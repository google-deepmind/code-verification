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
meta import Lean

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

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def hasRamAccess (e : Lean.Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => let s := n.getString!; s == "mem" || s == "regs" || s == "update"
    | _ => false).isSome

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if some decl.fvarId == negFVar? then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      let isRam := hasRamAccess ty
      cands := cands.push (decl.toExpr, fvs, !isAnd, !isRam)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let goalRam := hasRamAccess negTy
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then t1a := t1a.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > t2.size && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[negExpr]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if (← tryFacts t4.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if t4.size > 0 && (← tryFacts t4.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local syntax (name := pmOmegaTac) "pm_omega" : tactic

@[local tactic pmOmegaTac]
private meta def elabPmOmega : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_omega) => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore
  | _ => Lean.Elab.throwUnsupportedSyntax

local macro "fast_ram_not_mem" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let dsArr := ds.getElems
  `(tactic| (
    ram_simp_fin [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, $dsArr,*]
    first | decide | (intro _hMem; first | (clear * - _hMem; pm_omega) | pm_omega)))

local macro "fast_ram_not_mem" : tactic => `(tactic| fast_ram_not_mem [])

local macro "fast_ram_upd" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let dsArr := ds.getElems
  `(tactic| (
    dsimp only [AutoLinkNativeRamExec.straightData, MainSecurity.RAMData.set,
      MainSecurity.RAMBinOp.eval]
    repeat (first
      | rw [AutoLinkNativeTactics.regUpdate_self]
      | focus (
          rw [AutoLinkNativeTactics.regUpdate_of_ne]
          try swap
          intro _hEq
          have _hv := congrArg Fin.val _hEq
          ram_simp_fin [$dsArr,*] at _hv
          first | (clear * - _hv; revert _hv; decide) | (clear * - _hv; pm_omega) | pm_omega))))

local macro "fast_ram_upd" : tactic => `(tactic| fast_ram_upd [])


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
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec ramExec_step
  ramExec_det_next natToBits_length_le natToBits_length_mono natFieldBits_le_of_lt_pow
  binTreeAux binTreeAux_length_le binTreeAux_exec)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_ex ramExec_straight_jump ramExec_straight_branch_true
  ramExec_straight_noMem ramExec_straight_jump_noMem ramExec_straight_branch_true_noMem
  straightData straightTouched straightData_regs_of_not_mem straightData_mem_of_no_store)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics (regUpdate_self regUpdate_of_ne)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeBitLoop (bitCopyLoopCode bitCopyLoop_exec)

/-! ## 1. Pure `OracleComp` coupling (`CoupPure`) -/

section CoupPure
variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- Exact coupling of two `OracleComp spec` computations with relation `Rel` on the joint support. -/
@[expose] def CoupPure {α β : Type} (Rel : α → β → Prop)
    (x : OracleComp spec α) (y : OracleComp spec β) : Prop :=
  ∃ J : OracleComp spec (α × β),
    Prod.fst <$> J = x ∧ Prod.snd <$> J = y ∧ ∀ p ∈ support J, Rel p.1 p.2

theorem CoupPure.pure {α β : Type} {Rel : α → β → Prop} {a : α} {b : β} (h : Rel a b) :
    CoupPure (spec := spec) Rel (pure a) (pure b) :=
  ⟨Pure.pure (a, b), by simp, by simp, by simpa using h⟩

theorem CoupPure.refl {α : Type} (x : OracleComp spec α) : CoupPure (· = ·) x x :=
  ⟨(fun a => (a, a)) <$> x, by simp [Functor.map_map], by simp [Functor.map_map], fun p hp => by
    simp only [support_map, Set.mem_image] at hp; obtain ⟨_, -, rfl⟩ := hp; rfl⟩

theorem CoupPure.refl_mem {α : Type} (x : OracleComp spec α) :
    CoupPure (fun a b => a = b ∧ a ∈ support x) x x :=
  ⟨(fun a => (a, a)) <$> x, by simp [Functor.map_map], by simp [Functor.map_map], fun p hp => by
    simp only [support_map, Set.mem_image] at hp; obtain ⟨_, ha, rfl⟩ := hp; exact ⟨rfl, ha⟩⟩

theorem CoupPure.of_eq {α : Type} {x y : OracleComp spec α} (h : x = y) :
    CoupPure (· = ·) x y := h ▸ CoupPure.refl x

theorem CoupPure.eq {α : Type} {x y : OracleComp spec α} (h : CoupPure (· = ·) x y) : x = y := by
  obtain ⟨J, rfl, rfl, hEq⟩ := h; simp only [map_eq_bind_pure_comp]
  exact OracleComp.bind_congr_of_forall_mem_support J fun p hp => by simp [Function.comp, hEq p hp]

theorem CoupPure.mono {α β : Type} {R₁ R₂ : α → β → Prop} {x : OracleComp spec α} {y : OracleComp spec β}
    (h : CoupPure R₁ x y) (himp : ∀ a b, R₁ a b → R₂ a b) : CoupPure R₂ x y :=
  let ⟨J, h1, h2, hR⟩ := h; ⟨J, h1, h2, fun p hp => himp p.1 p.2 (hR p hp)⟩

theorem CoupPure.symm {α β : Type} {Rel : α → β → Prop} {x : OracleComp spec α} {y : OracleComp spec β}
    (h : CoupPure Rel x y) : CoupPure (fun b a => Rel a b) y x := by
  obtain ⟨J, h1, h2, hR⟩ := h
  refine ⟨Prod.swap <$> J, by simp [Functor.map_map, h2], by simp [Functor.map_map, h1], fun p hp => ?_⟩
  simp only [support_map, Set.mem_image] at hp; obtain ⟨q, hq, rfl⟩ := hp; exact hR q hq

theorem CoupPure.map {α β α' β' : Type} {Rel : α → β → Prop} {Rel' : α' → β' → Prop}
    {x : OracleComp spec α} {y : OracleComp spec β} (f : α → α') (g : β → β')
    (h : CoupPure Rel x y) (hfg : ∀ a b, Rel a b → Rel' (f a) (g b)) :
    CoupPure Rel' (f <$> x) (g <$> y) := by
  obtain ⟨J, rfl, rfl, hR⟩ := h
  refine ⟨Prod.map f g <$> J, by simp [Functor.map_map], by simp [Functor.map_map], fun p hp => ?_⟩
  simp only [support_map, Set.mem_image] at hp; obtain ⟨q, hq, rfl⟩ := hp; exact hfg q.1 q.2 (hR q hq)

/-- Support-indexed monadic bind constructed directly by `OracleComp.construct` (no `Inhabited`). -/
private noncomputable def bindOnSupport {α γ : Type} (J : OracleComp spec α) {P : α → Prop}
    (k : (a : α) → P a → OracleComp spec γ) : (∀ a ∈ support J, P a) → OracleComp spec γ :=
  OracleComp.construct (C := fun J' => (∀ a ∈ support J', P a) → OracleComp spec γ)
    (fun a h => k a (h a (by simp)))
    (fun t _ rec h =>
      (OracleSpec.query (spec := spec) t : OracleComp spec (spec.Range t)) >>= fun u =>
        rec u (fun a ha => h a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)))
    J

private theorem map_bindOnSupport_eq {α γ δ : Type} (J : OracleComp spec α) {P : α → Prop}
    (k : (a : α) → P a → OracleComp spec γ) (pr : γ → δ) (f : α → OracleComp spec δ)
    (hpr : ∀ a (ha : P a), pr <$> k a ha = f a) :
    ∀ (h : ∀ a ∈ support J, P a), pr <$> bindOnSupport J k h = J >>= f := by
  induction J using OracleComp.inductionOn with
  | pure a => intro _; change pr <$> k a _ = pure a >>= f; rw [pure_bind]; exact hpr a _
  | query_bind t mx ih =>
      intro _
      change pr <$> ((OracleSpec.query (spec := spec) t : OracleComp spec (spec.Range t)) >>=
        fun u => bindOnSupport (mx u) k _) = (query t >>= mx) >>= f
      rw [map_bind, bind_assoc]; exact bind_congr fun u => ih u _

private theorem mem_support_bindOnSupport {α γ : Type} (J : OracleComp spec α) {P : α → Prop}
    (k : (a : α) → P a → OracleComp spec γ) :
    ∀ (h : ∀ a ∈ support J, P a) {z : γ}, z ∈ support (bindOnSupport J k h) →
      ∃ (a : α) (ha : P a), a ∈ support J ∧ z ∈ support (k a ha) := by
  induction J using OracleComp.inductionOn with
  | pure a => intro h z hz; exact ⟨a, h a (by simp), by simp, hz⟩
  | query_bind t mx ih =>
      intro _ z hz
      change z ∈ support ((OracleSpec.query (spec := spec) t : OracleComp spec (spec.Range t)) >>=
        fun u => bindOnSupport (mx u) k _) at hz
      rw [mem_support_bind_iff] at hz; obtain ⟨u, -, hzu⟩ := hz
      obtain ⟨a, haP, haJ, hzk⟩ := ih u _ hzu
      exact ⟨a, haP, by rw [mem_support_bind_iff]; exact ⟨u, by simp, haJ⟩, hzk⟩

theorem CoupPure.bind {α β α' β' : Type} {Rel : α → β → Prop} {Rel' : α' → β' → Prop}
    {x : OracleComp spec α} {y : OracleComp spec β} {f : α → OracleComp spec α'} {g : β → OracleComp spec β'}
    (hxy : CoupPure Rel x y) (hfg : ∀ a b, Rel a b → CoupPure Rel' (f a) (g b)) :
    CoupPure Rel' (x >>= f) (y >>= g) := by
  classical
  obtain ⟨J, rfl, rfl, hJR⟩ := hxy
  let k : (p : α × β) → Rel p.1 p.2 → OracleComp spec (α' × β') := fun p hp => (hfg p.1 p.2 hp).choose
  refine ⟨bindOnSupport J k hJR,
    by rw [bind_map_left]; exact map_bindOnSupport_eq J k Prod.fst (fun p => f p.1) (fun p hp => (hfg p.1 p.2 hp).choose_spec.1) hJR,
    by rw [bind_map_left]; exact map_bindOnSupport_eq J k Prod.snd (fun p => g p.2) (fun p hp => (hfg p.1 p.2 hp).choose_spec.2.1) hJR,
    fun z hz => let ⟨p, hpR, _, hzk⟩ := mem_support_bindOnSupport J k hJR hz; (hfg p.1 p.2 hpR).choose_spec.2.2 z hzk⟩

theorem CoupPure.query_inl {α β : Type} {Rel : α → β → Prop} (u : ℕ)
    (k₁ : unifSpec.Range u → OracleComp (unifSpec + spec) α)
    (k₂ : unifSpec.Range u → OracleComp (unifSpec + spec) β)
    (hk : ∀ r, CoupPure Rel (k₁ r) (k₂ r)) :
    CoupPure Rel
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) : OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k₁)
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) : OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k₂) :=
  CoupPure.bind (CoupPure.refl _) fun r₁ _ hEq => hEq ▸ hk r₁

end CoupPure

/-! ## 2. Per-query `ShortAnsAt` / `eqOnAnsAt` & challenger simulation transport -/

section ShortTransport
variable {ι : Type}

theorem eqOnAnsAt.refl {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    eqOnAnsAt (spec := spec) ansBudget oa oa := rfl

theorem eqOnAnsAt.symm {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (h : eqOnAnsAt (spec := spec) ansBudget oa₁ oa₂) : eqOnAnsAt (spec := spec) ansBudget oa₂ oa₁ := h.symm

theorem eqOnAnsAt.trans {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type} {oa₁ oa₂ oa₃ : OracleComp (unifSpec + spec) α}
    (h₁ : eqOnAnsAt (spec := spec) ansBudget oa₁ oa₂) (h₂ : eqOnAnsAt (spec := spec) ansBudget oa₂ oa₃) :
    eqOnAnsAt (spec := spec) ansBudget oa₁ oa₃ := h₁.trans h₂

theorem eqOnAnsAt.bind {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α β : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    {f₁ f₂ : α → OracleComp (unifSpec + spec) β}
    (h : eqOnAnsAt (spec := spec) ansBudget oa₁ oa₂)
    (hf : ∀ a ∈ supportAnsAt (spec := spec) ansBudget oa₁, eqOnAnsAt (spec := spec) ansBudget (f₁ a) (f₂ a)) :
    eqOnAnsAt (spec := spec) ansBudget (oa₁ >>= f₁) (oa₂ >>= f₂) := by
  unfold eqOnAnsAt at h ⊢; rw [simulateQ_bind, simulateQ_bind, ← h]
  exact OracleComp.bind_congr_of_forall_mem_support _ hf

/-- Stateless per-query answer-length fit (`NonVacuityWitness.AnswersFitAt`). -/
@[expose] def AnswersFitAt {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec ProbComp) : Prop :=
  ∀ (q : spec.Domain) (a : spec.Range q), a ∈ support (impl q) → ShortAnsAt spec ansBudget q a

section ShortTree
variable {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- Along all `ShortAnsAt W ansBudget` paths of `X`, every emitted `W`-query `wq` has all outputs of
`impl wq` within `ShortAnsAt W ansBudget wq`. -/
@[expose] def AllQueriesShortUnderAt (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp)
    {α : Type} (X : OracleComp (unifSpec + W) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr wq => (∀ a ∈ support (impl wq), ShortAnsAt W ansBudget wq a) ∧
          ∀ a, ShortAnsAt W ansBudget wq a → r a) X

/-- Tree-level version of `AllQueriesShortUnderAt` on `OracleComp (unifSpec + specAnsAt W ansBudget)`. -/
@[expose] def AllQueriesShortTreeAt (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp)
    {α : Type} (T : OracleComp (unifSpec + specAnsAt W ansBudget) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr wq => (∀ a ∈ support (impl wq), ShortAnsAt W ansBudget wq a) ∧
          ∀ u : (specAnsAt W ansBudget).Range wq, r u) T

theorem allQueriesShortTreeAt_simulateQ_iff (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp)
    {α : Type} (X : OracleComp (unifSpec + W) α) :
    AllQueriesShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) X) ↔
      AllQueriesShortUnderAt ansBudget impl X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [AllQueriesShortTreeAt, AllQueriesShortUnderAt]
  | query_bind t mx ih =>
      rcases t with u | wq
      · exact forall_congr' fun r => ih r
      · rw [simulateQ_bind]
        change AllQueriesShortTreeAt ansBudget impl
            ((Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt W ansBudget) (.inr wq) :
              OracleComp (unifSpec + specAnsAt W ansBudget) ((specAnsAt W ansBudget).Range wq))) >>=
              fun r => simulateQ (restrictAnsAt ansBudget) (mx r)) ↔ _
        rw [bind_map_left]
        change ((∀ a ∈ support (impl wq), ShortAnsAt W ansBudget wq a) ∧
            ∀ u : { a : W.Range wq // ShortAnsAt W ansBudget wq a },
              AllQueriesShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) (mx u.1))) ↔ _
        simp only [Subtype.forall, ih]; rfl

theorem allQueriesShortTreeAt_map_iff (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp)
    {α β : Type} (f : α → β) (T : OracleComp (unifSpec + specAnsAt W ansBudget) α) :
    AllQueriesShortTreeAt ansBudget impl (f <$> T) ↔ AllQueriesShortTreeAt ansBudget impl T := by
  induction T using OracleComp.inductionOn with
  | pure _ => simp [map_pure, AllQueriesShortTreeAt]
  | query_bind t mx ih =>
      rw [map_bind]
      rcases t with u | wq
      · exact forall_congr' fun r => ih r
      · exact and_congr Iff.rfl (forall_congr' fun u => ih u)

theorem allQueriesShortUnderAt_of_answersFitAt {ansBudget : W.Domain → ℕ} {impl : QueryImpl W ProbComp}
    (hFit : AnswersFitAt ansBudget impl) {α : Type} (X : OracleComp (unifSpec + W) α) :
    AllQueriesShortUnderAt ansBudget impl X := by
  induction X using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t _ ih =>
      rcases t with _ | wq
      · exact fun r => ih r
      · exact ⟨fun a ha => hFit wq a ha, fun a _ => ih a⟩

private noncomputable def attachShortSupportAt {ansBudget : W.Domain → ℕ} {wq : W.Domain}
    (P : ProbComp (W.Range wq)) (h : ∀ a ∈ support P, ShortAnsAt W ansBudget wq a) :
    ProbComp { a : W.Range wq // ShortAnsAt W ansBudget wq a } :=
  bindOnSupport P (fun a ha => pure ⟨a, ha⟩) h

private theorem map_val_attachShortSupportAt {ansBudget : W.Domain → ℕ} {wq : W.Domain}
    (P : ProbComp (W.Range wq)) (h : ∀ a ∈ support P, ShortAnsAt W ansBudget wq a) :
    Subtype.val <$> attachShortSupportAt P h = P :=
  (map_bindOnSupport_eq P (fun a ha => pure (⟨a, ha⟩ : { a // ShortAnsAt W ansBudget wq a }))
    Subtype.val pure (fun _ _ => by simp) h).trans (bind_pure P)

/-- Evaluate `T : OracleComp (unifSpec + specAnsAt W ansBudget) α` into `ProbComp α`. -/
private noncomputable def evalShortTreeAt (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp)
    {α : Type} (T : OracleComp (unifSpec + specAnsAt W ansBudget) α) :
    AllQueriesShortTreeAt ansBudget impl T → ProbComp α :=
  OracleComp.construct (C := fun T' => AllQueriesShortTreeAt ansBudget impl T' → ProbComp α)
    (fun a _ => pure a)
    (fun q _ rec h => match q with
      | .inl u => (OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) >>= fun r => rec r (h r)
      | .inr wq => attachShortSupportAt (impl wq) h.1 >>= fun u => rec u (h.2 u)) T

private theorem evalShortTreeAt_congr (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp)
    {α : Type} {T₁ T₂ : OracleComp (unifSpec + specAnsAt W ansBudget) α} (hEq : T₁ = T₂)
    (h₁ : AllQueriesShortTreeAt ansBudget impl T₁) (h₂ : AllQueriesShortTreeAt ansBudget impl T₂) :
    evalShortTreeAt ansBudget impl T₁ h₁ = evalShortTreeAt ansBudget impl T₂ h₂ := by subst hEq; rfl

private theorem evalShortTreeAt_map (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp)
    {α β : Type} (f : α → β) (T : OracleComp (unifSpec + specAnsAt W ansBudget) α)
    (hT : AllQueriesShortTreeAt ansBudget impl T) :
    f <$> evalShortTreeAt ansBudget impl T hT =
      evalShortTreeAt ansBudget impl (f <$> T) ((allQueriesShortTreeAt_map_iff ansBudget impl f T).2 hT) := by
  induction T using OracleComp.inductionOn with
  | pure a => exact (map_pure f a).trans (evalShortTreeAt_congr ansBudget impl (map_pure f a).symm trivial _)
  | query_bind t _ ih =>
      rcases t with _ | _ <;> exact (map_bind ..).trans (bind_congr fun u => ih u _)

private theorem mem_support_evalShortTreeAt (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp)
    {α : Type} (T : OracleComp (unifSpec + specAnsAt W ansBudget) α) :
    ∀ (hT : AllQueriesShortTreeAt ansBudget impl T) {z : α},
      z ∈ support (evalShortTreeAt ansBudget impl T hT) → z ∈ support T := by
  induction T using OracleComp.inductionOn with
  | pure _ => intro _ _ hz; simpa [evalShortTreeAt] using hz
  | query_bind t _ ih =>
      intro hT z hz
      rcases t with u | wq
      · change z ∈ support ((OracleSpec.query (spec := unifSpec) u : ProbComp _) >>= _) at hz
        rw [mem_support_bind_iff] at hz ⊢; obtain ⟨r, -, hzr⟩ := hz; exact ⟨r, by simp, ih r _ hzr⟩
      · change z ∈ support (attachShortSupportAt (impl wq) hT.1 >>= _) at hz
        rw [mem_support_bind_iff] at hz ⊢; obtain ⟨u, -, hzu⟩ := hz; exact ⟨u, by simp, ih u _ hzu⟩

private theorem evalShortTreeAt_simulateQ_eq (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp)
    {α : Type} (X : OracleComp (unifSpec + W) α) (hX : AllQueriesShortUnderAt ansBudget impl X) :
    evalShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) X)
      ((allQueriesShortTreeAt_simulateQ_iff ansBudget impl X).2 hX) =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [evalShortTreeAt]
  | query_bind t mx ih =>
      rcases t with u | wq
      · have hSim : simulateQ (restrictAnsAt ansBudget) (liftM ((unifSpec + W).query (Sum.inl u)) >>= mx) =
            (OracleSpec.query (spec := unifSpec + specAnsAt W ansBudget) (.inl u) :
              OracleComp (unifSpec + specAnsAt W ansBudget) (unifSpec.Range u)) >>=
              fun r => simulateQ (restrictAnsAt ansBudget) (mx r) := by rw [simulateQ_bind, simulateQ_spec_query]; rfl
        refine (evalShortTreeAt_congr ansBudget impl hSim _
          (fun r => (allQueriesShortTreeAt_simulateQ_iff ansBudget impl (mx r)).2 (hX r))).trans ?_
        rw [simulateQ_bind, show simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl)
          (liftM ((unifSpec + W).query (Sum.inl u))) = (OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) by simp]
        exact bind_congr fun r => ih r (hX r)
      · have hSim : simulateQ (restrictAnsAt ansBudget) (liftM ((unifSpec + W).query (Sum.inr wq)) >>= mx) =
            (OracleSpec.query (spec := unifSpec + specAnsAt W ansBudget) (.inr wq) :
              OracleComp (unifSpec + specAnsAt W ansBudget) ((specAnsAt W ansBudget).Range wq)) >>=
              fun u => simulateQ (restrictAnsAt ansBudget) (mx u.1) := by
          rw [simulateQ_bind, simulateQ_spec_query]
          change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt W ansBudget) (.inr wq) :
            OracleComp (unifSpec + specAnsAt W ansBudget) ((specAnsAt W ansBudget).Range wq))) >>= _ = _
          simp [map_eq_bind_pure_comp]
        refine (evalShortTreeAt_congr ansBudget impl hSim _
          ⟨hX.1, fun u => (allQueriesShortTreeAt_simulateQ_iff ansBudget impl (mx u.1)).2 (hX.2 u.1 u.2)⟩).trans ?_
        change attachShortSupportAt (impl wq) hX.1 >>= _ = _
        rw [simulateQ_bind, show simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl)
          (liftM ((unifSpec + W).query (Sum.inr wq))) = impl wq by simp]
        conv_rhs => rw [← map_val_attachShortSupportAt (impl wq) hX.1]
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        exact bind_congr fun u => ih u.1 (hX.2 u.1 u.2)

/-- **Coupling transport from `restrictAnsAt ansBudget` to `QueryImpl.ofLift unifSpec ProbComp + impl`**
under query-scoped `AllQueriesShortUnderAt ansBudget impl Y`. -/
theorem coupPure_simulateQ_of_ansAt {ansBudget : W.Domain → ℕ} (impl : QueryImpl W ProbComp)
    {α β : Type} {Rel : α → β → Prop} {X : OracleComp (unifSpec + W) α} {Y : OracleComp (unifSpec + W) β}
    (hC : CoupPure Rel (simulateQ (restrictAnsAt ansBudget) X) (simulateQ (restrictAnsAt ansBudget) Y))
    (hY : AllQueriesShortUnderAt ansBudget impl Y) :
    CoupPure Rel
      (simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X)
      (simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Y) := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  have hYT := (allQueriesShortTreeAt_simulateQ_iff ansBudget impl Y).2 hY
  have hJT : AllQueriesShortTreeAt ansBudget impl J := by rwa [← hJ2, allQueriesShortTreeAt_map_iff] at hYT
  have hXT : AllQueriesShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) X) := by
    rw [← hJ1, allQueriesShortTreeAt_map_iff]; exact hJT
  refine ⟨evalShortTreeAt ansBudget impl J hJT,
    by rw [evalShortTreeAt_map, evalShortTreeAt_congr ansBudget impl hJ1 _ hXT]
       exact evalShortTreeAt_simulateQ_eq ansBudget impl X ((allQueriesShortTreeAt_simulateQ_iff ansBudget impl X).1 hXT),
    by rw [evalShortTreeAt_map, evalShortTreeAt_congr ansBudget impl hJ2 _ hYT]
       exact evalShortTreeAt_simulateQ_eq ansBudget impl Y hY,
    fun p hp => hJR p (mem_support_evalShortTreeAt ansBudget impl J hJT hp)⟩

end ShortTree
end ShortTransport

/-! ## 3. Free-monad inversion of `restrictAnsAt` & `AllQueriesFitShortAt` -/

section Inversion
variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem simulateQ_restrictAnsAt_queryBind_inl (ansBudget : spec.Domain → ℕ) {α : Type} (u : ℕ)
    (k : (unifSpec + spec).Range (.inl u) → OracleComp (unifSpec + spec) α) :
    simulateQ (restrictAnsAt (spec := spec) ansBudget) (OracleComp.queryBind (spec := unifSpec + spec) (.inl u) k) =
      OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget) (.inl u)
        (fun r => simulateQ (restrictAnsAt (spec := spec) ansBudget) (k r)) := by
  change simulateQ (restrictAnsAt (spec := spec) ansBudget)
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) : OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k) = _
  rw [simulateQ_bind]; rfl

private theorem simulateQ_restrictAnsAt_queryBind_inr (ansBudget : spec.Domain → ℕ) {α : Type} (t : spec.Domain)
    (k : (unifSpec + spec).Range (.inr t) → OracleComp (unifSpec + spec) α) :
    simulateQ (restrictAnsAt (spec := spec) ansBudget) (OracleComp.queryBind (spec := unifSpec + spec) (.inr t) k) =
      OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget) (.inr t)
        (fun a : (specAnsAt spec ansBudget).Range t => simulateQ (restrictAnsAt (spec := spec) ansBudget) (k a.1)) := by
  change simulateQ (restrictAnsAt (spec := spec) ansBudget) (liftM ((unifSpec + spec).query (.inr t)) >>= k) = _
  rw [simulateQ_bind, simulateQ_spec_query]
  change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr t) :
    OracleComp (unifSpec + specAnsAt spec ansBudget) ((specAnsAt spec ansBudget).Range t))) >>= _ = _
  rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp, pure_bind]; rfl

theorem eqOnAnsAt_pure_left {ansBudget : spec.Domain → ℕ} {α : Type} {x : α} {oa : OracleComp (unifSpec + spec) α}
    (h : eqOnAnsAt (spec := spec) ansBudget (pure x) oa) : oa = pure x := by
  unfold eqOnAnsAt at h; cases oa with
  | pure y =>
      change (PFunctor.FreeM.pure x : OracleComp (unifSpec + specAnsAt spec ansBudget) α) = PFunctor.FreeM.pure y at h
      injection h with hxy; subst hxy; rfl
  | queryBind q _ =>
      rcases q with _ | _
      · rw [simulateQ_restrictAnsAt_queryBind_inl] at h; nomatch h
      · rw [simulateQ_restrictAnsAt_queryBind_inr] at h; nomatch h

theorem eqOnAnsAt_queryBind_inl_left {ansBudget : spec.Domain → ℕ} {α : Type} {u : ℕ}
    {k₁ : (unifSpec + spec).Range (.inl u) → OracleComp (unifSpec + spec) α} {oa : OracleComp (unifSpec + spec) α}
    (h : eqOnAnsAt (spec := spec) ansBudget (OracleComp.queryBind (spec := unifSpec + spec) (.inl u) k₁) oa) :
    ∃ k₂ : (unifSpec + spec).Range (.inl u) → OracleComp (unifSpec + spec) α,
      oa = OracleComp.queryBind (spec := unifSpec + spec) (.inl u) k₂ ∧
      ∀ r, eqOnAnsAt (spec := spec) ansBudget (k₁ r) (k₂ r) := by
  unfold eqOnAnsAt at h; rw [simulateQ_restrictAnsAt_queryBind_inl] at h
  cases oa with
  | pure y => change OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget) (.inl u) _ = PFunctor.FreeM.pure y at h; nomatch h
  | queryBind q k₂ =>
      rcases q with u₂ | t₂
      · rw [simulateQ_restrictAnsAt_queryBind_inl] at h; injection h with hq hk; injection hq with hu; subst hu
        exact ⟨k₂, rfl, fun r => congrFun (eq_of_heq hk) r⟩
      · rw [simulateQ_restrictAnsAt_queryBind_inr] at h; injection h with hq _; nomatch hq

theorem eqOnAnsAt_queryBind_inr_left {ansBudget : spec.Domain → ℕ} {α : Type} {t : spec.Domain}
    {k₁ : (unifSpec + spec).Range (.inr t) → OracleComp (unifSpec + spec) α} {oa : OracleComp (unifSpec + spec) α}
    (h : eqOnAnsAt (spec := spec) ansBudget (OracleComp.queryBind (spec := unifSpec + spec) (.inr t) k₁) oa) :
    ∃ k₂ : (unifSpec + spec).Range (.inr t) → OracleComp (unifSpec + spec) α,
      oa = OracleComp.queryBind (spec := unifSpec + spec) (.inr t) k₂ ∧
      ∀ (a : spec.Range t), ShortAnsAt spec ansBudget t a → eqOnAnsAt (spec := spec) ansBudget (k₁ a) (k₂ a) := by
  unfold eqOnAnsAt at h; rw [simulateQ_restrictAnsAt_queryBind_inr] at h
  cases oa with
  | pure y => change OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget) (.inr t) _ = PFunctor.FreeM.pure y at h; nomatch h
  | queryBind q k₂ =>
      rcases q with u₂ | t₂
      · rw [simulateQ_restrictAnsAt_queryBind_inl] at h; injection h with hq _; nomatch hq
      · rw [simulateQ_restrictAnsAt_queryBind_inr] at h; injection h with hq hk; injection hq with ht; subst ht
        exact ⟨k₂, rfl, fun a ha => congrFun (eq_of_heq hk) ⟨a, ha⟩⟩

/-- Every game query emitted along `ShortAnsAt G ansG` execution paths encodes in at most `n` bits. -/
@[expose] def AllQueriesFitShortAt (G : OracleSpec ι) [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (n : ℕ) (ansG : G.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t => (BitCodec.encode t).length ≤ n ∧ ∀ a, ShortAnsAt G ansG t a → r a) oa

theorem allQueriesFitShortAt_of_allQueriesFit {G : OracleSpec ι} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {n : ℕ} (ansG : G.Domain → ℕ) {α : Type} {oa : OracleComp (unifSpec + G) α}
    (h : AllQueriesFit n oa) : AllQueriesFitShortAt G n ansG oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih => rcases q with _ | _ <;> [exact fun r => ih r (h r); exact ⟨h.1, fun a _ => ih a (h.2 a)⟩]

end Inversion

/-! ## 6. Bank-0 save/restore (`copyWordsCode`) -/

section Stage2Gadgets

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
    copyMemRange m srcBase dstBase 0 = m := by funext a; simp [copyMemRange]

private theorem copyMemRange_step (m : ℕ → ℕ) (srcCur dstCur rem : ℕ)
    (hDisj : srcCur + (rem + 1) ≤ dstCur ∨ dstCur + (rem + 1) ≤ srcCur) :
    copyMemRange (Function.update m dstCur (m srcCur)) (srcCur + 1) (dstCur + 1) rem =
      copyMemRange m srcCur dstCur (rem + 1) := by
  funext a; unfold copyMemRange
  rcases eq_or_ne a dstCur with rfl | ha0
  · split_ifs <;> first | pm_omega | simp
  · split_ifs <;> first | pm_omega | (rw [Function.update_of_ne (by pm_omega)]; congr 1; pm_omega) | exact Function.update_of_ne ha0 _ _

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
  let bIter : RAMProgram r :=
    [.branch (.eq regSA regEnd) (loopPC + 6), .load regV regSA, .store regDA regV,
     .bin .add regSA regSA regOne, .bin .add regDA regDA regOne]
  intro rem; induction rem with
  | zero =>
      intro srcCur dstCur c hpc _ hSA _ hEnd _ _ _ htime
      have hP0 : ProgAt p loopPC ([] ++ [.branch (.eq regSA regEnd) (loopPC + 6)]) :=
        fun k hk => by simp at hk; subst hk; simpa [copyWordsLoop] using hProg 0 (by simp [copyWordsLoop])
      exact ⟨_, ramExec_straight_branch_true (spec := spec) (w := w) (maxTime := maxTime) hP0 hpc trivial
        (by dsimp [straightData, AutoLinkNativeRamExec.ramCondProp]; rw [hSA, hEnd]; pm_omega) (by simp; pm_omega),
        rfl, (copyMemRange_zero _ _ _).symm, rfl, by simp [straightTouched], by simp, fun _ _ _ _ => rfl⟩
  | succ rem ih =>
      intro srcCur dstCur c hpc h1 hSA hDA hEnd hFS hFD hDisj htime
      obtain ⟨c_next, hs', hpcN, hdN, htN, hqN, htcN⟩ :=
        AutoLinkNativeRamExec.ramExec_straight_jump_ex (spec := spec) (w := w) (maxTime := maxTime) (is := bIter) hProg hpc
          (by simp only [bIter, AutoLinkNativeRamExec.straightOk, AutoLinkNativeRamExec.ramCondProp,
                RAMData.set, RAMBinOp.eval, Function.update_of_ne hSAV, Function.update_of_ne h1V,
                Function.update_of_ne hSADA.symm, Function.update_of_ne hDAV, Function.update_of_ne h1SA, hSA, hDA, hEnd, h1]
              exact ⟨by pm_omega, by unfold Fits at hFS ⊢; pm_omega, by unfold Fits at hFD ⊢; pm_omega, trivial⟩)
          (by dsimp [bIter]; pm_omega)
      have hFrNext : ∀ rg : Fin r, rg ≠ regSA → rg ≠ regDA → rg ≠ regV → c_next.data.regs rg = c.data.regs rg :=
        fun rg h1' h2' h3' => hdN ▸ straightData_regs_of_not_mem bIter c.data rg (by simp [bIter, AutoLinkNativeRamExec.straightWrittenRegs, h1', h2', h3'])
      obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
        ih (srcCur + 1) (dstCur + 1) c_next hpcN ((hFrNext _ h1SA h1DA h1V).trans h1)
          (by rw [hdN]; simp [bIter, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne hSADA, Function.update_of_ne hSAV, Function.update_of_ne h1V, hSA, h1])
          (by rw [hdN]; simp [bIter, straightData, RAMData.set, RAMBinOp.eval, Function.update_of_ne hSADA.symm, Function.update_of_ne hDAV, Function.update_of_ne h1SA, Function.update_of_ne h1V, hDA, h1])
          (by rw [hFrNext _ hSAEnd.symm hDAEnd.symm hEndV, hEnd]; pm_omega)
          (by unfold Fits at hFS ⊢; pm_omega) (by unfold Fits at hFD ⊢; pm_omega) (by pm_omega) (by dsimp [bIter] at htN; pm_omega)
      refine ⟨c', hs'.trans hc', hpc', ?_, hq'.trans hqN, ?_, by dsimp [bIter] at htN; pm_omega,
        fun rg h1' h2' h3' => (hrg' rg h1' h2' h3').trans (hFrNext rg h1' h2' h3')⟩
      · rw [hmem', hdN]; simp only [bIter, straightData, RAMData.set, Function.update_of_ne hDAV, Function.update_self, hSA, hDA]
        exact copyMemRange_step c.data.mem srcCur dstCur rem hDisj
      · rw [htc', htcN]; simp only [bIter, straightTouched, RAMData.set, Function.update_of_ne hDAV, hSA, hDA]
        ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
        by_cases ha : a ∈ c.touched <;> [simp [ha]; (simp [ha]; pm_omega)]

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
  obtain ⟨c₃, hs', hpc3, hd3, ht3, hq3, htc3⟩ :=
    ramExec_straight_ex (spec := spec) (w := w) (maxTime := maxTime) (is := bH) (pc' := basePC + 3) hHead hpc rfl
      ⟨by unfold Fits at hFS ⊢; pm_omega, by unfold Fits at hFD ⊢; pm_omega, hFS, trivial⟩ (by dsimp [bH]; pm_omega)
  have hFr3 : ∀ rg : Fin r, rg ∉ [regSA, regDA, regEnd] → c₃.data.regs rg = c.data.regs rg :=
    fun rg hrg => hd3 ▸ straightData_regs_of_not_mem bH c.data rg hrg
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
    copyWordsLoop_exec (spec := spec) (maxTime := maxTime) regOne regSA regDA regEnd regV hDistinct (basePC + 3) hLoop
      nWords srcBase dstBase c₃ hpc3 ((hFr3 _ (by simp [h1SA, h1DA, h1End])).trans hOne)
      (by rw [hd3]; simp [bH, straightData, RAMData.set, Function.update_of_ne hSAEnd, Function.update_of_ne hSADA])
      (by rw [hd3]; simp [bH, straightData, RAMData.set, Function.update_of_ne hDAEnd])
      (by rw [hd3]; simp [bH, straightData, RAMData.set]) hFS hFD hDisj (by dsimp [bH] at ht3; pm_omega)
  refine ⟨c', hs'.trans hc', by pm_omega, by rwa [hd3, straightData_mem_of_no_store bH c.data rfl] at hmem',
    hq'.trans hq3, by simpa [htc3, bH, straightTouched] using htc', by dsimp [bH] at ht3; pm_omega,
    fun rg h1 h2 h3 h4 => (hrg' rg h1 h2 h4).trans (hFr3 rg (by simp [h1, h2, h3]))⟩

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
  split_ifs <;> first | pm_omega | exact congrArg m (by pm_omega)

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

/-- Exact instruction lookup in `compileAdvBodyAux`, pairing `.query`/`.halt` with their site
ordinals in `advQuerySitesAux` / `advHaltSitesAux`. -/
theorem compileAdvBodyAux_getElem {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (advBasePC qStubsBase hStubsBase faultPC L_A : ℕ) :
    ∀ (pc qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)) (i : ℕ) (hi : i < xs.length),
      let out := (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd xs)[i]'(by
        simp; pm_omega)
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
      have hi' : i < rest.length := by simp at hi; pm_omega
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      have ih := compileAdvBodyAux_getElem embA advBasePC qStubsBase hStubsBase faultPC L_A
        (pc + 1) qOrd' hOrd' rest i hi'
      have hGet :
          (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd
              (instr :: rest))[i + 1]'(by simp; pm_omega) =
            (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd' hOrd'
              rest)[i]'(by simp; pm_omega) := by
        dsimp only [compileAdvBodyAux, qOrd', hOrd']
        cases instr <;> exact List.getElem_cons_succ _ _ i _
      dsimp only at ih ⊢
      simp only [List.getElem_cons_succ]
      rw [hGet]
      cases hxi : rest[i] with
      | query ptr len outR outLen =>
          rw [hxi] at ih; obtain ⟨k', hk', hout, hsite⟩ := ih
          cases instr with
          | query _ _ _ _ => exact ⟨k' + 1, Nat.succ_lt_succ hk', by rw [hout]; dsimp [qOrd']; congr 1; pm_omega, by simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hsite⟩
          | _ => exact ⟨k', hk', hout, by simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hsite⟩
      | halt ptr len =>
          rw [hxi] at ih; obtain ⟨m', hm', hout, hsite⟩ := ih
          cases instr with
          | halt _ _ => exact ⟨m' + 1, Nat.succ_lt_succ hm', by rw [hout]; dsimp [hOrd']; congr 1; pm_omega, by simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hsite⟩
          | _ => exact ⟨m', hm', hout, by simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hsite⟩
      | _ => rw [hxi] at ih; exact ih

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
      pm_omega

theorem compileQueryStubsAux_progAt {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r) (qHandlerPC : ℕ) {p : RAMProgram r} :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A))
      (_hP : ProgAt p off
        (compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites))
      (k : ℕ) (hk : k < sites.length),
      ProgAt p (off + 5 * k)
        (compileQueryStub embA regAPtr regALen regAOut regRetIdx qHandlerPC (k₀ + k) sites[k])
  | _, _, [], _, _, hk => by simp at hk
  | off, k₀, _ :: _, hP, 0, _ => by simpa using (ProgAt.split_append hP).1
  | off, k₀, _ :: rest, hP, k + 1, hk => by
      have hSub := compileQueryStubsAux_progAt embA regAPtr regALen regAOut regRetIdx qHandlerPC
        (off + 5) (k₀ + 1) rest (by simpa [compileQueryStub] using (ProgAt.split_append hP).2) k (by simp at hk; pm_omega)
      simpa [show off + 5 + 5 * k = off + 5 * (k + 1) by pm_omega, show k₀ + 1 + k = k₀ + (k + 1) by pm_omega] using hSub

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
      pm_omega

theorem compileHaltStubs_progAt {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen : Fin r) (hHandlerPC : ℕ) {p : RAMProgram r} :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A))
      (_hP : ProgAt p off (compileHaltStubs embA regAPtr regALen hHandlerPC sites))
      (m : ℕ) (hm : m < sites.length),
      ProgAt p (off + 3 * m) (compileHaltStub embA regAPtr regALen hHandlerPC sites[m])
  | _, [], _, _, hm => by simp at hm
  | off, _ :: _, hP, 0, _ => (ProgAt.split_append hP).1
  | off, _ :: rest, hP, m + 1, hm => by
      have hSub := compileHaltStubs_progAt embA regAPtr regALen hHandlerPC (off + 3) rest
        (by simpa [compileHaltStub] using (ProgAt.split_append hP).2) m (by simp at hm; pm_omega)
      simpa [show off + 3 + 3 * m = off + 3 * (m + 1) by pm_omega] using hSub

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
  · subst hn0; simp [advDispFuel]; pm_omega
  · have hlog : Nat.log 2 n < w := Nat.log_lt_of_lt_pow hn0 hn
    unfold advDispFuel; pm_omega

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
  pm_omega

private theorem exec_jump_straight_jump {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p bS : RAMProgram r} {pc_k tgt endPC : ℕ}
    (hNoMem : AutoLinkNativeRamExec.straightHasMem bS = false)
    (hJump : p[pc_k]? = some (.jump tgt))
    (hStub : ProgAt p tgt (bS ++ [.jump endPC]))
    (c : RAMCfg r) (hpc : c.pc = pc_k)
    (hOk : AutoLinkNativeRamExec.straightOk w bS c.data)
    (htime : c.time + (bS.length + 2) ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        ⟨endPC, ⟨(straightData bS c.data).regs, c.data.mem⟩,
         c.time + (bS.length + 2), c.queries, c.touched⟩ := by
  let c₀ : RAMCfg r := { c with pc := tgt, time := c.time + 1 }
  have hE0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₀ :=
    ramExec_det_next (hpc ▸ hJump) (by simp [ramInstrPreCost]; pm_omega)
      (by unfold ramStep; rw [hpc, hJump]) (by dsimp [c₀]; pm_omega)
  have hs := ramExec_straight_jump_noMem (spec := spec) (w := w) (maxTime := maxTime)
    (is := bS) hStub (c := c₀) rfl hNoMem hOk (by dsimp [c₀]; pm_omega)
  simpa [c₀, show c.time + 1 + (bS.length + 1) = c.time + (bS.length + 2) by pm_omega] using hE0.trans hs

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
  let bS : RAMProgram r := [.copy regAPtr (embA ptr), .copy regALen (embA len),
    .copy regAOut (embA outR), .const regRetIdx k]
  refine ⟨_, exec_jump_straight_jump (bS := bS) rfl hJump hStub c hpc ⟨hFitsK, trivial⟩ htime,
    rfl, rfl, rfl, rfl, le_rfl, ?_, ?_, ?_, ?_,
    fun rg hrg => straightData_regs_of_not_mem bS c.data rg hrg⟩
  · dsimp [bS, straightData, RAMData.set]
    rw [Function.update_of_ne hPR, Function.update_of_ne hPO, Function.update_of_ne hPL, Function.update_self]
  · dsimp [bS, straightData, RAMData.set]
    rw [Function.update_of_ne hLR, Function.update_of_ne hLO, Function.update_self, Function.update_of_ne hLenNot]
  · dsimp [bS, straightData, RAMData.set]
    rw [Function.update_of_ne hOR, Function.update_self, Function.update_of_ne hOutNot2, Function.update_of_ne hOutNot1]
  · dsimp [bS, straightData, RAMData.set]; rw [Function.update_self]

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
  let bS : RAMProgram r := [.copy regAPtr (embA ptr), .copy regALen (embA len)]
  refine ⟨_, exec_jump_straight_jump (bS := bS) rfl hJump hStub c hpc trivial htime,
    rfl, rfl, rfl, rfl, le_rfl, ?_, ?_,
    fun rg hrg => straightData_regs_of_not_mem bS c.data rg hrg⟩
  · dsimp [bS, straightData, RAMData.set]; rw [Function.update_of_ne hNe, Function.update_self]
  · dsimp [bS, straightData, RAMData.set]; rw [Function.update_self, Function.update_of_ne hLenNot]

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
  unfold natFieldBits; pm_omega

private theorem natFieldBits_lt32 {x : ℕ} (h : x < 32) : natFieldBits x ≤ 12 := by
  simpa using natFieldBits_le_of_lt_pow (k := 5) h

private theorem natFieldBits_le_398 {K x : ℕ} (hK : K ≤ 198) (hx : x < 2 ^ K) :
    natFieldBits x ≤ 398 :=
  le_trans (natFieldBits_le_of_lt_pow hx) (by pm_omega)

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
      have : natFieldBits retPC ≤ 398 := natFieldBits_le_398 hK (hLeaves (outR, retPC) (by simp))
      have := natFieldBits_lt32 hSys.2.2
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits,
        List.length_singleton, Nat.one_mul]; pm_omega
  | 0, _, _, l₁ :: l₂ :: rest, _, _, _, _ => by
      have := natFieldBits_lt32 hSys.2.1
      have : natFieldBits 0 ≤ 2 := by simpa using natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      have : 2 ≤ (l₁ :: l₂ :: rest).length := by simp
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; pm_omega
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, _, hIdx, hPC, hLeaves => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      have hm_pos : 1 ≤ m := by simp [m, leaves]; pm_omega
      have hm_lt : m < leaves.length := by simp [m, leaves]; pm_omega
      have hneR : leaves.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; pm_omega
      have hneL : leaves.take m ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at this; simp at this; pm_omega
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      have hLenTot : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC (l₁ :: l₂ :: rest)).length =
          2 + codeR.length + codeL.length := by simp [leaves, m, codeR, leftPC, codeL, binTreeAux]; pm_omega
      rw [hLenTot] at hPC; change idxBase + leaves.length ≤ 2 ^ K at hIdx
      have hPCR : (basePC + 2) + codeR.length ≤ 2 ^ K := by pm_omega
      have hPCL : leftPC + codeL.length ≤ 2 ^ K := by dsimp [leftPC]; pm_omega
      have ihR := ramInstrBits_binTreeAux_le_gen regRet regTmp regVal K hK hSys fuel
        (idxBase + m) (basePC + 2) (leaves.drop m) hneR (by rw [List.length_drop]; pm_omega)
        hPCR (fun l hl => hLeaves l (List.mem_of_mem_drop hl))
      have ihL := ramInstrBits_binTreeAux_le_gen regRet regTmp regVal K hK hSys fuel
        idxBase leftPC (leaves.take m) hneL (by rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]; pm_omega)
        hPCL (fun l hl => hLeaves l (List.mem_of_mem_take hl))
      rw [List.length_drop] at ihR; rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at ihL
      have hSumSplit : ((leaves.take m).map (fun l => natFieldBits l.1.val)).sum +
          ((leaves.drop m).map (fun l => natFieldBits l.1.val)).sum =
          (leaves.map (fun l => natFieldBits l.1.val)).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      have := natFieldBits_lt32 hSys.1; have := natFieldBits_lt32 hSys.2.1
      have := natFieldBits_le_398 hK (by pm_omega : idxBase + m < 2 ^ K)
      have hposL : 1 ≤ codeL.length := by
        dsimp only [codeL]; rcases htk : leaves.take m with _ | ⟨⟨_, _⟩, tl⟩
        · exact False.elim (hneL htk)
        · cases tl with | nil => simp [binTreeAux] | cons _ _ => cases fuel <;> simp [binTreeAux]
      have := natFieldBits_le_398 hK (by dsimp [leftPC] at hPC ⊢; pm_omega : leftPC < 2 ^ K)
      have hUnf : ((binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC (l₁ :: l₂ :: rest)).map ramInstrBits).sum =
          (4 + natFieldBits regTmp.val + natFieldBits (idxBase + m)) +
          (4 + 1 + natFieldBits regRet.val + natFieldBits regTmp.val + natFieldBits leftPC) +
          (codeR.map ramInstrBits).sum + (codeL.map ramInstrBits).sum := by
        simp [leaves, m, codeR, leftPC, codeL, binTreeAux, ramInstrBits]; pm_omega
      rw [hUnf]; dsimp only [codeR, codeL]
      change _ ≤ leaves.length * 1265 + (leaves.map (fun l => natFieldBits l.1.val)).sum; pm_omega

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
      have ih := compileQueryStubsAux_bits_le_gen embA regAPtr regALen regAOut regRetIdx qHandlerPC
        K hK hSys hEmb hQH (k₀ + 1) rest (by simp at hKB; pm_omega)
      have := natFieldBits_lt32 hSys.1; have := natFieldBits_lt32 hSys.2.1
      have := natFieldBits_lt32 hSys.2.2.1; have := natFieldBits_lt32 hSys.2.2.2
      have := hEmb ptr; have := hEmb len; have := hEmb outR
      have := natFieldBits_le_398 hK (by simp at hKB; pm_omega : k₀ < 2 ^ K)
      have := natFieldBits_le_398 hK hQH
      simp only [compileQueryStubsAux, compileQueryStub, List.map_append, List.sum_append,
        List.map, List.sum_cons, List.sum_nil, ramInstrBits]
      pm_omega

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
      have := natFieldBits_lt32 hSys.1; have := natFieldBits_lt32 hSys.2
      have := hEmb ptr; have := hEmb len; have := natFieldBits_le_398 hK hHH
      simp only [compileHaltStubs, compileHaltStub, List.map_append, List.sum_append,
        List.map, List.sum_cons, List.sum_nil, ramInstrBits]
      pm_omega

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
      have := natFieldBits_le_398 hK hFault
      simp [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, ramInstrBits]; pm_omega
  | pc, qOrd, hOrd, instr :: rest, hQB, hHB => by
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      have ih := compileAdvBodyAux_bits_le_gen embA advBasePC qStubsBase hStubsBase faultPC L_A K
        hK hEmb hAdvEnd hFault (pc + 1) qOrd' hOrd' rest
        (by cases instr <;> (simp only [qOrd', advQuerySitesAux, List.length_cons] at hQB ⊢; pm_omega))
        (by cases instr <;> (simp only [hOrd', advHaltSitesAux, List.length_cons] at hHB ⊢; pm_omega))
      have hSafeT : ∀ t, natFieldBits (if t < L_A then advBasePC + t else faultPC) ≤ 398 := fun t => by
        split_ifs with ht <;> exact natFieldBits_le_398 hK (by pm_omega)
      have := natFieldBits_le_398 hK hFault
      cases instr with
      | const d v =>
          have := hEmb d
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; pm_omega
      | copy d s | load d s | store d s | rand d s =>
          have := hEmb d; have := hEmb s
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; pm_omega
      | bin _ d j₁ j₂ =>
          have := hEmb d; have := hEmb j₁; have := hEmb j₂
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; pm_omega
      | jump t =>
          have := hSafeT t
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; pm_omega
      | branch cnd t =>
          have := hSafeT t
          cases cnd with
          | eq j₁ j₂ | lt j₁ j₂ =>
              have := hEmb j₁; have := hEmb j₂
              dsimp only [qOrd', hOrd', compileAdvBodyAux, mapCond, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; pm_omega
      | «macro» _ _ _ _ _ =>
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; pm_omega
      | query p l o n =>
          have := natFieldBits_le_398 hK (by simp only [advQuerySitesAux, List.length_cons] at hQB; pm_omega : qStubsBase + 5 * qOrd < 2 ^ K)
          have := natFieldBits_ge_two p.val; have := natFieldBits_ge_two l.val
          have := natFieldBits_ge_two o.val; have := natFieldBits_ge_two n.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; pm_omega
      | halt p l =>
          have := natFieldBits_le_398 hK (by simp only [advHaltSitesAux, List.length_cons] at hHB; pm_omega : hStubsBase + 3 * hOrd < 2 ^ K)
          have := natFieldBits_ge_two p.val; have := natFieldBits_ge_two l.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; pm_omega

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
      have ih := advQuerySitesAux_pc_lt_early (pc + 1) rest s
      cases instr with
      | query _ _ _ _ => rcases List.mem_cons.1 hs with rfl | hs <;> [simp; (have := ih hs; simp; pm_omega)]
      | _ => have := ih hs; simp; pm_omega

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
    simp [compileAdvUnit, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves]; pm_omega
  rw [hLenTot] at hEnd
  have hAdvEnd : advBasePC + p_A.length ≤ 2 ^ K := by pm_omega
  have hQB : qStubsBase + 5 * (0 + qSites.length) ≤ 2 ^ K := by dsimp [qStubsBase]; pm_omega
  have hHB : hStubsBase + 3 * (0 + hSites.length) ≤ 2 ^ K := by dsimp [hStubsBase, qStubsBase]; pm_omega
  have hBody := compileAdvBodyAux_bits_le_gen embA advBasePC qStubsBase hStubsBase faultPC p_A.length K hK hEmb hAdvEnd hFault 0 0 0 p_A hQB hHB
  have hQStubs := compileQueryStubsAux_bits_le_gen embA regAPtr regALen regAOut regRetIdx qHandlerPC K hK ⟨hSys.1, hSys.2.1, hSys.2.2.1, hSys.2.2.2.1⟩ hEmb hQH 0 qSites (by pm_omega)
  have hHStubs := compileHaltStubs_bits_le_gen embA regAPtr regALen hHandlerPC K hK ⟨hSys.1, hSys.2.1⟩ hEmb hHH hSites
  have hTreeQ : ((binTreeAux regRetIdx regTmp regVal (advDispFuel qSites.length) 0 dispBase leaves).map ramInstrBits).sum +
      ((compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC 0 qSites).map ramInstrBits).sum ≤
      (qSites.map (fun s => 3673 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
        natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum + 54 := by
    by_cases hne : leaves = []
    · have hq0 : qSites = [] := by cases hq : qSites with | nil => rfl | cons _ _ => simp [leaves, advDispLeaves, hq] at hne
      have hTmpB : natFieldBits regTmp.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.2.2.2.1
      have h0 : natFieldBits 0 ≤ 2 := by simpa using natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      rw [hne, hq0]; simp only [binTreeAux, compileQueryStubsAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; pm_omega
    · have hLeavesOK : ∀ l ∈ leaves, l.2 < 2 ^ K := by
        intro l hl; simp only [leaves, advDispLeaves, List.mem_map] at hl
        obtain ⟨⟨pc, p1, p2, p3, p4⟩, hs, rfl⟩ := hl
        have hpc := advQuerySitesAux_pc_lt_early 0 p_A (pc, p1, p2, p3, p4) hs; dsimp only at hpc ⊢; pm_omega
      have hLeavesLen : leaves.length = qSites.length := by simp [leaves, advDispLeaves]
      have hB := ramInstrBits_binTreeAux_le_gen regRetIdx regTmp regVal K hK
        ⟨hSys.2.2.2.1, hSys.2.2.2.2.1, hSys.2.2.2.2.2⟩ (advDispFuel qSites.length) 0 dispBase leaves hne
        (by rw [hLeavesLen]; pm_omega) (by dsimp [dispBase, hStubsBase, qStubsBase] at hEnd ⊢; pm_omega) hLeavesOK
      rw [hLeavesLen] at hB
      have hComb := qSites_tree_sum_le embA hEmb advBasePC qSites
      dsimp only [leaves, qSites] at hQStubs hComb hB ⊢; pm_omega
  dsimp only [compileAdvUnit]; simp only [List.map_append, List.sum_append]
  change ((compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC p_A.length 0 0 p_A).map ramInstrBits).sum +
      ((compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC 0 qSites).map ramInstrBits).sum +
      ((compileHaltStubs embA regAPtr regALen hHandlerPC hSites).map ramInstrBits).sum +
      ((binTreeAux regRetIdx regTmp regVal (advDispFuel qSites.length) 0 dispBase leaves).map ramInstrBits).sum ≤ _
  dsimp only [qSites, hSites] at hHStubs hTreeQ ⊢; pm_omega

end AdvCompile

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
  rw [hMem (a + j) (hIco (a + j) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩))]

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

/-- Shared canonical step-expansion lemma at a non-faulting `.query` instruction. -/
private theorem ramStepWithin_query_eq {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A : ℕ} {p_A : RAMProgram r_A} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem : List Bool}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem)) :
    ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
          OracleComp (unifSpec + G) (G.Range gq)) >>= fun a =>
        let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
        let wL := packBits w b
        let cN : RAMCfg r_A :=
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen b.length, writeWords c_A.data.mem (c_A.data.regs outR) wL⟩
            time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length
            queries := c_A.queries + 1
            touched := c_A.touched ∪
              Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wL.length) }
        if Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) then
          if cN.time ≤ T_A then pure (.next cN) else pure .fault
        else pure .fault) := by
  have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by pm_omega
  unfold ramStepWithin ramStep
  simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
  by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length ∧
      Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length)
  · by_cases h2 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
        (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T_A
    · simp [h1, h2, Finset.union_assoc]
    · simp [h1, h2]
  · simp [h1]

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
  have hPQStubs : ProgAt p qStubsBase (compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC 0 (advQuerySitesAux 0 p_A)) := by
    simpa [show advBasePC + (p_A.length + 1) = qStubsBase by dsimp [qStubsBase]; pm_omega] using hPQStubs0
  have hPHStubs : ProgAt p hStubsBase (compileHaltStubs embA regAPtr regALen hHandlerPC (advHaltSitesAux 0 p_A)) := by
    simpa [show advBasePC + ((p_A.length + 1) + 5 * (advQuerySitesAux 0 p_A).length) = hStubsBase by dsimp [hStubsBase, qStubsBase]; pm_omega] using hPHStubs0
  have hBodyElem := compileAdvBodyAux_getElem embA advBasePC qStubsBase hStubsBase faultPC p_A.length 0 0 0 p_A c_A.pc hpc_lt
  have hpL_at : p[advBasePC + c_A.pc]? = some ((compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC p_A.length 0 0 p_A)[c_A.pc]'(by simp; pm_omega)) :=
    hPBody c_A.pc (by simp; pm_omega)
  have hNotFault : ¬ (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure .fault) := fun hEqF =>
    hStep .fault (hEqF ▸ mem_supportAnsAt_pure ansBudget_A RAMStep.fault)
  have hpA_some : p_A[c_A.pc]? = some p_A[c_A.pc] := List.getElem?_eq_getElem hpc_lt
  dsimp only at hBodyElem
  have mkPre1 : ramInstrPreCost w RAMMacros.none p_A[c_A.pc] c_A.data.regs = 1 → c_A.time + 1 ≤ T_A := fun h1 => by
    by_contra hNP; apply hNotFault; unfold ramStepWithin; rw [hpA_some]; dsimp only; rw [h1]; simp [hNP]
  have mkRegSet : ∀ (d : Fin r_A) (v : ℕ) (tA tL : Finset ℕ)
      (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next ⟨c_A.pc + 1, c_A.data.set d v, c_A.time + 1, c_A.queries, tA⟩))
      (hStepL : c_L.time + 1 ≤ maxTime_L → ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L ⟨c_L.pc + 1, c_L.data.set (embA d) v, c_L.time + 1, c_L.queries, tL⟩),
      tL ⊆ c_L.touched ∪ Finset.Ico 0 addrBound →
      AdvStepOutcomeAt G W embA regAPtr regALen regAOut regRetIdx w T_A Q_A Sp_A ansBudget_A
        addrBound maxTime_L advBasePC qHandlerPC hHandlerPC p_A p post_A fuel c_A c_L :=
    fun d v tA tL hSW hStepL hTcSub => by
      let c_A' : RAMCfg r_A := ⟨c_A.pc + 1, c_A.data.set d v, c_A.time + 1, c_A.queries, tA⟩
      have hH' := hStep (.next c_A') (hSW ▸ mem_supportAnsAt_pure ansBudget_A (RAMStep.next c_A'))
      refine .detStep c_A' hSW hH' rfl rfl fun hTL =>
        ⟨⟨c_L.pc + 1, c_L.data.set (embA d) v, c_L.time + 1, c_L.queries, tL⟩, hStepL hTL, by dsimp [c_A']; pm_omega,
         fun j => by
           by_cases hj : j = d
           · subst hj; simp [c_A', RAMData.set]
           · simp [c_A', RAMData.set, Function.update_of_ne hj, Function.update_of_ne (hInjA.ne hj), hRegs j],
         fun rg hrg => by simp [RAMData.set, Function.update_of_ne (hrg d)], hMem, fun _ _ => rfl, rfl, rfl, hTcSub⟩
  have hInsSub : ∀ a < addrBound, insert a c_L.touched ⊆ c_L.touched ∪ Finset.Ico 0 addrBound := fun a ha x hx => by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hx ⊢
    rcases hx with rfl | hx; exact Or.inr ⟨Nat.zero_le _, ha⟩; exact Or.inl hx
  cases hInstr : p_A[c_A.pc] with
  | const d v =>
      rw [hInstr] at hBodyElem hpA_some; have hpL : p[c_L.pc]? = some (.const (embA d) v) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl)
      have hFV : Fits w v := by by_contra hNF; exact hNotFault (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, hNF])
      exact mkRegSet d v c_A.touched c_L.touched
        (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, hFV])
        (fun hTL => ramExec_det_next hpL (by simp [ramInstrPreCost]; pm_omega) (by unfold ramStep; simp [hpL, hFV]) hTL) Finset.subset_union_left
  | copy d s =>
      rw [hInstr] at hBodyElem hpA_some; have hpL : p[c_L.pc]? = some (.copy (embA d) (embA s)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl)
      exact mkRegSet d (c_A.data.regs s) c_A.touched c_L.touched
        (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA])
        (fun hTL => ramExec_det_next hpL (by simp [ramInstrPreCost]; pm_omega) (by unfold ramStep; rw [hpL]; dsimp only; rw [hRegs s]) hTL) Finset.subset_union_left
  | bin f d j₁ j₂ =>
      rw [hInstr] at hBodyElem hpA_some; have hpL : p[c_L.pc]? = some (.bin f (embA d) (embA j₁) (embA j₂)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl); let res := f.eval (c_A.data.regs j₁) (c_A.data.regs j₂)
      have hFR : Fits w res := by by_contra hNF; exact hNotFault (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, res, hNF])
      exact mkRegSet d res c_A.touched c_L.touched
        (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, res, hFR])
        (fun hTL => ramExec_det_next hpL (by simp [ramInstrPreCost]; pm_omega)
          (by unfold ramStep; rw [hpL]; dsimp only; rw [hRegs j₁, hRegs j₂]; simp only [show Fits w (f.eval (c_A.data.regs j₁) (c_A.data.regs j₂)) from hFR, ↓reduceIte]; rfl) hTL) Finset.subset_union_left
  | load d a =>
      rw [hInstr] at hBodyElem hpA_some; have hpL : p[c_L.pc]? = some (.load (embA d) (embA a)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl); let addr := c_A.data.regs a
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next ⟨c_A.pc + 1, c_A.data.set d (c_A.data.mem addr), c_A.time + 1, c_A.queries, insert addr c_A.touched⟩) := by
        unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, addr]
      have hAddrLt : addr < addrBound := by
        have hH' := hStep _ (hSW ▸ mem_supportAnsAt_pure ansBudget_A _); cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      exact mkRegSet d (c_A.data.mem addr) (insert addr c_A.touched) (insert addr c_L.touched) hSW
        (fun hTL => ramExec_det_next hpL (by simp [ramInstrPreCost]; pm_omega) (by unfold ramStep; rw [hpL]; dsimp only; rw [hRegs a, hMem addr hAddrLt]) hTL) (hInsSub addr hAddrLt)
  | store a s =>
      rw [hInstr] at hBodyElem hpA_some; have hpL : p[c_L.pc]? = some (.store (embA a) (embA s)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl); let addr := c_A.data.regs a; let val := c_A.data.regs s
      let c_A' : RAMCfg r_A := ⟨c_A.pc + 1, ⟨c_A.data.regs, Function.update c_A.data.mem addr val⟩, c_A.time + 1, c_A.queries, insert addr c_A.touched⟩
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A') := by
        unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, addr, val, c_A']
      have hH' := hStep (.next c_A') (hSW ▸ mem_supportAnsAt_pure ansBudget_A (RAMStep.next c_A'))
      have hAddrLt : addr < addrBound := by cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      refine .detStep c_A' hSW hH' rfl rfl fun hTL =>
        ⟨⟨c_L.pc + 1, ⟨c_L.data.regs, Function.update c_L.data.mem addr val⟩, c_L.time + 1, c_L.queries, insert addr c_L.touched⟩,
         ramExec_det_next hpL (by simp [ramInstrPreCost]; pm_omega) (by unfold ramStep; rw [hpL]; dsimp only; rw [hRegs a, hRegs s]) hTL,
         by dsimp [c_A']; pm_omega, hRegs, fun _ _ => rfl,
         fun x hx => by
           by_cases hxa : x = addr
           · subst hxa; simp [c_A']
           · simp [c_A', Function.update_of_ne hxa, hMem x hx],
         fun x hx => Function.update_of_ne (by pm_omega : x ≠ addr) val c_L.data.mem, rfl, rfl, hInsSub addr hAddrLt⟩
  | jump t =>
      rw [hInstr] at hBodyElem hpA_some
      have hpL : p[c_L.pc]? = some (.jump (if t < p_A.length then advBasePC + t else faultPC)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl); let c_A' : RAMCfg r_A := { c_A with pc := t, time := c_A.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A') := by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, c_A']
      have hH' := hStep (.next c_A') (hSW ▸ mem_supportAnsAt_pure ansBudget_A (RAMStep.next c_A'))
      have ht_lt : t < p_A.length := pc_lt_length_of_ramRunHaltsAt G hH'
      simp only [ht_lt, ↓reduceIte] at hpL
      refine .detStep c_A' hSW hH' rfl rfl fun hTL =>
        ⟨{ c_L with pc := advBasePC + t, time := c_L.time + 1 }, ramExec_det_next hpL (by simp [ramInstrPreCost]; pm_omega) (by unfold ramStep; rw [hpL]) hTL,
         rfl, hRegs, fun _ _ => rfl, hMem, fun _ _ => rfl, rfl, rfl, Finset.subset_union_left⟩
  | branch cnd t =>
      rw [hInstr] at hBodyElem hpA_some
      have hpL : p[c_L.pc]? = some (.branch (mapCond embA cnd) (if t < p_A.length then advBasePC + t else faultPC)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl); let bVal := evalCondA cnd c_A.data.regs; let nextPC_A := if bVal then t else c_A.pc + 1
      let c_A' : RAMCfg r_A := { c_A with pc := nextPC_A, time := c_A.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A') := by
        unfold ramStepWithin ramStep; cases cnd <;> simp [hpA_some, ramInstrPreCost, hPreA, bVal, evalCondA, nextPC_A, c_A']
      have hH' := hStep (.next c_A') (hSW ▸ mem_supportAnsAt_pure ansBudget_A (RAMStep.next c_A'))
      have hNextLt : nextPC_A < p_A.length := pc_lt_length_of_ramRunHaltsAt G hH'
      refine .detStep c_A' hSW hH' rfl rfl fun hTL =>
        ⟨{ c_L with pc := advBasePC + nextPC_A, time := c_L.time + 1 }, ramExec_det_next hpL (by simp [ramInstrPreCost]; pm_omega) ?_ hTL,
         rfl, hRegs, fun _ _ => rfl, hMem, fun _ _ => rfl, rfl, rfl, Finset.subset_union_left⟩
      cases cnd with
      | eq i j | lt i j =>
          unfold ramStep; rw [hpL]; dsimp only [mapCond]; simp only [hRegs i, hRegs j]
          change pure (RAMStep.next { c_L with pc := if bVal = true then (if t < p_A.length then advBasePC + t else faultPC) else c_L.pc + 1, time := c_L.time + 1 }) = _
          cases hb : bVal <;> [simp [nextPC_A, hb, hpcL, Nat.add_assoc]; simp [nextPC_A, hb, show t < p_A.length by simpa [nextPC_A, hb] using hNextLt]]
  | rand d s =>
      rw [hInstr] at hBodyElem hpA_some; have hpL : p[c_L.pc]? = some (.rand (embA d) (embA s)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl)
      let c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A := fun v => { c_A with pc := c_A.pc + 1, data := c_A.data.set d v.val, time := c_A.time + 1 }
      have hRandEq : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
          ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) : OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
            fun v => if Fits w v.val then pure (.next (c_A_next v)) else pure .fault) := by
        unfold ramStepWithin ramStep; simp only [hpA_some, ramInstrPreCost, hPreA, ↓reduceIte, bind_assoc]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun v _ => by by_cases hF : Fits w v.val <;> simp [hF, hPreA, c_A_next]
      have hFitV : ∀ v : Fin (c_A.data.regs s + 1), Fits w v.val := fun v => by
        by_contra hNF; exact hStep .fault (hRandEq ▸ mem_supportAnsAt_inl (c_A.data.regs s) _ v (by simp [hNF, mem_supportAnsAt_pure]))
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
          ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) : OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
            fun v => pure (.next (c_A_next v))) :=
        hRandEq.trans (OracleComp.bind_congr_of_forall_mem_support _ fun v _ => by simp [hFitV v])
      have hHV : ∀ v, ramRunHaltsAt G w p_A T_A Q_A Sp_A ansBudget_A (fun x => ∀ a ∈ x, a < addrBound) post_A fuel (c_A_next v) := fun v =>
        hStep (.next (c_A_next v)) (hSW ▸ mem_supportAnsAt_inl (c_A.data.regs s) _ v (mem_supportAnsAt_pure ansBudget_A _))
      refine .randStep d s c_A_next hpA_some hPreA hSW hHV (fun _ => ⟨rfl, rfl⟩) fun hTL =>
        ⟨fun v => RAMCfg.mk (advBasePC + (c_A.pc + 1)) (c_L.data.set (embA d) v.val) (c_L.time + 1) c_L.queries c_L.touched, ?_, fun v => ⟨rfl,
          fun j => by
            by_cases hj : j = d
            · subst hj; simp [c_A_next, RAMData.set]
            · simp [c_A_next, RAMData.set, Function.update_of_ne hj, Function.update_of_ne (hInjA.ne hj), hRegs j],
          fun rg hrg => by simp [RAMData.set, Function.update_of_ne (hrg d)], rfl, rfl, rfl, rfl⟩⟩
      rw [ramExec_step w p maxTime_L c_L (by pm_omega)]; unfold ramStepWithin ramStep
      simp only [hpL, ramInstrPreCost, hTL, ↓reduceIte, bind_assoc]; rw [hRegs s]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
      simp only [hFitV v, ↓reduceIte, pure_bind, hTL]; congr 2; pm_omega
  | «macro» m p1 p2 p3 p4 =>
      rw [hInstr] at hpA_some; exfalso; exact hNotFault (by unfold ramStepWithin ramStep; rw [hpA_some]; dsimp only; split_ifs <;> simp [RAMMacros.none])
  | query ptr len outR outLen =>
      rw [hInstr] at hBodyElem hpA_some; obtain ⟨k, hk, hOutJump, hSiteEq⟩ := hBodyElem; simp only [Nat.zero_add] at hOutJump hSiteEq
      unfold ramQueryPreOK at hPreQ; rw [hpA_some] at hPreQ; obtain ⟨hQA, _, hMemPre⟩ := hPreQ
      have hIco : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), x < addrBound :=
        fun x hx => hMemPre x (Finset.mem_union_right _ hx)
      have hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A := by
        by_contra hNP; exact hNotFault (by unfold ramStepWithin; simp only [hpA_some, ramInstrPreCost, show ¬ (c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A) by pm_omega, ↓reduceIte])
      have hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) := by
        by_contra hNF; exact hNotFault (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, show c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A by pm_omega, hNF])
      rcases hDec : BitCodec.decode (α := G.Domain) (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) with _ | ⟨gq, rem⟩
      · exfalso; exact hNotFault (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, show c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A by pm_omega, hFitQ, hDec])
      · refine .querySite ptr len outR outLen k gq rem hpA_some ⟨hk, hSiteEq⟩ hQA hPreT hFitQ hIco (unpackWords_congr_below hMem hIco) hDec ?_ ?_
        · intro ans hShort
          have hQSW := ramStepWithin_query_eq hpA_some hPreT hFitQ hDec
          have hFitBoth : Fits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length ∧
              Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length) := by
            by_contra hNFO; exact hStep .fault (hQSW ▸ mem_supportAnsAt_inr gq _ ans hShort (by dsimp only; rw [ite_eq_right_iff.2 fun h => absurd h hNFO]; exact mem_supportAnsAt_pure ansBudget_A _))
          have hTimeOut : c_A.time + 1 + wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length ≤ T_A := by
            by_contra hNTO; exact hStep .fault (hQSW ▸ mem_supportAnsAt_inr gq _ ans hShort (by dsimp only; rw [ite_eq_left_iff.2 fun h => absurd hFitBoth h, ite_eq_right_iff.2 fun h => absurd h hNTO]; exact mem_supportAnsAt_pure ansBudget_A _))
          have hHAns := hStep (.next _) (hQSW ▸ mem_supportAnsAt_inr gq _ ans hShort (by dsimp only; rw [ite_eq_left_iff.2 fun h => absurd hFitBoth h, ite_eq_left_iff.2 fun h => absurd hTimeOut h]; exact mem_supportAnsAt_pure ansBudget_A _))
          exact ⟨hFitBoth.1, hFitBoth.2, hTimeOut, fun x hx => by cases fuel with | zero => exact False.elim hHAns | succ _ => exact hHAns.2.2.2.1 x (Finset.mem_union_right _ hx), hHAns⟩
        · intro hFitK hTL
          have hStubK := compileQueryStubsAux_progAt embA regAPtr regALen regAOut regRetIdx qHandlerPC qStubsBase 0 (advQuerySitesAux 0 p_A) hPQStubs k hk
          simp only [Nat.zero_add, hSiteEq] at hStubK
          obtain ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hP, hL, hO, hR, hFr⟩ :=
            exec_advQueryStub (spec := W) embA regAPtr regALen regAOut regRetIdx hNodup hDisjA qStubsBase qHandlerPC k (advBasePC + c_A.pc) ptr len outR outLen hFitK (hpL_at.trans (congrArg some hOutJump)) hStubK c_L hpcL hTL
          exact ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hRegs ptr ▸ hP, hRegs len ▸ hL, hRegs outR ▸ hO, hR, hFr⟩
  | halt ptr len =>
      rw [hInstr] at hBodyElem hpA_some; obtain ⟨m, hm, hOutJump, hSiteEq⟩ := hBodyElem; simp only [Nat.zero_add] at hOutJump hSiteEq
      have hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A := by
        by_contra hNP; exact hNotFault (by unfold ramStepWithin; simp only [hpA_some, ramInstrPreCost, show ¬ (c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A) by pm_omega, ↓reduceIte])
      have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by pm_omega
      have hFitH : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) := by
        by_contra hNF; exact hNotFault (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreT', hNF])
      let outBits := unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
      let c_A' : RAMCfg r_A := { c_A with time := c_A.time + 1 + wordsFor w (c_A.data.regs len), touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.halt outBits c_A') := by
        unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreT', hPreT, hFitH, outBits, c_A']
      have hPostAll := hStep (.halt outBits c_A') (hSW ▸ mem_supportAnsAt_pure ansBudget_A (RAMStep.halt outBits c_A'))
      have hIco : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), x < addrBound :=
        fun x hx => hPostAll.2.2.2.1 x (Finset.mem_union_right _ hx)
      refine .haltSite ptr len outBits c_A' hpA_some hSW rfl (unpackWords_congr_below hMem hIco) hPreT hFitH hIco hPostAll.2.2.2.2 fun hTL => ?_
      have hND := hNodup; simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at hND
      have hStubM := compileHaltStubs_progAt embA regAPtr regALen hHandlerPC hStubsBase (advHaltSitesAux 0 p_A) hPHStubs m hm; rw [hSiteEq] at hStubM
      obtain ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hP, hL, hFr⟩ :=
        exec_advHaltStub (spec := W) embA regAPtr regALen hND.1.1 (fun j hm => hDisjA j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))
          hStubsBase hHandlerPC m (advBasePC + c_A.pc) ptr len (hpL_at.trans (congrArg some hOutJump)) hStubM c_L hpcL hTL
      exact ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hRegs ptr ▸ hP, hRegs len ▸ hL, hFr⟩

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
  have hHead := hCanon.1; rw [hpA] at hHead
  obtain ⟨hlen, q₀, hUnp⟩ := hHead hPreT
  have hDec0 : BitCodec.decode (α := G.Domain) (BitCodec.encode q₀) = some (q₀, []) := by simpa using hLawful q₀ []
  rw [hUnp, hDec0] at hDec; injection hDec with hPair; rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
  refine ⟨hlen, hUnp, rfl, fun ans hShort hFB hFO hT => hCanon.2 (.next _) ?_⟩
  have hQSW := ramStepWithin_query_eq hpA hPreT hFitQ (hUnp ▸ hDec0)
  rw [hQSW]; refine mem_supportAnsAt_inr q₀ _ ans hShort ?_
  dsimp only
  have hBoth : Fits w (BitCodec.encode (⟨q₀, ans⟩ : Σ q', G.Range q')).length ∧
      Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨q₀, ans⟩ : Σ q', G.Range q'))).length) := ⟨hFB, hFO⟩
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
  have hi : pc - off < seg.length := by pm_omega
  have hAt := hProg (pc - off) hi
  rw [show off + (pc - off) = pc by pm_omega, List.getElem?_eq_getElem hpc] at hAt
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
  have h9 : basePC + 3 + 6 = basePC + 9 := by pm_omega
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
            progAllowed_cons.2 ⟨by dsimp [InstrAllowed]; exact hGe _ (by pm_omega),
              progAllowed_nil _ _⟩⟩)
          (binTreeAux_progAllowed regRet regTmp regVal hTmp fuel _ (basePC + 2) _
            (fun p hp => hL p (List.mem_of_mem_drop hp))
            (fun t ht => hGe t (by pm_omega))))
        (binTreeAux_progAllowed regRet regTmp regVal hTmp fuel idxBase _ _
          (fun p hp => hL p (List.mem_of_mem_take hp))
          (fun t ht => hGe t (by pm_omega)))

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
          · exact hGe (advBasePC + t) (by pm_omega)
          · exact hFault
      | «macro» _ _ _ _ _ => exact hFault
      | query _ _ _ _ => exact hGe (qStubsBase + 5 * qOrd) (by pm_omega)
      | halt _ _ => exact hGe (hStubsBase + 3 * hOrd) (by pm_omega)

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
      (by pm_omega) (by pm_omega) hFault hGe 0 0 p_A
  · exact compileQueryStubsAux_progAllowed embA regAPtr regALen regAOut regRetIdx qHandlerPC
      hP hL hO hR hQH 0 _
  · exact compileHaltStubs_progAllowed embA regAPtr regALen hHandlerPC hP hL hHH _
  · refine binTreeAux_progAllowed regRetIdx regTmp regVal hTmp _ 0 _ _ ?_ (fun t ht => hGe t (by pm_omega))
    intro p hp
    simp only [advDispLeaves, List.mem_map] at hp
    obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := hp
    exact ⟨hEmb outLen, hGe (advBasePC + pc + 1) (by pm_omega)⟩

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
    zeroMemRange m dstBase 0 = m := by funext a; simp [zeroMemRange]

private theorem zeroMemRange_step (m : ℕ → ℕ) (dstCur rem : ℕ) :
    zeroMemRange (Function.update m dstCur 0) (dstCur + 1) rem =
      zeroMemRange m dstCur (rem + 1) := by
  funext a; unfold zeroMemRange
  rcases eq_or_ne a dstCur with rfl | ha
  · simp
  · simp only [Function.update_of_ne ha]; split_ifs <;> first | rfl | pm_omega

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
    rcases k with _ | _ | _ | _ | _ <;> first | exact hp0 | exact hp1 | exact hp2 | exact hp3 | (simp [bIter] at hk; pm_omega)
  intro rem; induction rem with
  | zero =>
      intro dstCur c hpc _ _ hDA hEnd _ htime
      have hP0 : ProgAt p loopPC ([] ++ [.branch (.eq regDA regEnd) (loopPC + 4)]) := fun k hk => by simp at hk; subst hk; exact hp0
      exact ⟨_, ramExec_straight_branch_true (spec := spec) (w := w) (maxTime := maxTime) hP0 hpc trivial
        (by dsimp [straightData, AutoLinkNativeRamExec.ramCondProp]; rw [hDA, hEnd]; pm_omega) (by simp; pm_omega),
        rfl, (zeroMemRange_zero _ _).symm, rfl, by simp [straightTouched], by simp, fun _ _ => rfl⟩
  | succ rem ih =>
      intro dstCur c hpc hZ h1 hDA hEnd hFD htime
      obtain ⟨c_next, hs', hpcN, hdN, htN, hqN, htcN⟩ :=
        AutoLinkNativeRamExec.ramExec_straight_jump_ex (spec := spec) (w := w) (maxTime := maxTime) (is := bIter) hPIter hpc
          ⟨by dsimp [AutoLinkNativeRamExec.ramCondProp]; rw [hDA, hEnd]; pm_omega,
           by dsimp [straightData, RAMBinOp.eval]; rw [hDA, h1]; unfold Fits at hFD ⊢; pm_omega, trivial⟩ (by dsimp [bIter]; pm_omega)
      have hFrNext : ∀ rg : Fin r, rg ≠ regDA → c_next.data.regs rg = c.data.regs rg :=
        fun rg hne => hdN ▸ straightData_regs_of_not_mem bIter c.data rg (by simp [bIter, AutoLinkNativeRamExec.straightWrittenRegs, hne])
      obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
        ih (dstCur + 1) c_next hpcN ((hFrNext _ hZDA).trans hZ) ((hFrNext _ h1DA).trans h1)
          (by rw [hdN]; simp [bIter, straightData, RAMData.set, RAMBinOp.eval, hDA, h1])
          (by rw [hFrNext _ hDAEnd.symm, hEnd]; pm_omega) (by unfold Fits at hFD ⊢; pm_omega) (by dsimp [bIter] at htN; pm_omega)
      refine ⟨c', hs'.trans hc', hpc', ?_, hq'.trans hqN, ?_, by dsimp [bIter] at htN; pm_omega, fun rg hne => (hrg' rg hne).trans (hFrNext rg hne)⟩
      · rw [hmem', hdN]; simp only [bIter, straightData, RAMData.set, hDA, hZ]; exact zeroMemRange_step c.data.mem dstCur rem
      · rw [htc', htcN]; simp only [bIter, straightTouched, hDA]
        ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
        by_cases ha : a ∈ c.touched <;> [simp [ha]; (simp [ha]; pm_omega)]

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
  have hPHead : ProgAt p basePC bH := fun k hk => by rcases k with _ | _ | _ <;> first | exact hProg 0 (by simp [zeroWordsCode]) | exact hProg 1 (by simp [zeroWordsCode]) | simp [bH] at hk
  obtain ⟨c₂, hs', hpc2, hd2, ht2, hq2, htc2⟩ :=
    ramExec_straight_ex (spec := spec) (w := w) (maxTime := maxTime) (is := bH) (pc' := basePC + 2) hPHead hpc rfl
      ⟨by unfold Fits at hFD ⊢; pm_omega, hFD, trivial⟩ (by dsimp [bH]; pm_omega)
  have hFr2 : ∀ rg : Fin r, rg ∉ [regDA, regEnd] → c₂.data.regs rg = c.data.regs rg :=
    fun rg hrg => hd2 ▸ straightData_regs_of_not_mem bH c.data rg hrg
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
    zeroWordsLoop_exec (spec := spec) (maxTime := maxTime) regZero regOne regDA regEnd hDistinct (basePC + 2)
      (by simpa [zeroWordsCode, show basePC + 2 + 4 = basePC + 6 by pm_omega] using hProg 2 (by simp [zeroWordsCode]))
      (by simpa [zeroWordsCode, show basePC + 2 + 1 = basePC + 3 by pm_omega] using hProg 3 (by simp [zeroWordsCode]))
      (by simpa [zeroWordsCode, show basePC + 2 + 2 = basePC + 4 by pm_omega] using hProg 4 (by simp [zeroWordsCode]))
      (by simpa [zeroWordsCode, show basePC + 2 + 3 = basePC + 5 by pm_omega] using hProg 5 (by simp [zeroWordsCode]))
      nWords dstBase c₂ hpc2 ((hFr2 _ (by simp [hZDA, hZEnd])).trans hZ) ((hFr2 _ (by simp [h1DA, h1End])).trans hOne)
      (by rw [hd2]; simp [bH, straightData, RAMData.set, Function.update_of_ne hDAEnd])
      (by rw [hd2]; simp [bH, straightData, RAMData.set]) hFD (by dsimp [bH] at ht2; pm_omega)
  refine ⟨c', hs'.trans hc', by pm_omega, by rwa [hd2, straightData_mem_of_no_store bH c.data rfl] at hmem',
    hq'.trans hq2, by simpa [htc2, bH, straightTouched] using htc', by dsimp [bH] at ht2; pm_omega,
    fun rg h1 h2 => (hrg' rg h1).trans (hFr2 rg (by simp [h1, h2]))⟩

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
  have hw0 : 0 < w := by pm_omega
  have hwf : wordsFor w 1 = 1 := by
    simp only [wordsFor, Nat.ne_of_gt hw0, ↓reduceIte, show 1 + w - 1 = w by pm_omega, Nat.div_self hw0]
  have htake : List.take w [b] = [b] := List.take_of_length_le (by simp; pm_omega)
  simp [packBits, hwf, MainSecurity.packBitsAux, htake, bitsToNat]

theorem testBit_zero_eq_and_one (v : ℕ) :
    (if v.testBit 0 then 1 else 0) = v &&& 1 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

theorem unpackWords_head_of_decode_bool {w : ℕ} (hw : 2 ≤ w) (mem : ℕ → ℕ) (ptr len : ℕ)
    {b : Bool} {rem : List Bool}
    (hDec : BitCodec.decode (α := Bool) (unpackWords w mem ptr len) = some (b, rem)) :
    1 ≤ len ∧ (mem ptr).testBit 0 = b ∧
      [mem ptr &&& 1] = packBits w (BitCodec.encode b) := by
  rcases hU : unpackWords w mem ptr len with _ | ⟨b₀, rest⟩
  · simp [hU, BitCodec.decode] at hDec
  · simp only [hU, BitCodec.decode, Option.some.injEq, Prod.mk.injEq] at hDec
    rcases hDec with ⟨rfl, rfl⟩
    have hlen : 1 ≤ len := by have := congrArg List.length hU; rw [Computational.Proofs.WordRAM.Link.NativePhaseReloc.unpackWords_length (w := w) (by pm_omega)] at this; simp at this; pm_omega
    have hget := Computational.Proofs.WordRAM.Link.NativePhaseReloc.unpackWords_getElem (w := w) (by pm_omega) mem ptr len 0 hlen
    have h0 : (mem ptr).testBit 0 = b₀ := by simpa [hU] using hget.symm
    exact ⟨hlen, h0, by change [mem ptr &&& 1] = packBits w [b₀]; rw [packBits_singleton_bool hw, ← h0, testBit_zero_eq_and_one]⟩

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
     hFitDst, trivial⟩ (by simp; pm_omega)
  refine ⟨_, hs, rfl, ?_, rfl, ?_, by simp, ?_,
    fun rg h1 h2 => straightData_regs_of_not_mem (packBoolBitCode regOne regAPtr regCur regTmp dstAddr) c.data rg (by dsimp [packBoolBitCode, AutoLinkNativeRamExec.straightWrittenRegs]; simp [h1, h2])⟩
  · dsimp [packBoolBitCode, straightData, RAMData.set, RAMBinOp.eval]
    rw [Function.update_self, Function.update_of_ne hCurTmp, Function.update_self, Function.update_self, Function.update_of_ne h1Cur, hOne]
    funext a; by_cases ha : a = dstAddr
    · subst ha; simp [writeWords]
    · rw [Function.update_of_ne ha, Computational.Proofs.WordRAM.Link.NativePhaseReloc.writeWords_out _ _ _ a (by simp; pm_omega)]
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
  isQueryBoundP_map_iff phaseRemComp)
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
      simp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt, ramRunHaltsAt]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun st =>
          imp_congr_right fun _ => ?_
      cases st with
      | next c' => exact np_ramRunHaltsAt_iff spec w p maxTime Q S ansBudget memOK post fuel c'
      | _ => exact Iff.rfl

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
  have e15 : basePC + 2 + 13 = basePC + 15 := by pm_omega
  have e16 : basePC + 2 + 14 = basePC + 16 := by pm_omega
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
    (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega))
    (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega))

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
      (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega))
      (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega))
  · exact streamAppendCode_progAllowed regOutPtr regOutLen regAOut regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 23) hSB hCur hT1 hT2 hT3
      (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega))
      (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega))

/-! ### `unpackWords_writeWords_packBits` and `writeConstWordsCode` -/

private theorem bitsToNat_testBit_of_lt :
    ∀ (xs : List Bool) (k : ℕ) (hk : k < xs.length),
      (bitsToNat xs).testBit k = xs[k]
  | [], _, hk => by simp at hk
  | b :: _, 0, _ => by cases b <;> simp [bitsToNat]
  | b :: xs, k + 1, hk => by
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNat xs) / 2 = bitsToNat xs := by cases b <;> simp; pm_omega
      rw [bitsToNat, Nat.testBit_succ, hdiv]; exact bitsToNat_testBit_of_lt xs k (by simp at hk; pm_omega)

theorem unpackWords_writeWords_packBits {w : ℕ} (hw : 0 < w) (m : ℕ → ℕ) (a : ℕ) (bs : List Bool) :
    unpackWords w (writeWords m a (packBits w bs)) a bs.length = bs := by
  refine List.ext_getElem (unpackWords_length hw _ a bs.length) fun i _ h2 => ?_
  have hdiv : i / w < (packBits w bs).length := by rw [packBits_length hw]; exact wordsFor_gt_div_of_lt hw h2
  have hdm := Nat.div_add_mod i w; rw [Nat.mul_comm] at hdm; have hml := Nat.mod_lt i hw
  rw [unpackWords_getElem hw _ a bs.length i h2, writeWords_in m a (packBits w bs) (i / w) hdiv,
    packBits_getElem bs (i / w) hdiv,
    bitsToNat_testBit_of_lt _ (i % w) (by simp only [List.length_take, List.length_drop]; pm_omega),
    List.getElem_take, List.getElem_drop]
  congr 1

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
      pm_omega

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
      obtain ⟨c₃, hs', hpc3, hd3, ht3, hq3, htc3⟩ :=
        ramExec_straight_ex (spec := spec) (w := w) (maxTime := maxTime) (is := bH) (pc' := basePC + 3) hHead hpc rfl
          ⟨by unfold Fits at hFitDst ⊢; simp at hFitDst; pm_omega, hFitsV v (by simp), trivial⟩ (by dsimp [bH]; simp at htime; pm_omega)
      obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
        writeConstWordsCode_exec (spec := spec) (maxTime := maxTime) regAddr regVal hNe rest (dstCur + 1) (basePC + 3) c₃ hTail0
          (fun u hu => hFitsV u (by simp [hu])) (by unfold Fits at hFitDst ⊢; simp at hFitDst; pm_omega) hpc3
          (by dsimp [bH] at ht3; simp at htime; pm_omega)
      refine ⟨c', hs'.trans hc', by simp; pm_omega, ?_, hq'.trans hq3, ?_, by dsimp [bH] at ht3; simp; pm_omega,
        fun rg h1 h2 => (hrg' rg h1 h2).trans (hd3 ▸ straightData_regs_of_not_mem bH c.data rg (by simp [bH, AutoLinkNativeRamExec.straightWrittenRegs, h1, h2]))⟩
      · rw [hmem', hd3]; simp only [bH, straightData, RAMData.set, Function.update_of_ne hNe, Function.update_self]; rw [writeWords_cons]
      · intro a ha; have := htc' ha; rw [htc3] at this
        simp only [bH, straightTouched, RAMData.set, Function.update_of_ne hNe, Function.update_self,
          Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at this ⊢
        rcases this with (rfl | hc) | ⟨h1, h2⟩
        · exact Or.inr ⟨le_rfl, by simp⟩
        · exact Or.inl hc
        · exact Or.inr ⟨by pm_omega, by simp; pm_omega⟩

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
    .bin .mod rTmp1 rIdx rW,
    .bin .shiftLeft rTmp1 rOne rTmp1,
    .bin .div rTmp2 rIdx rW,
    .bin .add rTmp2 rSrcBase rTmp2,
    .load rTmp2 rTmp2,
    .bin .and rTmp2 rTmp2 rTmp1,
    .bin .div rTmp1 rTmp2 rTmp1,
    .bin .add rIdx rIdx rOne,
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
  have e16 : basePC + 3 + 13 = basePC + 16 := by pm_omega
  have e17 : basePC + 3 + 14 = basePC + 17 := by pm_omega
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
  have hw0 : 0 < w := by pm_omega
  have hp0 : p[basePC]? = some (.branch (.eq rSrcLen rZero) (basePC + 23)) := hProg 0 (by simp)
  by_cases hSL0 : c.data.regs rSrcLen = 0
  · let c₁ := RAMCfg.mk (basePC + 23) c.data (c.time + 1) c.queries c.touched
    have hs0 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c (by rw [hpc]; exact hp0) (by rw [hSL0, hZero]) (by pm_omega)
    dsimp only
    refine ⟨c₁, hs0, rfl, by dsimp [c₁]; rw [hDstLen, hSL0]; simp, ?_, rfl,
      Finset.subset_union_left.trans Finset.subset_union_left, by dsimp [c₁]; pm_omega, fun _ _ => rfl⟩
    dsimp [c₁]; rw [hSL0, unpackWords_zero, List.drop_nil, List.append_nil]; exact hMem
  · have hPos : 1 ≤ c.data.regs rSrcLen := by pm_omega
    have hbs_eq : unpackWords w c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen) =
        unpackWords w m0 (c.data.regs rSrcBase) (c.data.regs rSrcLen) := by
      rw [hMem]; refine unpackWords_congr w (c.data.regs rSrcBase) (c.data.regs rSrcLen) fun j hj => ?_
      apply writeWords_out; rw [packBits_length hw0]
      have := wordsFor_mono w (Nat.le_add_right acc.length (c.data.regs rSrcLen - 1)); pm_omega
    dsimp only; rw [hbs_eq]
    have hnd := hR.mut_distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hFit1 : Fits w 1 := by unfold Fits; calc 1 < 2 ^ 2 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    let bPre : RAMProgram r := [.branch (.eq rSrcLen rZero) (basePC + 23), .const rIdx 1]
    have hSplit : ProgAt p basePC (bPre ++ bitCopyLoopCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 (basePC + 2)) := by
      simpa only [bitSliceAppendCode, bitCopyLoopCode, bPre, List.cons_append, List.nil_append,
        Nat.add_assoc] using hProg
    obtain ⟨hPPre, hPLoop0⟩ := ProgAt.split_append hSplit
    have hsPre := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bPre) hPPre hpc
      ⟨by dsimp [AutoLinkNativeRamExec.ramCondProp]; rw [hZero]; exact hSL0, hFit1, trivial⟩ (by dsimp [bPre]; pm_omega)
    let c₂ : RAMCfg r := ⟨basePC + 2, c.data.set rIdx 1, c.time + 2, c.queries, c.touched⟩
    have hsPre' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ := by
      simpa [c₂, bPre, straightData, straightTouched] using hsPre
    obtain ⟨c', hc', hpc', hdl', hmem', hq', htc', ht', hrg'⟩ :=
      bitCopyLoop_exec (spec := spec) (maxTime := maxTime) hw0 hR (by simpa [bPre] using hPLoop0)
        m0 c.data.regs c.touched 1 acc hPos hZero hOne hW hDisj hFitSLen hFitSAddr hFitDLen hFitDAddr
        (c.data.regs rSrcLen - 1) 1 c₂ le_rfl (by pm_omega) rfl (by simp [c₂, RAMData.set])
        (by simp [c₂, RAMData.set, Function.update_of_ne hnd.1.1, hDstLen])
        (by simpa [c₂, RAMData.set] using hMem)
        (fun rg hrg => by simp only [List.mem_cons, not_or] at hrg; simp [c₂, RAMData.set, Function.update_of_ne hrg.2.1])
        (Finset.subset_union_left.trans Finset.subset_union_left) (by dsimp [c₂]; pm_omega)
    exact ⟨c', hsPre'.trans hc', by pm_omega, hdl', hmem', hq', htc', by dsimp [c₂] at ht'; pm_omega, hrg'⟩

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
  have hw0 : 0 < w := by pm_omega
  let nw := wordsFor w srcLen
  have hLenL := unpackWords_length hw0 (writeWords m0 dstBase (shiftRightMemWords w m0 srcBase nw)) dstBase (srcLen - 1)
  have hLenR : ((unpackWords w m0 srcBase srcLen).drop 1).length = srcLen - 1 := by rw [List.length_drop, unpackWords_length hw0]
  refine List.ext_getElem (hLenL.trans hLenR.symm) fun i h1 _ => ?_
  have hi_lt : i < srcLen - 1 := by rwa [hLenL] at h1
  have hq_lt : i / w < nw := wordsFor_gt_div_of_lt hw0 (by pm_omega)
  rw [unpackWords_getElem hw0 _ dstBase (srcLen - 1) i hi_lt, List.getElem_drop,
    unpackWords_getElem hw0 m0 srcBase srcLen (1 + i) (by pm_omega), show 1 + i = i + 1 by pm_omega,
    writeWords_in m0 dstBase _ (i / w) (by simp only [shiftRightMemWords_length]; exact hq_lt)]
  simp only [shiftRightMemWords, List.getElem_map, List.getElem_range]
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have hmod_lt := Nat.mod_lt i hw0; have hdm := Nat.div_add_mod i w
  by_cases hlast : i % w + 1 < w
  · have hdiv : (i + 1) / w = i / w := by
      rw [show i + 1 = (i % w + 1) + w * (i / w) by pm_omega, Nat.add_mul_div_left _ _ hw0, Nat.div_eq_of_lt hlast, Nat.zero_add]
    have hmod : (i + 1) % w = 1 + i % w := by have := Nat.div_add_mod (i + 1) w; rw [hdiv] at this; pm_omega
    rw [decide_eq_false (by pm_omega), Bool.false_and, Bool.or_false, hdiv, hmod]
  · have heq : i + 1 = w * (i / w + 1) := by rw [Nat.mul_add, Nat.mul_one]; pm_omega
    have hdiv : (i + 1) / w = i / w + 1 := by rw [heq, Nat.mul_div_right _ hw0]
    have hq1 : i / w + 1 < nw := hdiv ▸ wordsFor_gt_div_of_lt hw0 (by pm_omega : i + 1 < srcLen)
    have hTop : (m0 (srcBase + i / w)).testBit (1 + i % w) = false := by
      rw [show 1 + i % w = w by pm_omega]; exact Nat.testBit_lt_two_pow (hWordsFit (i / w) hq_lt)
    rw [hTop, Bool.false_or, show i % w = w - 1 by pm_omega, decide_eq_true le_rfl, Bool.true_and, Nat.sub_self,
      ite_eq_left_iff.2 fun h => absurd hq1 h, Nat.testBit_and, show (1 : ℕ).testBit 0 = true by decide,
      Bool.and_true, hdiv, show (i + 1) % w = 0 by rw [heq, Nat.mul_mod_right], Nat.add_assoc]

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
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)} (hw : 2 ≤ w)
    (m0 : ℕ → ℕ) (srcBase dstBase nw k basePC : ℕ)
    (hk : k + 1 ≤ nw) (hDisj : srcBase + nw ≤ dstBase) (hWordFit : m0 (srcBase + k) < 2 ^ w)
    (hProg : ProgAt p basePC (shift1WordCode regTmp1 regPaused regTmp2 regOutLen regCur regOne regTmp3))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC) (hOne : c.data.regs regOne = 1) (hW1 : c.data.regs regTmp3 = w - 1)
    (hSrc : c.data.regs regTmp1 = srcBase + k + 1) (hDst : c.data.regs regPaused = dstBase + k + 1)
    (hCarry : c.data.regs regCur = ((if k + 1 < nw then m0 (srcBase + k + 1) &&& 1 else 0) <<< (w - 1)))
    (hMem : c.data.mem = writeWords m0 (dstBase + k + 1) ((shiftRightMemWords w m0 srcBase nw).drop (k + 1)))
    (hFitSrc : Fits w (srcBase + k)) (hFitDst : Fits w (dstBase + k)) (hTime : c.time + 8 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 8 ∧ c'.data.regs regTmp1 = srcBase + k ∧ c'.data.regs regPaused = dstBase + k ∧
      c'.data.regs regCur = ((if k < nw then m0 (srcBase + k) &&& 1 else 0) <<< (w - 1)) ∧
      c'.data.mem = writeWords m0 (dstBase + k) ((shiftRightMemWords w m0 srcBase nw).drop k) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) ∧
      c'.time = c.time + 8 ∧
      ∀ rg : Fin (linkRegs r_R r_A), rg ∉ [regTmp1, regPaused, regTmp2, regOutLen, regCur] → c'.data.regs rg = c.data.regs rg := by
  let v := m0 (srcBase + k)
  let oldCarry := (if k + 1 < nw then m0 (srcBase + k + 1) &&& 1 else 0) <<< (w - 1)
  let outW := (v >>> 1) ||| oldCarry; let b0 := v &&& 1
  have hReadSrc : c.data.mem (srcBase + k) = v := by rw [hMem, writeWords_out]; left; clear * - hk hDisj; pm_omega
  have hFitShr : Fits w (v >>> 1) := by unfold Fits; rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hWordFit
  have h2w1 : (2 : ℕ) ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by pm_omega)
  have hShlLt : ∀ x ≤ 1, x <<< (w - 1) < 2 ^ w := fun x hx => by
    rw [Nat.shiftLeft_eq]; exact lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right (2 ^ (w - 1)) hx) h2w1
  have hOldCarryLt : oldCarry < 2 ^ w := hShlLt _ (by split_ifs <;> [exact Nat.and_le_right; exact Nat.zero_le 1])
  have hFitB0 : Fits w b0 := lt_of_le_of_lt Nat.and_le_right (lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw))
  have hSubS : (srcBase + k + 1) - 1 = srcBase + k := Nat.add_sub_cancel _ 1
  have hSubD : (dstBase + k + 1) - 1 = dstBase + k := Nat.add_sub_cancel _ 1
  let b1 : RAMProgram (linkRegs r_R r_A) :=
    [.bin .sub regTmp1 regTmp1 regOne, .bin .sub regPaused regPaused regOne, .load regTmp2 regTmp1, .bin .shiftRight regOutLen regTmp2 regOne]
  let b2 : RAMProgram (linkRegs r_R r_A) :=
    [.bin .or regOutLen regOutLen regCur, .store regPaused regOutLen, .bin .and regCur regTmp2 regOne, .bin .shiftLeft regCur regCur regTmp3]
  obtain ⟨hP1, hP2⟩ := ProgAt.split_append (show ProgAt p basePC (b1 ++ b2) from hProg)
  obtain ⟨c1, hs1, hpc1, hd1, ht1, hq1, htc1⟩ :=
    ramExec_straight_ex (spec := spec) (w := w) (maxTime := maxTime) hP1 hpc rfl
      (by dsimp only [b1, AutoLinkNativeRamExec.straightOk]; refine ⟨?_, ?_, ?_, trivial⟩ <;> (fast_ram_upd; simp only [hSrc, hDst, hOne, hSubS, hSubD, hReadSrc]; first | exact hFitSrc | exact hFitDst | exact hFitShr))
      (by dsimp [b1]; pm_omega)
  have hc1_Fr : ∀ rg : Fin (linkRegs r_R r_A), rg ∉ [regTmp1, regPaused, regTmp2, regOutLen] → c1.data.regs rg = c.data.regs rg :=
    fun rg hrg => hd1 ▸ straightData_regs_of_not_mem b1 c.data rg (by simp [b1, AutoLinkNativeRamExec.straightWrittenRegs] at hrg ⊢; tauto)
  have hc1_1 : c1.data.regs regOne = 1 := (hc1_Fr _ (by fast_ram_not_mem)).trans hOne
  have hc1_W1 : c1.data.regs regTmp3 = w - 1 := (hc1_Fr _ (by fast_ram_not_mem)).trans hW1
  have hc1_Cu : c1.data.regs regCur = oldCarry := (hc1_Fr _ (by fast_ram_not_mem)).trans hCarry
  have hc1_T1 : c1.data.regs regTmp1 = srcBase + k := by rw [hd1]; dsimp only [b1]; fast_ram_upd; rw [hSrc, hOne, hSubS]
  have hc1_Ps : c1.data.regs regPaused = dstBase + k := by rw [hd1]; dsimp only [b1]; fast_ram_upd; rw [hDst, hOne, hSubD]
  have hc1_T2 : c1.data.regs regTmp2 = v := by rw [hd1]; dsimp only [b1]; fast_ram_upd; rw [hSrc, hOne, hSubS, hReadSrc]
  have hc1_OL : c1.data.regs regOutLen = v >>> 1 := by rw [hd1]; dsimp only [b1]; fast_ram_upd; rw [hSrc, hOne, hSubS, hReadSrc]
  have hc1_M : c1.data.mem = c.data.mem := hd1 ▸ straightData_mem_of_no_store b1 c.data rfl
  obtain ⟨c2, hs2, hpc2, hd2, ht2, hq2, htc2⟩ :=
    ramExec_straight_ex (spec := spec) (w := w) (maxTime := maxTime) hP2 hpc1 rfl
      (by dsimp only [b2, AutoLinkNativeRamExec.straightOk]; refine ⟨?_, ?_, ?_, trivial⟩ <;> (fast_ram_upd; simp only [hc1_OL, hc1_Cu, hc1_T2, hc1_1, hc1_W1]; first | exact Nat.or_lt_two_pow hFitShr hOldCarryLt | exact hFitB0 | exact hShlLt _ Nat.and_le_right))
      (by dsimp [b1, b2] at ht1 ⊢; pm_omega)
  have hDropK : (shiftRightMemWords w m0 srcBase nw).drop k = outW :: (shiftRightMemWords w m0 srcBase nw).drop (k + 1) := by
    rw [← List.cons_getElem_drop_succ (h := by simp; pm_omega)]; simp [shiftRightMemWords, outW, oldCarry, v]
  refine ⟨c2, hs1.trans hs2, by dsimp [b1, b2] at hpc2; pm_omega,
    by rw [hd2]; dsimp only [b2]; fast_ram_upd; exact hc1_T1,
    by rw [hd2]; dsimp only [b2]; fast_ram_upd; exact hc1_Ps,
    by rw [hd2]; dsimp only [b2]; fast_ram_upd; simp [hc1_T2, hc1_1, hc1_W1, show k < nw by pm_omega, v],
    ?_, hq2.trans hq1, ?_, by dsimp [b1, b2] at ht1 ht2; pm_omega,
    fun rg hrg => (hd2 ▸ straightData_regs_of_not_mem b2 c1.data rg (by simp [b2, AutoLinkNativeRamExec.straightWrittenRegs] at hrg ⊢; tauto)).trans (hc1_Fr rg (by simp at hrg ⊢; tauto))⟩
  · rw [hd2]; dsimp only [b2]; fast_ram_upd
    rw [hc1_M, hc1_Ps, hc1_OL, hc1_Cu, hMem, hDropK, writeWords_cons]; funext x
    rcases eq_or_ne x (dstBase + k) with rfl | hne
    · rw [Function.update_self, writeWords_out _ (dstBase + k + 1) _ _ (Or.inl (Nat.lt_succ_self _)), Function.update_self]
    · rw [Function.update_of_ne hne]; simp only [writeWords]; split_ifs <;> [rfl; exact (Function.update_of_ne hne _ _).symm]
  · rw [htc2, htc1]; dsimp only [b1, b2, straightTouched]; fast_ram_upd; rw [hSrc, hOne, hSubS, hc1_Ps]
    intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hx ⊢
    rcases hx with rfl | rfl | hx
    · exact Or.inr ⟨by pm_omega, by pm_omega⟩
    · exact Or.inl (Or.inr ⟨by pm_omega, by pm_omega⟩)
    · exact Or.inl (Or.inl hx)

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
    (dstBase basePC : ℕ) (h19 : tgtOK (basePC + 19)) (h36 : tgtOK (basePC + 36)) :
    ProgAllowed (fun x : Fin (linkRegs r_R r_A) => !isProtectedCapReg x) tgtOK
      (wordShiftRight1Code dstBase basePC) := by
  have okS : ∀ {k : ℕ} {hk : k < 22}, (k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9) →
      (!isProtectedCapReg (sysReg (r_R := r_R) (r_A := r_A) k hk)) = true :=
    fun h => by rw [not_isProtectedCapReg_sys h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2]; rfl
  simp [wordShiftRight1Code, shift1WordCode, InstrAllowed, h19, h36,
    okS (k := 5) (by decide), okS (k := 15) (by decide), okS (k := 16) (by decide),
    okS (k := 17) (by decide), okS (k := 18) (by decide), okS (k := 19) (by decide),
    okS (k := 20) (by decide), okS (k := 21) (by decide)]

private theorem wordShiftRight1Code_evenLoop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)} {dstBase basePC : ℕ}
    (hw : 2 ≤ w) (hProg : ProgAt p basePC (wordShiftRight1Code dstBase basePC))
    (m0 : ℕ → ℕ) (srcBase nw : ℕ) (t0 : Finset ℕ) (hDisj : srcBase + nw ≤ dstBase)
    (hWordsFit : ∀ q < nw, m0 (srcBase + q) < 2 ^ w)
    (hFitSrcEnd : Fits w (srcBase + nw)) (hFitDstEnd : Fits w (dstBase + nw)) :
    ∀ (m : ℕ) (c : RAMCfg (linkRegs r_R r_A)),
      1 ≤ m → 2 * m ≤ nw → c.pc = basePC + 19 →
      c.data.regs regOne = 1 → c.data.regs regTmp3 = w - 1 → c.data.regs regOutPtr = srcBase →
      c.data.regs regTmp1 = srcBase + 2 * m → c.data.regs regPaused = dstBase + 2 * m →
      c.data.regs regCur = ((if 2 * m < nw then m0 (srcBase + 2 * m) &&& 1 else 0) <<< (w - 1)) →
      c.data.mem = writeWords m0 (dstBase + 2 * m) ((shiftRightMemWords w m0 srcBase nw).drop (2 * m)) →
      c.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) →
      c.time + 17 * m ≤ maxTime →
      ∃ c' : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 36 ∧ c'.data.mem = writeWords m0 dstBase (shiftRightMemWords w m0 srcBase nw) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) ∧
        c'.time ≤ c.time + 17 * m ∧
        ∀ rg : Fin (linkRegs r_R r_A), rg ∉ [regTmp1, regPaused, regTmp2, regOutLen, regCur] →
          c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hP01234, hP5⟩ := ProgAt.split_append hProg
  obtain ⟨hP0123, hP4⟩ := ProgAt.split_append hP01234
  obtain ⟨_, hP3⟩ := ProgAt.split_append hP0123
  have hp35 : p[basePC + 35]? = some (.branch (.lt regOutPtr regTmp1) (basePC + 19)) := by simpa [Nat.add_assoc] using hP5 0 (by simp)
  intro m; induction m with
  | zero => intro _ hm; pm_omega
  | succ m' ih =>
      intro c _ h2m hpc hOne hW1 hOP hSrc hDst hCarry hMem hTc hTime
      let k1 := 2 * m' + 1; let k2 := 2 * m'
      have hk1 : 2 * (m' + 1) = k1 + 1 := by pm_omega
      obtain ⟨cA, hsA, hpcA, hSrcA, hDstA, hCarryA, hMemA, hqA, hTcA, htA, hFrA⟩ :=
        shift1WordCode_exec (spec := spec) (maxTime := maxTime) hw m0 srcBase dstBase nw k1 (basePC + 19)
          (by clear * - h2m; pm_omega) hDisj (hWordsFit k1 (by clear * - h2m; pm_omega)) (by simpa [Nat.add_assoc] using hP3) c hpc hOne hW1
          (by rw [hSrc, hk1, ← Nat.add_assoc]) (by rw [hDst, hk1, ← Nat.add_assoc])
          (by rw [hCarry, hk1, ← Nat.add_assoc]) (by rw [hMem, hk1, ← Nat.add_assoc])
          (by unfold Fits at hFitSrcEnd ⊢; clear * - h2m hFitSrcEnd; pm_omega)
          (by unfold Fits at hFitDstEnd ⊢; clear * - h2m hFitDstEnd; pm_omega) (by clear * - hTime; pm_omega)
      have hOneA : cA.data.regs regOne = 1 := (hFrA regOne (by fast_ram_not_mem)).trans hOne
      have hW1A : cA.data.regs regTmp3 = w - 1 := (hFrA regTmp3 (by fast_ram_not_mem)).trans hW1
      have hOPA : cA.data.regs regOutPtr = srcBase := (hFrA regOutPtr (by fast_ram_not_mem)).trans hOP
      obtain ⟨cB, hsB, hpcB, hSrcB, hDstB, hCarryB, hMemB, hqB, hTcB, htB, hFrB⟩ :=
        shift1WordCode_exec (spec := spec) (maxTime := maxTime) hw m0 srcBase dstBase nw k2 (basePC + 27)
          (by clear * - h2m; pm_omega) hDisj (hWordsFit k2 (by clear * - h2m; pm_omega)) (by simpa [Nat.add_assoc] using hP4) cA
          (by clear * - hpcA; pm_omega) hOneA hW1A (by simpa [k1, k2, Nat.add_assoc] using hSrcA)
          (by simpa [k1, k2, Nat.add_assoc] using hDstA) (by simpa [k1, k2, Nat.add_assoc] using hCarryA)
          (by simpa [k1, k2, Nat.add_assoc] using hMemA)
          (by unfold Fits at hFitSrcEnd ⊢; clear * - h2m hFitSrcEnd; pm_omega)
          (by unfold Fits at hFitDstEnd ⊢; clear * - h2m hFitDstEnd; pm_omega) (by clear * - htA hTime; pm_omega)
      have hOPB : cB.data.regs regOutPtr = srcBase := (hFrB regOutPtr (by fast_ram_not_mem)).trans hOPA
      have hTcB' : cB.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) :=
        hTcB.trans (Finset.union_subset (Finset.union_subset
          (hTcA.trans (Finset.union_subset (Finset.union_subset hTc (Finset.subset_union_right.trans Finset.subset_union_left)) Finset.subset_union_right))
          (Finset.subset_union_right.trans Finset.subset_union_left)) Finset.subset_union_right)
      rcases m' with _ | m''
      · refine ⟨_, hsA.trans (hsB.trans (exec_branch_lt_false (spec := spec) (maxTime := maxTime) cB
          (by rw [show cB.pc = basePC + 35 by pm_omega]; exact hp35) (by rw [hOPB, hSrcB]; dsimp [k2]; pm_omega)
          (by clear * - htA htB hTime; pm_omega))), by dsimp; clear * - hpcB; pm_omega, by simpa [k2] using hMemB, hqB.trans hqA, hTcB',
          by dsimp; clear * - htA htB; pm_omega, fun rg hrg => (hFrB rg hrg).trans (hFrA rg hrg)⟩
      · let cNext := RAMCfg.mk (basePC + 19) cB.data (cB.time + 1) cB.queries cB.touched
        have hsNext := exec_branch_lt_true (spec := spec) (w := w) (maxTime := maxTime) cB
          (by rw [show cB.pc = basePC + 35 by pm_omega]; exact hp35) (by rw [hOPB, hSrcB]; dsimp [k2]; pm_omega)
          (by clear * - htA htB hTime; pm_omega)
        obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
          ih cNext (by pm_omega) (by clear * - h2m; pm_omega) rfl ((hFrB regOne (by fast_ram_not_mem)).trans hOneA)
            ((hFrB regTmp3 (by fast_ram_not_mem)).trans hW1A) hOPB hSrcB hDstB hCarryB hMemB hTcB'
            (by dsimp [cNext]; clear * - htA htB hTime; pm_omega)
        exact ⟨c', hsA.trans (hsB.trans (hsNext.trans hc')), hpc', hmem', hq'.trans (hqB.trans hqA), htc',
          by dsimp [cNext] at ht'; clear * - ht' htA htB; pm_omega,
          fun rg hrg => (hrg' rg hrg).trans ((hFrB rg hrg).trans (hFrA rg hrg))⟩

theorem wordShiftRight1Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)} {dstBase basePC : ℕ}
    (hw : 2 ≤ w) (hProg : ProgAt p basePC (wordShiftRight1Code dstBase basePC))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hPos : 1 ≤ c.data.regs regOutLen) (hFitLen : Fits w (c.data.regs regOutLen))
    (hWordsFit : ∀ q < wordsFor w (c.data.regs regOutLen), c.data.mem (c.data.regs regOutPtr + q) < 2 ^ w)
    (hDisj : c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen) ≤ dstBase)
    (hFitDst : Fits w (dstBase + wordsFor w (c.data.regs regOutLen)))
    (hTime : c.time + (17 * (wordsFor w (c.data.regs regOutLen) / 2) + 19) ≤ maxTime) :
    let srcBase := c.data.regs regOutPtr; let srcLen := c.data.regs regOutLen; let nw := wordsFor w srcLen
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 36 ∧ c'.data.regs regStage = dstBase ∧ c'.data.regs regSrcB = srcLen - 1 ∧
      unpackWords w c'.data.mem dstBase (srcLen - 1) = (unpackWords w c.data.mem srcBase srcLen).drop 1 ∧
      (∀ addr, (addr < dstBase ∨ dstBase + nw ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) ∧
      c'.time ≤ c.time + (17 * (nw / 2) + 19) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ [regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2] →
        c'.data.regs rg = c.data.regs rg := by
  dsimp only; set srcBase := c.data.regs regOutPtr; set srcLen := c.data.regs regOutLen
  set chLen := srcLen - 1; set nw := wordsFor w srcLen
  have hnw_eq : chLen / w + 1 = nw := by
    dsimp [nw, chLen]; unfold wordsFor; simp only [show ¬ w = 0 by pm_omega, ↓reduceIte]
    rw [show srcLen + w - 1 = (srcLen - 1) + w by pm_omega, Nat.add_div_right _ (by pm_omega : 0 < w)]
  have hnw_pos : 1 ≤ nw := hnw_eq ▸ Nat.le_add_left 1 _
  have hFitSrcEnd : Fits w (srcBase + nw) := by unfold Fits at hFitDst ⊢; pm_omega
  have hFitChLen : Fits w chLen := by unfold Fits at hFitLen ⊢; pm_omega
  have hFitW1 : Fits w (w - 1) := lt_of_lt_of_le (by pm_omega) Nat.lt_two_pow_self.le
  have hFitDiv : Fits w (chLen / w) := lt_of_le_of_lt (Nat.div_le_self _ _) hFitChLen
  have hFitNw : Fits w nw := by unfold Fits at hFitLen ⊢; rw [← hnw_eq]; have := Nat.div_le_self chLen w; pm_omega
  have hFitMod2 : Fits w (nw &&& 1) := lt_of_le_of_lt Nat.and_le_right (lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw))
  obtain ⟨hP01234, _⟩ := ProgAt.split_append hProg; obtain ⟨hP0123, _⟩ := ProgAt.split_append hP01234
  obtain ⟨hP012, _⟩ := ProgAt.split_append hP0123; obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP012
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  have hp9 : p[basePC + 9]? = some (.branch (.eq regOutLen regZero) (basePC + 19)) := hP0 9 (by simp)
  let bPre : RAMProgram (linkRegs r_R r_A) :=
    [.bin .sub regSrcB regOutLen regOne, .bin .sub regTmp3 regW regOne, .bin .div regCur regSrcB regW,
     .bin .add regCur regCur regOne, .bin .add regTmp1 regOutPtr regCur, .const regStage dstBase,
     .bin .add regPaused regStage regCur, .bin .and regOutLen regCur regOne, .const regCur 0]
  have hPPre : ProgAt p basePC bPre := (ProgAt.split_append (show ProgAt p basePC (bPre ++ [.branch (.eq regOutLen regZero) (basePC + 19)]) from hP0)).1
  obtain ⟨s9, hPre9, hpc9, hd9, ht9, hq9, htc9⟩ :=
    ramExec_straight_ex (spec := spec) (w := w) (maxTime := maxTime) (is := bPre) hPPre hpc rfl
      (by
        dsimp only [bPre, AutoLinkNativeRamExec.straightOk]
        refine ⟨?_, ?_, ?_, ?_, ?_, by unfold Fits at hFitDst ⊢; pm_omega, ?_, ?_, Nat.two_pow_pos w, trivial⟩
        · fast_ram_upd; rw [hOne]; exact hFitChLen
        · fast_ram_upd; rw [hW, hOne]; exact hFitW1
        · fast_ram_upd; rw [hOne, hW]; exact hFitDiv
        · fast_ram_upd; rw [hOne, hW, show c.data.regs regOutLen - 1 = chLen from rfl, hnw_eq]; exact hFitNw
        · fast_ram_upd; rw [hOne, hW, show c.data.regs regOutLen - 1 = chLen from rfl, hnw_eq]; exact hFitSrcEnd
        · fast_ram_upd; rw [hOne, hW, show c.data.regs regOutLen - 1 = chLen from rfl, hnw_eq]; exact hFitDst
        · fast_ram_upd; rw [hOne, hW, show c.data.regs regOutLen - 1 = chLen from rfl, hnw_eq]; exact hFitMod2)
      (by simp [bPre]; pm_omega)
  have hs9_Fr : ∀ rg : Fin (linkRegs r_R r_A), rg ∉ [regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2] → s9.data.regs rg = c.data.regs rg := fun rg hrg => by
    rw [hd9]; exact straightData_regs_of_not_mem bPre c.data rg (by simp [bPre, AutoLinkNativeRamExec.straightWrittenRegs] at hrg ⊢; tauto)
  have hs9_Z : s9.data.regs regZero = 0 := (hs9_Fr _ (by fast_ram_not_mem)).trans hZero
  have hs9_1 : s9.data.regs regOne = 1 := (hs9_Fr _ (by fast_ram_not_mem)).trans hOne
  have hs9_OP : s9.data.regs regOutPtr = srcBase := hs9_Fr _ (by fast_ram_not_mem)
  have hs9_W1 : s9.data.regs regTmp3 = w - 1 := by rw [hd9]; dsimp only [bPre]; fast_ram_upd; rw [hW, hOne]
  have hs9_St : s9.data.regs regStage = dstBase := by rw [hd9]; dsimp only [bPre]; fast_ram_upd
  have hs9_SB : s9.data.regs regSrcB = chLen := by rw [hd9]; dsimp only [bPre]; fast_ram_upd; rw [hOne]
  have hs9_T1 : s9.data.regs regTmp1 = srcBase + nw := by rw [hd9]; dsimp only [bPre]; fast_ram_upd; rw [hOne, hW, show c.data.regs regOutLen - 1 = chLen from rfl, hnw_eq]
  have hs9_Ps : s9.data.regs regPaused = dstBase + nw := by rw [hd9]; dsimp only [bPre]; fast_ram_upd; rw [hOne, hW, show c.data.regs regOutLen - 1 = chLen from rfl, hnw_eq]
  have hs9_OL : s9.data.regs regOutLen = nw &&& 1 := by rw [hd9]; dsimp only [bPre]; fast_ram_upd; rw [hOne, hW, show c.data.regs regOutLen - 1 = chLen from rfl, hnw_eq]
  have hs9_Cu : s9.data.regs regCur = 0 := by rw [hd9]; dsimp only [bPre]; fast_ram_upd
  have hs9_Mem : s9.data.mem = c.data.mem := hd9 ▸ straightData_mem_of_no_store bPre c.data rfl
  have hs9_Tc : s9.touched = c.touched := htc9
  have hInitMem : c.data.mem = writeWords c.data.mem (dstBase + nw) ((shiftRightMemWords w c.data.mem srcBase nw).drop nw) := by
    simp [List.drop_of_length_le (by simp : (shiftRightMemWords w c.data.mem srcBase nw).length ≤ nw), writeWords_nil]
  have hSub5 : ∀ rg : Fin (linkRegs r_R r_A), rg ∉ [regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2] →
      rg ∉ [regTmp1, regPaused, regTmp2, regOutLen, regCur] := fun rg hrg hm => by simp at hrg hm; tauto
  let Goal : Prop := ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 36 ∧ c'.data.regs regStage = dstBase ∧ c'.data.regs regSrcB = chLen ∧
      c'.data.mem = writeWords c.data.mem dstBase (shiftRightMemWords w c.data.mem srcBase nw) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) ∧
      c'.time ≤ c.time + (17 * (nw / 2) + 19) ∧
      ∀ rg : Fin (linkRegs r_R r_A), rg ∉ [regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2] → c'.data.regs rg = c.data.regs rg
  suffices Goal by
    obtain ⟨c', hEx, hP, hSt, hSB, hM, hQ, hTc, hT, hFr⟩ := this
    exact ⟨c', hEx, hP, hSt, hSB, hM ▸ unpackWords_shiftRightMemWords hw c.data.mem srcBase dstBase srcLen hPos hWordsFit,
      fun addr hOut => by rw [hM, writeWords_out]; simpa using hOut, hQ, hTc, hT, hFr⟩
  have runEven : ∀ (s : RAMCfg (linkRegs r_R r_A)),
      1 ≤ nw / 2 → 2 * (nw / 2) ≤ nw →
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s →
      s.pc = basePC + 19 → s.data.regs regOne = 1 → s.data.regs regTmp3 = w - 1 →
      s.data.regs regOutPtr = srcBase → s.data.regs regStage = dstBase → s.data.regs regSrcB = chLen →
      s.data.regs regTmp1 = srcBase + 2 * (nw / 2) → s.data.regs regPaused = dstBase + 2 * (nw / 2) →
      s.data.regs regCur = ((if 2 * (nw / 2) < nw then c.data.mem (srcBase + 2 * (nw / 2)) &&& 1 else 0) <<< (w - 1)) →
      s.data.mem = writeWords c.data.mem (dstBase + 2 * (nw / 2)) ((shiftRightMemWords w c.data.mem srcBase nw).drop (2 * (nw / 2))) →
      s.queries = c.queries →
      s.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) →
      s.time ≤ c.time + 19 →
      (∀ rg : Fin (linkRegs r_R r_A), rg ∉ [regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2] →
        s.data.regs rg = c.data.regs rg) → Goal := by
    intro s hm1 h2m hEqS hpcS h1S hW1S hOPS hStS hSBS hT1S hPsS hCuS hMemS hQS hTcS htS hFrS
    obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
      wordShiftRight1Code_evenLoop (spec := spec) (maxTime := maxTime) hw hProg c.data.mem srcBase nw c.touched
        hDisj hWordsFit hFitSrcEnd hFitDst (nw / 2) s hm1 h2m hpcS h1S hW1S hOPS hT1S hPsS hCuS hMemS hTcS (by pm_omega)
    exact ⟨c', hEqS.trans hc', hpc', (hrg' _ (by fast_ram_not_mem)).trans hStS, (hrg' _ (by fast_ram_not_mem)).trans hSBS,
      hmem', hq'.trans hQS, htc', by pm_omega, fun rg hrg => (hrg' rg (hSub5 rg hrg)).trans (hFrS rg hrg)⟩
  by_cases hEven : nw &&& 1 = 0
  · have h2m : 2 * (nw / 2) = nw := by rw [Nat.and_one_is_mod] at hEven; pm_omega
    let s10 := RAMCfg.mk (basePC + 19) s9.data (s9.time + 1) s9.queries s9.touched
    have e9 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) s9 (hpc9 ▸ hp9) (by rw [hs9_OL, hs9_Z, hEven]) (by dsimp [bPre] at ht9; pm_omega)
    exact runEven s10 (by pm_omega) (by pm_omega) (hPre9.trans e9) rfl hs9_1 hs9_W1 hs9_OP hs9_St hs9_SB
      (by dsimp [s10]; rw [hs9_T1, h2m]) (by dsimp [s10]; rw [hs9_Ps, h2m])
      (by dsimp [s10]; rw [hs9_Cu, h2m]; simp) (by dsimp [s10]; rw [hs9_Mem, h2m]; exact hInitMem)
      hq9 (by dsimp [s10]; rw [hs9_Tc]; exact Finset.subset_union_left.trans Finset.subset_union_left)
      (by dsimp [s10, bPre] at ht9 ⊢; pm_omega) hs9_Fr
  · have hnw_odd : nw = 2 * (nw / 2) + 1 := by rw [Nat.and_one_is_mod] at hEven; have := Nat.mod_lt nw (by decide : 0 < 2); pm_omega
    let s10 := RAMCfg.mk (basePC + 10) s9.data (s9.time + 1) s9.queries s9.touched
    have e9 : ramExec (spec := spec) w p maxTime s9 = ramExec (spec := spec) w p maxTime s10 := by
      simpa [s10, hpc9, bPre] using exec_branch_eq_false (spec := spec) (maxTime := maxTime) s9 (hpc9 ▸ hp9) (by rw [hs9_OL, hs9_Z]; exact hEven) (by dsimp [bPre] at ht9; pm_omega)
    have hp18 : p[basePC + 18]? = some (.branch (.eq regTmp1 regOutPtr) (basePC + 36)) := by simpa [Nat.add_assoc] using hP2 0 (by simp)
    obtain ⟨cP, hsP, hpcP, hSrcP, hDstP, hCarryP, hMemP, hqP, hTcP, htP, hFrP⟩ :=
      shift1WordCode_exec (spec := spec) (maxTime := maxTime) hw c.data.mem srcBase dstBase nw (2 * (nw / 2)) (basePC + 10)
        (by clear * - hnw_odd; pm_omega) hDisj (hWordsFit _ (by clear * - hnw_odd; pm_omega)) (by simpa [Nat.add_assoc] using hP1) s10 rfl hs9_1 hs9_W1
        (by dsimp [s10]; rw [hs9_T1]; clear * - hnw_odd; pm_omega) (by dsimp [s10]; rw [hs9_Ps]; clear * - hnw_odd; pm_omega)
        (by dsimp [s10]; rw [hs9_Cu]; simp [show ¬ (2 * (nw / 2) + 1 < nw) by clear * - hnw_odd; pm_omega])
        (by dsimp [s10]; rw [hs9_Mem, show dstBase + 2 * (nw / 2) + 1 = dstBase + nw by pm_omega, show 2 * (nw / 2) + 1 = nw by pm_omega]; exact hInitMem)
        (by unfold Fits at hFitSrcEnd ⊢; clear * - hnw_odd hFitSrcEnd; pm_omega) (by unfold Fits at hFitDst ⊢; clear * - hnw_odd hFitDst; pm_omega)
        (by dsimp [s10, bPre] at ht9 ⊢; pm_omega)
    have hOPP : cP.data.regs regOutPtr = srcBase := (hFrP _ (by fast_ram_not_mem)).trans hs9_OP
    have hStP : cP.data.regs regStage = dstBase := (hFrP _ (by fast_ram_not_mem)).trans hs9_St
    have hSBP : cP.data.regs regSrcB = chLen := (hFrP _ (by fast_ram_not_mem)).trans hs9_SB
    have htP18 : cP.time = c.time + 18 := by dsimp [s10, bPre] at htP ht9; pm_omega
    have hTcP' : cP.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) := by
      simpa [s10, hs9_Tc] using hTcP
    by_cases hm0 : nw / 2 = 0
    · exact ⟨_, hPre9.trans (e9.trans (hsP.trans (exec_branch_eq_true (spec := spec) (maxTime := maxTime) cP
        (by rw [show cP.pc = basePC + 18 by pm_omega]; exact hp18) (by rw [hSrcP, hOPP, hm0]; simp) (by pm_omega)))), rfl,
        hStP, hSBP, by simpa [hm0] using hMemP, hqP.trans hq9, hTcP', by dsimp; pm_omega,
        fun rg hrg => (hFrP rg (hSub5 rg hrg)).trans (hs9_Fr rg hrg)⟩
    · let cLoop := RAMCfg.mk (basePC + 19) cP.data (cP.time + 1) cP.queries cP.touched
      have hsFall : ramExec (spec := spec) w p maxTime cP = ramExec (spec := spec) w p maxTime cLoop := by
        simpa [cLoop, show cP.pc + 1 = basePC + 19 by pm_omega] using exec_branch_eq_false (spec := spec) (maxTime := maxTime) cP
          (by rw [show cP.pc = basePC + 18 by pm_omega]; exact hp18) (by rw [hSrcP, hOPP]; pm_omega) (by pm_omega)
      exact runEven cLoop (by pm_omega) (by clear * - hnw_odd; pm_omega) (hPre9.trans (e9.trans (hsP.trans hsFall))) rfl
        ((hFrP _ (by fast_ram_not_mem)).trans hs9_1) ((hFrP _ (by fast_ram_not_mem)).trans hs9_W1) hOPP hStP hSBP
        hSrcP hDstP hCarryP hMemP (hqP.trans hq9) hTcP' (by dsimp [cLoop]; pm_omega)
        (fun rg hrg => (hFrP rg (hSub5 rg hrg)).trans (hs9_Fr rg hrg))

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
  fA ⟨j.val, by pm_omega⟩

/-- Preserved register holding `abortOutBase` (`fA ⟨r_A, _⟩`). -/
abbrev regAbortPtr {r_R r_A : ℕ} : Fin (linkRegs r_R (r_A + 2)) :=
  fA ⟨r_A, by pm_omega⟩

/-- Preserved register holding `dChBits.length` / `dOutBits.length` (`fA ⟨r_A + 1, _⟩`). -/
abbrev regAbortLen {r_R r_A : ℕ} : Fin (linkRegs r_R (r_A + 2)) :=
  fA ⟨r_A + 1, by pm_omega⟩

theorem embA2_injective {r_R r_A : ℕ} :
    Function.Injective (embA2 (r_R := r_R) (r_A := r_A)) := by
  intro j₁ j₂ h
  have hf := fA_injective h
  simp [Fin.ext_iff] at hf
  exact Fin.ext hf

theorem embA2_ne_abortPtr {r_R r_A : ℕ} (j : Fin r_A) :
    embA2 (r_R := r_R) j ≠ regAbortPtr := by
  simp [embA2, regAbortPtr, fA, Fin.ext_iff]; pm_omega

theorem embA2_ne_abortLen {r_R r_A : ℕ} (j : Fin r_A) :
    embA2 (r_R := r_R) j ≠ regAbortLen := by
  simp [embA2, regAbortLen, fA, Fin.ext_iff]; pm_omega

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
  simp [segPreInit1, Link2Params.wCh]; pm_omega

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
  simp [segPostPre1, Link2Params.wAns1]; pm_omega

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
  simp [segPre2, Link2Params.wOut]; pm_omega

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
  simp [segPostRes2, Link2Params.wAns2]; pm_omega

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
  simp [segPostPost2, Link2Params.wAns2]; pm_omega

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
    (h : ProgAt p a seg) (hab : a = b) : ProgAt p b seg := hab ▸ h

private theorem progAt_split12 {r : ℕ} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : RAMProgram r}
    {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 : ℕ}
    (p : RAMProgram r)
    (hp : p = a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11)
    (h1 : a0.length = o1) (h2 : o1 + a1.length = o2) (h3 : o2 + a2.length = o3)
    (h4 : o3 + a3.length = o4) (h5 : o4 + a4.length = o5) (h6 : o5 + a5.length = o6)
    (h7 : o6 + a6.length = o7) (h8 : o7 + a7.length = o8) (h9 : o8 + a8.length = o9)
    (h10 : o9 + a9.length = o10) (h11 : o10 + a10.length = o11) :
    ProgAt p 0 a0 ∧ ProgAt p o1 a1 ∧ ProgAt p o2 a2 ∧ ProgAt p o3 a3 ∧
    ProgAt p o4 a4 ∧ ProgAt p o5 a5 ∧ ProgAt p o6 a6 ∧ ProgAt p o7 a7 ∧
    ProgAt p o8 a8 ∧ ProgAt p o9 a9 ∧ ProgAt p o10 a10 ∧ ProgAt p o11 a11 ∧
    p.length = o11 + a11.length := by
  have hAll : ProgAt p 0 (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11) :=
    hp ▸ ProgAt.of_eq p
  obtain ⟨h010, s11⟩ := ProgAt.split_append hAll; obtain ⟨h09, s10⟩ := ProgAt.split_append h010
  obtain ⟨h08, s9⟩ := ProgAt.split_append h09; obtain ⟨h07, s8⟩ := ProgAt.split_append h08
  obtain ⟨h06, s7⟩ := ProgAt.split_append h07; obtain ⟨h05, s6⟩ := ProgAt.split_append h06
  obtain ⟨h04, s5⟩ := ProgAt.split_append h05; obtain ⟨h03, s4⟩ := ProgAt.split_append h04
  obtain ⟨h02, s3⟩ := ProgAt.split_append h03; obtain ⟨h01, s2⟩ := ProgAt.split_append h02
  obtain ⟨s0, s1⟩ := ProgAt.split_append h01
  refine ⟨s0, progAt_congr_pc s1 (by pm_omega), progAt_congr_pc s2 (by simp; pm_omega),
    progAt_congr_pc s3 (by simp; pm_omega), progAt_congr_pc s4 (by simp; pm_omega),
    progAt_congr_pc s5 (by simp; pm_omega), progAt_congr_pc s6 (by simp; pm_omega),
    progAt_congr_pc s7 (by simp; pm_omega), progAt_congr_pc s8 (by simp; pm_omega),
    progAt_congr_pc s9 (by simp; pm_omega), progAt_congr_pc s10 (by simp; pm_omega),
    progAt_congr_pc s11 (by simp; pm_omega), by rw [hp]; simp; pm_omega⟩

local macro "l2_pc" : tactic =>
  `(tactic| (
    simp [constBootHeader_length, clampBootHeader_length, segPreInit1_length, segPostInit1,
      segQPre1_length, segPostPre1_length, segHPre1_length, segPre2_length, segPostRes2_length,
      segQPre2_length, segPostPost2_length, segHAndFinPrep2_length, relocProg_length,
      Link2Params.initRelocPC₁, Link2Params.postInitPC₁, Link2Params.qHandlerPC₁,
      Link2Params.preRelocPC₁, Link2Params.postPrePC₁, Link2Params.hHandlerPC₁,
      Link2Params.chDoneRelocPC₁, Link2Params.chDoneExitPC₁, Link2Params.abortPC₁,
      Link2Params.advBasePC₁, Link2Params.resRelocPC₂, Link2Params.postResPC₂,
      Link2Params.qHandlerPC₂, Link2Params.postRelocPC₂, Link2Params.postPostPC₂,
      Link2Params.hHandlerPC₂, Link2Params.finPrepPC₂, Link2Params.finRelocPC₂,
      Link2Params.finExitPC₂, Link2Params.abortPC₂, Link2Params.advBasePC₂, Link2Params.relocLen]
    try pm_omega))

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
        (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A).length :=
  progAt_split12 (linkProg1 P R p_A) rfl
    (by l2_pc) (by l2_pc) (by l2_pc) (by l2_pc) (by l2_pc) (by l2_pc)
    (by l2_pc) (by l2_pc) (by l2_pc) (by l2_pc) (by l2_pc)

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
        (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A).length :=
  progAt_split12 (linkProg2 P R p_A) rfl
    (by l2_pc) (by l2_pc) (by l2_pc) (by l2_pc) (by l2_pc) (by l2_pc)
    (by l2_pc) (by l2_pc) (by l2_pc) (by l2_pc) (by l2_pc)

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
          · refine ⟨by pm_omega, ?_⟩
            simp [List.map_cons, List.sum_cons, relocInstrLen,
              Computational.Proofs.WordRAM.Link.NativePhaseReloc.relocQueryLen]
            pm_omega
          · obtain ⟨h1, h2⟩ := relocDBlocksAux_range mode abortPC _ rest blk hrest
            simp only [List.map_cons, List.sum_cons, relocInstrLen] at h1 h2 ⊢
            exact ⟨by pm_omega, by pm_omega⟩
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
      | branch _ _ | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          dsimp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.relocDBlocksAux] at h
          obtain ⟨h1, h2⟩ := relocDBlocksAux_range mode abortPC _ rest blk h
          simp only [List.map_cons, List.sum_cons] at h2 ⊢
          exact ⟨by pm_omega, by pm_omega⟩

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
  let allDPCs := dBlocks.map Prod.fst; let dLen := queryDispatchLen mode
  have mkRng : ∀ (q : RAMProgram r_R) (b e : ℕ), b + (relocProg (r_A := r_A) w capMask mode q b e abortPC).length = e →
      ∀ blk ∈ relocDBlocks (r_A := r_A) mode q b abortPC, b ≤ blk.1 ∧ blk.1 + dLen ≤ e := fun q b e hE blk hb => by
    have ⟨a, b'⟩ := relocDBlocks_range (r_A := r_A) mode q b abortPC hb
    have hL : (relocProg (r_A := r_A) w capMask mode q b e abortPC).length = Link2Params.relocLen mode q := by simp [Link2Params.relocLen, relocProg_length]
    exact ⟨a, by pm_omega⟩
  have hRng1 := mkRng p1 b1 e1 hE1; have hRng2 := mkRng p2 b2 e2 hE2; have hRng3 := mkRng p3 b3 e3 hE3
  have hAllBounds : ∀ dPC ∈ allDPCs, (b1 ≤ dPC ∧ dPC + dLen ≤ e1) ∨ (b2 ≤ dPC ∧ dPC + dLen ≤ e2) ∨ (b3 ≤ dPC ∧ dPC + dLen ≤ e3) := fun dPC hd => by
    obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hd; simp only [dBlocks, List.mem_append] at hblk
    rcases hblk with (hb | hb) | hb
    · exact Or.inl (hRng1 blk hb)
    · exact Or.inr (Or.inl (hRng2 blk hb))
    · exact Or.inr (Or.inr (hRng3 blk hb))
  have hSafeT : ∀ t, ((bootDone ≤ t ∧ t ≤ b1) ∨ (e1 ≤ t ∧ t ≤ b2) ∨ (e2 ≤ t ∧ t ≤ b3) ∨ e3 ≤ t) → ValidCapTarget bootDone dLen allDPCs t := fun t ht =>
    ⟨by rcases ht with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> pm_omega, fun dPC hd ⟨_, _⟩ => by
      rcases hAllBounds dPC hd with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases ht with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> pm_omega⟩
  have hAbV := hSafeT _ hAbOrd
  let mkWF := fun (q : RAMProgram r_R) (b e : ℕ)
      (hR : ProgAt p b (relocProg w capMask mode q b e abortPC))
      (hb : bootDone ≤ b) (hEV : ValidCapTarget bootDone dLen allDPCs e)
      (hE : b + (relocProg (r_A := r_A) w capMask mode q b e abortPC).length = e)
      (hSub : ∀ blk ∈ relocDBlocks (r_A := r_A) mode q b abortPC, blk.1 ∈ allDPCs)
      (hDisj : ∀ dPC ∈ allDPCs, dPC ∉ (relocDBlocks (r_A := r_A) mode q b abortPC).map Prod.fst →
        dPC + dLen ≤ b ∨ e ≤ dPC) =>
    relocProg_wf_segment w capMask bootDone mode q b e abortPC (allDPCs := allDPCs) hR hb hEV hAbV hSub
      (fun dPC hd hnot => by rcases hDisj dPC hd hnot with h1 | h2; exact Or.inl h1; exact Or.inr (by pm_omega))
  have hWF1 := mkWF p1 b1 e1 hR1 hOrd.1 (hSafeT _ (Or.inr (Or.inl ⟨le_rfl, hOrd.2.2.1⟩))) hE1
    (fun b hb => List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hb)))
    (fun dPC hd hnot => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd; simp only [dBlocks, List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · exact absurd (List.mem_map_of_mem hb) hnot
      · right; have := hRng2 b hb; pm_omega
      · right; have := hRng3 b hb; pm_omega)
  have hWF2 := mkWF p2 b2 e2 hR2 (by pm_omega) (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨le_rfl, hOrd.2.2.2.2.1⟩)))) hE2
    (fun b hb => List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hb)))
    (fun dPC hd hnot => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd; simp only [dBlocks, List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · left; have := hRng1 b hb; pm_omega
      · exact absurd (List.mem_map_of_mem hb) hnot
      · right; have := hRng3 b hb; pm_omega)
  have hWF3 := mkWF p3 b3 e3 hR3 (by pm_omega) (hSafeT _ (Or.inr (Or.inr (Or.inr le_rfl)))) hE3
    (fun b hb => List.mem_map_of_mem (List.mem_append_right _ hb))
    (fun dPC hd hnot => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd; simp only [dBlocks, List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · left; have := hRng1 b hb; pm_omega
      · left; have := hRng2 b hb; pm_omega
      · exact absurd (List.mem_map_of_mem hb) hnot)
  have hPair : ∀ {q₁ q₂ : RAMProgram r_R} {ba ea bb eb : ℕ}, ea ≤ bb →
      (∀ b ∈ relocDBlocks (r_A := r_A) mode q₁ ba abortPC, ba ≤ b.1 ∧ b.1 + dLen ≤ ea) →
      (∀ b ∈ relocDBlocks (r_A := r_A) mode q₂ bb abortPC, bb ≤ b.1 ∧ b.1 + dLen ≤ eb) →
      ∀ a ∈ (relocDBlocks (r_A := r_A) mode q₁ ba abortPC).map Prod.fst,
      ∀ b ∈ (relocDBlocks (r_A := r_A) mode q₂ bb abortPC).map Prod.fst, a + dLen ≤ b ∨ b + dLen ≤ a := by
    intro q₁ q₂ ba ea bb eb hle h1 h2 a ha b hb
    obtain ⟨xa, hxa, rfl⟩ := List.mem_map.1 ha; obtain ⟨xb, hxb, rfl⟩ := List.mem_map.1 hb
    have := h1 xa hxa; have := h2 xb hxb; left; pm_omega
  refine ⟨hBootPos, hBootNoQ, hBootStep,
    fun blk hm => by rcases hAllBounds blk.1 (List.mem_map_of_mem hm) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> pm_omega,
    by simp only [List.map_append]
       exact pairwise_append3 hWF1.2.1 hWF2.2.1 hWF3.2.1
         (hPair hOrd.2.2.1 hRng1 hRng2) (hPair (by pm_omega) hRng1 hRng3) (hPair hOrd.2.2.2.2.1 hRng2 hRng3),
    fun blk hm => by simp only [List.mem_append] at hm; rcases hm with (h1 | h2) | h3; exact (hWF1.1 blk h1).2.2; exact (hWF2.1 blk h2).2.2; exact (hWF3.1 blk h3).2.2,
    fun pc hpc hge hOut => by
      by_cases h1 : pc < b1; exact hOutside hSafeT pc hpc hge (Or.inl h1)
      by_cases h2 : pc < e1; exact hWF1.2.2 pc hpc (by pm_omega) (by rw [hE1]; exact h2) hOut
      by_cases h3 : pc < b2; exact hOutside hSafeT pc hpc hge (Or.inr (Or.inl ⟨by pm_omega, h3⟩))
      by_cases h4 : pc < e2; exact hWF2.2.2 pc hpc (by pm_omega) (by rw [hE2]; exact h4) hOut
      by_cases h5 : pc < b3; exact hOutside hSafeT pc hpc hge (Or.inr (Or.inr (Or.inl ⟨by pm_omega, h5⟩)))
      by_cases h6 : pc < e3; exact hWF3.2.2 pc hpc (by pm_omega) (by rw [hE3]; exact h6) hOut
      exact hOutside hSafeT pc hpc hge (Or.inr (Or.inr (Or.inr (by pm_omega))))⟩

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

private theorem sa_pa {r_R r_A : ℕ} {tgtOK : ℕ → Prop}
    (rSB rSL rDB rDL : Fin (linkRegs r_R r_A)) (bPC : ℕ)
    (hDL : (!isProtectedCapReg rDL) = true) (hIn : ∀ t, bPC + 1 ≤ t → t ≤ bPC + 22 → tgtOK t) :
    ProgAllowed (fun x => !isProtectedCapReg x) tgtOK
      (streamAppendCode rSB rSL rDB rDL regZero regOne regW regCur regTmp1 regTmp2 regTmp3 bPC) :=
  streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ hDL (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
    (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega))

private theorem cw_pa {r_R r_A : ℕ} {tgtOK : ℕ → Prop} (sB dB nW bPC : ℕ)
    (hIn : ∀ t, bPC + 3 ≤ t → t ≤ bPC + 9 → tgtOK t) :
    ProgAllowed (fun x : Fin (linkRegs r_R r_A) => !isProtectedCapReg x) tgtOK
      (copyWordsCode regOne regTmp1 regTmp2 regTmp3 regCur sB dB nW bPC) :=
  copyWordsCode_progAllowed _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
    (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega))

private theorem rlb_pa {r_R r_A : ℕ} {tgtOK : ℕ → Prop}
    (rSB rSL : Fin (linkRegs r_R r_A)) (bPC : ℕ) (hIn : ∀ t, bPC ≤ t → t ≤ bPC + 25 → tgtOK t) :
    ProgAllowed (fun x => !isProtectedCapReg x) tgtOK (ramLoadAtBankCode rSB rSL bPC) :=
  ramLoadAtBankCode_progAllowed _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) hIn

private theorem wcw_pa {r_R r_A : ℕ} {tgtOK : ℕ → Prop} (dB : ℕ) (ws : List ℕ) :
    ProgAllowed (fun x : Fin (linkRegs r_R r_A) => !isProtectedCapReg x) tgtOK
      (writeConstWordsCode regTmp1 regTmp2 dB ws) :=
  writeConstWordsCode_progAllowed _ _ (by tl2_rok) (by tl2_rok) dB ws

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
      Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁, Link2Params.postInitPC₁, Link2Params.initRelocPC₁]; pm_omega
  have hBoot := bootPrefixOK_const (spec := unifSpec) P.w 0 (linkProg1 P R p_A) P.caps₁ 0 hB
  refine wellFormedDispatchProg_of_3reloc (by decide) hBoot.no_query
    (fun hpc hst => boot_step_pc_const hB hpc hst) hRelI hRelPre hRelCD
    (by simp [Link2Params.postInitPC₁, Link2Params.relocLen, relocProg_length])
    (by simp [Link2Params.postPrePC₁, Link2Params.relocLen, relocProg_length])
    (by simp [Link2Params.chDoneExitPC₁, Link2Params.relocLen, relocProg_length])
    ⟨hOrd.1, hOrd.2.1, by pm_omega, hOrd.2.2.2.2.1, by pm_omega, hOrd.2.2.2.2.2.2.2.1⟩
    (Or.inr (Or.inr (Or.inr (by pm_omega))))
    fun hSafeT pc hpc hge hReg => ?_
  have hAbV := hSafeT (P.abortPC₁ R) (Or.inr (Or.inr (Or.inr (by pm_omega))))
  have hS0 := fun t h1 h2 => hSafeT t (Or.inl ⟨h1, h2⟩)
  have hS1 := fun t h1 h2 => hSafeT t (Or.inr (Or.inl ⟨h1, h2⟩))
  have hS2 := fun t h1 h2 => hSafeT t (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  apply capInertInstr_of_instrAllowed
  rcases hReg with hc1 | ⟨hGe1, hc4⟩ | ⟨hGe2, hc7⟩ | hGe3
  · refine ProgAt.instrAllowed_of_range hPreI ?_ hpc hge (by simp only [segPreInit1_length, Link2Params.initRelocPC₁] at hc1 ⊢; pm_omega)
    have hIR : 30 + 3 * P.wCh = P.initRelocPC₁ := rfl
    exact progAllowed_append (progAllowed_append (progAllowed_append (wcw_pa _ _) (by tl2_np_simp))
      (cw_pa _ _ _ _ fun t _ _ => hS0 t (by pm_omega) (by pm_omega)))
      (zeroWordsCode_progAllowed _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (hS0 _ (by pm_omega) (by pm_omega)) (hS0 _ (by pm_omega) (by pm_omega)))
  · by_cases hc3 : pc < P.qHandlerPC₁ R
    · refine ProgAt.instrAllowed_of_range hPostI ?_ hpc hGe1 (by simp only [segPostInit1, List.length_cons, List.length_nil]; pm_omega)
      have _ := hSafeT (P.advBasePC₁ R) (Or.inr (Or.inr (Or.inr (by pm_omega)))); unfold segPostInit1; tl2_np_simp
    · refine ProgAt.instrAllowed_of_range hQPre ?_ hpc (by pm_omega) (by simp only [segQPre1_length]; pm_omega)
      have _ := hS1 (P.qHandlerPC₁ R + 3) (by pm_omega) (by pm_omega)
      have _ := hS1 (P.qHandlerPC₁ R + 13) (by pm_omega) (by pm_omega)
      have _ := hS2 (P.chDoneRelocPC₁ R) (by pm_omega) le_rfl
      exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (progAllowed_append (by tl2_np_simp) (wcw_pa _ _)) (wcw_pa _ _)) (by tl2_np_simp))
        (sa_pa _ _ _ _ _ (by tl2_rok) fun t _ _ => hS1 t (by pm_omega) (by pm_omega)))
        (rlb_pa _ _ _ fun t _ _ => hS1 t (by pm_omega) (by pm_omega))
  · by_cases hc6 : pc < P.hHandlerPC₁ R
    · refine ProgAt.instrAllowed_of_range hPostPre ?_ hpc hGe2 (by simp only [segPostPre1_length]; pm_omega)
      have _ := hS2 (P.postPrePC₁ R + 51) (by pm_omega) (by pm_omega)
      have _ := hS2 (P.postPrePC₁ R + 54) (by pm_omega) (by pm_omega)
      have _ := hS2 (P.postPrePC₁ R + 56 + 3 * P.wAns1) (by pm_omega) (by pm_omega)
      have _ := hSafeT (advDispBasePC (P.advBasePC₁ R) p_A) (Or.inr (Or.inr (Or.inr (by simp [advDispBasePC]; pm_omega))))
      unfold segPostPre1; dsimp only
      exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
          (progAllowed_append (progAllowed_append (by tl2_np_simp)
            (wordShiftRight1Code_progAllowed _ _ (hS2 _ (by pm_omega) (by pm_omega)) (hS2 _ (by pm_omega) (by pm_omega))))
          (by tl2_np_simp)) (cw_pa _ _ _ _ fun t _ _ => hS2 t (by pm_omega) (by pm_omega)))
        (by tl2_np_simp)) (wcw_pa _ _)) (by tl2_np_simp))
        (sa_pa _ _ _ _ _ (by tl2_rok) fun t _ _ => hS2 t (by pm_omega) (by pm_omega)))
        (by tl2_np_simp))
        (bitSliceAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
          (hS2 _ (by pm_omega) (by pm_omega)) (hS2 _ (by pm_omega) (by pm_omega)) (hS2 _ (by pm_omega) (by pm_omega)) (hS2 _ (by pm_omega) (by pm_omega))))
        (by tl2_np_simp)
    · refine ProgAt.instrAllowed_of_range hHPre ?_ hpc (by pm_omega) (by simp only [segHPre1_length]; pm_omega)
      exact progAllowed_append (packBoolBitCode_progAllowed _ _ _ _ _ (by tl2_rok) (by tl2_rok)) (by tl2_np_simp)
  · by_cases hc9 : pc < P.abortPC₁ R
    · exact ProgAt.instrAllowed_of_range hCDEx (by tl2_np_simp) hpc hGe3 (by simp; pm_omega)
    · by_cases hc10 : pc < P.advBasePC₁ R
      · exact ProgAt.instrAllowed_of_range hAb (by tl2_np_simp) hpc (by pm_omega) (by simp; pm_omega)
      · exact ProgAt.instrAllowed_of_range hAdv
          (compileAdvUnit_progAllowed embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
            (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A
            (fun _ => regOK_fA _) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
            (hS1 _ (by pm_omega) (by pm_omega)) (hS2 _ (by pm_omega) (by pm_omega))
            hAbV (fun t ht => hSafeT t (Or.inr (Or.inr (Or.inr (by pm_omega))))))
          hpc (by pm_omega) (by rw [← hLen]; exact hpc)

private theorem progAllowed_post2_core {r_R r_A : ℕ} (P : Link2Params) (base packPC : ℕ)
    {tgtOK : ℕ → Prop} (hSeg : ∀ t, base ≤ t → t ≤ packPC + 48 → tgtOK t)
    (hPack : packPC = base + 5 + 3 * P.wAns2)
    (mid tail : RAMProgram (linkRegs r_R (r_A + 2)))
    (hMid : ProgAllowed (fun x => !isProtectedCapReg x) tgtOK mid)
    (hTail : ProgAllowed (fun x => !isProtectedCapReg x) tgtOK tail)
    (cBase : ℕ) (hc1 : base ≤ cBase) (hc2 : cBase + 45 ≤ packPC + 48) :
    ProgAllowed (fun x : Fin (linkRegs r_R (r_A + 2)) => !isProtectedCapReg x) tgtOK
      ([ .const regTmp1 P.nAns, .branch (.lt regTmp1 regOutLen) (base + 3), .jump packPC ] ++
       writeConstWordsCode regTmp1 regTmp2 P.ioOutBase (packBits P.w P.dAnsBits) ++
       mid ++ concatPackToACode cBase ++ tail) := by
  have _ := hSeg (base + 3) (by pm_omega) (by pm_omega)
  have _ := hSeg packPC (by pm_omega) (by pm_omega)
  exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (by tl2_np_simp) (wcw_pa _ _)) hMid) (concatPackToACode_progAllowed _ (by tl2_rok) (by tl2_rok)
      (by tl2_rok) (by tl2_rok) (by tl2_rok) fun t _ _ => hSeg t (by pm_omega) (by pm_omega))) hTail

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
      Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂]; pm_omega
  have hBoot := bootPrefixOK_clamp (spec := unifSpec) P.w 0 p P.caps₂ 0 hB
  refine wellFormedDispatchProg_of_3reloc (by decide) hBoot.no_query
    (fun hpc hst => boot_step_pc_clamp hB hpc hst) hRelRes hRelPost hRelFin
    (by simp [Link2Params.postResPC₂, Link2Params.relocLen, relocProg_length])
    (by simp [Link2Params.postPostPC₂, Link2Params.relocLen, relocProg_length])
    (by simp [Link2Params.finExitPC₂, Link2Params.relocLen, relocProg_length])
    ⟨hOrd.1, hOrd.2.1, by pm_omega, hOrd.2.2.2.2.1, by pm_omega, hOrd.2.2.2.2.2.2.2.2.1⟩
    (Or.inr (Or.inr (Or.inr (by pm_omega))))
    fun hSafeT pc hpc hge hReg => ?_
  have hAbV := hSafeT (P.abortPC₂ R) (Or.inr (Or.inr (Or.inr (by pm_omega))))
  have hDispV := hSafeT (advDispBasePC (P.advBasePC₂ R) p_A) (Or.inr (Or.inr (Or.inr (by simp [advDispBasePC]; pm_omega))))
  have hS0 := fun t h1 h2 => hSafeT t (Or.inl ⟨h1, h2⟩)
  have hS1 := fun t h1 h2 => hSafeT t (Or.inr (Or.inl ⟨h1, h2⟩))
  have hS2 := fun t h1 h2 => hSafeT t (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  have hFPV := hS2 (P.finPrepPC₂ R) (by pm_omega) (by pm_omega)
  apply capInertInstr_of_instrAllowed
  rcases hReg with hc1 | ⟨hGe1, hc4⟩ | ⟨hGe2, hc7⟩ | hGe3
  · refine ProgAt.instrAllowed_of_range hPre ?_ hpc hge (by simp only [segPre2_length, Link2Params.resRelocPC₂] at hc1 ⊢; pm_omega)
    have hRR : 71 + 3 * P.wOut = P.resRelocPC₂ := rfl
    exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (progAllowed_append (progAllowed_append (wcw_pa _ _) (by tl2_np_simp))
        (cw_pa _ _ _ _ fun t _ _ => hS0 t (by pm_omega) (by pm_omega))) (by tl2_np_simp))
        (cw_pa _ _ _ _ fun t _ _ => hS0 t (by pm_omega) (by pm_omega))) (by tl2_np_simp))
        (rlb_pa _ _ _ fun t _ _ => hS0 t (by pm_omega) (by pm_omega))
  · by_cases hc3 : pc < P.qHandlerPC₂ R
    · exact ProgAt.instrAllowed_of_range hPostRes
        (progAllowed_post2_core P (P.postResPC₂ R) _ (fun t _ _ => hS1 t (by pm_omega) (by pm_omega)) rfl _ _ (by tl2_np_simp) (by tl2_np_simp) _ (by pm_omega) (by pm_omega))
        hpc hGe1 (by simp only [segPostRes2_length]; pm_omega)
    · refine ProgAt.instrAllowed_of_range hQPre ?_ hpc (by pm_omega) (by simp only [segQPre2_length]; pm_omega)
      have _ := hS1 (P.qHandlerPC₂ R + 3) (by pm_omega) (by pm_omega); have _ := hS1 (P.qHandlerPC₂ R + 7) (by pm_omega) (by pm_omega)
      exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (by tl2_np_simp) (wcw_pa _ _)) (by tl2_np_simp))
        (sa_pa _ _ _ _ _ (by tl2_rok) fun t _ _ => hS1 t (by pm_omega) (by pm_omega)))
        (rlb_pa _ _ _ fun t _ _ => hS1 t (by pm_omega) (by pm_omega))
  · by_cases hc6 : pc < P.hHandlerPC₂ R
    · exact ProgAt.instrAllowed_of_range hPostPost
        (progAllowed_post2_core P (P.postPostPC₂ R) _ (fun t _ _ => hS2 t (by pm_omega) (by pm_omega)) rfl _ _ (by tl2_np_simp) (by tl2_np_simp) _ (by pm_omega) (by pm_omega))
        hpc hGe2 (by simp only [segPostPost2_length]; pm_omega)
    · refine ProgAt.instrAllowed_of_range hHFin ?_ hpc (by pm_omega) (by simp only [segHAndFinPrep2_length]; pm_omega)
      exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (packBoolBitCode_progAllowed _ _ _ _ _ (by tl2_rok) (by tl2_rok)) (by tl2_np_simp))
        (sa_pa _ _ _ _ _ (by tl2_rok) fun t _ _ => hS2 t (by pm_omega) (by pm_omega))) (by tl2_np_simp))
        (sa_pa _ _ _ _ _ (by tl2_rok) fun t _ _ => hS2 t (by pm_omega) (by pm_omega))
  · by_cases hc9 : pc < P.abortPC₂ R
    · exact ProgAt.instrAllowed_of_range hFinEx (by tl2_np_simp) hpc hGe3 (by simp; pm_omega)
    · by_cases hc10 : pc < P.advBasePC₂ R
      · exact ProgAt.instrAllowed_of_range hAb (by tl2_np_simp) hpc (by pm_omega) (by simp; pm_omega)
      · exact ProgAt.instrAllowed_of_range hAdv
          (compileAdvUnit_progAllowed embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
            (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A
            (fun _ => regOK_fA _) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
            (hS1 _ (by pm_omega) (by pm_omega)) (hS2 _ (by pm_omega) (by pm_omega))
            hAbV (fun t ht => hSafeT t (Or.inr (Or.inr (Or.inr (by pm_omega))))))
          hpc (by pm_omega) (by rw [← hLen]; exact hpc)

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
    pm_omega
  · by_cases hab : a ≤ b' + 1
    · have hle : a + (b' + 1) ≤ 2 * b' + 1 + 1 := by pm_omega
      have hlen := natToBits_length_mono hle
      have hdiv : (2 * b' + 1 + 1) / 2 = b' + 1 := by pm_omega
      have htb : (natToBits (2 * b' + 1 + 1)).length = 1 + (natToBits (b' + 1)).length := by
        simp [natToBits, hdiv]; pm_omega
      unfold natFieldBits
      pm_omega
    · have hlt2 : a + (b' + 1) < 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; pm_omega
      have hb1 := natFieldBits_le_of_lt_pow hlt2
      have hbPos : 4 ≤ natFieldBits (b' + 1) := by
        unfold natFieldBits natToBits; simp
      pm_omega

private def InstrBounded {r : ℕ} (regOK : Fin r → Bool) (M : ℕ) : RAMInstr r → Bool
  | .const d v => regOK d && decide (v < M)
  | .copy d s | .load d s | .store d s | .rand d s | .halt d s => regOK d && regOK s
  | .bin _ d i j => regOK d && regOK i && regOK j
  | .jump t => decide (t < M)
  | .branch (.eq i j) t | .branch (.lt i j) t => regOK i && regOK j && decide (t < M)
  | _ => false

private theorem ramInstrBits_sum_le_of_bounded {r M R : ℕ} {regOK : Fin r → Bool}
    (hM : M ≤ 2 ^ 198) (hReg : ∀ x : Fin r, regOK x = true → natFieldBits x.val ≤ R) :
    ∀ (seg : RAMProgram r),
      seg.all (InstrBounded regOK M) = true →
      (seg.map ramInstrBits).sum ≤ (405 + 3 * R) * seg.length
  | [], _ => by simp
  | instr :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have h2 := ramInstrBits_sum_le_of_bounded hM hReg rest h.2
      have h1 : ramInstrBits instr ≤ 405 + 3 * R := by
        cases instr with
        | const d v =>
            simp only [InstrBounded, Bool.and_eq_true, decide_eq_true_eq] at h
            have := hReg d h.1.1; have := natFieldBits_le_398 le_rfl (lt_of_lt_of_le h.1.2 hM)
            simp only [ramInstrBits]; pm_omega
        | copy d s | load d s | store d s | rand d s | halt d s =>
            simp only [InstrBounded, Bool.and_eq_true] at h
            have := hReg d h.1.1; have := hReg s h.1.2; simp only [ramInstrBits]; pm_omega
        | bin _ d i j =>
            simp only [InstrBounded, Bool.and_eq_true] at h
            have := hReg d h.1.1.1; have := hReg i h.1.1.2; have := hReg j h.1.2
            simp only [ramInstrBits]; pm_omega
        | jump t =>
            simp only [InstrBounded, decide_eq_true_eq] at h
            have := natFieldBits_le_398 le_rfl (lt_of_lt_of_le h.1 hM)
            simp only [ramInstrBits]; pm_omega
        | branch cnd t =>
            cases cnd with
            | eq i j | lt i j =>
                simp only [InstrBounded, Bool.and_eq_true, decide_eq_true_eq] at h
                have := hReg i h.1.1.1; have := hReg j h.1.1.2
                have := natFieldBits_le_398 le_rfl (lt_of_lt_of_le h.1.2 hM)
                simp only [ramInstrBits]; pm_omega
        | query _ _ _ _ | «macro» _ _ _ _ _ => simp [InstrBounded] at h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; pm_omega

private theorem list_all_bounded_mono {r M : ℕ} {reg₁ reg₂ : Fin r → Bool} {l : RAMProgram r}
    (hImp : ∀ x, reg₁ x = true → reg₂ x = true)
    (h : l.all (InstrBounded reg₁ M) = true) : l.all (InstrBounded reg₂ M) = true := by
  rw [List.all_eq_true] at h ⊢; intro i hi; have := h i hi
  cases i with
  | branch c _ => cases c <;> simp_all [InstrBounded]
  | _ => simp_all [InstrBounded]

private theorem writeConstWordsCode_bounded {r : ℕ} {regOK : Fin r → Bool}
    (regAddr regVal : Fin r) (M : ℕ) (hA : regOK regAddr = true) (hV0 : regOK regVal = true) :
    ∀ (dstCur : ℕ) (ws : List ℕ),
      (∀ v ∈ ws, v < M) → dstCur + ws.length ≤ M →
      (writeConstWordsCode regAddr regVal dstCur ws).all (InstrBounded regOK M) = true
  | _, [], _, _ => rfl
  | dstCur, v :: rest, hV, hD => by
      simp only [List.length_cons] at hD
      have hv : v < M := hV v List.mem_cons_self
      have hd : dstCur < M := by pm_omega
      have hRest := writeConstWordsCode_bounded regAddr regVal M hA hV0 (dstCur + 1) rest
        (fun u hu => hV u (List.mem_cons_of_mem _ hu)) (by pm_omega)
      simp [writeConstWordsCode, InstrBounded, hA, hV0, hd, hv, hRest]

private theorem packBits_words_lt_M {w M : ℕ} (hw : 2 ^ w ≤ M) (bs : List Bool) :
    ∀ v ∈ packBits w bs, v < M := by
  intro v hv; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  rw [packBits_getElem bs i hi]
  have hlt : bitsToNat ((bs.drop (i * w)).take w) < 2 ^ w :=
    lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  pm_omega

private abbrev isSys32 {r : ℕ} (x : Fin r) : Bool := decide (x.val < 32)

local macro "tl2_glue_lt" : tactic =>
  `(tactic| (
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.true_and,
      InstrBounded, decide_eq_true_eq]
    repeat' refine And.intro ?_ ?_
    all_goals first | exact trivial | decide | pm_omega))

local macro "tl2_sys_lt" : tactic =>
  `(tactic| (
    simp only [isSys32, regZero, regOne, regW, regBank, regBankSz, regStage, regAPtr, regALen, regAOut,
      regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      capReg, sysReg, Fin.val_mk, List.all_append, List.all_cons, List.all_nil,
      Bool.and_eq_true, InstrBounded, decide_eq_true_eq]
    repeat' refine And.intro ?_ ?_
    all_goals first | exact trivial | decide | assumption | pm_omega))

local macro "tl2_sys_lt_u" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [$ds,*, isSys32, regZero, regOne, regW, regBank, regBankSz, regStage, regAPtr, regALen, regAOut,
      regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      capReg, sysReg, Fin.val_mk, List.all_append, List.all_cons, List.all_nil,
      Bool.and_eq_true, InstrBounded, decide_eq_true_eq]
    repeat' refine And.intro ?_ ?_
    all_goals first | exact trivial | decide | assumption | (exact min_lt_iff.2 (Or.inr ‹_›)) | pm_omega))

private theorem wordShiftRight1Code_sysLtB {r_R r_A : ℕ} (M dstBase basePC : ℕ)
    (hDst : dstBase < M) (h19 : basePC + 19 < M) (h36 : basePC + 36 < M) (_hM1 : 1 < M) :
    (wordShiftRight1Code (r_R := r_R) (r_A := r_A) dstBase basePC).all (InstrBounded isSys32 M) = true := by
  tl2_sys_lt_u [wordShiftRight1Code, shift1WordCode]

private theorem bitSliceAppendCode_sysLtB {r_R r_A : ℕ} (M basePC : ℕ)
    (hEnd : basePC + 23 < M) (hM2 : 2 ≤ M) :
    (bitSliceAppendCode (r := linkRegs r_R r_A) regOutPtr regOutLen regAOut regSrcB
      regZero regOne regW regCur regTmp1 regTmp2 regTmp3 basePC).all (InstrBounded isSys32 M) = true := by
  tl2_sys_lt_u [bitSliceAppendCode, bitCopyLoopCode]

private theorem copyWordsCode_sysLtB {r_R r_A : ℕ} (M srcBase dstBase nWords basePC : ℕ)
    (hS : srcBase < M) (hD : dstBase < M) (hSE : srcBase + nWords < M) (hEnd : basePC + 9 < M) :
    (copyWordsCode (r := linkRegs r_R r_A) regOne regTmp1 regTmp2 regTmp3 regCur
      srcBase dstBase nWords basePC).all (InstrBounded isSys32 M) = true := by
  tl2_sys_lt_u [copyWordsCode, copyWordsLoop]

private theorem zeroWordsCode_sysLtB {r_R r_A : ℕ} (M dstBase nWords basePC : ℕ)
    (hD : dstBase < M) (hDE : dstBase + nWords < M) (hEnd : basePC + 6 < M) :
    (zeroWordsCode (r := linkRegs r_R r_A) regZero regOne regTmp1 regTmp2
      dstBase nWords basePC).all (InstrBounded isSys32 M) = true := by
  tl2_sys_lt_u [zeroWordsCode]

private theorem streamAppendCode_sysLtB {r_R r_A : ℕ} (M : ℕ)
    (rSrcBase rSrcLen rDstBase rDstLen : Fin (linkRegs r_R r_A)) (basePC : ℕ)
    (h1 : rSrcBase.val < 32 := by simp [sysReg]) (h2 : rSrcLen.val < 32 := by simp [sysReg])
    (h3 : rDstBase.val < 32 := by simp [sysReg]) (h4 : rDstLen.val < 32 := by simp [sysReg])
    (hEnd : basePC + 22 < M) (hM2 : 2 ≤ M) :
    (streamAppendCode (r := linkRegs r_R r_A) rSrcBase rSrcLen rDstBase rDstLen
      regZero regOne regW regCur regTmp1 regTmp2 regTmp3 basePC).all (InstrBounded isSys32 M) = true := by
  have _ := hM2; tl2_sys_lt_u [streamAppendCode]

private theorem ramLoadAtBankCode_sysLtB {r_R r_A : ℕ} (M : ℕ)
    (rSrcBase rSrcLen : Fin (linkRegs r_R r_A)) (basePC : ℕ)
    (h1 : rSrcBase.val < 32 := by simp [sysReg]) (h2 : rSrcLen.val < 32 := by simp [sysReg])
    (hEnd : basePC + 25 < M) (hM2 : 2 ≤ M) :
    (ramLoadAtBankCode (r_R := r_R) (r_A := r_A) rSrcBase rSrcLen basePC).all (InstrBounded isSys32 M) = true := by
  unfold ramLoadAtBankCode; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨by tl2_sys_lt, streamAppendCode_sysLtB M rSrcBase rSrcLen regSrcB regOutLen (basePC + 3) h1 h2 (hEnd := by pm_omega) (hM2 := hM2)⟩

private theorem concatPackToACode_sysLtB {r_R r_A : ℕ} (M basePC : ℕ)
    (hEnd : basePC + 45 < M) (hM2 : 2 ≤ M) :
    (concatPackToACode (r_R := r_R) (r_A := r_A) basePC).all (InstrBounded isSys32 M) = true := by
  unfold concatPackToACode; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨by tl2_sys_lt, streamAppendCode_sysLtB M regStage regALen regAOut regSrcB (basePC + 1) (hEnd := by pm_omega) (hM2 := hM2)⟩,
    streamAppendCode_sysLtB M regOutPtr regOutLen regAOut regSrcB (basePC + 23) (hEnd := by pm_omega) (hM2 := hM2)⟩

private theorem wcw_sysLtB {r_R r_A : ℕ} (M dst : ℕ) (ws : List ℕ)
    (hV : ∀ v ∈ ws, v < M) (hD : dst + ws.length ≤ M) :
    (writeConstWordsCode (r := linkRegs r_R r_A) regTmp1 regTmp2 dst ws).all (InstrBounded isSys32 M) = true :=
  writeConstWordsCode_bounded _ _ M (by simp [isSys32, sysReg]) (by simp [isSys32, sysReg]) dst ws hV hD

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
  have hMaskLt : 2 ^ P.w - 1 < M := by have := Nat.pow_pos (a := 2) (n := P.w) (by decide); pm_omega
  have hMemSub : P.abortOutBase + 2 < M ∧ P.saveBase + P.saveWords + 2 < M ∧ P.x2SaveBase + P.saveWords < M ∧
      P.bSaveBase + 2 < M ∧ P.qSaveBase + P.saveWords < M ∧ P.ioOutBase + P.bankSize < M ∧
      P.bankBase + P.bankSize < M ∧ P.saveWords < M ∧ 2 ≤ P.saveWords := by
    simp only [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase, Link2Params.x2SaveBase,
      Link2Params.bSaveBase, Link2Params.qSaveBase, Link2Params.ioOutBase, Link2Params.bankBase, Link2Params.saveWords] at hMemM ⊢
    exact ⟨by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩
  have hOrdAll : P.finPrepPC₂ R < P.advBasePC₂ R ∧ P.resRelocPC₂ ≤ P.advBasePC₂ R ∧ 71 + 3 * P.wOut = P.resRelocPC₂ ∧
      P.qHandlerPC₁ R + 62 = P.preRelocPC₁ R ∧ P.preRelocPC₁ R ≤ P.chDoneRelocPC₁ R ∧ P.chDoneRelocPC₁ R < P.advBasePC₁ R ∧
      P.postPrePC₁ R + (105 + 3 * P.wAns1) = P.hHandlerPC₁ R ∧ P.postResPC₂ R + (53 + 3 * P.wAns2) = P.qHandlerPC₂ R ∧
      P.qHandlerPC₂ R + 56 = P.postRelocPC₂ R ∧ P.postRelocPC₂ R ≤ P.finPrepPC₂ R ∧
      P.postPostPC₂ R + (54 + 3 * P.wAns2) = P.hHandlerPC₂ R ∧ P.finPrepPC₂ R + 52 = P.finRelocPC₂ R ∧
      P.finRelocPC₂ R ≤ P.advBasePC₂ R := by
    simp [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁,
      Link2Params.hHandlerPC₁, Link2Params.postPrePC₁, Link2Params.preRelocPC₁,
      Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂,
      Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂,
      Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂]; pm_omega
  have hGlueReg : ∀ x : Fin (linkRegs R.r (r_A + 2)), (fun _ => true) x = true →
      natFieldBits x.val ≤ 98 + natFieldBits r_A := fun x _ => by
    have hx : x.val < (24 + R.r) + r_A := by have := x.isLt; unfold linkRegs at this; pm_omega
    by_cases hlt : x.val < 24 + R.r
    · have := natFieldBits_le_of_lt_pow (k := 48) (by pm_omega : x.val < 2 ^ 48)
      have := natFieldBits_pos_two r_A; pm_omega
    · have hle := natToBits_length_mono (show x.val ≤ (24 + R.r) + r_A by pm_omega)
      have hadd := natFieldBits_add_le_pow (a := 24 + R.r) (b := r_A) (k := 49) (by decide) (by pm_omega)
      unfold natFieldBits at hadd ⊢; pm_omega
  have hB_GP1 : (segPreInit1 P R r_A).all (InstrBounded (fun _ => true) M) = true := by
    unfold segPreInit1; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨writeConstWordsCode_bounded _ _ M rfl rfl _ _ (packBits_words_lt_M hwM _) (by change P.abortOutBase + P.wCh ≤ M; pm_omega),
      by tl2_glue_lt⟩,
      list_all_bounded_mono (fun _ _ => rfl) (copyWordsCode_sysLtB M 0 P.bankBase P.saveWords _ (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))⟩,
      list_all_bounded_mono (fun _ _ => rfl) (zeroWordsCode_sysLtB M 0 P.saveWords _ (by pm_omega) (by pm_omega) (by pm_omega))⟩
  have hB_GPre2 : (segPre2 P R r_A).all (InstrBounded (fun _ => true) M) = true := by
    unfold segPre2; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨writeConstWordsCode_bounded _ _ M rfl rfl _ _ (packBits_words_lt_M hwM _) (by change P.abortOutBase + P.wOut ≤ M; pm_omega),
      by tl2_glue_lt⟩,
      list_all_bounded_mono (fun _ _ => rfl) (copyWordsCode_sysLtB M 0 P.x2SaveBase P.saveWords _ (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))⟩,
      by tl2_glue_lt⟩,
      list_all_bounded_mono (fun _ _ => rfl) (copyWordsCode_sysLtB M P.saveBase 0 P.saveWords _ (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))⟩,
      by tl2_glue_lt⟩,
      list_all_bounded_mono (fun _ _ => rfl) (ramLoadAtBankCode_sysLtB M regOutPtr regStage _ (hEnd := by pm_omega) (hM2 := by pm_omega))⟩
  have hB1 : (constBootHeader (r_R := R.r) (r_A := r_A + 2) P.w (P.caps₁ 0) (P.caps₁ 1) (P.caps₁ 2) (P.caps₁ 3)).all (InstrBounded isSys32 M) = true := by
    tl2_sys_lt_u [constBootHeader]
  have hB2 : (segPostInit1 P R r_A).all (InstrBounded isSys32 M) = true := by tl2_sys_lt_u [segPostInit1]
  have hB3 : (segQPre1 P R r_A).all (InstrBounded isSys32 M) = true := by
    unfold segQPre1; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨by tl2_sys_lt, wcw_sysLtB M _ _ (by intro v hv; simp at hv; subst hv; split_ifs <;> pm_omega) (by simp; pm_omega)⟩,
      wcw_sysLtB M _ _ (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> (try split_ifs) <;> pm_omega) (by simp; pm_omega)⟩,
      by tl2_sys_lt⟩, streamAppendCode_sysLtB M regAPtr regALen regOutPtr regSrcB _ (hEnd := by pm_omega) (hM2 := by pm_omega)⟩,
      ramLoadAtBankCode_sysLtB M regAPtr regALen _ (hEnd := by pm_omega) (hM2 := by pm_omega)⟩
  have hB4 : (segPostPre1 P R p_A).all (InstrBounded isSys32 M) = true := by
    unfold segPostPre1; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by tl2_sys_lt, wordShiftRight1Code_sysLtB M P.ioOutBase (P.postPrePC₁ R + 4) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)⟩,
      by tl2_sys_lt⟩, copyWordsCode_sysLtB M 0 P.saveBase P.saveWords _ (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)⟩,
      by tl2_sys_lt⟩, wcw_sysLtB M _ _ (packBits_words_lt_M hwM _) (by change P.ioOutBase + P.wAns1 ≤ M; pm_omega)⟩,
      by tl2_sys_lt⟩, streamAppendCode_sysLtB M regPaused regALen regAOut regSrcB _ (hEnd := by pm_omega) (hM2 := by pm_omega)⟩,
      by tl2_sys_lt⟩, bitSliceAppendCode_sysLtB M _ (by pm_omega) (by pm_omega)⟩, by tl2_sys_lt⟩
  have hB5 : (segHPre1 P R r_A).all (InstrBounded isSys32 M) = true := by tl2_sys_lt_u [segHPre1, packBoolBitCode]
  have hB6 : ([(.const regPaused 0 : RAMInstr (linkRegs R.r (r_A + 2))), .halt regOutPtr regOutLen]).all (InstrBounded isSys32 M) = true := by tl2_sys_lt
  have hB7 : (clampBootHeader (r_R := R.r) (r_A := r_A + 2) P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3)).all (InstrBounded isSys32 M) = true := by
    tl2_sys_lt_u [clampBootHeader, Computational.Proofs.WordRAM.Link.NativePhaseReloc.clampCapCode]
  have hB8 : (segPostRes2 P R p_A).all (InstrBounded isSys32 M) = true := by
    unfold segPostRes2; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by tl2_sys_lt, wcw_sysLtB M _ _ (packBits_words_lt_M hwM _) (by change P.ioOutBase + P.wAns2 ≤ M; pm_omega)⟩,
      by tl2_sys_lt⟩, concatPackToACode_sysLtB M _ (by pm_omega) (by pm_omega)⟩, by tl2_sys_lt⟩
  have hB9 : (segQPre2 P R r_A).all (InstrBounded isSys32 M) = true := by
    unfold segQPre2; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by tl2_sys_lt, wcw_sysLtB M _ _ (by intro v hv; simp at hv; subst hv; split_ifs <;> pm_omega) (by simp; pm_omega)⟩,
      by tl2_sys_lt⟩, streamAppendCode_sysLtB M regAPtr regALen regOutPtr regSrcB _ (hEnd := by pm_omega) (hM2 := by pm_omega)⟩,
      ramLoadAtBankCode_sysLtB M regAPtr regALen _ (hEnd := by pm_omega) (hM2 := by pm_omega)⟩
  have hB10 : (segPostPost2 P R p_A).all (InstrBounded isSys32 M) = true := by
    unfold segPostPost2; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by tl2_sys_lt, wcw_sysLtB M _ _ (packBits_words_lt_M hwM _) (by change P.ioOutBase + P.wAns2 ≤ M; pm_omega)⟩,
      by tl2_sys_lt⟩, concatPackToACode_sysLtB M _ (by pm_omega) (by pm_omega)⟩, by tl2_sys_lt⟩
  have hB11 : (segHAndFinPrep2 P R r_A).all (InstrBounded isSys32 M) = true := by
    unfold segHAndFinPrep2; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by tl2_sys_lt_u [packBoolBitCode], by tl2_sys_lt⟩,
      streamAppendCode_sysLtB M regOutPtr regOne regSrcB regOutLen _ (h2 := by simp only [regOne, sysReg]; decide) (hEnd := by pm_omega) (hM2 := by pm_omega)⟩,
      by tl2_sys_lt⟩, streamAppendCode_sysLtB M regOutPtr regStage regSrcB regOutLen _ (hEnd := by pm_omega) (hM2 := by pm_omega)⟩
  have hB12 : ([(.halt regOutPtr regOutLen : RAMInstr (linkRegs R.r (r_A + 2)))]).all (InstrBounded isSys32 M) = true := by tl2_sys_lt
  have hGP1 := ramInstrBits_sum_le_of_bounded hM hGlueReg _ hB_GP1
  have hGPre2 := ramInstrBits_sum_le_of_bounded hM hGlueReg _ hB_GPre2
  have hGAb := ramInstrBits_sum_le_of_bounded hM hGlueReg ([ (.halt regAbortPtr regAbortLen : RAMInstr (linkRegs R.r (r_A + 2))) ]) (by simp [InstrBounded])
  have hS := fun (q : RAMProgram (linkRegs R.r (r_A + 2))) (hq : q.all (InstrBounded isSys32 M) = true) =>
    ramInstrBits_sum_le_of_bounded hM (fun x hx => natFieldBits_lt32 (of_decide_eq_true hx)) q hq
  have hS1 := hS _ hB1; have hS2 := hS _ hB2; have hS3 := hS _ hB3; have hS4 := hS _ hB4
  have hS5 := hS _ hB5; have hS6 := hS _ hB6; have hS7 := hS _ hB7; have hS8 := hS _ hB8
  have hS9 := hS _ hB9; have hS10 := hS _ hB10; have hS11 := hS _ hB11; have hS12 := hS _ hB12
  have hPostI1Len : (segPostInit1 P R r_A).length = 2 := rfl
  simp only [hPostI1Len, constBootHeader_length, segPreInit1_length, segQPre1_length, segPostPre1_length,
    segHPre1_length, clampBootHeader_length, segPre2_length, segPostRes2_length, segQPre2_length,
    segPostPost2_length, segHAndFinPrep2_length, List.length_cons, List.length_nil] at hGP1 hGPre2 hGAb hS1 hS2 hS3 hS4 hS5 hS6 hS7 hS8 hS9 hS10 hS11 hS12
  have hGP1' : ((segPreInit1 P R r_A).map ramInstrBits).sum ≤ 699 * 30 + 3 * 30 * natFieldBits r_A := by
    have := Nat.mul_le_mul_left (405 + 3 * (98 + natFieldBits r_A)) (show 24 + 3 * P.wCh ≤ 30 by pm_omega); linarith
  have hGPre2' : ((segPre2 P R r_A).map ramInstrBits).sum ≤ 699 * 63 + 3 * 63 * natFieldBits r_A := by
    have := Nat.mul_le_mul_left (405 + 3 * (98 + natFieldBits r_A)) (show 57 + 3 * P.wOut ≤ 63 by pm_omega); linarith
  pm_omega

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
  have hPow192_M : (2 : ℕ) ^ 192 ≤ M := Nat.pow_le_pow_right (by decide) (by decide)
  have hw1 : 1 ≤ P.w := by pm_omega
  have hwM : 2 ^ P.w ≤ M := le_trans (Nat.pow_le_pow_right (by decide) hw192) hPow192_M
  have hwFor2 : ∀ k ≤ 65, wordsFor P.w k ≤ 2 := fun k hk => by
    unfold wordsFor; split_ifs; pm_omega; exact Nat.div_le_of_le_mul (by pm_omega)
  have hwCh : P.wCh ≤ 2 := by unfold Link2Params.wCh; rw [packBits_length hw1]; exact hwFor2 _ (by pm_omega)
  have hwOut : P.wOut ≤ 2 := by unfold Link2Params.wOut; rw [packBits_length hw1]; exact hwFor2 _ (by pm_omega)
  have hwAns1 : P.wAns1 ≤ 2 := by unfold Link2Params.wAns1; rw [packBits_length hw1]; simp only [List.length_cons]; exact hwFor2 _ (by pm_omega)
  have hwAns2 : P.wAns2 ≤ 2 := by unfold Link2Params.wAns2; rw [packBits_length hw1]; exact hwFor2 _ (by pm_omega)
  have hRLen_six : ∀ {r' : ℕ} (q : RAMProgram r'), 6 * q.length ≤ (q.map ramInstrBits).sum := by
    intro r' q; induction q with | nil => simp | cons hd tl ih => have := ramInstrBits_ge_six hd; simp only [List.length_cons, List.map_cons, List.sum_cons]; pm_omega
  have hALenLt : p_A.length < 2 ^ 192 := by have := hRLen_six p_A; unfold ramProgramBits at hABits; pm_omega
  have hRelL : ∀ mode (q : RAMProgram R.r), Link2Params.relocLen mode q ≤ 34 * q.length := fun mode q => by
    simpa [relocProg_length, Link2Params.relocLen] using relocProg_length_le (r_A := r_A + 2) P.w (2 ^ P.w - 1) mode q 0 0 0
  have hInitL := hRelL P.mode₁ R.initP; have hPreL := hRelL P.mode₁ R.handlePreP; have hCDL := hRelL P.mode₁ R.chDoneP
  have hResL := hRelL P.mode₂ R.resumeP; have hPostL := hRelL P.mode₂ R.handlePostP; have hFinL := hRelL P.mode₂ R.finishP
  have hDescUnf :
      (R.initP.map ramInstrBits).sum + (R.handlePreP.map ramInstrBits).sum + (R.chDoneP.map ramInstrBits).sum +
      (R.resumeP.map ramInstrBits).sum + (R.handlePostP.map ramInstrBits).sum + (R.finishP.map ramInstrBits).sum ≤ R.descBits := by
    unfold TwoStageRAMTransducer.descBits ramProgramBits; pm_omega
  have hRLens : R.initP.length + R.handlePreP.length + R.chDoneP.length + R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 2 ^ 40 := by
    have := hRLen_six R.initP; have := hRLen_six R.handlePreP; have := hRLen_six R.chDoneP
    have := hRLen_six R.resumeP; have := hRLen_six R.handlePostP; have := hRLen_six R.finishP; pm_omega
  have hPC1 : P.advBasePC₁ R < 2 ^ 46 ∧ P.qHandlerPC₁ R < P.advBasePC₁ R ∧ P.hHandlerPC₁ R < P.advBasePC₁ R ∧ P.abortPC₁ R < P.advBasePC₁ R ∧
      P.postInitPC₁ R < 2 ^ 46 ∧ P.postPrePC₁ R < 2 ^ 46 ∧ P.chDoneExitPC₁ R < 2 ^ 46 ∧
      P.initRelocPC₁ < 2 ^ 46 ∧ P.preRelocPC₁ R < 2 ^ 46 ∧ P.chDoneRelocPC₁ R < 2 ^ 46 := by
    simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁,
      Link2Params.hHandlerPC₁, Link2Params.postPrePC₁, Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁,
      Link2Params.postInitPC₁, Link2Params.initRelocPC₁]; pm_omega
  have hPC2 : P.advBasePC₂ R < 2 ^ 46 ∧ P.qHandlerPC₂ R < P.advBasePC₂ R ∧ P.hHandlerPC₂ R < P.advBasePC₂ R ∧ P.abortPC₂ R < P.advBasePC₂ R ∧
      P.postResPC₂ R < 2 ^ 46 ∧ P.postPostPC₂ R < 2 ^ 46 ∧ P.finExitPC₂ R < 2 ^ 46 ∧
      P.resRelocPC₂ < 2 ^ 46 ∧ P.postRelocPC₂ R < 2 ^ 46 ∧ P.finRelocPC₂ R < 2 ^ 46 := by
    simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂,
      Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂,
      Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂]; pm_omega
  have hAdv1M : P.advBasePC₁ R < M := lt_trans hPC1.1 (by decide)
  have hAdv2M : P.advBasePC₂ R < M := lt_trans hPC2.1 (by decide)
  have hQSitesLe : (advQuerySitesAux 0 p_A).length ≤ p_A.length := by
    suffices ∀ k (xs : RAMProgram r_A), (advQuerySitesAux k xs).length ≤ xs.length from this 0 p_A
    intro k xs; induction xs generalizing k with | nil => simp [advQuerySitesAux] | cons hd tl ih => have := ih (k + 1); cases hd <;> simp [advQuerySitesAux] <;> pm_omega
  have hHSitesLe : (advHaltSitesAux 0 p_A).length ≤ p_A.length := by
    suffices ∀ k (xs : RAMProgram r_A), (advHaltSitesAux k xs).length ≤ xs.length from this 0 p_A
    intro k xs; induction xs generalizing k with | nil => simp [advHaltSitesAux] | cons hd tl ih => have := ih (k + 1); cases hd <;> simp [advHaltSitesAux] <;> pm_omega
  have hCA1_len := compileAdvUnit_length_le (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A
  have hCA2_len := compileAdvUnit_length_le (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A
  have hEnd1 : P.advBasePC₁ R + (compileAdvUnit (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A).length < M := by change _ < 2 ^ 198; pm_omega
  have hEnd2 : P.advBasePC₂ R + (compileAdvUnit (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A).length < M := by change _ < 2 ^ 198; pm_omega
  have hEmbB : ∀ j : Fin r_A, natFieldBits (embA2 (r_R := R.r) j).val ≤ 386 + natFieldBits j.val := fun j => by
    rw [show (embA2 (r_R := R.r) j).val = (22 + R.r) + j.val by simp [embA2, fA]]
    exact le_trans (natFieldBits_add_le_pow (k := 49) (by decide) (by pm_omega)) (by pm_omega)
  have hSys32 : (regAPtr : Fin (linkRegs R.r (r_A + 2))).val < 32 ∧ (regALen : Fin (linkRegs R.r (r_A + 2))).val < 32 ∧
      (regAOut : Fin (linkRegs R.r (r_A + 2))).val < 32 ∧ (regRetIdx : Fin (linkRegs R.r (r_A + 2))).val < 32 ∧
      (regTmp1 : Fin (linkRegs R.r (r_A + 2))).val < 32 ∧ (regSrcB : Fin (linkRegs R.r (r_A + 2))).val < 32 := by simp [sysReg]
  have hCA1 := compileAdvUnit_instrSum_le_gen (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) 198 p_A le_rfl hSys32 hEmbB
    (Nat.le_of_lt hEnd1) (lt_trans hPC1.2.1 hAdv1M) (lt_trans hPC1.2.2.1 hAdv1M) (lt_trans hPC1.2.2.2.1 hAdv1M)
  have hCA2 := compileAdvUnit_instrSum_le_gen (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) 198 p_A le_rfl hSys32 hEmbB
    (Nat.le_of_lt hEnd2) (lt_trans hPC2.2.1 hAdv2M) (lt_trans hPC2.2.2.1 hAdv2M) (lt_trans hPC2.2.2.2.1 hAdv2M)
  have hFB47 : ∀ t < 2 ^ 47, natFieldBits t ≤ 96 := fun t ht => le_trans (natFieldBits_le_of_lt_pow (k := 47) ht) (by decide)
  have hRelB : ∀ mode (q : RAMProgram R.r) (bPC ePC aPC : ℕ), ePC < 2 ^ 47 → aPC < 2 ^ 47 → bPC + 34 * q.length < 2 ^ 47 →
      ((relocProg (r_A := r_A + 2) P.w (2 ^ P.w - 1) mode q bPC ePC aPC).map ramInstrBits).sum ≤ 250 * (q.map ramInstrBits).sum :=
    fun mode q bPC ePC aPC he ha hEndQ =>
      (relocProg_ramInstrBits_le (r_A := r_A + 2) P.w (2 ^ P.w - 1) 96 mode q bPC ePC aPC (hFB47 _ he) (hFB47 _ ha) (fun t ht => hFB47 t (by pm_omega))).2 hw192 le_rfl
  have hRel1 := hRelB P.mode₁ R.initP P.initRelocPC₁ (P.postInitPC₁ R) (P.abortPC₁ R) (by pm_omega) (by pm_omega) (by pm_omega)
  have hRel2 := hRelB P.mode₁ R.handlePreP (P.preRelocPC₁ R) (P.postPrePC₁ R) (P.abortPC₁ R) (by pm_omega) (by pm_omega) (by pm_omega)
  have hRel3 := hRelB P.mode₁ R.chDoneP (P.chDoneRelocPC₁ R) (P.chDoneExitPC₁ R) (P.abortPC₁ R) (by pm_omega) (by pm_omega) (by pm_omega)
  have hRel4 := hRelB P.mode₂ R.resumeP P.resRelocPC₂ (P.postResPC₂ R) (P.abortPC₂ R) (by pm_omega) (by pm_omega) (by pm_omega)
  have hRel5 := hRelB P.mode₂ R.handlePostP (P.postRelocPC₂ R) (P.postPostPC₂ R) (P.abortPC₂ R) (by pm_omega) (by pm_omega) (by pm_omega)
  have hRel6 := hRelB P.mode₂ R.finishP (P.finRelocPC₂ R) (P.finExitPC₂ R) (P.abortPC₂ R) (by pm_omega) (by pm_omega) (by pm_omega)
  have hGlue := linkProg12_glue_bits_le_gen P R p_A M le_rfl (by decide) hwM (lt_of_le_of_lt hw192 (by decide)) hRr hBS2
    (lt_of_lt_of_le hMem hPow192_M) (lt_of_lt_of_le hNIO hPow192_M) (lt_of_lt_of_le hNAns hPow192_M)
    (lt_of_lt_of_le hQF1 hPow192_M) (lt_of_lt_of_le hQF2 hPow192_M) hDef hwCh hwOut hwAns1 hwAns2 hAdv1M hAdv2M
    (by unfold advDispBasePC; change _ < 2 ^ 198; pm_omega) (by unfold advDispBasePC; change _ < 2 ^ 198; pm_omega)
    ⟨hPC1.2.1, hPC1.2.2.1, hPC1.2.2.2.1⟩ ⟨hPC2.2.1, hPC2.2.2.1, hPC2.2.2.2.1⟩
  have hLinkRegsB : natFieldBits (linkRegs R.r (r_A + 2)) ≤ 98 + natFieldBits r_A := by
    rw [show linkRegs R.r (r_A + 2) = (24 + R.r) + r_A by simp [linkRegs]; pm_omega]
    exact le_trans (natFieldBits_add_le_pow (k := 49) (by decide) (by pm_omega)) (by pm_omega)
  have hFB_len1 : natFieldBits (linkProg1 P R p_A).length ≤ 398 := by
    rw [(linkProg1_segments P R p_A).2.2.2.2.2.2.2.2.2.2.2.2]; exact natFieldBits_le_398 le_rfl hEnd1
  have hFB_len2 : natFieldBits (linkProg2 P R p_A).length ≤ 398 := by
    rw [(linkProg2_segments P R p_A).2.2.2.2.2.2.2.2.2.2.2.2]; exact natFieldBits_le_398 le_rfl hEnd2
  unfold ramProgramBits
  generalize (linkProg1 P R p_A).length = L1 at hFB_len1 ⊢
  generalize (linkProg2 P R p_A).length = L2 at hFB_len2 ⊢
  conv_lhs => unfold linkProg1 linkProg2
  simp only [List.map_append, List.sum_append]; pm_omega

end PhaseRelocGadgetsAndBridges

end Computational.Proofs.WordRAM.Link.TransducerLink2
