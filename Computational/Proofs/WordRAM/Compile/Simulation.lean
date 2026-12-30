/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Guard  -- proof-setup: allow-public-import

/-!
# Abstract transducer simulation

Untrusted. The RAM handle loop `runRAMHandleLoop` simulates `A` under a stateful wire-level
handler, modulo a guard `gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D))` (e.g. `ansGuard I A`,
or `liftImpl impl` for a never-failing implementation `impl` into any `OracleComp D`).

* `Coup R x y`: an exact coupling of `x y : OptionT (OracleComp spec) _` (a joint computation
  whose projections are `x` and `y`, with `R` on its support); `Coup.bind`, `Coup.eq`.
* `runRAMHandleLoop_coup`: if each handle phase from related `(snap, s)` couples with the wire
  handler (answers decode equal, invariant preserved), and `A` makes at most `n` game queries,
  then the guarded loop couples with the guarded `(simulateQ wImpl oa).run s`.
* `evalKernel_guard_eq`: with init/finish couplings too, the guarded `evalKernel` equals the
  guarded wire reduction `wireRed`.
* `wireHandlerImpl` / `wireRedR`: the wire-level semantics of a `CostedReduction`, which
  `wireBridge I` maps onto `R.eval` (`simulateQ_wireRedR`).
* `transducer_eval_eq`: for the guard `ansGuard I Ans`, a spec-side bridge equal to `wireBridge I`,
  and any challenger answering inside `Ans`, `Rram.eval = R.eval` (after `simulateQ chal`).
  The phase couplings are hypotheses here; they are discharged from `CompOK` and the codec
  routines in the concrete compiler.
* `transducer_eval_eq_lift`: the same conclusion with the phase couplings stated under
  `liftImpl (chal ∘ₛ wireBridge I)` (`PhaseSim.phase_coup` produces couplings in this form).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Simulation

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot GameWireCodec WireCodec evalRAMPhase
  runRAMHandleLoop OracleRAMTransducer TransducerWireSpec stepFuel)
open _root_.ReductionDsl (Sig Ops Ty Env Comp Iface GameCodec handlerImpl CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval wireBridge AnsPred ansGuard)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn simulateQ_ansGuard_run)
open OracleComp OracleSpec

section Coup

variable {ι : Type} {spec : OracleSpec ι}

/-- Bind congruence on the support of an `OptionT` computation. -/
theorem optionT_bind_congr {α β : Type} (x : OptionT (OracleComp spec) α)
    {f g : α → OptionT (OracleComp spec) β} (h : ∀ a, some a ∈ support x.run → f a = g a) :
    x >>= f = x >>= g := by
  apply OptionT.ext
  simp only [OptionT.run_bind]
  refine bind_congr_of_forall_mem_support _ fun o ho => ?_
  cases o with
  | none => rfl
  | some a => simp [h a ho]

/-- Exact coupling of two `OptionT` computations with relation `R` on the joint support. -/
@[expose] def Coup {α β : Type} (R : α → β → Prop) (x : OptionT (OracleComp spec) α)
    (y : OptionT (OracleComp spec) β) : Prop :=
  ∃ J : OptionT (OracleComp spec) (α × β),
    Prod.fst <$> J = x ∧ Prod.snd <$> J = y ∧ ∀ p, some p ∈ support J.run → R p.1 p.2

theorem Coup.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    Coup R (pure a : OptionT (OracleComp spec) α) (pure b) :=
  ⟨Pure.pure (a, b), by simp, by simp, by simpa using h⟩

theorem Coup.refl {α : Type} (x : OptionT (OracleComp spec) α) : Coup (· = ·) x x :=
  ⟨(fun a => (a, a)) <$> x, by simp [Functor.map_map], by simp [Functor.map_map], by
    intro p hp
    simp only [OptionT.run_map, support_map, Set.mem_image] at hp
    obtain ⟨o, _, ho⟩ := hp
    cases o <;> simp at ho
    subst ho; rfl⟩

theorem Coup.bind {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop}
    {x : OptionT (OracleComp spec) α} {y : OptionT (OracleComp spec) β}
    {f : α → OptionT (OracleComp spec) α'} {g : β → OptionT (OracleComp spec) β'}
    (hxy : Coup R x y) (hfg : ∀ a b, R a b → Coup R' (f a) (g b)) :
    Coup R' (x >>= f) (y >>= g) := by
  classical
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hxy
  let K : α × β → OptionT (OracleComp spec) (α' × β') := fun p =>
    if h : R p.1 p.2 then (hfg p.1 p.2 h).choose else failure
  have hK : ∀ p (hp : some p ∈ support J.run), K p = (hfg p.1 p.2 (hJR p hp)).choose := by
    intro p hp; simp [K, hJR p hp]
  refine ⟨J >>= K, ?_, ?_, ?_⟩
  · rw [← hJ1, map_bind, bind_map_left]
    refine optionT_bind_congr _ fun p hp => ?_
    rw [hK p hp]; exact (hfg p.1 p.2 (hJR p hp)).choose_spec.1
  · rw [← hJ2, map_bind, bind_map_left]
    refine optionT_bind_congr _ fun p hp => ?_
    rw [hK p hp]; exact (hfg p.1 p.2 (hJR p hp)).choose_spec.2.1
  · intro q hq
    simp only [OptionT.run_bind, Option.elimM, mem_support_bind_iff] at hq
    obtain ⟨o, ho, hq⟩ := hq
    cases o with
    | none => simp at hq
    | some p =>
      simp only [Option.elim] at hq
      rw [hK p ho] at hq
      exact (hfg p.1 p.2 (hJR p ho)).choose_spec.2.2 q hq

theorem Coup.map {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop}
    {x : OptionT (OracleComp spec) α} {y : OptionT (OracleComp spec) β}
    {f : α → α'} {g : β → β'} (hxy : Coup R x y) (hfg : ∀ a b, R a b → R' (f a) (g b)) :
    Coup R' (f <$> x) (g <$> y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact hxy.bind fun a b h => Coup.pure (hfg a b h)

/-- Weaken the relation of a coupling. -/
theorem Coup.mono {α β : Type} {R R' : α → β → Prop} {x : OptionT (OracleComp spec) α}
    {y : OptionT (OracleComp spec) β} (h : Coup R x y) (hR : ∀ a b, R a b → R' a b) :
    Coup R' x y :=
  let ⟨J, h1, h2, h3⟩ := h
  ⟨J, h1, h2, fun p hp => hR _ _ (h3 p hp)⟩

theorem Coup.eq {α : Type} {x y : OptionT (OracleComp spec) α} (h : Coup (· = ·) x y) : x = y := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := h
  rw [← hJ1, ← hJ2]
  apply OptionT.ext
  simp only [map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun o ho => ?_
  cases o with
  | none => rfl
  | some p => simp [hJR p ho]

/-- Coupling of two lifted (never-failing) computations that are projections of one computation
`Z`. -/
theorem Coup.lift {α β γ : Type} {R : α → β → Prop} (Z : OracleComp spec γ) (f : γ → α)
    (g : γ → β) (h : ∀ z ∈ support Z, R (f z) (g z)) :
    Coup R (OptionT.lift (f <$> Z)) (OptionT.lift (g <$> Z)) := by
  refine ⟨OptionT.lift ((fun z => (f z, g z)) <$> Z), ?_, ?_, ?_⟩
  · apply OptionT.ext; simp [OptionT.run_lift, Functor.map_map]
  · apply OptionT.ext; simp [OptionT.run_lift, Functor.map_map]
  · intro p hp
    simp only [OptionT.run_lift, mem_support_bind_iff, support_map, Set.mem_image,
      support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hp
    exact h z hz

end Coup

section Lift

variable {ιA : Type} {A' : OracleSpec ιA} {ι : Type} {spec : OracleSpec ι}

/-- An implementation viewed as a never-failing `OptionT` implementation. -/
@[expose] def liftImpl (impl : QueryImpl A' (OracleComp spec)) : QueryImpl A' (OptionT (OracleComp spec)) :=
  QueryImpl.mk fun q => OptionT.lift (impl q)

private theorem liftImpl_apply (impl : QueryImpl A' (OracleComp spec)) (q : A'.Domain) :
    liftImpl impl q = OptionT.lift (impl q) := rfl

theorem simulateQ_liftImpl (impl : QueryImpl A' (OracleComp spec)) {α : Type}
    (oa : OracleComp A' α) : simulateQ (liftImpl impl) oa = OptionT.lift (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => apply OptionT.ext; simp
  | query_bind q mx ih =>
    simp only [simulateQ_query_bind, ih, liftImpl_apply]
    apply OptionT.ext
    simp [OptionT.run_bind, OptionT.run_lift, Option.elimM]

/-- `OptionT.lift` is injective (given a default value). -/
theorem optionT_lift_inj {α : Type} (d : α) {x y : OracleComp spec α}
    (h : (OptionT.lift x : OptionT (OracleComp spec) α) = OptionT.lift y) : x = y := by
  have h' := congrArg (fun z => (fun o => Option.getD o d) <$> OptionT.run z) h
  simpa [OptionT.run_lift, Functor.map_map] using h'

end Lift

section StepFuel

/-- Function form of `stepFuel_nil`, under a hypothesis `tStepK = []`. -/
theorem stepFuel_nil_of {ιG : Type} {G : OracleSpec ιG} {w tStep : Nat} {tStepK : List Nat}
    (h : tStepK = []) (game : GameWireCodec G) :
    stepFuel w tStep tStepK game = fun _ => tStep := by
  subst h; rfl

/-- The per-kind fuel never exceeds the uniform `tStep`. -/
theorem stepFuel_le {ιG : Type} {G : OracleSpec ιG} (w tStep : Nat) (tStepK : List Nat)
    (game : GameWireCodec G) (t : ιG) : stepFuel w tStep tStepK game t ≤ tStep := by
  unfold stepFuel
  split
  · exact le_rfl
  · exact min_le_left _ _

end StepFuel

section Loop

variable {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut : Type} {r : Nat}
  (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : ιG → Nat) (game : GameWireCodec G)
  (cAOut : WireCodec aOut)

theorem runRAMHandleLoop_pure (b : aOut) (n : Nat) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut (pure b) n snap = pure (b, snap) := by
  simp [runRAMHandleLoop]

theorem runRAMHandleLoop_inl (u : ℕ) (mx : unifSpec.Range u → OracleComp (unifSpec + G) aOut)
    (n : Nat) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut
        (liftM ((unifSpec + G).query (.inl u)) >>= mx) n snap =
      (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (unifSpec.Range u)) >>=
        fun x => runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut (mx x) n snap := by
  simp [runRAMHandleLoop]

theorem runRAMHandleLoop_inr (t : ιG) (mx : G.Range t → OracleComp (unifSpec + G) aOut)
    (n : Nat) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut
        (liftM ((unifSpec + G).query (.inr t)) >>= mx) (n + 1) snap =
      evalRAMPhase (spec := W) w M handleP (tStep t) snap (game.encQ t) >>= fun p =>
        runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut (mx (game.decR t p.1)) n p.2 := by
  simp [runRAMHandleLoop]

variable {σ : Type} {ιD : Type} {D : OracleSpec ιD} (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
  (wImpl : QueryImpl (unifSpec + G) (StateT σ (OracleComp (unifSpec + W))))
  (Inv : RAMSnapshot r → σ → Prop)

/-- **Loop simulation, fuel-indexed invariant.** `InvN n` relates the snapshot and the state when
at most `n` game queries remain. Each handle phase consumes one unit (`InvN (n+1)` to `InvN n`), so
resource bounds that grow with the number of phases run so far (e.g. the persistent heap pointer)
can be carried in the invariant. On exit some `InvN m` with `m ≤ n` holds. -/
theorem runRAMHandleLoop_coupN (InvN : Nat → RAMSnapshot r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ n t snap s, InvN (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G.Range t × σ) =>
          game.decR t p.1 = q.1 ∧ InvN n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) w M handleP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G) aOut) :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : σ),
      IsQueryBoundP oa (fun q => q.isRight = true) n → InvN n snap s →
      Coup (fun (p : aOut × RAMSnapshot r) (q : aOut × σ) => p.1 = q.1 ∧ ∃ m ≤ n, InvN m p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut oa n snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s _ hInv
    simp only [runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]
    exact Coup.pure ⟨rfl, n, le_rfl, hInv⟩
  | query_bind q mx ih =>
    intro n snap s hb hInv
    rcases q with u | t
    · rw [runRAMHandleLoop_inl]
      rw [isQueryBoundP_query_bind_iff] at hb
      simp [simulateQ_query, StateT.run_bind, hwu]
      exact (Coup.refl _).bind fun a b hab => by
        subst hab; exact ih a n snap s (by simpa using hb.2 a) hInv
    · rw [isQueryBoundP_query_bind_iff] at hb
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
      rw [runRAMHandleLoop_inr]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      refine (hstep n t snap s hInv).bind fun p q hpq => ?_
      rw [hpq.1]
      exact (ih q.1 n p.2 q.2 (by simpa using hb.2 q.1) hpq.2).mono
        fun a b ⟨h1, m, hm, h2⟩ => ⟨h1, m, by omega, h2⟩

end Loop

section Kernel

variable {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {In aIn aOut Out σ : Type}
  (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (ws : TransducerWireSpec G W T In aIn aOut Out)
  {ιD : Type} {D : OracleSpec ιD} (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
  (initW : OracleComp (unifSpec + W) (aIn × σ))
  (wImpl : QueryImpl (unifSpec + G) (StateT σ (OracleComp (unifSpec + W))))
  (finW : σ → aOut → OracleComp (unifSpec + W) Out)
  (Inv : RAMSnapshot R.r → σ → Prop)

/-- Wire-level reduction semantics: `initW`, then `A` once under `wImpl`, then `finW`. -/
@[expose] def wireRed (A : aIn → OracleComp (unifSpec + G) aOut) : OracleComp (unifSpec + W) Out := do
  let p ← initW
  let q ← (simulateQ wImpl (A p.1)).run p.2
  finW q.2 q.1

/-- **Abstract kernel simulation, fuel-indexed invariant.** As `evalKernel_guard_eq`, with an
invariant `InvN n` indexed by the remaining game-query fuel: init establishes `InvN qFuel`, each
handle phase goes from `InvN (n+1)` to `InvN n`, and finish starts from any `InvN n` with
`n ≤ qFuel`. -/
theorem evalKernel_guard_eqN (InvN : Nat → RAMSnapshot R.r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (x : In) (qFuel : Nat)
    (hinit : Coup (fun (p : List Bool × RAMSnapshot R.r) (q : aIn × σ) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2)
      (simulateQ gd (evalRAMPhase (spec := W) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
        (ws.cIn.encode x)))
      (simulateQ gd initW))
    (hstep : ∀ n t snap s, n < qFuel → InvN (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot R.r) (q : G.Range t × σ) =>
          ws.game.decR t p.1 = q.1 ∧ InvN n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) wd M R.handleP R.tStep snap (ws.game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s →
      Coup (fun (p : List Bool × RAMSnapshot R.r) (o : Out) => ws.cOut.decodeOut p.1 = o)
        (simulateQ gd (evalRAMPhase (spec := W) wd M R.finishP R.tFin snap (ws.cAOut.encode b)))
        (simulateQ gd (finW s b)))
    (A : aIn → OracleComp (unifSpec + G) aOut)
    (hQ : ∀ a, IsQueryBoundP (A a) (fun q => q.isRight = true) qFuel)
    (hTK : R.tStepK = [] := by rfl) :
    simulateQ gd (R.evalKernel wd M ws A x qFuel) = simulateQ gd (wireRed initW wImpl finW A) := by
  apply Coup.eq
  simp only [OracleRAMTransducer.evalKernel, wireRed, simulateQ_bind, simulateQ_pure,
    stepFuel_nil_of hTK]
  refine hinit.bind fun p q hpq => ?_
  rw [hpq.1]
  refine (runRAMHandleLoop_coupN wd M R.handleP (fun _ => R.tStep) ws.game ws.cAOut gd wImpl
    (fun n snap s => n ≤ qFuel ∧ InvN n snap s) hwu
    (fun n t snap s h => (hstep n t snap s (by omega) h.2).mono fun a b hab =>
      ⟨hab.1, by omega, hab.2⟩)
    (A q.1) qFuel p.2 q.2 (hQ q.1) ⟨le_rfl, hpq.2⟩).bind fun p' q' hpq' => ?_
  rw [hpq'.1]
  rw [← bind_pure (simulateQ gd (finW q'.2 q'.1))]
  obtain ⟨m, -, hm, hI⟩ := hpq'.2
  exact (hfin m p'.2 q'.2 q'.1 hm hI).bind fun p'' o h'' => Coup.pure h''

end Kernel

section Reduction

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec S G}

/-- Wire-level handler: `handlerImpl` with `wireEval` in place of `Comp.eval`. -/
@[expose] def wireHandlerImpl {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ)) :
    QueryImpl (unifSpec + G) (StateT σ.denote (OracleComp (unifSpec + wireSpec I))) where
  toFun
  | .inl u => StateT.lift (query (spec := unifSpec + wireSpec I) (.inl u) :
      OracleComp (unifSpec + wireSpec I) (unifSpec.Range u))
  | .inr t => StateT.mk fun s =>
      (fun p => (C.rdec t p.1, p.2)) <$> wireEval h (.cons s (.cons (C.qenc t) .nil))

private theorem wireHandlerImpl_inl {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ)) (u : ℕ) :
    wireHandlerImpl (I := I) (C := C) h (.inl u) =
      StateT.lift (query (spec := unifSpec + wireSpec I) (.inl u) :
        OracleComp (unifSpec + wireSpec I) (unifSpec.Range u)) := rfl

private theorem wireHandlerImpl_inr {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ)) (t : G.Domain) :
    wireHandlerImpl (I := I) (C := C) h (.inr t) =
      StateT.mk fun s =>
        (fun p => (C.rdec t p.1, p.2)) <$> wireEval h (.cons s (.cons (C.qenc t) .nil)) := rfl

private theorem handlerImpl_inl {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ)) (u : ℕ) :
    handlerImpl (I := I) (C := C) h (.inl u) = StateT.lift (I.fwdU u) := rfl

private theorem handlerImpl_inr {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ)) (t : G.Domain) :
    handlerImpl (I := I) (C := C) h (.inr t) =
      StateT.mk fun s => do
        let p ← h.eval (.cons s (.cons (C.qenc t) .nil))
        return (C.rdec t p.1, p.2) := rfl

private theorem wireBridge_inl (u : ℕ) : wireBridge I (.inl u) = I.fwdU u := rfl

theorem simulateQ_wireHandlerImpl {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ)) {α : Type}
    (oa : OracleComp (unifSpec + G) α) (s : σ.denote) :
    simulateQ (wireBridge I) ((simulateQ (wireHandlerImpl h) oa).run s) =
      (simulateQ (handlerImpl (I := I) (C := C) h) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q mx ih =>
    rcases q with u | t
    · simp [wireHandlerImpl_inl, handlerImpl_inl, StateT.run_bind, ih, wireBridge_inl]
    · simp [wireHandlerImpl_inr, handlerImpl_inr, StateT.run_bind, ih]
      rw [wireBridge_sound h]

variable {rIn aIn aOut out : Ty S}

/-- Wire-level semantics of a `CostedReduction`. -/
@[expose] def wireRedR (R : CostedReduction O I G C rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    OracleComp (unifSpec + wireSpec I) out.denote :=
  wireRed (wireEval R.init (.cons x .nil)) (wireHandlerImpl R.handle)
    (fun s b => wireEval R.finish (.cons s (.cons b .nil))) A

theorem simulateQ_wireRedR (R : CostedReduction O I G C rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    simulateQ (wireBridge I) (wireRedR R A x) = R.eval A x := by
  simp only [wireRedR, wireRed, simulateQ_bind, wireBridge_sound R.init, wireBridge_sound R.finish,
    simulateQ_wireHandlerImpl, CostedReduction.eval, CostedReduction.impl]

/-- Cancel `some <$>` on `OracleComp`. -/
theorem map_some_inj {ι' : Type} {spec' : OracleSpec ι'} {α : Type} (d : α)
    {x y : OracleComp spec' α} (h : some <$> x = some <$> y) : x = y := by
  have := congrArg (fun z => (fun o => Option.getD o d) <$> z) h
  simpa [Functor.map_map] using this

/-- **Transducer simulation, implementation form, fuel-indexed invariant** (see
`evalKernel_guard_eqN`). As `transducer_eval_eq`, but with the phase
couplings stated directly under the challenger-side implementation `chal ∘ₛ wireBridge I` (lifted
to a never-failing `OptionT` implementation). This is the form discharged from `CompOK`: under an
implementation answering inside the answer predicate, compiled blocks never fault. -/
theorem transducer_eval_eq_liftN (R : CostedReduction O I G C rIn aIn aOut out)
    (Rram : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    [BitCodec (wireSpec I).Domain] [BitCodec (Σ q : (wireSpec I).Domain, (wireSpec I).Range q)]
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    {ι' : Type} {spec' : OracleSpec ι'} (chal : QueryImpl T (OracleComp spec'))
    (InvN : Nat → RAMSnapshot Rram.r → R.σ.denote → Prop) (x : rIn.denote) (qFuel : Nat)
    (hinit : Coup (fun (p : List Bool × RAMSnapshot Rram.r) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2)
      (simulateQ (liftImpl (chal ∘ₛ wireBridge I)) (evalRAMPhase (spec := wireSpec I) wd M
        Rram.initP Rram.tInit (RAMSnapshot.empty Rram.r) (ws.cIn.encode x)))
      (simulateQ (liftImpl (chal ∘ₛ wireBridge I)) (wireEval R.init (.cons x .nil))))
    (hstep : ∀ n t snap s, n < qFuel → InvN (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot Rram.r) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ InvN n p.2 q.2)
        (simulateQ (liftImpl (chal ∘ₛ wireBridge I)) (evalRAMPhase (spec := wireSpec I) wd M
          Rram.handleP Rram.tStep snap (ws.game.encQ t)))
        (simulateQ (liftImpl (chal ∘ₛ wireBridge I)) ((wireHandlerImpl R.handle (.inr t)).run s)))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s →
      Coup (fun (p : List Bool × RAMSnapshot Rram.r) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
        (simulateQ (liftImpl (chal ∘ₛ wireBridge I)) (evalRAMPhase (spec := wireSpec I) wd M
          Rram.finishP Rram.tFin snap (ws.cAOut.encode b)))
        (simulateQ (liftImpl (chal ∘ₛ wireBridge I)) (wireEval R.finish (.cons s (.cons b .nil)))))
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (A a) (fun q => q.isRight = true) qFuel)
    (hTK : Rram.tStepK = [] := by rfl) :
    simulateQ chal (Rram.eval wd M ws A x qFuel) = simulateQ chal (R.eval A x) := by
  have hK := evalKernel_guard_eqN Rram wd M ws (liftImpl (chal ∘ₛ wireBridge I))
    (wireEval R.init (.cons x .nil)) (wireHandlerImpl R.handle)
    (fun s b => wireEval R.finish (.cons s (.cons b .nil))) InvN
    (fun u => rfl) x qFuel hinit hstep hfin A hQ hTK
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK
  have h3 := optionT_lift_inj ws.cOut.defaultVal hK
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose] at h3
  rw [OracleRAMTransducer.eval, hbr, h3, ← simulateQ_wireRedR R A x]
  rfl

end Reduction

end Computational.Proofs.WordRAM.Compile.Simulation
