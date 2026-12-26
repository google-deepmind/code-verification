/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Transducer  -- proof-setup: allow-public-import

/-!
# Two-stage transducer simulation

Untrusted. The two-stage analogue of `Simulation` / `Transducer`: a `TwoStageRAMTransducer` whose
six phases couple with the six `Comp`s of a `TwoStageCostedReduction` computes `eval1` / `eval2`.

* `wireRunFuel`, `wireRun1`, `wireEval1`, `wireEval2`: the wire-level semantics (`wireEval` in place
  of `Comp.eval`), mapped onto `runFuel` / `run1` / `eval1` / `eval2` by `wireBridge I`.
* `runRAMHandleLoop_coup_fuel`: the RAM handle loop couples with `wireRunFuel` at the same fuel
  (no query bound: both stop out of fuel with the same default).
* `runRAMStage1Loop_coup`: the RAM stage-1 loop couples with `wireRun1` followed by `chDone`.
* `eval1Kernel_coup` / `eval2Kernel_coup`: kernel couplings; `MidRel` relates the two `Mid`s.
* `twoStage_eval_eq`: for any continuation `Φ` of stage 1 that runs stage 2 through a supplied
  function, the RAM and DSL two-stage runs agree after any challengers `chal₁`, `chal₂`.
* `twoStage_eval_eq_phases`: the same from `PhaseOK` obligations for the six phases.

The fuel convention is the DSL default `dflt := ws.cAOut.defaultVal`, so no query bound is needed.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.TwoStage

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot evalRAMPhase GameWireCodec WireCodec
  runRAMHandleLoop runRAMStage1Loop RAMTransducerMid TwoStageRAMTransducer TwoStageWireSpec)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec TwoStageCostedReduction Mid runFuel)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup Coup.pure Coup.refl Coup.bind Coup.eq
  liftImpl simulateQ_liftImpl optionT_lift_inj stepFuel_nil_of)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open OracleComp OracleSpec

/-! ## 1. Wire-level two-stage semantics -/

section Wire

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec S G}

/-- Wire-level `runFuel`. -/
@[expose] def wireRunFuel {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ)) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) :
    ℕ → σ.denote → OracleComp (unifSpec + wireSpec I) (α × σ.denote) :=
  OracleComp.construct
    (C := fun _ => ℕ → σ.denote → OracleComp (unifSpec + wireSpec I) (α × σ.denote))
    (fun a _ s => pure (a, s))
    (fun q _ r f s => match q with
      | .inl n => do
          let u ← (query (spec := unifSpec + wireSpec I) (.inl n) :
            OracleComp (unifSpec + wireSpec I) (unifSpec.Range n))
          r u f s
      | .inr t => match f with
        | 0 => pure (dflt, s)
        | f + 1 => do
          let p ← wireEval h (.cons s (.cons (C.qenc t) .nil))
          r (C.rdec t p.1) f p.2)
    oa

section RunFuel

variable {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ)) {α : Type} (dflt : α)

theorem wireRunFuel_pure (a : α) (n : ℕ) (s : σ.denote) :
    wireRunFuel h dflt (pure a) n s = pure (a, s) := by
  simp [wireRunFuel]

theorem wireRunFuel_inl (u : ℕ) (mx : unifSpec.Range u → OracleComp (unifSpec + G) α)
    (n : ℕ) (s : σ.denote) :
    wireRunFuel h dflt (liftM ((unifSpec + G).query (.inl u)) >>= mx) n s =
      (query (spec := unifSpec + wireSpec I) (.inl u) :
        OracleComp (unifSpec + wireSpec I) (unifSpec.Range u)) >>= fun x =>
        wireRunFuel h dflt (mx x) n s := by
  simp [wireRunFuel]

theorem wireRunFuel_inr_zero (t : κ) (mx : G.Range t → OracleComp (unifSpec + G) α)
    (s : σ.denote) :
    wireRunFuel h dflt (liftM ((unifSpec + G).query (.inr t)) >>= mx) 0 s = pure (dflt, s) := by
  simp [wireRunFuel]

theorem wireRunFuel_inr_succ (t : κ) (mx : G.Range t → OracleComp (unifSpec + G) α)
    (n : ℕ) (s : σ.denote) :
    wireRunFuel h dflt (liftM ((unifSpec + G).query (.inr t)) >>= mx) (n + 1) s =
      ((fun p => (C.rdec t p.1, p.2)) <$> wireEval h (.cons s (.cons (C.qenc t) .nil))) >>=
        fun q => wireRunFuel h dflt (mx q.1) n q.2 := by
  simp [wireRunFuel]

theorem runFuel_inl (u : ℕ) (mx : unifSpec.Range u → OracleComp (unifSpec + G) α)
    (n : ℕ) (s : σ.denote) :
    runFuel (I := I) h dflt (liftM ((unifSpec + G).query (.inl u)) >>= mx) n s =
      I.fwdU u >>= fun x => runFuel (I := I) h dflt (mx x) n s := by
  simp [runFuel]

theorem runFuel_inr_succ (t : κ) (mx : G.Range t → OracleComp (unifSpec + G) α)
    (n : ℕ) (s : σ.denote) :
    runFuel (I := I) h dflt (liftM ((unifSpec + G).query (.inr t)) >>= mx) (n + 1) s =
      h.eval (.cons s (.cons (C.qenc t) .nil)) >>= fun p =>
        runFuel (I := I) h dflt (mx (C.rdec t p.1)) n p.2 := by
  simp [runFuel]

private theorem wireBridge_inl (u : ℕ) : wireBridge I (.inl u) = I.fwdU u := rfl

/-- `wireBridge I` maps `wireRunFuel` onto `runFuel`. -/
theorem simulateQ_wireRunFuel (oa : OracleComp (unifSpec + G) α) (n : ℕ) (s : σ.denote) :
    simulateQ (wireBridge I) (wireRunFuel h dflt oa n s) = runFuel (I := I) h dflt oa n s := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure a => simp [wireRunFuel, runFuel]
  | query_bind q mx ih =>
    rcases q with u | t
    · rw [wireRunFuel_inl, runFuel_inl]
      simp [ih, wireBridge_inl]
    · cases n with
      | zero => simp [wireRunFuel, runFuel]
      | succ n =>
        rw [wireRunFuel_inr_succ, runFuel_inr_succ]
        simp [ih, wireBridge_sound h]

end RunFuel

variable {rIn aIn aOut ch rIn2 out : Ty S}

/-- Wire-level `run1`. -/
@[expose] def wireRun1 (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) :
    ℕ → R.σ.denote →
      OracleComp (unifSpec + wireSpec I) (Mid G α R.π.denote R.σ.denote ch.denote) :=
  OracleComp.construct
    (C := fun _ => ℕ → R.σ.denote →
      OracleComp (unifSpec + wireSpec I) (Mid G α R.π.denote R.σ.denote ch.denote))
    (fun a _ s => pure (.done a s))
    (fun q k r f s => match q with
      | .inl n => do
          let u ← (query (spec := unifSpec + wireSpec I) (.inl n) :
            OracleComp (unifSpec + wireSpec I) (unifSpec.Range n))
          r u f s
      | .inr t => match f with
        | 0 => pure (.done dflt s)
        | f + 1 => do
          match ← wireEval R.handlePre (.cons s (.cons (C.qenc t) .nil)) with
          | .inl (v, s') => r (C.rdec t v) f s'
          | .inr (c, p, s') => pure (.paused t c p s' k))
    oa

section Run1

variable (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) {α : Type} (dflt : α)

theorem wireRun1_pure (a : α) (n : ℕ) (s : R.σ.denote) :
    wireRun1 R dflt (pure a) n s = pure (.done a s) := by
  simp [wireRun1]

theorem wireRun1_inl (u : ℕ) (mx : unifSpec.Range u → OracleComp (unifSpec + G) α)
    (n : ℕ) (s : R.σ.denote) :
    wireRun1 R dflt (liftM ((unifSpec + G).query (.inl u)) >>= mx) n s =
      (query (spec := unifSpec + wireSpec I) (.inl u) :
        OracleComp (unifSpec + wireSpec I) (unifSpec.Range u)) >>= fun x =>
        wireRun1 R dflt (mx x) n s := by
  simp [wireRun1]

theorem wireRun1_inr_zero (t : κ) (mx : G.Range t → OracleComp (unifSpec + G) α)
    (s : R.σ.denote) :
    wireRun1 R dflt (liftM ((unifSpec + G).query (.inr t)) >>= mx) 0 s =
      pure (.done dflt s) := by
  simp [wireRun1]

theorem wireRun1_inr_succ (t : κ) (mx : G.Range t → OracleComp (unifSpec + G) α)
    (n : ℕ) (s : R.σ.denote) :
    wireRun1 R dflt (liftM ((unifSpec + G).query (.inr t)) >>= mx) (n + 1) s =
      wireEval R.handlePre (.cons s (.cons (C.qenc t) .nil)) >>=
        fun (o : (C.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote)) =>
          match o with
          | .inl (v, s') => wireRun1 R dflt (mx (C.rdec t v)) n s'
          | .inr (c, p, s') => pure (.paused t c p s' mx) := by
  simp only [wireRun1, construct_query_bind]
  refine bind_congr fun o => ?_
  rcases o with ⟨v, s'⟩ | ⟨c, p, s'⟩ <;> rfl

theorem run1_inl (u : ℕ) (mx : unifSpec.Range u → OracleComp (unifSpec + G) α)
    (n : ℕ) (s : R.σ.denote) :
    R.run1 dflt (liftM ((unifSpec + G).query (.inl u)) >>= mx) n s =
      I.fwdU u >>= fun x => R.run1 dflt (mx x) n s := by
  simp [TwoStageCostedReduction.run1]

theorem run1_inr_succ (t : κ) (mx : G.Range t → OracleComp (unifSpec + G) α)
    (n : ℕ) (s : R.σ.denote) :
    R.run1 dflt (liftM ((unifSpec + G).query (.inr t)) >>= mx) (n + 1) s =
      R.handlePre.eval (.cons s (.cons (C.qenc t) .nil)) >>=
        fun (o : (C.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote)) =>
          match o with
          | .inl (v, s') => R.run1 dflt (mx (C.rdec t v)) n s'
          | .inr (c, p, s') => pure (.paused t c p s' mx) := by
  simp only [TwoStageCostedReduction.run1, construct_query_bind]
  refine bind_congr fun o => ?_
  rcases o with ⟨v, s'⟩ | ⟨c, p, s'⟩ <;> rfl

/-- `wireBridge I` maps `wireRun1` onto `run1`. -/
theorem simulateQ_wireRun1 (oa : OracleComp (unifSpec + G) α) (n : ℕ) (s : R.σ.denote) :
    simulateQ (wireBridge I) (wireRun1 R dflt oa n s) = R.run1 dflt oa n s := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure a => simp [wireRun1, TwoStageCostedReduction.run1]
  | query_bind q mx ih =>
    rcases q with u | t
    · rw [wireRun1_inl, run1_inl]
      simp [ih, wireBridge_inl]
    · cases n with
      | zero => simp [wireRun1, TwoStageCostedReduction.run1]
      | succ n =>
        rw [wireRun1_inr_succ, run1_inr_succ, simulateQ_bind, wireBridge_sound R.handlePre]
        refine bind_congr fun o => ?_
        rcases o with ⟨v, s'⟩ | ⟨c, p, s'⟩
        · exact ih _ n s'
        · simp

end Run1

/-- `chDone` after a finished stage-1 run (wire level). -/
@[expose] def wireChDone (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) :
    OracleComp (unifSpec + wireSpec I)
      (ch.denote × Mid G aOut.denote R.π.denote R.σ.denote ch.denote) :=
  match m with
  | .done b s' => do let c ← wireEval R.chDone (.cons s' (.cons b .nil)); pure (c, m)
  | .paused _ c _ _ _ => pure (c, m)

/-- Wire-level `eval1`. -/
@[expose] def wireEval1 (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    OracleComp (unifSpec + wireSpec I)
      (ch.denote × Mid G aOut.denote R.π.denote R.σ.denote ch.denote) := do
  let p ← wireEval R.init (.cons x .nil)
  let m ← wireRun1 R dflt (A p.1) fuel p.2
  wireChDone R m

theorem simulateQ_wireEval1 (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    simulateQ (wireBridge I) (wireEval1 R A x fuel dflt) = R.eval1 A x fuel dflt := by
  simp only [wireEval1, TwoStageCostedReduction.eval1, simulateQ_bind, wireBridge_sound R.init,
    simulateQ_wireRun1]
  refine bind_congr fun p => bind_congr fun m => ?_
  rcases m with ⟨b, s'⟩ | ⟨t, c, p', s', k⟩
  · simp [wireChDone, wireBridge_sound R.chDone]
  · simp [wireChDone]

/-- Wire-level `eval2`. -/
@[expose] def wireEval2 (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) : OracleComp (unifSpec + wireSpec I) out.denote := do
  let q ← match m with
    | .done b s => pure (b, s)
    | .paused t _ p s k => do
      let v ← (fun v => (C.rdec t v.1, v.2)) <$> wireEval R.resume (.cons s (.cons p (.cons y .nil)))
      wireRunFuel R.handlePost dflt (k v.1) fuel v.2
  wireEval R.finish (.cons q.2 (.cons q.1 (.cons y .nil)))

theorem simulateQ_wireEval2 (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    simulateQ (wireBridge I) (wireEval2 R m y fuel dflt) = R.eval2 m y fuel dflt := by
  rcases m with ⟨b, s⟩ | ⟨t, c, p, s, k⟩
  · simp [wireEval2, TwoStageCostedReduction.eval2, wireBridge_sound R.finish]
  · simp [wireEval2, TwoStageCostedReduction.eval2, wireBridge_sound R.finish,
      wireBridge_sound R.resume, simulateQ_wireRunFuel]

end Wire

/-! ## 2. Loop couplings -/

section Loops

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {r : Nat} (w : Nat) (M : RAMMacros) (game : GameWireCodec G)
  {ιD : Type} {D : OracleSpec ιD} (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp D)))

theorem runRAMHandleLoop_pure' (hP : RAMProgram r) (tStep : κ → Nat) {α : Type} (cA : WireCodec α)
    (b : α) (n : Nat) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := wireSpec I) w M hP tStep game cA (pure b) n snap = pure (b, snap) := by
  simp [runRAMHandleLoop]

theorem runRAMHandleLoop_inl' (hP : RAMProgram r) (tStep : κ → Nat) {α : Type} (cA : WireCodec α)
    (u : ℕ) (mx : unifSpec.Range u → OracleComp (unifSpec + G) α) (n : Nat) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := wireSpec I) w M hP tStep game cA
        (liftM ((unifSpec + G).query (.inl u)) >>= mx) n snap =
      (query (spec := unifSpec + wireSpec I) (.inl u) :
        OracleComp (unifSpec + wireSpec I) (unifSpec.Range u)) >>= fun x =>
        runRAMHandleLoop (W_chal := wireSpec I) w M hP tStep game cA (mx x) n snap := by
  simp [runRAMHandleLoop]

theorem runRAMHandleLoop_inr_zero (hP : RAMProgram r) (tStep : κ → Nat) {α : Type} (cA : WireCodec α)
    (t : κ) (mx : G.Range t → OracleComp (unifSpec + G) α) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := wireSpec I) w M hP tStep game cA
      (liftM ((unifSpec + G).query (.inr t)) >>= mx) 0 snap = pure (cA.defaultVal, snap) := by
  simp [runRAMHandleLoop]

theorem runRAMHandleLoop_inr_succ (hP : RAMProgram r) (tStep : κ → Nat) {α : Type} (cA : WireCodec α)
    (t : κ) (mx : G.Range t → OracleComp (unifSpec + G) α) (n : Nat) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := wireSpec I) w M hP tStep game cA
        (liftM ((unifSpec + G).query (.inr t)) >>= mx) (n + 1) snap =
      evalRAMPhase (spec := wireSpec I) w M hP (tStep t) snap (game.encQ t) >>= fun p =>
        runRAMHandleLoop (W_chal := wireSpec I) w M hP tStep game cA (mx (game.decR t p.1)) n p.2 := by
  simp [runRAMHandleLoop]

section Stage1

variable (hPre cdP : RAMProgram r) (tPre : κ → Nat) (tCD : Nat) {Ch α : Type} (cCh : WireCodec Ch)
  (cA : WireCodec α)

theorem runRAMStage1Loop_pure (b : α) (n : Nat) (snap : RAMSnapshot r) :
    runRAMStage1Loop (W_chal₁ := wireSpec I) w M hPre tPre cdP tCD game cCh cA (pure b) n snap =
      evalRAMPhase (spec := wireSpec I) w M cdP tCD snap (cA.encode b) >>= fun p =>
        pure (cCh.decodeOut p.1, .done b p.2) := by
  simp [runRAMStage1Loop]

theorem runRAMStage1Loop_inl (u : ℕ) (mx : unifSpec.Range u → OracleComp (unifSpec + G) α)
    (n : Nat) (snap : RAMSnapshot r) :
    runRAMStage1Loop (W_chal₁ := wireSpec I) w M hPre tPre cdP tCD game cCh cA
        (liftM ((unifSpec + G).query (.inl u)) >>= mx) n snap =
      (query (spec := unifSpec + wireSpec I) (.inl u) :
        OracleComp (unifSpec + wireSpec I) (unifSpec.Range u)) >>= fun x =>
        runRAMStage1Loop (W_chal₁ := wireSpec I) w M hPre tPre cdP tCD game cCh cA (mx x) n snap := by
  simp [runRAMStage1Loop]

theorem runRAMStage1Loop_inr_zero (t : κ) (mx : G.Range t → OracleComp (unifSpec + G) α)
    (snap : RAMSnapshot r) :
    runRAMStage1Loop (W_chal₁ := wireSpec I) w M hPre tPre cdP tCD game cCh cA
        (liftM ((unifSpec + G).query (.inr t)) >>= mx) 0 snap =
      evalRAMPhase (spec := wireSpec I) w M cdP tCD snap (cA.encode cA.defaultVal) >>= fun p =>
        pure (cCh.decodeOut p.1, .done cA.defaultVal p.2) := by
  simp [runRAMStage1Loop]

theorem runRAMStage1Loop_inr_succ (t : κ) (mx : G.Range t → OracleComp (unifSpec + G) α)
    (n : Nat) (snap : RAMSnapshot r) :
    runRAMStage1Loop (W_chal₁ := wireSpec I) w M hPre tPre cdP tCD game cCh cA
        (liftM ((unifSpec + G).query (.inr t)) >>= mx) (n + 1) snap =
      evalRAMPhase (spec := wireSpec I) w M hPre (tPre t) snap (game.encQ t) >>= fun p =>
        match p.1 with
        | true :: chBits => pure (cCh.decodeOut chBits, .paused t p.2 mx)
        | false :: respBits =>
            runRAMStage1Loop (W_chal₁ := wireSpec I) w M hPre tPre cdP tCD game cCh cA
              (mx (game.decR t respBits)) n p.2
        | [] =>
            runRAMStage1Loop (W_chal₁ := wireSpec I) w M hPre tPre cdP tCD game cCh cA
              (mx (game.decR t [])) n p.2 := by
  simp only [runRAMStage1Loop, construct_query_bind]
  refine bind_congr fun p => ?_
  rcases p with ⟨bs, sn⟩
  rcases bs with _ | ⟨_ | _, bs⟩ <;> rfl

end Stage1

/-- Relation of a RAM handle-pre output `p` to the DSL `handlePre` result: an answer
(`false :: resp`, decoding to the same `G`-answer, `Inv1` kept) or a pause (`true :: chBits`,
decoding to the target value, `InvP` holding of the kept value and state). -/
@[expose] def PreRel (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (t : κ)
    (game : GameWireCodec G) (cCh : WireCodec ch.denote)
    (Inv1 : RAMSnapshot r → R.σ.denote → Prop) (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop)
    (p : List Bool × RAMSnapshot r)
    (o : (C.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote)) : Prop :=
  match o with
  | .inl (v, s') => ∃ resp, p.1 = false :: resp ∧ game.decR t resp = C.rdec t v ∧ Inv1 p.2 s'
  | .inr (c, pv, s') => ∃ chBits, p.1 = true :: chBits ∧ cCh.decodeOut chBits = c ∧ InvP p.2 pv s'

/-- Relation of the RAM and DSL stage-1 suspensions: same output and `Inv2` on the (post-`chDone`
RAM / pre-`chDone` DSL) state, or the same paused query and continuation with `InvP`. -/
@[expose] def MidRel (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (Inv2 : RAMSnapshot r → R.σ.denote → Prop) (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop) :
    RAMTransducerMid G aOut.denote r → Mid G aOut.denote R.π.denote R.σ.denote ch.denote → Prop
  | .done b snap, .done b' s => b = b' ∧ Inv2 snap s
  | .paused t snap k, .paused t' _ pv s k' => t = t' ∧ HEq k k' ∧ InvP snap pv s
  | _, _ => False

/-- Relation of the stage-1 results: equal target value and `MidRel`. -/
@[expose] def Stage1Rel (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (Inv2 : RAMSnapshot r → R.σ.denote → Prop) (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop)
    (p : ch.denote × RAMTransducerMid G aOut.denote r)
    (q : ch.denote × Mid G aOut.denote R.π.denote R.σ.denote ch.denote) : Prop :=
  p.1 = q.1 ∧ MidRel R Inv2 InvP p.2 q.2

end Loops

/-- `OptionT.lift` is injective. -/
theorem optionT_lift_inj' {ι' : Type} {spec' : OracleSpec ι'} {α : Type} {x y : OracleComp spec' α}
    (h : (OptionT.lift x : OptionT (OracleComp spec') α) = OptionT.lift y) : x = y := by
  have h' := congrArg OptionT.run h
  simp only [OptionT.run_lift] at h'
  refine (map_inj_right (f := some) (fun h => Option.some.inj h)).mp ?_
  simpa [map_eq_bind_pure_comp] using h'

/-- `OptionT.lift` commutes with `bind`. -/
theorem optionT_lift_bind {ι' : Type} {spec' : OracleSpec ι'} {α β : Type} (x : OracleComp spec' α)
    (f : α → OracleComp spec' β) :
    (OptionT.lift (x >>= f) : OptionT (OracleComp spec') β) =
      OptionT.lift x >>= fun a => OptionT.lift (f a) := by
  apply OptionT.ext
  simp [OptionT.run_bind, OptionT.run_lift, Option.elimM]

/-- The compiled two-stage transducer from its six phase programs and fuels. -/
@[expose] def mkTwoStage (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : Nat) : TwoStageRAMTransducer :=
  ⟨numRegs, initP, handlePreP, chDoneP, resumeP, handlePostP, finishP, tInit, tPre, tCD, tRes, tPost,
    tFin, [], []⟩

end Computational.Proofs.WordRAM.Compile.TwoStage
