/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompIter  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# Packaged 1-stage simulation theorem (`compile_sim`)

Untrusted. Packages the 1-stage `CostedReduction` compiler (`CompileRed.compileRed` /
`compileRedB` / `compileRed35`) into `compile_sim` with guarded (`OptionT`), stateless, stateful,
query-conditioned (`RF-4`), time, fuel-bit, and `ramDesc` bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileSim

open _root_.MainSecurity (BitCodec RAMProgram RAMMacros RAMCfg RAMSnapshot Fits wordsFor writeWords
  ramLoad evalRAMPhase GameWireCodec WireCodec OracleRAMTransducer TransducerWireSpec
  runRAMHandleLoop natFieldBits ramProgramBits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction iterM findML anyML
  mapML consumeFirstML foldML bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots FrameDiscipline wireSpec
  wireCoins wireEval wireBridge AnsPred ansGuard gsupp compSize)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn simulateQ_of_compOK_eq)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl runRAMHandleLoop_pure
  runRAMHandleLoop_inl runRAMHandleLoop_inr wireRed wireHandlerImpl wireRedR simulateQ_wireRedR
  map_some_inj)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup phase3_coup mkTransducer)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA answersIn_implA unguard_compose
  map_inj_of_leftInv transducer_eval_eq_stateful_of_kernel)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG)
open Computational.Proofs.WordRAM.Compile.Prims (execs straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC ExtOKC CompXB compLen compReq
  GenOKC compileComp)
open Computational.Proofs.WordRAM.Compile.CompIter (iterM_succ')
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.DescBits (natToBits_length_le_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.Phase (regOut regLen regC SerPre SerPost SerHaltPre
  SerHaltPost serPreCode serPostCode serPreCode_safe serPreCode_exec serPostCode_safe
  serPostCode_exec unpackWords_writeWords wordsFor_mul blockSpec_choose stStoreCode pairLoadCode
  finLoadCode WidthOK LayoutOK InOK DesOK SerOK Hmax InvN)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg compilePhase phaseFuel
  DesSerOK phaseOK_of_genOKC RedCode compileRed compileRed_tInit compileRed_tStep compileRed_tFin
  kernel_eq_phasesR RedHolesR compileRed_eval_eqR compileRed_eval_eqR_stateful
  ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC finishPC
  blockAt_cons_right blockAt_whole desSerOK_init desSerOK_handle_gen desSerOK_finish_gen codecRC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ramDescH)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp compOpW redOpW
  compilePhase_caps_op base_desc_add_le_ramDescH)
open OracleComp OracleSpec

/-! ## 1. Guarded (`OptionT`) simulation -/

section Guarded

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `gd` answers every non-failing wire query `⟨g, x⟩` inside `A g x` (the `OptionT` analogue of
`Guard.AnswersIn`, matching target-level `guardChal` implementations). -/
@[expose] def AnswersInOpt {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec'))) (A : AnsPred I) : Prop :=
  ∀ (g : I.Tag) (x : (I.dom g).denote),
    ∀ y : (I.cod g).denote, some y ∈ support (gd (.inr ⟨g, x⟩)).run → A g x y

/-- Lifting a stateless implementation with `AnswersIn` gives `AnswersInOpt`. -/
theorem answersInOpt_liftImpl {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')) (A : AnsPred I)
    (hA : AnswersIn impl A) : AnswersInOpt (liftImpl impl) A := by
  intro g x y hy; simp [liftImpl, OptionT.run_lift] at hy
  obtain ⟨y', hy', hyy'⟩ := hy; cases hyy'; exact hA g x y hy'

/-- Criterion for `AnswersInOpt (gchal ∘ₛ wireBridge I) A` directly on target answers of `gchal`. -/
theorem answersInOpt_comp_wireBridge {ι' : Type} {spec' : OracleSpec ι'}
    (gchal : QueryImpl T (OptionT (OracleComp spec'))) (A : AnsPred I)
    (h : ∀ (g : I.Tag) (x : (I.dom g).denote) (u : T (I.enc g x)),
      some u ∈ support (gchal (I.enc g x)).run → A g x (I.dec g x u)) :
    AnswersInOpt (gchal ∘ₛ wireBridge I) A := by
  intro g x y hy
  change some y ∈ support
    (simulateQ gchal (I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _))).run at hy
  rw [simulateQ_map, OptionT.run_map, support_map, simulateQ_spec_query] at hy
  obtain ⟨_ | u, ho, hoy⟩ := hy
  · simp at hoy
  · simp only [Option.map_some, Option.some.injEq] at hoy; subst hoy; exact h g x u ho

open Classical in
/-- **The answer guard is absorbed** into any `OptionT` implementation answering inside `A`. -/
theorem simulateQ_ansGuard_opt {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec'))) (A : AnsPred I)
    (hA : AnswersInOpt gd A) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    Option.join <$> (simulateQ gd (simulateQ (ansGuard I A) oa).run).run =
      (simulateQ gd oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [Option.join]
  | query_bind t mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
    rcases t with u | ⟨g, x⟩ <;> simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
    · exact bind_congr fun | none => by simp [Option.join] | some y => by simpa using ih y
    · exact bind_congr_of_forall_mem_support _ fun
        | none, _ => by simp [Option.join]
        | some y, ho => by simp [hA g x y ho, ih]

/-- **Transport to `OptionT` implementations.** An equality after the restricted implementation
`implA I A` holds under every `OptionT` implementation answering inside `A`. -/
theorem opt_eq_of_implA (A : AnsPred I) {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec')))
    (hA : AnswersInOpt gd A) {α : Type} {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : simulateQ (implA I A) X = simulateQ (implA I A) Y) :
    simulateQ gd X = simulateQ gd Y := by
  have h1 : simulateQ (ansGuard I A) X = simulateQ (ansGuard I A) Y := by
    rw [← unguard_compose A, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, h]
  have h2 := congrArg (fun z => Option.join <$> (simulateQ gd z.run).run) h1
  simp only [simulateQ_ansGuard_opt gd A hA] at h2
  exact OptionT.ext h2

section Reduction

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Transducer simulation under an `OptionT` guard, from the wire kernel.** -/
theorem transducer_eval_eq_opt_of_kernel (R : CostedReduction O I G Cd rIn aIn aOut out)
    (Rram : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (hbr : ws.bridge.toQueryImpl = wireBridge I) (A : AnsPred I)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (qFuel : Nat)
    (hK : simulateQ (implA I A) (Rram.evalKernel wd M ws Adv x qFuel) =
      simulateQ (implA I A) (wireRedR R Adv x))
    {ι' : Type} {spec' : OracleSpec ι'}
    (gchal : QueryImpl T (OptionT (OracleComp spec')))
    (hA : AnswersInOpt (gchal ∘ₛ wireBridge I) A) :
    simulateQ gchal (Rram.eval wd M ws Adv x qFuel) = simulateQ gchal (R.eval Adv x) := by
  have h := opt_eq_of_implA A (gchal ∘ₛ wireBridge I) hA hK
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireRedR] at h
  rw [OracleRAMTransducer.eval, hbr]
  exact h

/-- **`implA` wire-kernel equality from `RedHolesR`.** Common core for guarded (`OptionT`),
stateless, and stateful simulation (both unconditional and query-conditioned). -/
theorem compileRed_kernel_eq_implA {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesR w M enc A E EC R rc ws InvN Reach x qFuel) (hw : w ≤ 154)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel) :
    simulateQ (implA I A) ((compileRed w E EC R rc).evalKernel w M ws Adv x qFuel) =
      simulateQ (implA I A) (wireRedR R Adv x) :=
  let ⟨h1, h2, h3⟩ := h.phases (by omega)
  kernel_eq_phasesR R w M enc A _ _ _ _ _ _ ws InvN Reach x qFuel
    h.reachInit h.reachStep h1 h2 h3 Adv hQ (implA I A) (answersIn_implA A)

/-- **I/O equality of `compileRed` under an `OptionT` guard, reachability form.** -/
theorem compileRed_eval_eqR_opt {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesR w M enc A E EC R rc ws InvN Reach x qFuel) (hw : w ≤ 154)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    {ι' : Type} {spec' : OracleSpec ι'}
    (gchal : QueryImpl T (OptionT (OracleComp spec')))
    (hA : AnswersInOpt (gchal ∘ₛ wireBridge I) A) :
    simulateQ gchal ((compileRed w E EC R rc).eval w M ws Adv x qFuel) =
      simulateQ gchal (R.eval Adv x) :=
  transducer_eval_eq_opt_of_kernel R _ w M ws hbr A Adv x qFuel
    (compileRed_kernel_eq_implA R rc ws InvN Reach x qFuel h hw Adv hQ) gchal hA

end Reduction

end Guarded

/-! ## 1a. `B`-parametric (`B = 35`) transducer, `AllGameQueries`, `RedHolesR35`, and `CodecHolesR35` -/

/-- **Game-query input guard along `oa : OracleComp (unifSpec + G) α`:** along every coin/answer
branch of `oa`, every game query `.inr t` satisfies `Q_in t`. Definitionally `rfl` to
`WireFitDefs.AllGameQueriesWireFit w n C oa` at `Q_in := fun t => WireFits w n C.Q (C.qenc t)`. -/
@[expose] def AllGameQueries {κ : Type} {G : OracleSpec κ} (Q_in : G.Domain → Prop)
    {α : Type} (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t => Q_in t ∧ ∀ u, r u)
    oa

theorem allGameQueries_true {κ : Type} {G : OracleSpec κ} {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    AllGameQueries (G := G) (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih => rcases q with u | t <;> simpa [AllGameQueries] using ih

theorem AllGameQueries.mono {κ : Type} {G : OracleSpec κ} {P Q : G.Domain → Prop}
    (hPQ : ∀ t, P t → Q t) {α : Type} {oa : OracleComp (unifSpec + G) α}
    (h : AllGameQueries P oa) : AllGameQueries Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind q _ ih =>
    rcases q with u | t
    · simp only [AllGameQueries, construct_query_bind] at h ⊢
      exact fun v => ih v (h v)
    · simp only [AllGameQueries, construct_query_bind] at h ⊢
      exact ⟨hPQ t h.1, fun v => ih v (h.2 v)⟩

section SerOKP

variable {S : Sig} {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Predicate-guarded `Phase.SerOK`:** identical to `Phase.SerOK` except restricted to values
`v : t.denote` satisfying `P v` (definitionally equal to `KindRedPhaseCodec.SerOKP`). -/
@[expose] def SerOKP (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len : Nat) (HB Hmax tS : Nat) (t : Ty S)
    (P : t.denote → Prop) (Out : List Bool → t.denote → Prop) : Prop :=
  ∃ tS' hw : Nat, tS' + hw ≤ tS ∧
    ∀ v : t.denote, P v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o len (SerPre w enc HB Hmax tS t v) (SerPost w hw Out v) tS'
        (fun c => pure (some (g c)))

theorem serOKP_of_serOK {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB Hmax tS : Nat} {t : Ty S}
    {P : t.denote → Prop} {Out : List Bool → t.denote → Prop}
    (h : SerOK (spec := spec) w M enc p o len HB Hmax tS t Out) :
    SerOKP (spec := spec) w M enc p o len HB Hmax tS t P Out := by
  obtain ⟨tS', hw, hsum, h⟩ := h
  exact ⟨tS', hw, hsum, fun v _ => h v⟩

/-- **Predicate-guarded serialize-and-halt suffix (`SerOKP` analogue of `Phase.serHalt_spec`).** -/
theorem serHalt_spec_serOKP (w : Nat) (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (p : RAMProgram numRegs) (o lS HB Hmax tS : Nat)
    (t : Ty S) (P : t.denote → Prop) (Out : List Bool → t.denote → Prop)
    (hpre : BlockAt p o serPreCode)
    (hser : SerOKP (spec := spec) w M enc p (o + 2) lS HB Hmax tS t P Out)
    (hpost : BlockAt p (o + (2 + lS)) (serPostCode w)) :
    ∃ (tSH hw' : Nat) (g : RAMCfg numRegs → RAMCfg numRegs),
      tSH + hw' ≤ tS + 5 ∧
      BlockSpec (spec := spec) w M p o (2 + lS + 3)
        (fun c => ∃ v, P v ∧ SerHaltPre w enc HB Hmax tS t v c)
        (fun c c' => ∀ v, P v → SerHaltPre w enc HB Hmax tS t v c → SerHaltPost w hw' Out v c c')
        tSH (fun c => pure (some (g c))) := by
  obtain ⟨tS', hw', hsum, hser⟩ := hser
  obtain ⟨g, hg⟩ := blockSpec_choose (spec := spec) (w := w) (M := M) (p := p) (o := o)
      (len := 2 + lS + 3) (V := { v : t.denote // P v })
      (Pre := fun vp => SerHaltPre w enc HB Hmax tS t vp.1)
      (Post := fun vp => SerHaltPost w hw' Out vp.1) (t := tS' + 5) fun ⟨v, hvP⟩ => by
    obtain ⟨gS, hS⟩ := hser v hvP
    have h1' : BlockSpec (spec := spec) w M p o 2 (SerHaltPre w enc HB Hmax tS t v)
        (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
      block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
        (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
    have h12 := det_seq h1' hS (by
      rintro c - ⟨hr, hb, hH, hF, -⟩ - -
      obtain ⟨_, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c
      exact ⟨by rw [e3, e6, e7]; exact hr, by rw [e2, e3], by rw [e3]; exact hb,
        by rw [e3]; exact hH, hF⟩)
    have h123 := det_seq h12 (straight_spec (spec := spec) w M p (serPostCode w) (o + (2 + lS)) hpost) (by
      rintro c - ⟨-, -, -, hF, hF2⟩ - ⟨-, -, ws, -, hl, -, hC, -, -, hO, -⟩
      obtain ⟨e1, e2, -⟩ := serPreCode_exec c
      have hd : (gS (execs serPreCode c)).data.regs regC -
          (gS (execs serPreCode c)).data.regs regOut = ws.length := by rw [hC, hO, e1, e2]; omega
      refine serPostCode_safe w _ (by rw [hd]; simp only [Fits] at hF ⊢; omega) Nat.lt_two_pow_self ?_
      rw [hd]; simp only [Fits] at hF2 ⊢
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : ws.length ≤ tS)) hF2)
    refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by simp [serPostCode]; omega)⟩
    rintro c _ - ⟨-, -, hH, hF, -⟩ - ⟨⟨-, -, ws, hOut, hl, hm, hC, hHp, hFp, hO, hSt⟩, rfl, -⟩
    obtain ⟨e1, e2, e3, e4, e5, _, e7⟩ := serPreCode_exec c
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := serPostCode_exec w (gS (execs serPreCode c))
    rw [show (gS (execs serPreCode c)).data.regs regC -
        (gS (execs serPreCode c)).data.regs regOut = ws.length by rw [hC, hO, e1, e2]; omega] at f1
    refine ⟨by simp only [haltOut]; rw [f1, f2, f6, hm, hO, e1, e2, unpackWords_writeWords hw]; exact hOut,
      by rw [f1, f2, hO, e1, wordsFor_mul hw]; simp only [Fits] at hF ⊢; omega,
      by rw [f3, hHp, e3], by rw [f4, hFp, e4], by rw [f5, hSt, e5],
      fun a ha => by rw [f6, hm, e2, e7]; simp only [writeWords]; split_ifs <;> [omega; rfl],
      by rw [f1, wordsFor_mul hw]; exact hl⟩
  exact ⟨tS' + 5, hw', g, by omega, block_mono hg (fun _ _ ⟨v, hvP, hSH⟩ => ⟨⟨v, hvP⟩, hSH⟩)
    (fun _ _ _ _ _ hpost' v hvP hSH => hpost' ⟨v, hvP⟩ hSH) le_rfl⟩

end SerOKP

section MultiplierB

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- **The compiled transducer of `R` at body multiplier `B`:** identical compiled instruction lists
to `CompileRed.compileRed`, with phase fuels `phaseFuel B`. -/
@[expose] def compileRedB (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) : OracleRAMTransducer :=
  mkTransducer (compilePhase w E EC rc.init R.init) (compilePhase w E EC rc.step R.handle)
    (compilePhase w E EC rc.fin R.finish) (phaseFuel B rc.init R.init)
    (phaseFuel B rc.step R.handle) (phaseFuel B rc.fin R.finish)

/-- **`B = 35` compiled transducer** (required when `EC` uses `CompMapM` / `CompConsumeFirst`). -/
abbrev compileRed35 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) : OracleRAMTransducer :=
  compileRedB 35 w E EC R rc

theorem compileRedB_tInit (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) :
    (compileRedB B w E EC R rc).tInit =
      rc.init.tPre + (B * R.init.cost + rc.init.xMax) + rc.init.tSuf + 1 := rfl

theorem compileRedB_tStep (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) :
    (compileRedB B w E EC R rc).tStep =
      rc.step.tPre + (B * R.handle.cost + rc.step.xMax) + rc.step.tSuf + 1 := rfl

theorem compileRedB_tFin (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) :
    (compileRedB B w E EC R rc).tFin =
      rc.fin.tPre + (B * R.finish.cost + rc.fin.xMax) + rc.fin.tSuf + 1 := rfl

/-- **Concrete-codec compiled transducer at body multiplier `B`.** -/
@[expose] def compileCodecB (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    OracleRAMTransducer :=
  compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)

/-- **`B = 35` concrete-codec compiled transducer.** -/
abbrev compileCodec35 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    OracleRAMTransducer :=
  compileCodecB 35 w E EC R cc FB HB dst xI xS xF

section HolesB

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Weaken/remap the postcondition relation of `DesSerOK`. -/
theorem desSerOK_mono_rel {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : Nat}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ}
    {β₁ β₂ : Type} {m₁ : t.denote → β₁} {m₂ : t.denote → β₂}
    {Rel₁ : List Bool × RAMSnapshot numRegs → β₁ → Prop}
    {Rel₂ : List Bool × RAMSnapshot numRegs → β₂ → Prop}
    (h : DesSerOK I w M enc pc p lB tB snap bs t ρ m₁ Rel₁)
    (hRel : ∀ out v, Rel₁ out (m₁ v) → Rel₂ out (m₂ v)) :
    DesSerOK I w M enc pc p lB tB snap bs t ρ m₂ Rel₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := h
  exact ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS,
    fun tm htm v c' hpc hD =>
      let ⟨h1, h2, h2w, h3⟩ := hsuf tm htm v c' hpc hD
      ⟨h1, h2, h2w, hRel _ v h3⟩⟩

/-- **`gsupp`-strengthened phase obligation (`PhaseOKG`):** identical to `Transducer.PhaseOK`
except the body uses `CompOKG` (retaining `v ∈ gsupp I Ans (wireEval cm ρ)`) and the suffix
postcondition only needs to hold for body exits with `v ∈ gsupp I Ans (wireEval cm ρ)`. -/
@[expose] def PhaseOKG (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) : Prop :=
  ∃ (c0 : RAMCfg numRegs) (lP lB lS tP tS hw : Nat) (gP gS : RAMCfg numRegs → RAMCfg numRegs)
    (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) (hb : Nat)
    (PreS : RAMCfg numRegs → Prop) (ptr len : Fin numRegs),
    ramLoad w snap bs = some c0 ∧
    BlockSpec (spec := wireSpec I) w M p 0 lP (fun c => c = c0) (fun _ _ => True) tP
      (fun c => pure (some (gP c))) ∧
    FramePre w enc ρ offs hb dst room (time ρ) (gP c0) ∧ compFitsW w enc Ans cm ρ ∧
    CompOKG w M enc Ans p lP lB cm offs dst room time ∧
    BlockSpec (spec := wireSpec I) w M p (lP + lB) lS PreS (fun _ _ => True) tS
      (fun c => pure (some (gS c))) ∧
    p[lP + lB + lS]? = some (.halt ptr len) ∧ tP + time ρ + tS + hw + 1 ≤ fuel ∧
    ∀ v c', c'.pc = lP + lB → FrameDiscipline w enc t hb dst room (time ρ) (gP c0) v c' →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      PreS c' ∧
      MainSecurity.Fits w ((gS c').data.regs ptr + MainSecurity.wordsFor w ((gS c').data.regs len)) ∧
      MainSecurity.wordsFor w ((gS c').data.regs len) ≤ hw ∧
      Rel (haltOut w ptr len (gS c'), haltSnap w ptr len (gS c')) (m v)

/-- **Phase coupling from `PhaseOKG`.** -/
theorem phaseOKG_coup (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (p : RAMProgram numRegs) (fuel : Nat) (snap : RAMSnapshot numRegs)
    (bs : List Bool) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl Ans) :
    Coup Rel (simulateQ (liftImpl impl) (evalRAMPhase (spec := wireSpec I) w M p fuel snap bs))
      (simulateQ (liftImpl impl) (m <$> wireEval cm ρ)) := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨ramLoad_pc hload, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hx := fun z (hz : some z ∈ support (F (gP c0))) =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz
    hsuf z.1 z.2 hp.1 hp.2.2.1 hp.2.2.2
  exact phase3_coup impl w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hx z hz).1) hS ptr len hhalt (by omega) (wireEval cm ρ) m
    (simulateQ_of_compOK_eq impl Ans hA cm ρ (F (gP c0)) (hEqA (gP c0)))
    (fun z hz => (hx z hz).2.1) (fun z hz => (hx z hz).2.2.1) (fun z hz => (hx z hz).2.2.2)

/-- **`gsupp`-guarded codec obligation (`DesSerOKG`) of one phase:** retains
`v ∈ gsupp I Ans (wireEval cm ρ)` from `CompOKG` when discharging `PreS`, output fit, and `Rel`. -/
@[expose] def DesSerOKG (I : Iface S T) [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (pc : PhaseCode) (p : RAMProgram numRegs) (lB tB : Nat) (snap : RAMSnapshot numRegs)
    (bs : List Bool) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop) : Prop :=
  ∃ (c0 : RAMCfg numRegs) (tP tS hw : Nat) (gP gS : RAMCfg numRegs → RAMCfg numRegs) (hb : Nat)
    (PreS : RAMCfg numRegs → Prop),
    ramLoad w snap bs = some c0 ∧ tP ≤ pc.tPre ∧ tS + hw ≤ pc.tSuf ∧
    BlockSpec (spec := wireSpec I) w M p 0 pc.pre.length (fun c => c = c0) (fun _ _ => True) tP
      (fun c => pure (some (gP c))) ∧
    FramePre w enc ρ pc.offs hb pc.dst pc.room tB (gP c0) ∧
    BlockSpec (spec := wireSpec I) w M p (pc.pre.length + lB) pc.suf.length PreS
      (fun _ _ => True) tS (fun c => pure (some (gS c))) ∧
    ∀ tm, tm ≤ tB → ∀ v c', c'.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room tm (gP c0) v c' →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      PreS c' ∧
      MainSecurity.Fits w ((gS c').data.regs pc.ptr +
        MainSecurity.wordsFor w ((gS c').data.regs pc.len)) ∧
      MainSecurity.wordsFor w ((gS c').data.regs pc.len) ≤ hw ∧
      Rel (haltOut w pc.ptr pc.len (gS c'), haltSnap w pc.ptr pc.len (gS c')) (m v)

/-- Lift an unguarded `DesSerOK` into `DesSerOKG`. -/
theorem desSerOKG_of_desSerOK {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : Nat}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOK I w M enc pc p lB tB snap bs t ρ m Rel) :
    DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := h
  exact ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS,
    fun tm htm v c' hpc hD _ => hsuf tm htm v c' hpc hD⟩

/-- **`PhaseOKG` from `GenOKC` and `DesSerOKG`**, preserving `CompOKG`'s `gsupp` guarantee. -/
theorem phaseOKG_of_genOKC {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req : Nat} {X : Env Γ → Nat} (hg : GenOKC w M enc A B g lB req X cm) (pc : PhaseCode)
    (hreq : req ≤ pc.room) (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (hX : X ρ ≤ pc.xMax) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hds : DesSerOKG I w M enc A pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB
      (B * cm.cost + pc.xMax) snap bs cm ρ m Rel)
    (hfits : compFitsW w enc A cm ρ) :
    PhaseOKG w M enc A (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      (pc.tPre + (B * cm.cost + pc.xMax) + pc.tSuf + 1) snap bs cm ρ m Rel := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  have hblk : BlockAt (phaseProg pc (g pc.offs pc.dst pc.pre.length)) pc.pre.length
      (g pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  have hok := ok _ pc.offs pc.dst pc.room pc.pre.length hreq hblk
  have ht : time ρ ≤ B * cm.cost + pc.xMax := by have := htb ρ; omega
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  refine ⟨c0, pc.pre.length, lB, pc.suf.length, tP, tS, hw, gP, gS, pc.offs, pc.dst, pc.room, time,
    hb, PreS, pc.ptr, pc.len, hload, hP,
    Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hpre ht, hfits, hok, hS,
    ?_, by omega, fun v c' hpc hD hv => hsuf (time ρ) ht v c' hpc hD hv⟩
  simp only [phaseProg, List.append_assoc]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
    by omega]

/-- **`gsupp`-guarded handle codec obligation (`desSerOK_handle_gsupp`):** accepts `SerOKP`
guarded by any `P_out` covering `gsupp I A (wireEval cm (.cons s (.cons q .nil)))`, avoiding
`qFuel`-quadratic `SerOK` on `Rt`. -/
theorem desSerOK_handle_gsupp (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (cc : CodecCode S) (FB HB dst room Δ qFuel xMax lB tB : Nat) {σ Qt Rt : Ty S}
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Qt.denote → Prop) {β : Type} (rd : Rt.denote → β) (dec : List Bool → β)
    (P_out : Rt.denote → Prop) (Out : List Bool → Rt.denote → Prop)
    (hW : WidthOK w HB Δ qFuel cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (handlePC cc w FB dst room xMax lB Qt Rt) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    (n : Nat) (hn : n < qFuel) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ qFuel σ (n + 1) snap s)
    (bs : List Bool) (q : Qt.denote) (hin : InOK w HB bs) (hq : InD bs q)
    (hPout : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))), P_out v.1)
    (hser : SerOKP (spec := wireSpec I) w M enc
      (phaseProg (handlePC cc w FB dst room xMax lB Qt Rt) body)
      (cc.desLen Qt + 5 + lB + 7 + 2) (cc.serLen Rt) HB (Hmax HB Δ qFuel) cc.tS Rt P_out Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))) →
      Out bs' v.1 → dec bs' = rd v.1) :
    DesSerOKG I w M enc A (handlePC cc w FB dst room xMax lB Qt Rt)
      (phaseProg (handlePC cc w FB dst room xMax lB Qt Rt) body) lB tB snap bs cm
      (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        dec p.1 = rd v.1 ∧ InvN w enc HB Δ qFuel σ n p.2 v.2) := by
  set P := phaseProg (handlePC cc w FB dst room xMax lB Qt Rt) body
  have hblk : BlockAt P 0 (cc.des Qt 0 ++ stStoreCode FB ++ body ++ pairLoadCode dst ++
      serPreCode ++ cc.ser Rt (cc.desLen Qt + 5 + lB + 7 + 2) ++ serPostCode w ++
      [.halt regOut regLen]) := by
    simp only [P, phaseProg, handlePC, List.append_assoc]; exact blockAt_whole _
  have hL1 : (cc.des Qt 0).length = cc.desLen Qt := cc.des_length _ _
  have hL2 : (cc.ser Rt (cc.desLen Qt + 5 + lB + 7 + 2)).length = cc.serLen Rt := cc.ser_length _ _
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHalt_spec_serOKP (spec := wireSpec I) w hW.1 M enc P
    (cc.desLen Qt + 5 + lB + 7) (cc.serLen Rt) HB (Hmax HB Δ qFuel) cc.tS Rt P_out Out
    (by blk_get hblk [hL1, hlB, stStoreCode, pairLoadCode]) hser
    (by blk_get hblk [hL1, hL2, hlB, stStoreCode, pairLoadCode, serPreCode])
  exact desSerOK_handle_gen (I := I) w M enc cc FB HB dst room Δ qFuel xMax lB tB body hlB InD id
    (fun v => v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil)))) P_out Out
    (fun p v => dec p.1 = rd v.1 ∧ InvN w enc HB Δ qFuel σ n p.2 v.2)
    hW hL hΔ hDes n hn snap s hinv bs q hin hq hPout hSH_le hH
    (fun bs' snap' v hvG ho hi => ⟨hOut bs' v hvG ho, hi⟩)

/-- **Relational `gsupp`-guarded finish codec obligation (`desSerOK_finish_gsupp_rel`).** -/
theorem desSerOK_finish_gsupp_rel (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (cc : CodecCode S) (FB HB dst room Δ qFuel xMax lB tB : Nat) {σ Bt Ot : Ty S}
    (cm : Comp O I [σ, Bt] Ot)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Bt.denote → Prop) (RelO : List Bool → Ot.denote → Prop)
    (P_out : Ot.denote → Prop) (Out : List Bool → Ot.denote → Prop)
    (hW : WidthOK w HB Δ qFuel cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    (n : Nat) (hn : n ≤ qFuel) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ qFuel σ n snap s)
    (bs : List Bool) (b : Bt.denote) (hin : InOK w HB bs) (hb : InD bs b)
    (hPout : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))), P_out v)
    (hser : SerOKP (spec := wireSpec I) w M enc
      (phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + 3 + 2) (cc.serLen Ot) HB (Hmax HB Δ qFuel) cc.tS Ot P_out Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))) →
      Out bs' v → RelO bs' v) :
    DesSerOKG I w M enc A (finishPC cc w FB dst room xMax lB Bt Ot)
      (phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body) lB tB snap bs cm
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => RelO p.1 o) := by
  set P := phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body
  have hblk : BlockAt P 0 (cc.des Bt 0 ++ stStoreCode FB ++ body ++ finLoadCode dst ++
      serPreCode ++ cc.ser Ot (cc.desLen Bt + 5 + lB + 3 + 2) ++ serPostCode w ++
      [.halt regOut regLen]) := by
    simp only [P, phaseProg, finishPC, List.append_assoc]; exact blockAt_whole _
  have hL1 : (cc.des Bt 0).length = cc.desLen Bt := cc.des_length _ _
  have hL2 : (cc.ser Ot (cc.desLen Bt + 5 + lB + 3 + 2)).length = cc.serLen Ot := cc.ser_length _ _
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHalt_spec_serOKP (spec := wireSpec I) w hW.1 M enc P
    (cc.desLen Bt + 5 + lB + 3) (cc.serLen Ot) HB (Hmax HB Δ qFuel) cc.tS Ot P_out Out
    (by blk_get hblk [hL1, hlB, stStoreCode, finLoadCode]) hser
    (by blk_get hblk [hL1, hL2, hlB, stStoreCode, finLoadCode, serPreCode])
  exact desSerOK_finish_gen (I := I) w M enc cc FB HB dst room Δ qFuel xMax lB tB body hlB InD
    (fun v => v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil)))) P_out Out RelO
    hW hL hΔ hDes n hn snap s hinv bs b hin hb hPout hSH_le hH hOut

/-- **`gsupp`-guarded finish codec obligation (`desSerOK_finish_gsupp`):** the finish-phase
analogue of `desSerOK_handle_gsupp`; accepts `SerOKP` guarded by any `P_out` covering
`gsupp I A (wireEval cm (.cons s (.cons b .nil)))`, avoiding `qFuel`-quadratic `SerOK` on `Ot`. -/
theorem desSerOK_finish_gsupp (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (cc : CodecCode S) (FB HB dst room Δ qFuel xMax lB tB : Nat) {σ Bt Ot : Ty S}
    (cm : Comp O I [σ, Bt] Ot)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Bt.denote → Prop) (dec : List Bool → Ot.denote)
    (P_out : Ot.denote → Prop) (Out : List Bool → Ot.denote → Prop)
    (hW : WidthOK w HB Δ qFuel cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    (n : Nat) (hn : n ≤ qFuel) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ qFuel σ n snap s)
    (bs : List Bool) (b : Bt.denote) (hin : InOK w HB bs) (hb : InD bs b)
    (hPout : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))), P_out v)
    (hser : SerOKP (spec := wireSpec I) w M enc
      (phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + 3 + 2) (cc.serLen Ot) HB (Hmax HB Δ qFuel) cc.tS Ot P_out Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))) →
      Out bs' v → dec bs' = v) :
    DesSerOKG I w M enc A (finishPC cc w FB dst room xMax lB Bt Ot)
      (phaseProg (finishPC cc w FB dst room xMax lB Bt Ot) body) lB tB snap bs cm
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) :=
  desSerOK_finish_gsupp_rel w M enc A cc FB HB dst room Δ qFuel xMax lB tB cm body hlB InD
    (fun bs' v => dec bs' = v) P_out Out hW hL hΔ hDes n hn snap s hinv bs b hin hb hPout hser hOut

private theorem runRAMHandleLoop_coupN_qIn {ιG ιW : Type} {G' : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut' σ ιD : Type}
    {D : OracleSpec ιD} {r : Nat}
    (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : Nat) (game : GameWireCodec G')
    (cAOut : WireCodec aOut') (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (Q_in : G'.Domain → Prop) (InvN : Nat → RAMSnapshot r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ n t snap s, Q_in t → InvN (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧ InvN n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) w M handleP tStep snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : σ),
      IsQueryBoundP oa (fun q => q.isRight = true) n → AllGameQueries Q_in oa → InvN n snap s →
      Coup (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) => p.1 = q.1 ∧ ∃ m ≤ n, InvN m p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut oa n snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro n snap s _ _ hInv; simp only [runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]; exact Coup.pure ⟨rfl, n, le_rfl, hInv⟩
  | query_bind q mx ih =>
    intro n snap s hb hG hInv; rw [isQueryBoundP_query_bind_iff] at hb; simp only [AllGameQueries, construct_query_bind] at hG
    rcases q with u | t
    · rw [runRAMHandleLoop_inl]; simp [simulateQ_query, StateT.run_bind, hwu]
      exact (Coup.refl _).bind fun a _ hab => hab ▸ ih a n snap s (by simpa using hb.2 a) (hG a) hInv
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
      rw [runRAMHandleLoop_inr]; simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      exact (hstep n t snap s hG.1 hInv).bind fun p q hpq =>
        hpq.1.symm ▸ (ih q.1 n p.2 q.2 (by simpa using hb.2 q.1) (hG.2 q.1) hpq.2).mono fun _ _ ⟨h1, m, hm, h2⟩ => ⟨h1, m, by omega, h2⟩

private theorem evalKernel_guard_eqN_qIn {ιG ιW ιT : Type} {G' : OracleSpec ιG}
    {W : OracleSpec ιW} {T' : OracleSpec ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {In aIn' aOut' Out σ ιD : Type}
    {D : OracleSpec ιD}
    (Rram : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (ws : TransducerWireSpec G' W T' In aIn' aOut' Out)
    (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (initW : OracleComp (unifSpec + W) (aIn' × σ))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (finW : σ → aOut' → OracleComp (unifSpec + W) Out)
    (Q_in : G'.Domain → Prop) (InvN : Nat → RAMSnapshot Rram.r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (x : In) (qFuel : Nat)
    (hinit : Coup (fun (p : List Bool × RAMSnapshot Rram.r) (q : aIn' × σ) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2)
      (simulateQ gd (evalRAMPhase (spec := W) wd M Rram.initP Rram.tInit (RAMSnapshot.empty Rram.r)
        (ws.cIn.encode x)))
      (simulateQ gd initW))
    (hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot Rram.r) (q : G'.Range t × σ) =>
          ws.game.decR t p.1 = q.1 ∧ InvN n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) wd M Rram.handleP Rram.tStep snap (ws.game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s →
      Coup (fun (p : List Bool × RAMSnapshot Rram.r) (o : Out) => ws.cOut.decodeOut p.1 = o)
        (simulateQ gd (evalRAMPhase (spec := W) wd M Rram.finishP Rram.tFin snap
          (ws.cAOut.encode b)))
        (simulateQ gd (finW s b)))
    (Adv : aIn' → OracleComp (unifSpec + G') aOut')
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a)) (hTK : Rram.tStepK = [] := by rfl) :
    simulateQ gd (Rram.evalKernel wd M ws Adv x qFuel) =
      simulateQ gd (wireRed initW wImpl finW Adv) := by
  apply Coup.eq
  simp only [OracleRAMTransducer.evalKernel, wireRed, simulateQ_bind, simulateQ_pure,
    Computational.Proofs.WordRAM.Compile.Simulation.stepFuel_nil_of hTK]
  refine hinit.bind fun p q hpq => ?_
  rw [hpq.1]
  refine (runRAMHandleLoop_coupN_qIn wd M Rram.handleP Rram.tStep ws.game ws.cAOut gd wImpl Q_in
    (fun n snap s => n ≤ qFuel ∧ InvN n snap s) hwu
    (fun n t snap s ht h => (hstep n t snap s (by omega) ht h.2).mono fun a b hab =>
      ⟨hab.1, by omega, hab.2⟩)
    (Adv q.1) qFuel p.2 q.2 (hQ q.1) (hG q.1) ⟨le_rfl, hpq.2⟩).bind fun p' q' hpq' => ?_
  rw [hpq'.1]
  rw [← bind_pure (simulateQ gd (finW q'.2 q'.1))]
  obtain ⟨m, -, hm, hI⟩ := hpq'.2
  exact (hfin m p'.2 q'.2 q'.1 hm hI).bind fun p'' o h'' => Coup.pure h''

/-- **`Q_in`- and `gsupp`-guarded wire-kernel equality from reachability-form phase obligations.** -/
theorem kernel_eq_phasesR_qIn (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG w M enc A handleP tStep snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl A) :
    simulateQ impl ((mkTransducer initP handleP finishP tInit tStep tFin).evalKernel w M ws Adv x
      qFuel) = simulateQ impl (wireRedR R Adv x) := by
  have hK := evalKernel_guard_eqN_qIn (mkTransducer initP handleP finishP tInit tStep tFin) w M ws
    (liftImpl impl) (wireEval R.init (.cons x .nil)) (wireHandlerImpl R.handle)
    (fun s b => wireEval R.finish (.cons s (.cons b .nil))) Q_in
    (fun n snap s => InvN n snap s ∧ Reach n s) (fun _ => rfl) x qFuel ?_ ?_ ?_ Adv hQ hG
  · rw [Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
      Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl] at hK
    exact Computational.Proofs.WordRAM.Compile.Simulation.optionT_lift_inj ws.cOut.defaultVal hK
  · have hC := phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hinit _ hA
    have hC' := coup_restrict_map impl A hA _ _ _
      (fun q : aIn.denote × R.σ.denote => Reach qFuel q.2) (fun v hv => hRinit v hv) hC
    have hm : (fun v : aIn.denote × R.σ.denote => v) = id := rfl
    rw [hm, id_map] at hC'
    exact hC'.mono fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩
  · intro n t snap s hn ht hs
    obtain ⟨hinv, hR⟩ := hs
    have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hstep n t snap s hn ht hinv hR) impl hA
    have hC1 := coup_restrict_map impl A hA _ (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil)))
      id (fun v : Cd.R.denote × R.σ.denote => Reach n v.2)
      (fun v hv => hRstep n s hn hR t ht v hv) hC0
    rw [id_map] at hC1
    have hC2 := hC1.map (f := id) (g := fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
      (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
        ws.game.decR t p.1 = q.1 ∧ (InvN n p.2 q.2 ∧ Reach n q.2))
      fun p v h => ⟨h.1.1, h.1.2, h.2⟩
    rw [id_map, ← simulateQ_map] at hC2
    simp only [wireHandlerImpl, StateT.run_mk]
    exact hC2
  · intro n snap s b hn hs
    have := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hfin n snap s b hn hs.1 hs.2) _ hA
    rwa [id_map] at this

/-- **Per-program compile correctness (`RedGenOK1`), 1-stage analogue of `CompileSim2.RedGenOK`.**
For each of the three programs of `R`, every extra-time derivation `CompXB A E EC cm X` yields
`GenOKC` for `compileComp w E EC cm`. This is the only consequence of `ExtOKC` used by the
`B`-parametric 1-stage holes, and unlike `ExtOKC` it can be discharged per program (e.g.
tag-relativized via `CompCompileOn.concreteTagCompileComp_ok_on`). -/
structure RedGenOK1 (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop where
  init : ∀ {X}, CompXB A E EC R.init X →
    GenOKC w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) X
      R.init
  handle : ∀ {X}, CompXB A E EC R.handle X →
    GenOKC w M enc A B (compileComp w E EC R.handle) (compLen E EC R.handle)
      (compReq E EC R.handle) X R.handle
  finish : ∀ {X}, CompXB A E EC R.finish X →
    GenOKC w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) X R.finish

/-- **`B`-parametric reachability-form compiler holes (`RedHolesRB`), with game-query guard `Q_in`
and `DesSerOKG` (`gsupp`-guarded) handle codec obligation.** -/
structure RedHolesRB (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK1 B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ rc.init.xMax
  xStep : ∃ X, CompXB A E EC R.handle X ∧ ∀ n q snap s, n < qFuel → Q_in q →
    InvN (n + 1) snap s → Reach (n + 1) s → X (.cons s (.cons (Cd.qenc q) .nil)) ≤ rc.step.xMax
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b, n ≤ qFuel → InvN n snap s →
    Reach n s → X (.cons s (.cons b .nil)) ≤ rc.fin.xMax
  reqInit : compReq E EC R.init ≤ rc.init.room
  reqStep : compReq E EC R.handle ≤ rc.step.room
  reqFin : compReq E EC R.finish ≤ rc.fin.room
  dsInit : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
    (B * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
    (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
    (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
      ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2)
  dsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN (n + 1) snap s → Reach (n + 1) s →
    DesSerOKG I w M enc A rc.step (compilePhase w E EC rc.step R.handle) (compLen E EC R.handle)
      (B * R.handle.cost + rc.step.xMax) snap (ws.game.encQ q) R.handle
      (.cons s (.cons (Cd.qenc q) .nil) : Env [R.σ, Cd.Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
        ws.game.decR q p.1 = Cd.rdec q v.1 ∧ InvN n p.2 v.2)
  dsFin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
    DesSerOKG I w M enc A rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
      (B * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b) R.finish
      (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN (n + 1) snap s → Reach (n + 1) s →
    compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc q) .nil))
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
    compFitsW w enc A R.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2

/-- **`B = 35` reachability-form compiler holes, with game-query guard `Q_in`.** -/
abbrev RedHolesR35 (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat) : Prop :=
  RedHolesRB 35 w M enc A Q_in E EC R rc ws InvN Reach x qFuel

/-- **`B`-parametric concrete-codec compiler holes (`CodecHolesRB`), with game-query guard `Q_in`
and `gsupp`-guarded `SerOKP` on `serStep`.** -/
structure CodecHolesRB (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF Δ : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : Nat → R.σ.denote → Prop) (x : rIn.denote) (qFuel : Nat) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK1 B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ xI
  xStep : ∃ X, CompXB A E EC R.handle X ∧ ∀ n q snap s, n < qFuel → Q_in q →
    InvN w enc HB Δ qFuel R.σ (n + 1) snap s → Reach (n + 1) s →
    X (.cons s (.cons (Cd.qenc q) .nil)) ≤ xS
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b, n ≤ qFuel →
    InvN w enc HB Δ qFuel R.σ n snap s → Reach n s → X (.cons s (.cons b .nil)) ≤ xF
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layStep : LayoutOK FB HB dst (compReq E EC R.handle)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  width : WidthOK w HB Δ qFuel cc.tS
  ΔInit : cc.tD + (B * R.init.cost + xI) ≤ Δ
  ΔStep : cc.tD + (B * R.handle.cost + xS) ≤ Δ
  ΔFin : cc.tD + (B * R.finish.cost + xF) ≤ Δ
  desInit : ∃ InD : List Bool → rIn.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init) 1
      (cc.desLen rIn) HB cc.tD rIn InD ∧
    InD (ws.cIn.encode x) x ∧ InOK w HB (ws.cIn.encode x)
  desStep : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD ∧
    ∀ q, Q_in q → InD (ws.game.encQ q) (Cd.qenc q) ∧ InOK w HB (ws.game.encQ q)
  desFin : ∃ InD : List Bool → aOut.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.desLen aOut) HB cc.tD aOut InD ∧
    ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  serInit : ∃ Out : List Bool → aIn.denote → Prop,
    SerOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) HB
      (Hmax HB Δ qFuel) cc.tS aIn Out ∧
    ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r
  serStep : ∀ n q s, n < qFuel → Q_in q → Reach (n + 1) s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))), P_out v.1) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle)
        (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (cc.serLen Cd.R) HB
        (Hmax HB Δ qFuel) cc.tS Cd.R P_out Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))) →
        Out bs v.1 → ws.game.decR q bs = Cd.rdec q v.1
  serFin : ∀ n s b, n ≤ qFuel → Reach n s →
    ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), P_out v) ∧
      SerOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish)
        (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) HB
        (Hmax HB Δ qFuel) cc.tS out P_out Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))) →
        Out bs v → ws.cOut.decodeOut bs = v
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w enc HB Δ qFuel R.σ (n + 1) snap s →
    Reach (n + 1) s → compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc q) .nil))
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN w enc HB Δ qFuel R.σ n snap s → Reach n s →
    compFitsW w enc A R.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2

/-- **`B = 35` concrete-codec compiler holes, with game-query guard `Q_in`.** -/
abbrev CodecHolesR35 (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF Δ : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : Nat → R.σ.denote → Prop) (x : rIn.denote) (qFuel : Nat) : Prop :=
  CodecHolesRB 35 w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws Reach x qFuel

/-- `CodecHolesRB` discharges `RedHolesRB` with `InvN := Phase.InvN` for any `28 ≤ B` and
`23 * w + 30 ≤ 128 * B`. -/
theorem CodecHolesRB.toRB {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {cc : CodecCode S} {FB HB dst xI xS xF Δ : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {Reach : Nat → R.σ.denote → Prop} {x : rIn.denote} {qFuel : Nat}
    (h : CodecHolesRB B w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedHolesRB B w M enc A Q_in E EC R (codecRC w E EC R cc FB HB dst xI xS xF) ws
      (fun n snap s => InvN w enc HB Δ qFuel R.σ n snap s) Reach x qFuel := by
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit
  obtain ⟨XS, hXS, hXSb⟩ := h.xStep
  obtain ⟨XF, hXF, hXFb⟩ := h.xFin
  have lI := ((h.gen hB hw).init hXI).1
  have lS := ((h.gen hB hw).handle hXS).1
  have lF := ((h.gen hB hw).finish hXF).1
  obtain ⟨DI, hDI, hDIx, hIIx⟩ := h.desInit
  obtain ⟨DS, hDS, hDSq⟩ := h.desStep
  obtain ⟨DF, hDF, hDFb⟩ := h.desFin
  obtain ⟨OI, hOI, hOIo⟩ := h.serInit
  refine
    { extOK := h.extOK, gen := h.gen, xInit := ⟨XI, hXI, hXIb⟩, xStep := ⟨XS, hXS, hXSb⟩,
      xFin := ⟨XF, hXF, hXFb⟩, reqInit := le_refl _, reqStep := le_refl _, reqFin := le_refl _,
      dsInit := ?_, dsStep := ?_, dsFin := ?_, fitsInit := h.fitsInit, fitsStep := h.fitsStep,
      fitsFin := h.fitsFin, reachInit := h.reachInit, reachStep := h.reachStep }
  · exact desSerOK_init w M enc cc FB HB dst _ Δ qFuel xI _ _ _ (lI _ _ _) DI
      ws.cAIn.decodeOut id OI h.width h.layInit h.ΔInit hDI hOI hOIo _ x hIIx hDIx
  · intro n q snap s hn hq hs hR
    obtain ⟨P_out, OS, hPout, hOS, hOSo⟩ := h.serStep n q s hn hq hR
    exact desSerOK_handle_gsupp w M enc A cc FB HB dst _ Δ qFuel xS _ _ R.handle _ (lS _ _ _) DS
      (Cd.rdec q) (ws.game.decR q) P_out OS h.width h.layStep h.ΔStep hDS n hn snap s hs _ _
      (hDSq q hq).2 (hDSq q hq).1 hPout hOS hOSo
  · intro n snap s b hn hs hR
    obtain ⟨P_out, OF, hPout, hOF, hOFo⟩ := h.serFin n s b hn hR
    exact desSerOK_finish_gsupp w M enc A cc FB HB dst _ Δ qFuel xF _ _ R.finish _ (lF _ _ _) DF
      ws.cOut.decodeOut P_out OF h.width h.layFin h.ΔFin hDF n hn snap s hs _ b
      (hDFb b).2 (hDFb b).1 hPout hOF hOFo

/-- `CodecHolesR35` (`B = 35`) discharges `RedHolesR35` whenever `23 * w + 30 ≤ 128 * 35`
(holds for all `w ≤ 193`). -/
theorem CodecHolesRB.toR35 {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {cc : CodecCode S} {FB HB dst xI xS xF Δ : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {Reach : Nat → R.σ.denote → Prop} {x : rIn.denote} {qFuel : Nat}
    (h : CodecHolesR35 w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws Reach x qFuel)
    (hw : 23 * w + 30 ≤ 128 * 35) :
    RedHolesR35 w M enc A Q_in E EC R (codecRC w E EC R cc FB HB dst xI xS xF) ws
      (fun n snap s => InvN w enc HB Δ qFuel R.σ n snap s) Reach x qFuel :=
  h.toRB (by omega) hw

/-- **`implA` wire-kernel equality from `RedHolesRB` (`28 ≤ B`, `23 * w + 30 ≤ 128 * B`).** -/
theorem compileRedB_kernel_eq_implA {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a)) :
    simulateQ (implA I A) ((compileRedB B w E EC R rc).evalKernel w M ws Adv x qFuel) =
      simulateQ (implA I A) (wireRedR R Adv x) := by
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit
  obtain ⟨XS, hXS, hXSb⟩ := h.xStep
  obtain ⟨XF, hXF, hXFb⟩ := h.xFin
  have gI := (h.gen hB hw).init hXI
  have gS := (h.gen hB hw).handle hXS
  have gF := (h.gen hB hw).finish hXF
  refine kernel_eq_phasesR_qIn R w M enc A Q_in _ _ _ _ _ _ ws InvN Reach x qFuel
    h.reachInit h.reachStep ?_ ?_ ?_ Adv hQ hG (implA I A) (answersIn_implA A)
  · exact phaseOK_of_genOKC gI rc.init h.reqInit _ _ _ hXIb _ _ h.dsInit h.fitsInit
  · intro n q snap s hn hq hs hR
    exact phaseOKG_of_genOKC gS rc.step h.reqStep _ _ _ (hXSb n q snap s hn hq hs hR) _ _
      (h.dsStep n q snap s hn hq hs hR) (h.fitsStep n q snap s hn hq hs hR)
  · intro n snap s b hn hs hR
    exact phaseOKG_of_genOKC gF rc.fin h.reqFin _ _ _ (hXFb n snap s b hn hs hR) _ _
      (h.dsFin n snap s b hn hs hR) (h.fitsFin n snap s b hn hs hR)

/-- **Stateful challenger equality for `compileRedB`.** -/
theorem compileRedB_eval_eqR_stateful {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hA : AnswersInSInv (chal ∘ₛ wireBridge I) A Inv) (s : σ) (hs : Inv s) :
    (simulateQ chal ((compileRedB B w E EC R rc).eval w M ws Adv x qFuel)).run s =
      (simulateQ chal (R.eval Adv x)).run s :=
  transducer_eval_eq_stateful_of_kernel R _ w M ws hbr A Adv x qFuel
    (compileRedB_kernel_eq_implA R rc ws InvN Reach x qFuel h hB hw Adv hQ hG) chal Inv hA s hs

end HolesB

end MultiplierB

/-! ## 1b. Query-conditioned and `qOut`-step-bounded simulation (RF-4) -/

section QueryBounded

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

open Classical in
theorem run_simulateQ_ansGuard_inl (A : AnsPred I) {α : Type} (u : unifSpec.Domain)
    (mx : unifSpec.Range u → OracleComp (unifSpec + wireSpec I) α) :
    (simulateQ (ansGuard I A) (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx)).run =
      liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
        fun v => (simulateQ (ansGuard I A) (mx v)).run := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]

open Classical in
theorem run_simulateQ_ansGuard_inr (A : AnsPred I) {α : Type} (g : I.Tag) (x : (I.dom g).denote)
    (mx : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) → OracleComp (unifSpec + wireSpec I) α) :
    (simulateQ (ansGuard I A) (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx)).run =
      liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= fun y =>
        if A g x y then (simulateQ (ansGuard I A) (mx y)).run else pure none := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine bind_congr fun y => ?_
  by_cases hy : A g x y <;> simp [hy]

/-- Every wire query `⟨g, x⟩` along `oa` satisfies `Q g x` and fits within remaining tag-weight
budget `rem` (`wt g ≤ rem`, stepping `rem` to `rem - wt g`; coins leave `rem` unchanged). -/
@[expose] def WireQueriesWithin (I : Iface S T) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → Nat) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) : Nat → Prop :=
  OracleComp.construct
    (C := fun _ => Nat → Prop)
    (fun _ _ => True)
    (fun q _ r rem => match q with
      | .inl _ => ∀ u, r u rem
      | .inr ⟨g, x⟩ => wt g ≤ rem ∧ Q g x ∧ ∀ y, r y (rem - wt g))
    oa

theorem WireQueriesWithin.mono {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → Nat}
    {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α} {m n : Nat}
    (h : WireQueriesWithin I Q wt oa m) (hle : m ≤ n) :
    WireQueriesWithin I Q wt oa n := by
  induction oa using OracleComp.inductionOn generalizing m n with
  | pure a => simp [WireQueriesWithin]
  | query_bind t mx ih =>
    simp only [WireQueriesWithin, construct_query_bind] at h ⊢
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v (h v) hle
    · exact ⟨by omega, h.2.1, fun y => ih y (h.2.2 y) (by omega)⟩

theorem WireQueriesWithin.bind {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → Nat}
    {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {ob : α → OracleComp (unifSpec + wireSpec I) β} {n₁ n₂ : Nat}
    (ha : WireQueriesWithin I Q wt oa n₁)
    (hb : ∀ a ∈ support oa, WireQueriesWithin I Q wt (ob a) n₂) :
    WireQueriesWithin I Q wt (oa >>= ob) (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ with
  | pure a =>
    simp only [pure_bind]
    exact (hb a (by simp)).mono (by omega)
  | query_bind t mx ih =>
    simp only [WireQueriesWithin, construct_query_bind] at ha
    rw [bind_assoc]
    simp only [WireQueriesWithin, construct_query_bind]
    rcases t with u | ⟨g, x⟩
    · intro v
      exact ih v (ha v) fun a ha' => hb a (by rw [mem_support_bind_iff]; exact ⟨v, by simp, ha'⟩)
    · refine ⟨by omega, ha.2.1, fun y => ?_⟩
      have heq : n₁ + n₂ - wt g = n₁ - wt g + n₂ := by have := ha.1; omega
      rw [heq]
      exact ih y (ha.2.2 y) fun a ha' =>
        hb a (by rw [mem_support_bind_iff]; exact ⟨y, by simp, ha'⟩)

/-- Every wire query issued along `oa` before `ansGuard I A` faults satisfies `Q g x` and stays
within remaining weighted budget `rem`. -/
@[expose] def GuardedQueriesWithin (I : Iface S T) (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (rem : Nat)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) : Prop :=
  WireQueriesWithin I Q wt (simulateQ (ansGuard I A) oa).run rem

theorem GuardedQueriesWithin.pure {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {wt : I.Tag → Nat} (rem : Nat) {α : Type} (a : α) :
    GuardedQueriesWithin I A Q wt rem (pure a) := by
  simp [GuardedQueriesWithin, WireQueriesWithin]

theorem GuardedQueriesWithin.mono {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {wt : I.Tag → Nat} {m n : Nat} {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    (h : GuardedQueriesWithin I A Q wt m oa) (hle : m ≤ n) :
    GuardedQueriesWithin I A Q wt n oa :=
  WireQueriesWithin.mono h hle

theorem GuardedQueriesWithin.bind {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {wt : I.Tag → Nat} {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {ob : α → OracleComp (unifSpec + wireSpec I) β} {n₁ n₂ : Nat}
    (ha : GuardedQueriesWithin I A Q wt n₁ oa)
    (hb : ∀ a ∈ gsupp I A oa, GuardedQueriesWithin I A Q wt n₂ (ob a)) :
    GuardedQueriesWithin I A Q wt (n₁ + n₂) (oa >>= ob) := by
  unfold GuardedQueriesWithin at ha ⊢
  rw [simulateQ_bind, OptionT.run_bind]
  refine WireQueriesWithin.bind ha fun o ho => ?_
  rcases o with _ | a
  · simp [WireQueriesWithin]
  · simpa [Option.elimM, GuardedQueriesWithin] using hb a ho

theorem GuardedQueriesWithin.map {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {wt : I.Tag → Nat} {rem : Nat} {α β : Type} (f : α → β)
    {oa : OracleComp (unifSpec + wireSpec I) α} (ha : GuardedQueriesWithin I A Q wt rem oa) :
    GuardedQueriesWithin I A Q wt rem (f <$> oa) := by
  rw [map_eq_bind_pure_comp, ← Nat.add_zero rem]
  exact GuardedQueriesWithin.bind (ob := Pure.pure ∘ f) ha fun a _ =>
    GuardedQueriesWithin.pure 0 (f a)

/-- Query-conditioned `OptionT` answer fit (`Q g x ⇒` non-failing answers lie in `A g x`). -/
@[expose] def AnswersInOptQ {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec')))
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (A : AnsPred I) : Prop :=
  ∀ (g : I.Tag) (x : (I.dom g).denote), Q g x →
    ∀ y : (I.cod g).denote, some y ∈ support (gd (.inr ⟨g, x⟩)).run → A g x y

/-- Query-conditioned stateless answer fit (`Q g x ⇒` answers lie in `A g x`). -/
@[expose] def AnswersInQ {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (A : AnsPred I) : Prop :=
  ∀ (g : I.Tag) (x : (I.dom g).denote), Q g x →
    ∀ y ∈ support (impl (.inr ⟨g, x⟩)), A g x y

/-- Query-conditioned, `qOut`-step-bounded stateful answer fit (`Inv : Nat → σ → Prop` indexed by
remaining weighted query budget `rem`): coins preserve `Inv rem`, and valid queries `Q g x` with
`wt g ≤ rem` answer inside `A g x` and step to `Inv (rem - wt g)`. -/
@[expose] def AnswersInSInvQ {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec')))
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (A : AnsPred I)
    (Inv : Nat → σ → Prop) : Prop :=
  (∀ (rem : Nat) (u : unifSpec.Domain) (s : σ), Inv rem s →
    ∀ p ∈ support ((impl (.inl u)).run s), Inv rem p.2) ∧
  (∀ (rem : Nat) (g : I.Tag) (x : (I.dom g).denote) (s : σ),
    wt g ≤ rem → Q g x → Inv rem s →
    ∀ p ∈ support ((impl (.inr ⟨g, x⟩)).run s), A g x p.1 ∧ Inv (rem - wt g) p.2)

theorem AnswersInOpt.toQ {ι' : Type} {spec' : OracleSpec ι'}
    {gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec'))} {A : AnsPred I}
    (h : AnswersInOpt gd A) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    AnswersInOptQ gd Q A :=
  fun g x _ y hy => h g x y hy

theorem AnswersIn.toQ {ι' : Type} {spec' : OracleSpec ι'}
    {impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')} {A : AnsPred I}
    (h : AnswersIn impl A) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    AnswersInQ impl Q A :=
  fun g x _ y hy => h g x y hy

theorem AnswersInSInv.toQ {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    {impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))} {A : AnsPred I}
    {Inv : σ → Prop} (h : AnswersInSInv impl A Inv)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) :
    AnswersInSInvQ impl Q wt A (fun _ => Inv) :=
  ⟨fun _ u s hs p hp => h.1 u s hs p hp, fun _ g x s _ _ hs p hp => h.2 g x s hs p hp⟩

theorem answersInQ_comp_wireBridge {ι' : Type} {spec' : OracleSpec ι'}
    (chal : QueryImpl T (OracleComp spec'))
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (A : AnsPred I)
    (h : ∀ (g : I.Tag) (x : (I.dom g).denote), Q g x →
      ∀ u ∈ support (chal (I.enc g x)), A g x (I.dec g x u)) :
    AnswersInQ (chal ∘ₛ wireBridge I) Q A := by
  intro g x hqx y hy
  change y ∈ support (simulateQ chal (I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _)))
    at hy
  rw [simulateQ_map, support_map, simulateQ_spec_query] at hy
  obtain ⟨u, hu, rfl⟩ := hy
  exact h g x hqx u hu

theorem answersInSInvQ_comp_wireBridge {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec')))
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (A : AnsPred I)
    (Inv : Nat → σ → Prop)
    (hU : ∀ (rem : Nat) (u : unifSpec.Domain) (s : σ), Inv rem s →
      ∀ p ∈ support ((simulateQ chal (I.fwdU u)).run s), Inv rem p.2)
    (hQ : ∀ (rem : Nat) (g : I.Tag) (x : (I.dom g).denote) (s : σ),
      wt g ≤ rem → Q g x → Inv rem s →
      ∀ p ∈ support ((chal (I.enc g x)).run s), A g x (I.dec g x p.1) ∧ Inv (rem - wt g) p.2) :
    AnswersInSInvQ (chal ∘ₛ wireBridge I) Q wt A Inv := by
  refine ⟨hU, fun rem g x s hwt hqx hs p hp => ?_⟩
  change p ∈ support ((simulateQ chal
    (I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _))).run s) at hp
  rw [simulateQ_map, StateT.run_map, support_map, simulateQ_spec_query] at hp
  obtain ⟨⟨u, s'⟩, hu, rfl⟩ := hp
  exact hQ rem g x s hwt hqx hs (u, s') hu

open Classical in
/-- `ansGuard` absorption for `OptionT` implementations under `GuardedQueriesWithin`. -/
theorem simulateQ_ansGuard_opt_q {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec')))
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (A : AnsPred I)
    (hA : AnswersInOptQ gd Q A) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    {rem : Nat} (hQ : GuardedQueriesWithin I A Q wt rem oa) :
    Option.join <$> (simulateQ gd (simulateQ (ansGuard I A) oa).run).run =
      (simulateQ gd oa).run := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [Option.join]
  | query_bind t mx ih =>
    unfold GuardedQueriesWithin at hQ
    rcases t with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl] at hQ ⊢; simp only [WireQueriesWithin, construct_query_bind] at hQ
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, OptionT.run_bind, Option.elimM, map_bind]
      exact bind_congr fun | none => by simp [Option.join] | some v => by simpa using ih v (hQ v)
    · rw [run_simulateQ_ansGuard_inr] at hQ ⊢; simp only [WireQueriesWithin, construct_query_bind] at hQ
      obtain ⟨_, hqx, hcont⟩ := hQ
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, OptionT.run_bind, Option.elimM, map_bind]
      exact bind_congr_of_forall_mem_support _ fun
        | none, _ => by simp [Option.join]
        | some y, ho => by
            have hy := hA g x hqx y ho; have hc := hcont y; simp only [hy, ↓reduceIte] at hc
            simpa [hy] using ih y hc

open Classical in
/-- `ansGuard` absorption for stateless implementations under `GuardedQueriesWithin`. -/
theorem simulateQ_ansGuard_run_q {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (A : AnsPred I)
    (hA : AnswersInQ impl Q A) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    {rem : Nat} (hQ : GuardedQueriesWithin I A Q wt rem oa) :
    simulateQ impl (simulateQ (ansGuard I A) oa).run = some <$> simulateQ impl oa := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp
  | query_bind t mx ih =>
    unfold GuardedQueriesWithin at hQ
    rcases t with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl] at hQ ⊢; simp only [WireQueriesWithin, construct_query_bind] at hQ
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, map_bind]
      exact bind_congr fun v => ih v (hQ v)
    · rw [run_simulateQ_ansGuard_inr] at hQ ⊢; simp only [WireQueriesWithin, construct_query_bind] at hQ
      obtain ⟨_, hqx, hcont⟩ := hQ
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, map_bind]
      exact bind_congr_of_forall_mem_support _ fun y hy => by
        have hAy := hA g x hqx y hy; have hc := hcont y; simp only [hAy, ↓reduceIte] at hc
        simpa [hAy] using ih y hc

open Classical in
/-- `ansGuard` absorption for stateful implementations under `GuardedQueriesWithin` and `Inv rem`. -/
theorem simulateQ_ansGuard_run_qinv {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec')))
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (A : AnsPred I)
    (Inv : Nat → σ → Prop) (hA : AnswersInSInvQ impl Q wt A Inv)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    {rem : Nat} (hQ : GuardedQueriesWithin I A Q wt rem oa) (s : σ) (hs : Inv rem s) :
    (simulateQ impl (simulateQ (ansGuard I A) oa).run).run s =
      (fun p => (some p.1, p.2)) <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing rem s with
  | pure a => simp
  | query_bind t mx ih =>
    unfold GuardedQueriesWithin at hQ
    rcases t with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl] at hQ ⊢; simp only [WireQueriesWithin, construct_query_bind] at hQ
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind, map_bind]
      exact bind_congr_of_forall_mem_support _ fun p hp => ih p.1 (hQ p.1) p.2 (hA.1 rem u s hs p hp)
    · rw [run_simulateQ_ansGuard_inr] at hQ ⊢; simp only [WireQueriesWithin, construct_query_bind] at hQ
      obtain ⟨hwt, hqx, hcont⟩ := hQ
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind, map_bind]
      exact bind_congr_of_forall_mem_support _ fun p hp => by
        obtain ⟨hAp, hInv⟩ := hA.2 rem g x s hwt hqx hs p hp
        have hc := hcont p.1; simp only [hAp, ↓reduceIte] at hc
        simpa [hAp] using ih p.1 hc p.2 hInv

private theorem ansGuard_eq_and_q (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (rem : Nat)
    {α : Type} {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : simulateQ (implA I A) X = simulateQ (implA I A) Y)
    (hQY : GuardedQueriesWithin I A Q wt rem Y) :
    (simulateQ (ansGuard I A) X).run = (simulateQ (ansGuard I A) Y).run ∧
      GuardedQueriesWithin I A Q wt rem X := by
  have h1 : (simulateQ (ansGuard I A) X).run = (simulateQ (ansGuard I A) Y).run :=
    congrArg OptionT.run (by
      rw [← unguard_compose A, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, h])
  exact ⟨h1, by unfold GuardedQueriesWithin at hQY ⊢; rwa [h1]⟩

/-- Transport of `implA` equality to query-conditioned `OptionT` implementations (transferring
`GuardedQueriesWithin` from `Y` to `X` automatically). -/
theorem opt_eq_of_implA_q (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (rem : Nat)
    {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec')))
    (hA : AnswersInOptQ gd Q A) {α : Type} {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : simulateQ (implA I A) X = simulateQ (implA I A) Y)
    (hQY : GuardedQueriesWithin I A Q wt rem Y) :
    simulateQ gd X = simulateQ gd Y := by
  obtain ⟨h1, hQX⟩ := ansGuard_eq_and_q A Q wt rem h hQY
  have h2 := congrArg (fun z => Option.join <$> (simulateQ gd z).run) h1
  rw [simulateQ_ansGuard_opt_q gd Q wt A hA X hQX,
    simulateQ_ansGuard_opt_q gd Q wt A hA Y hQY] at h2
  exact OptionT.ext h2

/-- Transport of `implA` equality to query-conditioned stateless implementations. -/
theorem eq_of_implA_q (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (rem : Nat)
    {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersInQ impl Q A) {α : Type} (d : α) {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : simulateQ (implA I A) X = simulateQ (implA I A) Y)
    (hQY : GuardedQueriesWithin I A Q wt rem Y) :
    simulateQ impl X = simulateQ impl Y := by
  obtain ⟨h1, hQX⟩ := ansGuard_eq_and_q A Q wt rem h hQY
  have h2 := congrArg (simulateQ impl) h1
  rw [simulateQ_ansGuard_run_q impl Q wt A hA X hQX,
    simulateQ_ansGuard_run_q impl Q wt A hA Y hQY] at h2
  exact map_some_inj d h2

/-- Transport of `implA` equality to query-conditioned, `qOut`-step-bounded stateful
implementations. -/
theorem run_eq_of_implA_q (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (rem : Nat)
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec')))
    (Inv : Nat → σ → Prop) (hA : AnswersInSInvQ impl Q wt A Inv) {α : Type} (d : α)
    {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : simulateQ (implA I A) X = simulateQ (implA I A) Y)
    (hQY : GuardedQueriesWithin I A Q wt rem Y) (s : σ) (hs : Inv rem s) :
    (simulateQ impl X).run s = (simulateQ impl Y).run s := by
  obtain ⟨h1, hQX⟩ := ansGuard_eq_and_q A Q wt rem h hQY
  have h2 := congrArg (fun z => (simulateQ impl z).run s) h1
  rw [simulateQ_ansGuard_run_qinv impl Q wt A Inv hA X hQX s hs,
    simulateQ_ansGuard_run_qinv impl Q wt A Inv hA Y hQY s hs] at h2
  exact map_inj_of_leftInv (fun p : α × σ => (some p.1, p.2))
    (fun p : Option α × σ => (p.1.getD d, p.2)) (fun _ => rfl) h2

/-! ### Syntactic/guarded `compQFit` and `wireRedR_queriesWithin` -/

/-- Every `.query g e` reached along the guarded wire evaluation of `cm` at `ρ` satisfies
`Q g (e.eval ρ)` (same guarded-support shape as `Spec.compFitsW`). -/
@[expose] def compQFit (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ → Prop
  | _, _, .ret _, _ => True
  | _, _, .bind c k, ρ => compQFit A Q c ρ ∧
      ∀ x ∈ gsupp I A (wireEval c ρ), compQFit A Q k (.cons x ρ)
  | _, _, .ite b c d, ρ =>
      if b.eval ρ then compQFit A Q c ρ else compQFit A Q d ρ
  | _, _, .caseOpt e n s, ρ => match e.eval ρ with
    | Option.none => compQFit A Q n ρ
    | Option.some x => compQFit A Q s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval ρ with
    | Sum.inl x => compQFit A Q l (.cons x ρ)
    | Sum.inr y => compQFit A Q r (.cons y ρ)
  | _, _, .sample _ _, _ => True
  | _, _, .query g e, ρ => Q g (e.eval ρ)
  | _, _, .iter n e body, ρ =>
      ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
        compQFit A Q body (.cons a ρ)
  | _, _, .findM K l p, ρ =>
      ∀ x ∈ (l.eval ρ).take K, compQFit A Q p (.cons x ρ)
  | _, _, .anyM K l p, ρ =>
      ∀ x ∈ (l.eval ρ).take K, compQFit A Q p (.cons x ρ)
  | _, _, .mapM K l f, ρ =>
      ∀ x ∈ (l.eval ρ).take K, compQFit A Q f (.cons x ρ)
  | _, _, .consumeFirstM K l p _, ρ =>
      ∀ x ∈ (l.eval ρ).take K, compQFit A Q p (.cons x ρ)
  | _, _, .foldM K l z f, ρ =>
      ∀ j < K, ∀ (x : _), (l.eval ρ)[j]? = some x →
        ∀ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)),
          compQFit A Q f (.cons x (.cons acc ρ))

private theorem wireCoins_queriesWithin (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) {α : Type}
    (p : ProbComp α) : GuardedQueriesWithin I A Q wt 0 (simulateQ (wireCoins I) p) := by
  induction p using OracleComp.inductionOn with
  | pure a => exact GuardedQueriesWithin.pure 0 a
  | query_bind u mx ih =>
    unfold GuardedQueriesWithin at ih ⊢
    simp only [simulateQ_query_bind, wireCoins]
    change WireQueriesWithin I Q wt
      (simulateQ (ansGuard I A)
        (liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
          fun v => simulateQ (wireCoins I) (mx v))).run 0
    rw [run_simulateQ_ansGuard_inl]
    simp only [WireQueriesWithin, construct_query_bind]
    exact ih

private theorem listLoop_queriesWithin (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → Nat) {α β γ : Type}
    (step : α → OracleComp (unifSpec + wireSpec I) β)
    (run : List α → OracleComp (unifSpec + wireSpec I) γ) (k : Nat)
    (hnil : GuardedQueriesWithin I A Q wt 0 (run []))
    (hcons : ∀ x xs, GuardedQueriesWithin I A Q wt k (step x) →
      GuardedQueriesWithin I A Q wt (xs.length * k) (run xs) →
      GuardedQueriesWithin I A Q wt (k + xs.length * k) (run (x :: xs))) :
    ∀ (xs : List α), (∀ x ∈ xs, GuardedQueriesWithin I A Q wt k (step x)) →
      GuardedQueriesWithin I A Q wt (xs.length * k) (run xs)
  | [], _ => by simpa using hnil
  | x :: xs, hxs => by
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ k]
    exact hcons x xs (hxs x List.mem_cons_self)
      (listLoop_queriesWithin A Q wt step run k hnil hcons xs fun y hy => hxs y (List.mem_cons_of_mem x hy))

private theorem foldML_append_singleton {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : α → β → m β) : ∀ (xs : List α) (x : α) (b : β),
      foldML f b (xs ++ [x]) = foldML f b xs >>= fun acc => f x acc
  | [], _, _ => by simp [foldML]
  | _ :: ys, x, _ => by simp only [List.cons_append, foldML, bind_assoc]; exact bind_congr fun b' => foldML_append_singleton f ys x b'

private theorem take_succ_of_getElem? {α : Type} :
    ∀ (l : List α) (j : Nat) (x : α), l[j]? = some x → l.take (j + 1) = l.take j ++ [x]
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h; subst h; rfl
  | _ :: ys, j + 1, x, h => by simp only [List.getElem?_cons_succ] at h; simp [List.take_succ_cons, take_succ_of_getElem? ys j x h]

/-- **Every guarded wire evaluation of `cm` stays within `cm.queries wt wsmp` and `Q`.** -/
theorem wireEval_queriesWithin (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), compQFit A Q cm ρ →
      GuardedQueriesWithin I A Q wt (cm.queries wt wsmp) (wireEval cm ρ) := by
  induction cm with
  | ret _ => intro _ _; exact GuardedQueriesWithin.pure _ _
  | bind _ _ ihc ihk => intro ρ hc; exact GuardedQueriesWithin.bind (ihc ρ hc.1) fun x hx => ihk (.cons x ρ) (hc.2 x hx)
  | ite b _ _ ihc ihd =>
    intro ρ hc; simp only [wireEval, Comp.queries, compQFit] at hc ⊢
    split
    · exact (ihc ρ (by simpa [*] using hc)).mono (le_max_left _ _)
    · exact (ihd ρ (by simpa [*] using hc)).mono (le_max_right _ _)
  | caseOpt e _ _ ihn ihs =>
    intro ρ hc; simp only [wireEval, Comp.queries, compQFit] at hc ⊢
    rcases he : e.eval ρ with _ | x <;> simp only [he] at hc
    · exact (ihn ρ hc).mono (le_max_left _ _)
    · exact (ihs (.cons x ρ) hc).mono (le_max_right _ _)
  | caseSum e _ _ ihl ihr =>
    intro ρ hc; simp only [wireEval, Comp.queries, compQFit] at hc ⊢
    rcases he : e.eval ρ with x | y <;> simp only [he] at hc
    · exact (ihl (.cons x ρ) hc).mono (le_max_left _ _)
    · exact (ihr (.cons y ρ) hc).mono (le_max_right _ _)
  | sample _ _ => intro _ _; exact (wireCoins_queriesWithin A Q wt _).mono (Nat.zero_le _)
  | query g e =>
    intro ρ hc; simp only [compQFit] at hc; unfold GuardedQueriesWithin
    change WireQueriesWithin I Q wt (simulateQ (ansGuard I A) (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure)).run (wt g)
    rw [run_simulateQ_ansGuard_inr]; simp only [WireQueriesWithin, construct_query_bind, simulateQ_pure, OptionT.run_pure]
    exact ⟨le_rfl, hc, fun y => by by_cases hy : A g (e.eval ρ) y <;> simp [hy]⟩
  | iter n e body ihb =>
    intro ρ hc; simp only [wireEval, Comp.queries, compQFit] at hc ⊢
    suffices ∀ j ≤ n, GuardedQueriesWithin I A Q wt (j * body.queries wt wsmp) (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) from this n le_rfl
    intro j hj; induction j with
    | zero => simpa [iterM] using GuardedQueriesWithin.pure 0 (e.eval ρ)
    | succ j ihj =>
      rw [iterM_succ', Nat.succ_mul]
      exact GuardedQueriesWithin.bind (ihj (by omega)) fun a ha => ihb (.cons a ρ) (hc j (by omega) a ha)
  | findM K l p ihp =>
    intro ρ hc; simp only [wireEval, Comp.queries, compQFit] at hc ⊢
    refine (listLoop_queriesWithin A Q wt (fun x => wireEval p (.cons x ρ)) (findML _) _
      (by simp [findML, GuardedQueriesWithin, WireQueriesWithin])
      (fun x xs hx hxs => GuardedQueriesWithin.bind hx fun | false, _ => hxs | true, _ => by simp [GuardedQueriesWithin, WireQueriesWithin])
      _ fun x hx => ihp (.cons x ρ) (hc x hx)).mono (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ)))
  | anyM K l p ihp =>
    intro ρ hc; simp only [wireEval, Comp.queries, compQFit] at hc ⊢
    refine (listLoop_queriesWithin A Q wt (fun x => wireEval p (.cons x ρ)) (anyML _) _
      (by simp [anyML, GuardedQueriesWithin, WireQueriesWithin])
      (fun x xs hx hxs => GuardedQueriesWithin.bind hx fun | false, _ => hxs | true, _ => by simp [GuardedQueriesWithin, WireQueriesWithin])
      _ fun x hx => ihp (.cons x ρ) (hc x hx)).mono (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ)))
  | mapM K l f ihf =>
    intro ρ hc; simp only [wireEval, Comp.queries, compQFit] at hc ⊢
    refine (listLoop_queriesWithin A Q wt (fun x => wireEval f (.cons x ρ)) (mapML _) _
      (by simp [mapML, GuardedQueriesWithin, WireQueriesWithin])
      (fun x xs hx hxs => GuardedQueriesWithin.bind hx fun y _ => by simpa using GuardedQueriesWithin.map (fun ys => y :: ys) hxs)
      _ fun x hx => ihf (.cons x ρ) (hc x hx)).mono (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ)))
  | consumeFirstM K l p mk ihp =>
    intro ρ hc; simp only [wireEval, Comp.queries, compQFit] at hc ⊢
    refine (listLoop_queriesWithin A Q wt (fun x => wireEval p (.cons x ρ)) (consumeFirstML _ _) _
      (by simp [consumeFirstML, GuardedQueriesWithin, WireQueriesWithin])
      (fun x xs hx hxs => GuardedQueriesWithin.bind hx fun
        | false, _ => by simpa using GuardedQueriesWithin.map (fun r => (r.1, x :: r.2)) hxs
        | true, _ => by simp [GuardedQueriesWithin, WireQueriesWithin])
      _ fun x hx => ihp (.cons x ρ) (hc x hx)).mono (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ)))
  | foldM K l z f ihf =>
    intro ρ hc; simp only [wireEval, Comp.queries, compQFit] at hc ⊢
    set xs := l.eval ρ; set m := min K xs.length
    rw [show xs.take K = xs.take m by rcases le_total K xs.length with hK | hK <;> [simp [m, Nat.min_eq_left hK]; rw [List.take_of_length_le hK, show m = xs.length from Nat.min_eq_right hK, List.take_length]]]
    suffices ∀ j ≤ m, GuardedQueriesWithin I A Q wt (j * f.queries wt wsmp) (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) (xs.take j)) from
      (this m le_rfl).mono (Nat.mul_le_mul_right _ (Nat.min_le_left K xs.length))
    intro j hj; induction j with
    | zero => simpa [foldML] using GuardedQueriesWithin.pure 0 (z.eval ρ)
    | succ j ihj =>
      have hjL : j < xs.length := by have := Nat.min_le_right K xs.length; omega
      have hx : xs[j]? = some xs[j] := List.getElem?_eq_getElem hjL
      rw [take_succ_of_getElem? xs j xs[j] hx, foldML_append_singleton, Nat.succ_mul]
      exact GuardedQueriesWithin.bind (ihj (by omega)) fun acc hacc =>
        ihf (.cons xs[j] (.cons acc ρ)) (hc j (by have := Nat.min_le_left K xs.length; omega) xs[j] hx acc hacc)

section ReductionQ

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

theorem gsupp_bind_elim {A : AnsPred I} {α β : Type}
    {oa : OracleComp (unifSpec + wireSpec I) α}
    {ob : α → OracleComp (unifSpec + wireSpec I) β} {b : β}
    (hb : b ∈ gsupp I A (oa >>= ob)) :
    ∃ a ∈ gsupp I A oa, b ∈ gsupp I A (ob a) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff] at hb
  obtain ⟨o, ho, hbo⟩ := hb
  rcases o with _ | a
  · simp at hbo
  · exact ⟨a, ho, hbo⟩

/-- Inductive handler-loop query-count + reachability step with game-query guard `Q_in`. -/
theorem wireHandlerImpl_reach_and_queries_qIn (A : AnsPred I) (Q_in : G.Domain → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (Reach : Nat → R.σ.denote → Prop) (qFuel : Nat)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hQstep : ∀ n t s, n < qFuel → Q_in t → Reach (n + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (n : Nat) (s : R.σ.denote),
      n ≤ qFuel → Reach n s → IsQueryBoundP oa (fun q => q.isRight = true) n →
      AllGameQueries Q_in oa →
      GuardedQueriesWithin I A Q wt (n * R.handle.queries wt wsmp)
        ((simulateQ (wireHandlerImpl R.handle) oa).run s) ∧
      (∀ r ∈ gsupp I A ((simulateQ (wireHandlerImpl R.handle) oa).run s),
        ∃ m ≤ n, Reach m r.2) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro n s _ hR _ _; simp only [simulateQ_pure, StateT.run_pure]
    refine ⟨GuardedQueriesWithin.pure _ _, fun r hr => ?_⟩
    simp only [gsupp, Set.mem_ofPred_eq, simulateQ_pure, OptionT.run_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
    exact hr ▸ ⟨n, le_rfl, hR⟩
  | query_bind q mx ih =>
    intro n s hn hR hb hG; rw [isQueryBoundP_query_bind_iff] at hb; simp only [AllGameQueries, construct_query_bind] at hG
    rcases q with u | t
    · rw [show (simulateQ (wireHandlerImpl R.handle) (liftM ((unifSpec + G).query (.inl u)) >>= mx)).run s =
          liftM ((unifSpec + wireSpec I).query (.inl u)) >>= fun v => (simulateQ (wireHandlerImpl R.handle) (mx v)).run s by
        simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]]
      refine ⟨?_, fun r hr => ?_⟩
      · unfold GuardedQueriesWithin; rw [run_simulateQ_ansGuard_inl]; simp only [WireQueriesWithin, construct_query_bind]
        exact fun v => (ih v n s hn hR (by simpa using hb.2 v) (hG v)).1
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hr
        obtain ⟨v, -, hrv⟩ := hr; exact (ih v n s hn hR (by simpa using hb.2 v) (hG v)).2 r hrv
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
      have hm : m < qFuel := by omega
      rw [show (simulateQ (wireHandlerImpl R.handle) (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s =
          wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil)) >>= fun v =>
            (simulateQ (wireHandlerImpl R.handle) (mx (Cd.rdec t v.1))).run v.2 by
        simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk, bind_map_left],
        Nat.succ_mul, Nat.add_comm _ (R.handle.queries wt wsmp)]
      refine ⟨GuardedQueriesWithin.bind (wireEval_queriesWithin A Q wt wsmp R.handle _ (hQstep m t s hm hG.1 hR)) fun v hv =>
          (ih (Cd.rdec t v.1) m v.2 (by omega) (hRstep m s hm hR t hG.1 v hv) (by simpa using hb.2 (Cd.rdec t v.1)) (hG.2 (Cd.rdec t v.1))).1,
        fun r hr => ?_⟩
      obtain ⟨v, hv, hrv⟩ := gsupp_bind_elim hr
      obtain ⟨m', hm', hRm'⟩ := (ih (Cd.rdec t v.1) m v.2 (by omega) (hRstep m s hm hR t hG.1 v hv)
        (by simpa using hb.2 (Cd.rdec t v.1)) (hG.2 (Cd.rdec t v.1))).2 r hrv
      exact ⟨m', by omega, hRm'⟩

/-- **`wireRedR` stays within `qOut` weighted target queries and `Q` along `Reach` under `Q_in`.** -/
theorem wireRedR_queriesWithin_qIn (A : AnsPred I) (Q_in : G.Domain → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel qOut : Nat)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ n t s, n < qFuel → Q_in t → Reach (n + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ n s b, n ≤ qFuel → Reach n s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (hqOut : R.totalQueries wt wsmp qFuel ≤ qOut)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a)) :
    GuardedQueriesWithin I A Q wt qOut (wireRedR R Adv x) := by
  unfold wireRedR wireRed
  refine (GuardedQueriesWithin.bind
    (wireEval_queriesWithin A Q wt wsmp R.init _ hQinit)
    (n₂ := qFuel * R.handle.queries wt wsmp + R.finish.queries wt wsmp) fun p hp => ?_).mono ?_
  · have hloop := wireHandlerImpl_reach_and_queries_qIn A Q_in Q wt wsmp R Reach qFuel hRstep hQstep
      (Adv p.1) qFuel p.2 le_rfl (hRinit p hp) (hAdv p.1) (hG p.1)
    exact GuardedQueriesWithin.bind hloop.1 fun r hr => by
      obtain ⟨m, hm, hRm⟩ := hloop.2 r hr
      exact wireEval_queriesWithin A Q wt wsmp R.finish _ (hQfin m r.2 r.1 hm hRm)
  · unfold CostedReduction.totalQueries at hqOut
    omega

theorem wireHandlerImpl_reach_and_queries (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (Reach : Nat → R.σ.denote → Prop) (qFuel : Nat)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t,
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hQstep : ∀ n t s, n < qFuel → Reach (n + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (n : Nat) (s : R.σ.denote),
      n ≤ qFuel → Reach n s → IsQueryBoundP oa (fun q => q.isRight = true) n →
      GuardedQueriesWithin I A Q wt (n * R.handle.queries wt wsmp)
        ((simulateQ (wireHandlerImpl R.handle) oa).run s) ∧
      (∀ r ∈ gsupp I A ((simulateQ (wireHandlerImpl R.handle) oa).run s),
        ∃ m ≤ n, Reach m r.2) := fun n s hn hR hb =>
  wireHandlerImpl_reach_and_queries_qIn A (fun _ => True) Q wt wsmp R Reach qFuel
    (fun n s hn hR t _ => hRstep n s hn hR t) (fun n t s hn _ hR => hQstep n t s hn hR) oa
    n s hn hR hb (allGameQueries_true oa)

/-- **`wireRedR` stays within `qOut` weighted target queries and `Q` along `Reach`.** -/
theorem wireRedR_queriesWithin (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel qOut : Nat)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t,
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ n t s, n < qFuel → Reach (n + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ n s b, n ≤ qFuel → Reach n s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (hqOut : R.totalQueries wt wsmp qFuel ≤ qOut)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel) :
    GuardedQueriesWithin I A Q wt qOut (wireRedR R Adv x) :=
  wireRedR_queriesWithin_qIn A (fun _ => True) Q wt wsmp R Reach x qFuel qOut hRinit
    (fun n s hn hR t _ => hRstep n s hn hR t) hQinit (fun n t s hn _ hR => hQstep n t s hn hR)
    hQfin hqOut Adv hAdv (fun a => allGameQueries_true (Adv a))

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Query-conditioned `OptionT` simulation for `compileRed`.** -/
theorem compileRed_eval_eqR_opt_q {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel qOut : Nat)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat)
    (h : RedHolesR w M enc A E EC R rc ws InvN Reach x qFuel) (hw : w ≤ 154)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ n t s, n < qFuel → Reach (n + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ n s b, n ≤ qFuel → Reach n s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (hqOut : R.totalQueries wt wsmp qFuel ≤ qOut)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    {ι' : Type} {spec' : OracleSpec ι'}
    (gchal : QueryImpl T (OptionT (OracleComp spec')))
    (hA : AnswersInOptQ (gchal ∘ₛ wireBridge I) Q A) :
    simulateQ gchal ((compileRed w E EC R rc).eval w M ws Adv x qFuel) =
      simulateQ gchal (R.eval Adv x) := by
  have hOpt := opt_eq_of_implA_q A Q wt qOut (gchal ∘ₛ wireBridge I) hA
    (compileRed_kernel_eq_implA R rc ws InvN Reach x qFuel h hw Adv hAdv)
    (wireRedR_queriesWithin A Q wt wsmp R Reach x qFuel qOut h.reachInit h.reachStep hQinit hQstep hQfin hqOut Adv hAdv)
  rw [OracleRAMTransducer.eval, hbr]; rwa [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireRedR] at hOpt

/-- **Query-conditioned stateless simulation for `compileRed`.** -/
theorem compileRed_eval_eqR_q {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel qOut : Nat)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat)
    (h : RedHolesR w M enc A E EC R rc ws InvN Reach x qFuel) (hw : w ≤ 154)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ n t s, n < qFuel → Reach (n + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ n s b, n ≤ qFuel → Reach n s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (hqOut : R.totalQueries wt wsmp qFuel ≤ qOut)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    {ι' : Type} {spec' : OracleSpec ι'}
    (chal : QueryImpl T (OracleComp spec'))
    (hA : AnswersInQ (chal ∘ₛ wireBridge I) Q A) :
    simulateQ chal ((compileRed w E EC R rc).eval w M ws Adv x qFuel) =
      simulateQ chal (R.eval Adv x) := by
  have hEq := eq_of_implA_q A Q wt qOut (chal ∘ₛ wireBridge I) hA ws.cOut.defaultVal
    (compileRed_kernel_eq_implA R rc ws InvN Reach x qFuel h hw Adv hAdv)
    (wireRedR_queriesWithin A Q wt wsmp R Reach x qFuel qOut h.reachInit h.reachStep hQinit hQstep hQfin hqOut Adv hAdv)
  rw [OracleRAMTransducer.eval, hbr]; rwa [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireRedR] at hEq

/-- **Query-conditioned, `qOut`-step-bounded stateful simulation for `compileRed`.** -/
theorem compileRed_eval_eqR_stateful_q {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel qOut : Nat)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat)
    (h : RedHolesR w M enc A E EC R rc ws InvN Reach x qFuel) (hw : w ≤ 154)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ n t s, n < qFuel → Reach (n + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ n s b, n ≤ qFuel → Reach n s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (hqOut : R.totalQueries wt wsmp qFuel ≤ qOut)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : Nat → σ → Prop)
    (hA : AnswersInSInvQ (chal ∘ₛ wireBridge I) Q wt A Inv) (s₀ : σ) (hs₀ : Inv qOut s₀) :
    (simulateQ chal ((compileRed w E EC R rc).eval w M ws Adv x qFuel)).run s₀ =
      (simulateQ chal (R.eval Adv x)).run s₀ := by
  have hEq := run_eq_of_implA_q A Q wt qOut (chal ∘ₛ wireBridge I) Inv hA ws.cOut.defaultVal
    (compileRed_kernel_eq_implA R rc ws InvN Reach x qFuel h hw Adv hAdv)
    (wireRedR_queriesWithin A Q wt wsmp R Reach x qFuel qOut h.reachInit h.reachStep hQinit hQstep hQfin hqOut Adv hAdv) s₀ hs₀
  rw [OracleRAMTransducer.eval, hbr]; rwa [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireRedR] at hEq

/-- **Query-conditioned stateless simulation for `compileRedB`.** -/
theorem compileRedB_eval_eqR_q {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel qOut : Nat)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ n t s, n < qFuel → Q_in t → Reach (n + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ n s b, n ≤ qFuel → Reach n s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (hqOut : R.totalQueries wt wsmp qFuel ≤ qOut)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'}
    (chal : QueryImpl T (OracleComp spec'))
    (hA : AnswersInQ (chal ∘ₛ wireBridge I) Q A) :
    simulateQ chal ((compileRedB B w E EC R rc).eval w M ws Adv x qFuel) =
      simulateQ chal (R.eval Adv x) := by
  have hEq := eq_of_implA_q A Q wt qOut (chal ∘ₛ wireBridge I) hA ws.cOut.defaultVal
    (compileRedB_kernel_eq_implA R rc ws InvN Reach x qFuel h hB hw Adv hAdv hG)
    (wireRedR_queriesWithin_qIn A Q_in Q wt wsmp R Reach x qFuel qOut h.reachInit h.reachStep hQinit hQstep hQfin hqOut Adv hAdv hG)
  rw [OracleRAMTransducer.eval, hbr]; rwa [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireRedR] at hEq

/-- **Query-conditioned, `qOut`-step-bounded stateful simulation for `compileRedB`.** -/
theorem compileRedB_eval_eqR_stateful_q {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel qOut : Nat)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ n t s, n < qFuel → Q_in t → Reach (n + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ n s b, n ≤ qFuel → Reach n s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (hqOut : R.totalQueries wt wsmp qFuel ≤ qOut)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : Nat → σ → Prop)
    (hA : AnswersInSInvQ (chal ∘ₛ wireBridge I) Q wt A Inv) (s₀ : σ) (hs₀ : Inv qOut s₀) :
    (simulateQ chal ((compileRedB B w E EC R rc).eval w M ws Adv x qFuel)).run s₀ =
      (simulateQ chal (R.eval Adv x)).run s₀ := by
  have hEq := run_eq_of_implA_q A Q wt qOut (chal ∘ₛ wireBridge I) Inv hA ws.cOut.defaultVal
    (compileRedB_kernel_eq_implA R rc ws InvN Reach x qFuel h hB hw Adv hAdv hG)
    (wireRedR_queriesWithin_qIn A Q_in Q wt wsmp R Reach x qFuel qOut h.reachInit h.reachStep hQinit hQstep hQfin hqOut Adv hAdv hG) s₀ hs₀
  rw [OracleRAMTransducer.eval, hbr]; rwa [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireRedR] at hEq

end ReductionQ

/-! ### Target-level `tGuard` (`guardChal` at `id'`) elimination for black-box `GRedRAMBounded` -/

section TargetGuardElim

open Classical in
/-- Generic target-level answer guard (`guardChal w n I (QueryImpl.id' T)` is `tGuard T AT` at
`AT := AnswerWireFits w n I`). -/
@[expose] noncomputable def tGuard (T : OracleSpec ι) (AT : ∀ i : ι, T i → Prop) :
    QueryImpl T (OptionT (OracleComp T)) :=
  fun i => do
    let u ← OptionT.lift (liftM (T.query i) : OracleComp T (T i))
    if AT i u then pure u else failure

open Classical in
theorem run_simulateQ_tGuard (T : OracleSpec ι) (AT : ∀ i : ι, T i → Prop) {α : Type}
    (i : ι) (mx : T i → OracleComp T α) :
    (simulateQ (tGuard T AT) (liftM (T.query i) >>= mx)).run =
      liftM (T.query i) >>= fun u =>
        if AT i u then (simulateQ (tGuard T AT) (mx u)).run else pure none := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  simp [tGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine bind_congr fun u => ?_
  by_cases hu : AT i u <;> simp [hu]

/-- Target-level query validity & weighted-budget predicate along `oa : OracleComp T α`. -/
@[expose] def TargetQueriesWithin (T : OracleSpec ι) (QT : ι → Prop) (wtT : ι → Nat)
    {α : Type} (oa : OracleComp T α) : Nat → Prop :=
  OracleComp.construct
    (C := fun _ => Nat → Prop)
    (fun _ _ => True)
    (fun i _ r rem => wtT i ≤ rem ∧ QT i ∧ ∀ u, r u (rem - wtT i))
    oa

theorem TargetQueriesWithin.mono {QT : ι → Prop} {wtT : ι → Nat} {α : Type}
    {oa : OracleComp T α} {m n : Nat} (h : TargetQueriesWithin T QT wtT oa m) (hle : m ≤ n) :
    TargetQueriesWithin T QT wtT oa n := by
  induction oa using OracleComp.inductionOn generalizing m n with
  | pure a => simp [TargetQueriesWithin]
  | query_bind i mx ih =>
    simp only [TargetQueriesWithin, construct_query_bind] at h ⊢
    exact ⟨by omega, h.2.1, fun u => ih u (h.2.2 u) (by omega)⟩

theorem TargetQueriesWithin.bind {QT : ι → Prop} {wtT : ι → Nat} {α β : Type}
    {oa : OracleComp T α} {ob : α → OracleComp T β} {n₁ n₂ : Nat}
    (ha : TargetQueriesWithin T QT wtT oa n₁)
    (hb : ∀ a ∈ support oa, TargetQueriesWithin T QT wtT (ob a) n₂) :
    TargetQueriesWithin T QT wtT (oa >>= ob) (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ with
  | pure a =>
    simp only [pure_bind]
    exact (hb a (by simp)).mono (by omega)
  | query_bind i mx ih =>
    simp only [TargetQueriesWithin, construct_query_bind] at ha
    rw [bind_assoc]
    simp only [TargetQueriesWithin, construct_query_bind]
    refine ⟨by omega, ha.2.1, fun u => ?_⟩
    have heq : n₁ + n₂ - wtT i = n₁ - wtT i + n₂ := by have := ha.1; omega
    rw [heq]
    exact ih u (ha.2.2 u) fun a ha' =>
      hb a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha'⟩)

/-- Target-level stateful query-conditioned, `qOut`-step-bounded answer fit. -/
@[expose] def TargetAnswersInSInvQ {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec')))
    (QT : ι → Prop) (wtT : ι → Nat) (AT : ∀ i : ι, T i → Prop)
    (Inv : Nat → σ → Prop) : Prop :=
  ∀ (rem : Nat) (i : ι) (s : σ), wtT i ≤ rem → QT i → Inv rem s →
    ∀ p ∈ support ((chal i).run s), AT i p.1 ∧ Inv (rem - wtT i) p.2

open Classical in

open Classical in
theorem simulateQ_tGuard_run_qinv {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec')))
    (QT : ι → Prop) (wtT : ι → Nat) (AT : ∀ i : ι, T i → Prop) (Inv : Nat → σ → Prop)
    (hA : TargetAnswersInSInvQ chal QT wtT AT Inv)
    {α : Type} (oa : OracleComp T α) {rem : Nat}
    (hQ : TargetQueriesWithin T QT wtT (simulateQ (tGuard T AT) oa).run rem)
    (s : σ) (hs : Inv rem s) :
    (simulateQ chal (simulateQ (tGuard T AT) oa).run).run s =
      (fun p => (some p.1, p.2)) <$> (simulateQ chal oa).run s := by
  induction oa using OracleComp.inductionOn generalizing rem s with
  | pure a => simp
  | query_bind i mx ih =>
    rw [run_simulateQ_tGuard] at hQ ⊢
    simp only [TargetQueriesWithin, construct_query_bind] at hQ
    obtain ⟨hwt, hqi, hcont⟩ := hQ
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      StateT.run_bind, map_bind]
    refine bind_congr_of_forall_mem_support _ fun p hp => ?_
    obtain ⟨hAp, hInv⟩ := hA rem i s hwt hqi hs p hp
    have hcp : TargetQueriesWithin T QT wtT (simulateQ (tGuard T AT) (mx p.1)).run
        (rem - wtT i) := by
      have := hcont p.1; simp only [hAp, ↓reduceIte] at this; exact this
    simpa [hAp] using ih p.1 hcp p.2 hInv

/-- **Eliminate `tGuard` (`guardChal` at `QueryImpl.id' T`) for stateful Class 2 / Class 3
challengers** from black-box `simulateQ (tGuard T AT) X = simulateQ (tGuard T AT) Y` plus
`TargetQueriesWithin` on `Y` alone. -/
theorem tGuard_elim_stateful {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec')))
    (QT : ι → Prop) (wtT : ι → Nat) (AT : ∀ i : ι, T i → Prop) (Inv : Nat → σ → Prop)
    (rem : Nat) (hA : TargetAnswersInSInvQ chal QT wtT AT Inv)
    {α : Type} (d : α) {X Y : OracleComp T α}
    (hEq : simulateQ (tGuard T AT) X = simulateQ (tGuard T AT) Y)
    (hQY : TargetQueriesWithin T QT wtT (simulateQ (tGuard T AT) Y).run rem)
    (s₀ : σ) (hs₀ : Inv rem s₀) :
    (simulateQ chal X).run s₀ = (simulateQ chal Y).run s₀ := by
  have h1 := congrArg OptionT.run hEq
  have hQX : TargetQueriesWithin T QT wtT (simulateQ (tGuard T AT) X).run rem := by rwa [h1]
  have h2 := congrArg (fun z => (simulateQ chal z).run s₀) h1
  rw [simulateQ_tGuard_run_qinv chal QT wtT AT Inv hA X hQX s₀ hs₀,
    simulateQ_tGuard_run_qinv chal QT wtT AT Inv hA Y hQY s₀ hs₀] at h2
  exact map_inj_of_leftInv (fun p : α × σ => (some p.1, p.2))
    (fun p : Option α × σ => (p.1.getD d, p.2)) (fun _ => rfl) h2

end TargetGuardElim

end QueryBounded

/-! ## 2. Fuel-independence and `n`-uniform fuel updates -/

section FuelUniform

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Two `PhaseCode` records carry the same code and frame slots (differing at most in the ghost
room and static time caps `room`, `tPre`, `tSuf`, `xMax`). -/
structure PhaseCodeSameProg (pc₀ pc : PhaseCode) : Prop where
  pre : pc₀.pre = pc.pre
  suf : pc₀.suf = pc.suf
  ptr : pc₀.ptr = pc.ptr
  len : pc₀.len = pc.len
  offs : pc₀.offs = pc.offs
  dst : pc₀.dst = pc.dst

theorem PhaseCodeSameProg.refl (pc : PhaseCode) : PhaseCodeSameProg pc pc :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PhaseCodeSameProg.symm {pc₀ pc : PhaseCode} (h : PhaseCodeSameProg pc₀ pc) :
    PhaseCodeSameProg pc pc₀ :=
  ⟨h.pre.symm, h.suf.symm, h.ptr.symm, h.len.symm, h.offs.symm, h.dst.symm⟩

theorem PhaseCodeSameProg.trans {pc₀ pc₁ pc₂ : PhaseCode}
    (h01 : PhaseCodeSameProg pc₀ pc₁) (h12 : PhaseCodeSameProg pc₁ pc₂) :
    PhaseCodeSameProg pc₀ pc₂ :=
  ⟨h01.pre.trans h12.pre, h01.suf.trans h12.suf, h01.ptr.trans h12.ptr, h01.len.trans h12.len,
    h01.offs.trans h12.offs, h01.dst.trans h12.dst⟩

/-- `compilePhase` depends only on `pre`, `suf`, `ptr`, `len`, `offs`, and `dst`. -/
theorem compilePhase_eq_of_sameProg (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    {pc₀ pc : PhaseCode} (h : PhaseCodeSameProg pc₀ pc) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) :
    compilePhase w E EC pc₀ cm = compilePhase w E EC pc cm := by
  simp only [compilePhase, phaseProg, h.pre, h.suf, h.ptr, h.len, h.offs, h.dst]

/-- Two `RedCode` records generate the exact same three phase programs. -/
structure RedCodeSameProg (rc₀ rc : RedCode) : Prop where
  init : PhaseCodeSameProg rc₀.init rc.init
  step : PhaseCodeSameProg rc₀.step rc.step
  fin : PhaseCodeSameProg rc₀.fin rc.fin

theorem RedCodeSameProg.refl (rc : RedCode) : RedCodeSameProg rc rc :=
  ⟨.refl _, .refl _, .refl _⟩

theorem RedCodeSameProg.symm {rc₀ rc : RedCode} (h : RedCodeSameProg rc₀ rc) :
    RedCodeSameProg rc rc₀ :=
  ⟨h.init.symm, h.step.symm, h.fin.symm⟩

theorem RedCodeSameProg.trans {rc₀ rc₁ rc₂ : RedCode}
    (h01 : RedCodeSameProg rc₀ rc₁) (h12 : RedCodeSameProg rc₁ rc₂) :
    RedCodeSameProg rc₀ rc₂ :=
  ⟨h01.init.trans h12.init, h01.step.trans h12.step, h01.fin.trans h12.fin⟩

/-- Overwriting the fuels of `compileRed w E EC R rc₀` with those of `compileRed w E EC R rc`
recovers `compileRed w E EC R rc` whenever `RedCodeSameProg rc₀ rc`. -/
theorem compileRed_with_fuels (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) {rc₀ rc : RedCode}
    (hsame : RedCodeSameProg rc₀ rc) :
    { compileRed w E EC R rc₀ with
        tInit := (compileRed w E EC R rc).tInit
        tStep := (compileRed w E EC R rc).tStep
        tFin := (compileRed w E EC R rc).tFin } =
      compileRed w E EC R rc := by
  simp only [compileRed, mkTransducer, compilePhase_eq_of_sameProg w E EC hsame.init,
    compilePhase_eq_of_sameProg w E EC hsame.step, compilePhase_eq_of_sameProg w E EC hsame.fin]

/-- `descBits` of `compileRed` is invariant under `RedCodeSameProg`. -/
theorem compileRed_descBits_eq (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) {rc₀ rc : RedCode}
    (hsame : RedCodeSameProg rc₀ rc) :
    (compileRed w E EC R rc₀).descBits = (compileRed w E EC R rc).descBits := by
  rw [← compileRed_with_fuels w E EC R hsame]
  rfl

/-- When `qFuel = 0`, `runRAMHandleLoop` never invokes `handleP` and does not depend on `tStep`. -/
theorem runRAMHandleLoop_zero_tStep {ιG ιW : Type} {G' : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut' : Type} {r : Nat}
    (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep tStep' : ιG → Nat)
    (game : GameWireCodec G') (cAOut : WireCodec aOut')
    (oa : OracleComp (unifSpec + G') aOut') (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut oa 0 snap =
      runRAMHandleLoop (W_chal := W) w M handleP tStep' game cAOut oa 0 snap := by
  induction oa using OracleComp.inductionOn generalizing snap with
  | pure b => simp [runRAMHandleLoop]
  | query_bind q mx ih =>
    rcases q with u | t
    · simp only [runRAMHandleLoop_inl]
      exact bind_congr fun x => ih x snap
    · simp [runRAMHandleLoop]

/-- Fuels of `compileRed w E EC R rc` for query budget `q`, with `tStep` zeroed at `q = 0` so all
three fuels are bounded by `tInit + q * tStep + tFin`. -/
@[expose] def compiledFuels (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) (q : Nat) :
    Nat × Nat × Nat :=
  let P := compileRed w E EC R rc
  (P.tInit, if q = 0 then 0 else P.tStep, P.tFin)

end FuelUniform

/-! ## 3. Time and fuel-bit bounds (`B = 35`) -/

section Time

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Per-phase non-`(B * cost)` fuel contribution: prefix, suffix, body extra time `xMax`, and
halt. -/
@[expose] def phaseOverhead (pc : PhaseCode) : Nat :=
  pc.tPre + pc.tSuf + pc.xMax + 1

/-- Trusted RAM time formula (`RAMReductionBound.ramTime`, `ramTimeK = 1024`, `ramTime0 = 1024`). -/
@[expose] def ramTime (costBudget q n : Nat) : Nat :=
  1024 * (costBudget + (q + 1) * (n + 1)) + 1024

/-- Transdichotomous word-width condition (`RAMReductionBound.RAMWidthOK`). -/
@[expose] def ramWidthOK (w T n : Nat) : Prop :=
  Nat.log 2 ((T + n + 1) * (w + 1)) + 1 ≤ w

/-- Raw DSL phase costs never exceed `R.totalCost q`. -/
theorem dsl_phase_cost_le_totalCost (R : CostedReduction O I G Cd rIn aIn aOut out) (q : Nat) :
    R.init.cost + q * R.handle.cost + R.finish.cost ≤ R.totalCost q := by
  have h1 : R.handle.cost ≤ max I.uCost (R.handle.cost + Cd.codecCost) :=
    (Nat.le_add_right _ _).trans (Nat.le_max_right _ _)
  have h2 : q * R.handle.cost ≤ q * max I.uCost (R.handle.cost + Cd.codecCost) :=
    Nat.mul_le_mul_left q h1
  unfold CostedReduction.totalCost
  omega

theorem compileRed_time_phase_le (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) (q : Nat) :
    (compileRed w E EC R rc).tInit + q * (compileRed w E EC R rc).tStep +
        (compileRed w E EC R rc).tFin ≤
      35 * (R.init.cost + q * R.handle.cost + R.finish.cost) +
        (phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin) := by
  simp only [compileRed_tInit, compileRed_tStep, compileRed_tFin, phaseOverhead]; nlinarith

theorem compileRed_time_le (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    {q n cX cW c0 : Nat}
    (hover : phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * R.totalCost q + cW * (q + 1) * (n + 1) + c0) :
    (compileRed w E EC R rc).tInit + q * (compileRed w E EC R rc).tStep +
        (compileRed w E EC R rc).tFin ≤
      (35 + cX) * R.totalCost q + cW * (q + 1) * (n + 1) + c0 := by
  have hp := compileRed_time_phase_le w E EC R rc q
  have := Nat.mul_le_mul_left 35 (dsl_phase_cost_le_totalCost R q)
  rw [Nat.add_mul]; omega

theorem codecRC_phaseOverhead (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    phaseOverhead (codecRC w E EC R cc FB HB dst xI xS xF).init = cc.tD + cc.tS + xI + 19 ∧
      phaseOverhead (codecRC w E EC R cc FB HB dst xI xS xF).step = cc.tD + cc.tS + xS + 18 ∧
      phaseOverhead (codecRC w E EC R cc FB HB dst xI xS xF).fin = cc.tD + cc.tS + xF + 14 := by
  simp only [codecRC, initPC, handlePC, finishPC, phaseOverhead]; omega

theorem codecRC_phaseOverhead_le (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {q n cX cC cX0 : Nat}
    (hcc : cc.tD + cc.tS ≤ cC * (n + 1))
    (hx : xI + q * xS + xF ≤ cX * R.totalCost q + cX0) :
    let rc := codecRC w E EC R cc FB HB dst xI xS xF
    phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * R.totalCost q + (2 * cC + 18) * (q + 1) * (n + 1) + (15 + cX0) := by
  obtain ⟨hI, hS, hF⟩ := codecRC_phaseOverhead w E EC R cc FB HB dst xI xS xF
  have := Nat.mul_le_mul (by omega : q + 2 ≤ 2 * (q + 1)) hcc
  have := Nat.le_mul_of_pos_right (18 * (q + 1)) (by omega : 0 < n + 1)
  dsimp only; rw [hI, hS, hF]; nlinarith

/-- `ramWidthOK w T n` implies `T < 2 ^ w`. -/
theorem lt_two_pow_of_ramWidthOK {w T n : Nat} (hw : ramWidthOK w T n) : T < 2 ^ w := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ((T + n + 1) * (w + 1))
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hw
  have : T < (T + n + 1) * (w + 1) := by nlinarith
  omega

/-- Any fuel `< 2 ^ w` encodes in at most `2 * w + 2` self-delimiting bits. -/
theorem natFieldBits_le_of_lt_two_pow {t w : Nat} (ht : t < 2 ^ w) :
    natFieldBits t ≤ 2 * w + 2 := by
  unfold natFieldBits; have := (natToBits_length_le_iff t w).2 ht; omega

theorem compileRedB_time_phase_le {B : Nat} (hB35 : B ≤ 35) (w : Nat) (E : ExtCode O)
    (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) (q : Nat) :
    (compileRedB B w E EC R rc).tInit + q * (compileRedB B w E EC R rc).tStep +
        (compileRedB B w E EC R rc).tFin ≤
      35 * (R.init.cost + q * R.handle.cost + R.finish.cost) +
        (phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin) := by
  have := Nat.mul_le_mul_right R.init.cost hB35
  have := Nat.mul_le_mul_left q (Nat.mul_le_mul_right R.handle.cost hB35)
  have := Nat.mul_le_mul_right R.finish.cost hB35
  simp only [compileRedB_tInit, compileRedB_tStep, compileRedB_tFin, phaseOverhead]; nlinarith

theorem codecRC_phaseOverhead_le_budget (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {costBudget q n cX cC cC0 cXn cX0 : Nat}
    (hcc : cc.tD + cc.tS ≤ cC * (n + 1) + cC0)
    (hx : (q + 2) * cC0 + (xI + q * xS + xF) ≤ cX * costBudget + cXn * (q + 1) * (n + 1) + cX0) :
    let rc := codecRC w E EC R cc FB HB dst xI xS xF
    phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * costBudget + (2 * cC + cXn + 18) * (q + 1) * (n + 1) + (15 + cX0) := by
  obtain ⟨hI, hS, hF⟩ := codecRC_phaseOverhead w E EC R cc FB HB dst xI xS xF
  have := (Nat.mul_le_mul_left (q + 2) hcc).trans_eq (Nat.mul_add _ _ _)
  have := Nat.mul_le_mul_right (cC * (n + 1)) (by omega : q + 2 ≤ 2 * (q + 1))
  have := Nat.le_mul_of_pos_right (18 * (q + 1)) (by omega : 0 < n + 1)
  dsimp only; rw [hI, hS, hF]; nlinarith

theorem compileRedB_time_le_budget {B : Nat} (hB35 : B ≤ 35) (w : Nat) (E : ExtCode O)
    (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    {costBudget q n cX cW c0 : Nat}
    (hover : phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * costBudget + cW * (q + 1) * (n + 1) + c0)
    (hcost : R.totalCost q ≤ costBudget) :
    (compileRedB B w E EC R rc).tInit + q * (compileRedB B w E EC R rc).tStep +
        (compileRedB B w E EC R rc).tFin ≤
      (35 + cX) * costBudget + cW * (q + 1) * (n + 1) + c0 := by
  have hp := compileRedB_time_phase_le hB35 w E EC R rc q
  have := Nat.mul_le_mul_left 35 ((dsl_phase_cost_le_totalCost R q).trans hcost)
  rw [Nat.add_mul]; omega

theorem compileRed35_time_le_budget (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    {costBudget q n cX cW c0 : Nat}
    (hover : phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * costBudget + cW * (q + 1) * (n + 1) + c0)
    (hcost : R.totalCost q ≤ costBudget) :
    (compileRed35 w E EC R rc).tInit + q * (compileRed35 w E EC R rc).tStep +
        (compileRed35 w E EC R rc).tFin ≤
      (35 + cX) * costBudget + cW * (q + 1) * (n + 1) + c0 :=
  compileRedB_time_le_budget (le_refl 35) w E EC R rc hover hcost

theorem compileRedB_time_le_ramTime {B : Nat} (hB35 : B ≤ 35) (w : Nat) (E : ExtCode O)
    (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    {costBudget q n cX cW c0 : Nat}
    (hover : phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * costBudget + cW * (q + 1) * (n + 1) + c0)
    (hcost : R.totalCost q ≤ costBudget)
    (hcX : 35 + cX ≤ 1024) (hcW : cW ≤ 1024) (hc0 : c0 ≤ 1024) :
    (compileRedB B w E EC R rc).tInit + q * (compileRedB B w E EC R rc).tStep +
        (compileRedB B w E EC R rc).tFin ≤
      ramTime costBudget q n := by
  have := compileRedB_time_le_budget hB35 w E EC R rc hover hcost
  have := Nat.mul_le_mul_right costBudget hcX
  have := Nat.mul_le_mul_right ((q + 1) * (n + 1)) hcW
  simp only [ramTime]; nlinarith

/-- Direct `ramTime` bound for `compileRed35`. -/
theorem compileRed35_time_le_ramTime (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    {costBudget q n cX cW c0 : Nat}
    (hover : phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * costBudget + cW * (q + 1) * (n + 1) + c0)
    (hcost : R.totalCost q ≤ costBudget)
    (hcX : 35 + cX ≤ 1024) (hcW : cW ≤ 1024) (hc0 : c0 ≤ 1024) :
    (compileRed35 w E EC R rc).tInit + q * (compileRed35 w E EC R rc).tStep +
        (compileRed35 w E EC R rc).tFin ≤
      ramTime costBudget q n :=
  compileRedB_time_le_ramTime (le_refl 35) w E EC R rc hover hcost hcX hcW hc0

end Time

/-! ## 4. Description-length, `ramDesc`, and `< 2 ^ 63` / `< 2 ^ 64` advice bounds -/

section Desc

/-- Trusted RAM description formula (`RAMReductionBound.ramDesc`, `ramDescK = 8192`). -/
@[expose] def ramDesc (s τ w : Nat) : Nat :=
  8192 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)

theorem ramDesc_eq_ramDescH (s τ w : Nat) : ramDesc s τ w = ramDescH s τ w := rfl

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Explicit code-size and wide-field caps for `compileRed w E EC R rc` at small-field cap `N`,
body-length multiplier `C` (`52 ≤ C`), and `.op` wide-field charge `opW : O.Op → Nat`. -/
structure SimDescCaps (w N C cP Wp K : Nat) (opW : O.Op → Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) : Prop where
  hN : 15 ≤ N
  hwN : w ≤ N
  hC : 52 ≤ C
  extW : ExtWOp N opW E
  extWC : ExtWC N EC
  extL : ExtL C E
  extLC : ExtLC C EC
  pre : ∀ pc ∈ [rc.init, rc.step, rc.fin],
    pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ Wp ∧
      ∀ k ∈ pc.offs, k ≤ N
  size : compSize R.init ≤ K ∧ compSize R.handle ≤ K ∧ compSize R.finish ≤ K
  frames : rc.init.dst + compReq E EC R.init ≤ N ∧
    rc.init.pre.length + compLen E EC R.init ≤ N ∧
    rc.step.dst + compReq E EC R.handle ≤ N ∧
    rc.step.pre.length + compLen E EC R.handle ≤ N ∧
    rc.fin.dst + compReq E EC R.finish ≤ N ∧
    rc.fin.pre.length + compLen E EC R.finish ≤ N

/-- Frame-cap description bound from `SimDescCaps` (`CodeSizeDepth.compilePhase_caps_op`). -/
theorem SimDescCaps.descBits_le {w N C cP Wp K : Nat} {opW : O.Op → Nat}
    {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {rc : RedCode}
    (hd : SimDescCaps w N C cP Wp K opW E EC R rc) :
    (compileRed w E EC R rc).descBits ≤
      3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (Wp + 2 * K)) +
        5 * redOpW opW R := by
  have mk : ∀ (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      pc ∈ [rc.init, rc.step, rc.fin] → compSize cm ≤ K →
      pc.dst + compReq E EC cm ≤ N → pc.pre.length + compLen E EC cm ≤ N →
      ramProgramBits (compilePhase w E EC pc cm) ≤
        28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) +
          5 * (Wp + 2 * K + compOpW opW cm) := by
    intro pc Γ t cm hpc hk hf1 hf2
    obtain ⟨h1, h2, h3⟩ := hd.pre pc hpc
    obtain ⟨hl, hw⟩ := compilePhase_caps_op E EC hd.hN hd.hwN hd.hC hd.extW hd.extWC hd.extL
      hd.extLC pc cm h3 hf1 hf2
    have := Nat.mul_le_mul_left C hk
    exact ramProgramBits_le_caps (by omega) (by omega)
  obtain ⟨fI1, fI2, fS1, fS2, fF1, fF2⟩ := hd.frames
  obtain ⟨kI, kS, kF⟩ := hd.size
  have pI := mk rc.init R.init (by simp) kI fI1 fI2
  have pS := mk rc.step R.handle (by simp) kS fS1 fS2
  have pF := mk rc.fin R.finish (by simp) kF fF1 fF2
  simp only [OracleRAMTransducer.descBits, compileRed, mkTransducer, redOpW]
  omega

/-- **`descBits + dBits ≤ ramDesc s τ w` for `compileRed` (`CodeSizeDepth` closure).**
Absorbs `compSize ≤ K ≤ 2 * s` (`exprSize (.var _) = 1`), `OpCall` length multiplier
`C ≤ 13 * (τ + 1) ^ 2`, codec wrapper `cP ≤ 20 * (τ + 1) ^ 2`, `.op` inline literal wide-bits
`5 * redOpW opW R`, and boundary-default/fuel bits `dBits` inside `ramDesc s τ w`. -/
theorem compileRed_descBits_add_le_ramDesc {w N C cP Wp K s τ dBits : Nat} {opW : O.Op → Nat}
    {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {rc : RedCode}
    (hd : SimDescCaps w N C cP Wp K opW E EC R rc)
    (hNw : N < 2 ^ w) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hcP : cP ≤ 20 * (τ + 1) ^ 2)
    (hKs : K ≤ 2 * s) (hτ : 1 ≤ τ)
    (hHead : 15 * Wp + 5 * redOpW opW R + dBits ≤
      1580 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) :
    (compileRed w E EC R rc).descBits + dBits ≤ ramDesc s τ w := by
  have hD := hd.descBits_le
  simp only [numRegs] at hD
  have hB := base_desc_add_le_ramDescH hd.hN hNw hCQ hcP hKs hτ hHead
  rw [ramDesc_eq_ramDescH]
  omega

end Desc

/-! ## 5. Packaged 1-stage `compile_sim` deliverable -/

section Packaged

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Full simulation agreement between an `OracleRAMTransducer` `P` and `R` at `(w, x, q)` under
answer predicate `A` and reachability invariant `Reach`: packages both unconditional
(`AnswersInOpt`, `AnswersIn`, `AnswersInSInv`) and RF-4 query-conditioned, `qOut`-step-bounded
(`AnswersInOptQ`, `AnswersInQ`, `AnswersInSInvQ`) challengers. -/
structure SimAgrees (w : Nat) (M : RAMMacros) (A : AnsPred I)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : Nat → R.σ.denote → Prop) (P : OracleRAMTransducer) (x : rIn.denote) (q : Nat) :
    Prop where
  opt : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (gchal : QueryImpl T (OptionT (OracleComp spec'))),
    AnswersInOpt (gchal ∘ₛ wireBridge I) A →
    ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
      (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
      simulateQ gchal (P.eval w M ws Adv x q) = simulateQ gchal (R.eval Adv x)
  stateless : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (chal : QueryImpl T (OracleComp spec')),
    AnswersIn (chal ∘ₛ wireBridge I) A →
    ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
      (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
      simulateQ chal (P.eval w M ws Adv x q) = simulateQ chal (R.eval Adv x)
  stateful : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop),
    AnswersInSInv (chal ∘ₛ wireBridge I) A Inv →
    ∀ (s₀ : σ), Inv s₀ →
    ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
      (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
      (simulateQ chal (P.eval w M ws Adv x q)).run s₀ =
        (simulateQ chal (R.eval Adv x)).run s₀
  optQ : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat) (qOut : Nat),
    compQFit A Q R.init (.cons x .nil) →
    (∀ m t s, m < q → Reach (m + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m s b, m ≤ q → Reach m s →
      compQFit A Q R.finish (.cons s (.cons b .nil))) →
    R.totalQueries wt wsmp q ≤ qOut →
    ∀ (gchal : QueryImpl T (OptionT (OracleComp spec'))),
      AnswersInOptQ (gchal ∘ₛ wireBridge I) Q A →
      ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
        (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
        simulateQ gchal (P.eval w M ws Adv x q) = simulateQ gchal (R.eval Adv x)
  statelessQ : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat) (qOut : Nat),
    compQFit A Q R.init (.cons x .nil) →
    (∀ m t s, m < q → Reach (m + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m s b, m ≤ q → Reach m s →
      compQFit A Q R.finish (.cons s (.cons b .nil))) →
    R.totalQueries wt wsmp q ≤ qOut →
    ∀ (chal : QueryImpl T (OracleComp spec')),
      AnswersInQ (chal ∘ₛ wireBridge I) Q A →
      ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
        (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
        simulateQ chal (P.eval w M ws Adv x q) = simulateQ chal (R.eval Adv x)
  statefulQ : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {σ : Type}
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat) (qOut : Nat),
    compQFit A Q R.init (.cons x .nil) →
    (∀ m t s, m < q → Reach (m + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m s b, m ≤ q → Reach m s →
      compQFit A Q R.finish (.cons s (.cons b .nil))) →
    R.totalQueries wt wsmp q ≤ qOut →
    ∀ (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : Nat → σ → Prop),
      AnswersInSInvQ (chal ∘ₛ wireBridge I) Q wt A Inv →
      ∀ (s₀ : σ), Inv qOut s₀ →
      ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
        (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
        (simulateQ chal (P.eval w M ws Adv x q)).run s₀ =
          (simulateQ chal (R.eval Adv x)).run s₀

/-- Establish `SimAgrees` for `compileRed w E EC R rc` from `RedHolesR`. -/
theorem simAgrees_compileRed {w q : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (hHoles : RedHolesR w M enc A E EC R rc ws InvN Reach x q) (hw : w ≤ 154)
    (hbr : ws.bridge.toQueryImpl = wireBridge I) :
    SimAgrees w M A R ws Reach (compileRed w E EC R rc) x q where
  opt gchal hA Adv hAdv :=
    compileRed_eval_eqR_opt R rc ws InvN Reach x q hHoles hw hbr Adv hAdv gchal hA
  stateless chal hA Adv hAdv :=
    compileRed_eval_eqR R rc ws InvN Reach x q hHoles (by omega) hbr Adv hAdv chal hA
  stateful chal Inv hA s₀ hs₀ Adv hAdv :=
    compileRed_eval_eqR_stateful R rc ws InvN Reach x q hHoles (by omega) hbr Adv hAdv chal Inv hA
      s₀ hs₀
  optQ Q wt wsmp qOut hQi hQs hQf hqO gchal hA Adv hAdv :=
    compileRed_eval_eqR_opt_q R rc ws InvN Reach x q qOut Q wt wsmp hHoles hw hbr hQi hQs hQf hqO
      Adv hAdv gchal hA
  statelessQ Q wt wsmp qOut hQi hQs hQf hqO chal hA Adv hAdv :=
    compileRed_eval_eqR_q R rc ws InvN Reach x q qOut Q wt wsmp hHoles hw hbr hQi hQs hQf hqO
      Adv hAdv chal hA
  statefulQ Q wt wsmp qOut hQi hQs hQf hqO chal Inv hA s₀ hs₀ Adv hAdv :=
    compileRed_eval_eqR_stateful_q R rc ws InvN Reach x q qOut Q wt wsmp hHoles hw hbr hQi hQs hQf
      hqO Adv hAdv chal Inv hA s₀ hs₀

/-- **Single packaged 1-stage simulation theorem (`compile_sim`).**

For `P := compileRed w E EC R rc`, given the compiler hole obligations `RedHolesR`, the code-size
caps `SimDescCaps`, and the phase-overhead bound `hover`:
* **(a)** `SimAgrees w M A R ws Reach P x q` (`P.eval` agrees with `R.eval` on every `q`-query
  adversary under both unconditional and RF-4 query-conditioned `OptionT`/stateless/stateful
  challengers);
* **(b)** `P.tInit + q * P.tStep + P.tFin ≤ (35 + cX) * R.totalCost q + cW * (q + 1) * (n + 1) + c0`;
* **(c)** `P.descBits` is bounded by the `SimDescCaps` frame formula, `P.descBits + dBits ≤ ramDesc s τ w`,
  and `P.descBits ≤ ramDesc s τ w`. -/
theorem compile_sim {w N C cP Wp K s τ dBits q n cX cW c0 : Nat} {opW : O.Op → Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote)
    (hHoles : RedHolesR w M enc A E EC R rc ws InvN Reach x q)
    (hw : w ≤ 154)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (hover : phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * R.totalCost q + cW * (q + 1) * (n + 1) + c0)
    (hDesc : SimDescCaps w N C cP Wp K opW E EC R rc)
    (hNw : N < 2 ^ w) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hcP : cP ≤ 20 * (τ + 1) ^ 2)
    (hKs : K ≤ 2 * s) (hτ : 1 ≤ τ)
    (hHead : 15 * Wp + 5 * redOpW opW R + dBits ≤
      1580 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) :
    let P := compileRed w E EC R rc
    SimAgrees w M A R ws Reach P x q ∧
      P.tInit + q * P.tStep + P.tFin ≤
        (35 + cX) * R.totalCost q + cW * (q + 1) * (n + 1) + c0 ∧
      (P.descBits ≤
          3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) +
            5 * (Wp + 2 * K)) + 5 * redOpW opW R ∧
        P.descBits + dBits ≤ ramDesc s τ w ∧
        P.descBits ≤ ramDesc s τ w) := by
  have hdAdd := compileRed_descBits_add_le_ramDesc hDesc hNw hCQ hcP hKs hτ hHead
  exact ⟨simAgrees_compileRed R rc ws InvN Reach x hHoles hw hbr,
    compileRed_time_le w E EC R rc hover,
    ⟨hDesc.descBits_le, hdAdd, Nat.le_trans (Nat.le_add_right _ _) hdAdd⟩⟩

/-- Full simulation agreement between an `OracleRAMTransducer` `P` and `R` at `(w, x, q)` under
answer predicate `A`, game-query guard `Q_in : G.Domain → Prop` (`∀ a, AllGameQueries Q_in (Adv a)`),
and reachability invariant `Reach`. -/
structure SimAgreesQ (w : Nat) (M : RAMMacros) (A : AnsPred I) (Q_in : G.Domain → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : Nat → R.σ.denote → Prop) (P : OracleRAMTransducer) (x : rIn.denote) (q : Nat) :
    Prop where
  opt : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (gchal : QueryImpl T (OptionT (OracleComp spec'))),
    AnswersInOpt (gchal ∘ₛ wireBridge I) A →
    ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
      (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
      (∀ a, AllGameQueries Q_in (Adv a)) →
      simulateQ gchal (P.eval w M ws Adv x q) = simulateQ gchal (R.eval Adv x)
  stateless : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (chal : QueryImpl T (OracleComp spec')),
    AnswersIn (chal ∘ₛ wireBridge I) A →
    ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
      (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
      (∀ a, AllGameQueries Q_in (Adv a)) →
      simulateQ chal (P.eval w M ws Adv x q) = simulateQ chal (R.eval Adv x)
  stateful : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop),
    AnswersInSInv (chal ∘ₛ wireBridge I) A Inv →
    ∀ (s₀ : σ), Inv s₀ →
    ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
      (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
      (∀ a, AllGameQueries Q_in (Adv a)) →
      (simulateQ chal (P.eval w M ws Adv x q)).run s₀ =
        (simulateQ chal (R.eval Adv x)).run s₀
  optQ : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat) (qOut : Nat),
    compQFit A Q R.init (.cons x .nil) →
    (∀ m t s, m < q → Q_in t → Reach (m + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m s b, m ≤ q → Reach m s →
      compQFit A Q R.finish (.cons s (.cons b .nil))) →
    R.totalQueries wt wsmp q ≤ qOut →
    ∀ (gchal : QueryImpl T (OptionT (OracleComp spec'))),
      AnswersInOptQ (gchal ∘ₛ wireBridge I) Q A →
      ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
        (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
        (∀ a, AllGameQueries Q_in (Adv a)) →
        simulateQ gchal (P.eval w M ws Adv x q) = simulateQ gchal (R.eval Adv x)
  statelessQ : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat) (qOut : Nat),
    compQFit A Q R.init (.cons x .nil) →
    (∀ m t s, m < q → Q_in t → Reach (m + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m s b, m ≤ q → Reach m s →
      compQFit A Q R.finish (.cons s (.cons b .nil))) →
    R.totalQueries wt wsmp q ≤ qOut →
    ∀ (chal : QueryImpl T (OracleComp spec')),
      AnswersInQ (chal ∘ₛ wireBridge I) Q A →
      ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
        (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
        (∀ a, AllGameQueries Q_in (Adv a)) →
        simulateQ chal (P.eval w M ws Adv x q) = simulateQ chal (R.eval Adv x)
  statefulQ : ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {σ : Type}
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat) (qOut : Nat),
    compQFit A Q R.init (.cons x .nil) →
    (∀ m t s, m < q → Q_in t → Reach (m + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m s b, m ≤ q → Reach m s →
      compQFit A Q R.finish (.cons s (.cons b .nil))) →
    R.totalQueries wt wsmp q ≤ qOut →
    ∀ (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : Nat → σ → Prop),
      AnswersInSInvQ (chal ∘ₛ wireBridge I) Q wt A Inv →
      ∀ (s₀ : σ), Inv qOut s₀ →
      ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
        (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
        (∀ a, AllGameQueries Q_in (Adv a)) →
        (simulateQ chal (P.eval w M ws Adv x q)).run s₀ =
          (simulateQ chal (R.eval Adv x)).run s₀

/-- **`Q_in`-guarded simulation agreement (`SimAgrees35`), paired with `RedHolesR35`.** -/
abbrev SimAgrees35 (w : Nat) (M : RAMMacros) (A : AnsPred I) (Q_in : G.Domain → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : Nat → R.σ.denote → Prop) (P : OracleRAMTransducer) (x : rIn.denote) (q : Nat) :
    Prop :=
  SimAgreesQ w M A Q_in R ws Reach P x q

end Packaged

end Computational.Proofs.WordRAM.Compile.CompileSim
