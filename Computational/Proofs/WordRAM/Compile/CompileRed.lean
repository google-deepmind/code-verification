/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Compose
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Compiled  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.StatefulChal  -- proof-setup: allow-public-import

/-!
# The generic compiled transducer of a single-stage `CostedReduction`

Untrusted. Generic 3-phase compiler (`PhaseCode`, `compilePhase`, `DesSerOK`, `compileRed`,
`RedHolesR`, `compileRed_eval_eqR*`, `compileRed_descBits_le`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileRed

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr ramLoad
  OracleRAMTransducer TransducerWireSpec ramProgramBits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots FrameDiscipline wireSpec
  wireBridge AnsPred compSize gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Simulation (transducer_eval_eq_liftN)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup mkTransducer)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA answersIn_implA kernel_eq_liftN
  transducer_eval_eq_stateful_of_kernel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC ExtOKC compileComp compLen
  compReq CompXB GenOKC compileComp_ok)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum ramProgramBits_le_wide)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono)
open OracleComp OracleSpec

/-! ## 1. One phase: codec prefix, compiled body, codec suffix, `halt` -/

section Phase

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Codec code and layout of one phase: the deserialization prefix `pre`, the serialization
suffix `suf`, the halt registers, the body frame (`offs`, `dst`, `room`), and static time caps
for the prefix (`tPre`), the suffix (`tSuf`) and the body's extra time (`xMax`). -/
structure PhaseCode where
  pre : RAMProgram numRegs
  suf : RAMProgram numRegs
  ptr : Fin numRegs
  len : Fin numRegs
  offs : Slots
  dst : Nat
  room : Nat
  tPre : Nat
  tSuf : Nat
  xMax : Nat

/-- The phase program `pre ++ body ++ suf ++ [halt ptr len]`. -/
@[expose] def phaseProg (pc : PhaseCode) (body : List (RAMInstr numRegs)) : RAMProgram numRegs :=
  pc.pre ++ body ++ (pc.suf ++ [.halt pc.ptr pc.len])

/-- The compiled phase program for `cm`. -/
@[expose] def compilePhase (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) : RAMProgram numRegs :=
  phaseProg pc (compileComp w E EC cm pc.offs pc.dst pc.pre.length)

/-- Fuel of a phase: prefix, body (`B * cost + xMax`), suffix, and the final `halt`. -/
@[expose] def phaseFuel (B : Nat) (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) : Nat :=
  pc.tPre + (B * cm.cost + pc.xMax) + pc.tSuf + 1

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Codec obligation (Des/Ser hole) of one phase.** For the phase program `p` whose body has
length `lB`, on input `bs` from `snap`: the prefix (`[0, |pre|)`) loads and deserializes into a
`FramePre` frame for `ρ` (for every body-time head `≤ tB`), within `pc.tPre`; the suffix
(`[|pre| + lB, |pre| + lB + |suf|)`) runs within `tS` with `tS + hw ≤ pc.tSuf`; and every
frame-disciplined body exit is accepted by the suffix, whose halt output fits (`≤ hw` words) and is
`Rel`-related to `m v`. -/
@[expose] def DesSerOK (I : Iface S T) [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (pc : PhaseCode)
    (p : RAMProgram numRegs) (lB tB : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} (t : Ty S) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) : Prop :=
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
      PreS c' ∧
      MainSecurity.Fits w ((gS c').data.regs pc.ptr +
        MainSecurity.wordsFor w ((gS c').data.regs pc.len)) ∧
      MainSecurity.wordsFor w ((gS c').data.regs pc.len) ≤ hw ∧
      Rel (haltOut w pc.ptr pc.len (gS c'), haltSnap w pc.ptr pc.len (gS c')) (m v)

/-- **`PhaseOK` from a correct generator and the codec obligation.** -/
theorem phaseOK_of_genOKC {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req : Nat} {X : Env Γ → Nat} (hg : GenOKC w M enc A B g lB req X cm) (pc : PhaseCode)
    (hreq : req ≤ pc.room) (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (hX : X ρ ≤ pc.xMax) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hds : DesSerOK I w M enc pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB
      (B * cm.cost + pc.xMax) snap bs t ρ m Rel)
    (hfits : compFitsW w enc A cm ρ) :
    PhaseOK w M enc A (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      (pc.tPre + (B * cm.cost + pc.xMax) + pc.tSuf + 1) snap bs cm ρ m Rel := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  have hblk : BlockAt (phaseProg pc (g pc.offs pc.dst pc.pre.length)) pc.pre.length
      (g pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  have hok := (ok _ pc.offs pc.dst pc.room pc.pre.length hreq hblk).toCompOK
  have ht : time ρ ≤ B * cm.cost + pc.xMax := by have := htb ρ; omega
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  refine ⟨c0, pc.pre.length, lB, pc.suf.length, tP, tS, hw, gP, gS, pc.offs, pc.dst,
    pc.room, time, hb, PreS, pc.ptr, pc.len, hload, hP,
    Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hpre ht, hfits, hok, hS,
    ?_, by omega, fun v c' hpc hD => hsuf (time ρ) ht v c' hpc hD⟩
  simp only [phaseProg, List.append_assoc]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
    by omega]

end Phase

/-! ## 2. The generic compiled transducer -/

section Red

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Codec code of the three phases. -/
structure RedCode where
  init : PhaseCode
  step : PhaseCode
  fin : PhaseCode

/-- **The compiled transducer** of `R` at word size `w`, body time constant `28`. -/
@[expose] def compileRed (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) : OracleRAMTransducer :=
  mkTransducer (compilePhase w E EC rc.init R.init) (compilePhase w E EC rc.step R.handle)
    (compilePhase w E EC rc.fin R.finish) (phaseFuel 28 rc.init R.init)
    (phaseFuel 28 rc.step R.handle) (phaseFuel 28 rc.fin R.finish)

/-- Fuels of the compiled transducer: `tPre + (28 * cost + xMax) + tSuf + 1` per phase. -/
theorem compileRed_tInit (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) :
    (compileRed w E EC R rc).tInit =
      rc.init.tPre + (28 * R.init.cost + rc.init.xMax) + rc.init.tSuf + 1 := rfl

theorem compileRed_tStep (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) :
    (compileRed w E EC R rc).tStep =
      rc.step.tPre + (28 * R.handle.cost + rc.step.xMax) + rc.step.tSuf + 1 := rfl

theorem compileRed_tFin (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) :
    (compileRed w E EC R rc).tFin =
      rc.fin.tPre + (28 * R.finish.cost + rc.fin.xMax) + rc.fin.tSuf + 1 := rfl

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem phasesR_coups (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t,
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hstep : ∀ n t snap s, n < qFuel → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOK w M enc A handleP tStep snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ InvN n p.2 q.2))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOK w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl A) :
    Computational.Proofs.WordRAM.Compile.Simulation.Coup
        (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
          ws.cAIn.decodeOut p.1 = q.1 ∧ (InvN qFuel p.2 q.2 ∧ Reach qFuel q.2))
        (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
          (MainSecurity.evalRAMPhase (spec := wireSpec I) w M initP tInit
            (RAMSnapshot.empty numRegs) (ws.cIn.encode x)))
        (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
          (wireEval R.init (.cons x .nil))) ∧
    (∀ n t snap s, n < qFuel → (InvN (n + 1) snap s ∧ Reach (n + 1) s) →
      Computational.Proofs.WordRAM.Compile.Simulation.Coup
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ (InvN n p.2 q.2 ∧ Reach n q.2))
        (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
          (MainSecurity.evalRAMPhase (spec := wireSpec I) w M handleP tStep snap (ws.game.encQ t)))
        (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
          (((fun p => (Cd.rdec t p.1, p.2)) <$>
            wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil)))))) ∧
    (∀ n snap s b, n ≤ qFuel → (InvN n snap s ∧ Reach n s) →
      Computational.Proofs.WordRAM.Compile.Simulation.Coup
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
        (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
          (MainSecurity.evalRAMPhase (spec := wireSpec I) w M finishP tFin snap (ws.cAOut.encode b)))
        (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
          (wireEval R.finish (.cons s (.cons b .nil))))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hC := coup_restrict_map impl A hA _ _ _ (fun q : aIn.denote × R.σ.denote => Reach qFuel q.2)
      hRinit (phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hinit _ hA)
    rw [show (fun v : aIn.denote × R.σ.denote => v) = id from rfl, id_map] at hC
    exact hC.mono fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩
  · intro n t snap s hn hs
    exact (coup_restrict_map impl A hA _ _ _ (fun q : G.Range t × R.σ.denote => Reach n q.2)
      (hRstep n s hn hs.2 t) (phaseOK_coup w M enc A _ _ _ _ _ _ _ _ (hstep n t snap s hn hs.1 hs.2)
        _ hA)).mono fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩
  · intro n snap s b hn hs
    simpa [id_map] using phaseOK_coup w M enc A _ _ _ _ _ _ _ _ (hfin n snap s b hn hs.1 hs.2) _ hA

/-- **`transducer_eval_eq_phasesN` with a reachability invariant.** `Reach n s` is a fuel-indexed
invariant on DSL states, holding after init (at `qFuel`) and closed under the guarded support of
`R.handle` (from `n + 1` to `n`); the phase obligations are only required on reachable states. -/
theorem transducer_eval_eq_phasesR (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t,
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hstep : ∀ n t snap s, n < qFuel → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOK w M enc A handleP tStep snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ InvN n p.2 q.2))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOK w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    {ι' : Type} {spec' : OracleSpec ι'} (chal : QueryImpl T (OracleComp spec'))
    (hA : AnswersIn (chal ∘ₛ wireBridge I) A) :
    simulateQ chal ((mkTransducer initP handleP finishP tInit tStep tFin).eval w M ws Adv x qFuel) =
      simulateQ chal (R.eval Adv x) :=
  let ⟨h1, h2, h3⟩ := phasesR_coups R w M enc A initP handleP finishP tInit tStep tFin ws InvN
    Reach x qFuel hRinit hRstep hinit hstep hfin (chal ∘ₛ wireBridge I) hA
  transducer_eval_eq_liftN R (mkTransducer initP handleP finishP tInit tStep tFin) w M ws
    hbr chal (fun n snap s => InvN n snap s ∧ Reach n s) x qFuel h1 h2 h3 Adv hQ

/-- **Wire-kernel equality from reachability-form phase obligations**, for a generic wire
implementation `impl` answering inside `A` (`kernel_eq_liftN` with invariant `InvN ∧ Reach`). -/
theorem kernel_eq_phasesR (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t,
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hstep : ∀ n t snap s, n < qFuel → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOK w M enc A handleP tStep snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ InvN n p.2 q.2))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOK w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl A) :
    simulateQ impl ((mkTransducer initP handleP finishP tInit tStep tFin).evalKernel w M ws Adv x
      qFuel) = simulateQ impl (wireRedR R Adv x) :=
  let ⟨h1, h2, h3⟩ := phasesR_coups R w M enc A initP handleP finishP tInit tStep tFin ws InvN
    Reach x qFuel hRinit hRstep hinit hstep hfin impl hA
  kernel_eq_liftN R (mkTransducer initP handleP finishP tInit tStep tFin) w M ws impl
    (fun n snap s => InvN n snap s ∧ Reach n s) x qFuel h1 h2 h3 Adv hQ

/-- **`transducer_eval_eq_phasesR` against a stateful challenger** `chal : QueryImpl T (StateT σ _)`
answering (through the wire bridge) inside `A` from `Inv` states, from every `Inv` state. -/
theorem transducer_eval_eq_phasesR_stateful (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t,
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hstep : ∀ n t snap s, n < qFuel → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOK w M enc A handleP tStep snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ InvN n p.2 q.2))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOK w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hA : AnswersInSInv (chal ∘ₛ wireBridge I) A Inv) (s : σ) (hs : Inv s) :
    (simulateQ chal ((mkTransducer initP handleP finishP tInit tStep tFin).eval w M ws Adv x
      qFuel)).run s = (simulateQ chal (R.eval Adv x)).run s :=
  transducer_eval_eq_stateful_of_kernel R _ w M ws hbr A Adv x qFuel
    (kernel_eq_phasesR R w M enc A _ _ _ _ _ _ ws InvN Reach x qFuel hRinit hRstep hinit hstep hfin
      Adv hQ (implA I A) (answersIn_implA A)) chal Inv hA s hs

/-- **The named holes, reachability form.** As `RedHoles`, with a fuel-indexed reachability
invariant `Reach` on DSL states: the extra-time caps and the width obligations are only required
on reachable environments (and on states meeting the persistent-heap invariant `InvN`). -/
structure RedHolesR (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat) : Prop where
  /-- Expression hole code (H5). -/
  extOK : ExtOK w M enc 28 E
  /-- Computation hole code (H5), including the query template and its answer guard. -/
  extOKC : ExtOKC w M enc A 28 E EC
  /-- Extra-time derivations, bounded by the static cap of their phase on reachable inputs. -/
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ rc.init.xMax
  xStep : ∃ X, CompXB A E EC R.handle X ∧ ∀ n q snap s, n < qFuel → InvN (n + 1) snap s →
    Reach (n + 1) s → X (.cons s (.cons (Cd.qenc q) .nil)) ≤ rc.step.xMax
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b, n ≤ qFuel → InvN n snap s →
    Reach n s → X (.cons s (.cons b .nil)) ≤ rc.fin.xMax
  /-- The codec's frame windows cover the bodies' windows. -/
  reqInit : compReq E EC R.init ≤ rc.init.room
  reqStep : compReq E EC R.handle ≤ rc.step.room
  reqFin : compReq E EC R.finish ≤ rc.fin.room
  /-- Des/Ser of init: decode the input, encode `(aIn, σ)` with the invariant at `qFuel`. -/
  dsInit : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
    (28 * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
    (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
    (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
      ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2)
  /-- Des/Ser of handle: the invariant steps from `n + 1` to `n`. -/
  dsStep : ∀ n q snap s, n < qFuel → InvN (n + 1) snap s → Reach (n + 1) s →
    DesSerOK I w M enc rc.step (compilePhase w E EC rc.step R.handle) (compLen E EC R.handle)
      (28 * R.handle.cost + rc.step.xMax) snap (ws.game.encQ q)
      (.prod Cd.R R.σ) (.cons s (.cons (Cd.qenc q) .nil) : Env [R.σ, Cd.Q])
      (fun p => (Cd.rdec q p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range q × R.σ.denote) =>
        ws.game.decR q p.1 = r.1 ∧ InvN n p.2 r.2)
  /-- Des/Ser of finish: decode the adversary output, encode the result. -/
  dsFin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
    DesSerOK I w M enc rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
      (28 * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b)
      out (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
  /-- Width obligations (WidthOK) of the three bodies, on reachable environments. -/
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsStep : ∀ n q snap s, n < qFuel → InvN (n + 1) snap s → Reach (n + 1) s →
    compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc q) .nil))
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
    compFitsW w enc A R.finish (.cons s (.cons b .nil))
  /-- `Reach` holds after init and is closed under the guarded support of `R.handle`. -/
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t,
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2

/-- The three `PhaseOK` obligations extracted from `RedHolesR`. -/
theorem RedHolesR.phases {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {rc : RedCode}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop} {Reach : Nat → R.σ.denote → Prop}
    {x : rIn.denote} {qFuel : Nat}
    (h : RedHolesR w M enc A E EC R rc ws InvN Reach x qFuel) (hw : 23 * w + 30 ≤ 128 * 28) :
    PhaseOK w M enc A (compilePhase w E EC rc.init R.init) (phaseFuel 28 rc.init R.init)
        (RAMSnapshot.empty numRegs) (ws.cIn.encode x) R.init (.cons x .nil) id
        (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
          ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2) ∧
    (∀ n q snap s, n < qFuel → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOK w M enc A (compilePhase w E EC rc.step R.handle) (phaseFuel 28 rc.step R.handle)
        snap (ws.game.encQ q) R.handle (.cons s (.cons (Cd.qenc q) .nil))
        (fun p => (Cd.rdec q p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range q × R.σ.denote) =>
          ws.game.decR q p.1 = r.1 ∧ InvN n p.2 r.2)) ∧
    (∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOK w M enc A (compilePhase w E EC rc.fin R.finish) (phaseFuel 28 rc.fin R.finish)
        snap (ws.cAOut.encode b) R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) =>
          ws.cOut.decodeOut p.1 = o)) := by
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit
  obtain ⟨XS, hXS, hXSb⟩ := h.xStep
  obtain ⟨XF, hXF, hXFb⟩ := h.xFin
  exact ⟨phaseOK_of_genOKC (compileComp_ok E EC h.extOK h.extOKC le_rfl hw hXI) rc.init h.reqInit
      _ _ _ hXIb _ _ h.dsInit h.fitsInit,
    fun n q snap s hn hs hR => phaseOK_of_genOKC
      (compileComp_ok E EC h.extOK h.extOKC le_rfl hw hXS) rc.step h.reqStep _ _ _
      (hXSb n q snap s hn hs hR) _ _ (h.dsStep n q snap s hn hs hR)
      (h.fitsStep n q snap s hn hs hR),
    fun n snap s b hn hs hR => phaseOK_of_genOKC
      (compileComp_ok E EC h.extOK h.extOKC le_rfl hw hXF) rc.fin h.reqFin _ _ _
      (hXFb n snap s b hn hs hR) _ _ (h.dsFin n snap s b hn hs hR)
      (h.fitsFin n snap s b hn hs hR)⟩

/-- **I/O equality of the compiled transducer, reachability form.** -/
theorem compileRed_eval_eqR {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesR w M enc A E EC R rc ws InvN Reach x qFuel) (hw : 23 * w + 30 ≤ 128 * 28)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    {ι' : Type} {spec' : OracleSpec ι'} (chal : QueryImpl T (OracleComp spec'))
    (hA : AnswersIn (chal ∘ₛ wireBridge I) A) :
    simulateQ chal ((compileRed w E EC R rc).eval w M ws Adv x qFuel) =
      simulateQ chal (R.eval Adv x) :=
  let ⟨h1, h2, h3⟩ := h.phases hw
  transducer_eval_eq_phasesR R w M enc A _ _ _ _ _ _ ws hbr InvN Reach x qFuel
    h.reachInit h.reachStep h1 h2 h3 Adv hQ chal hA

/-- **I/O equality of the compiled transducer, reachability form, stateful challenger.** As
`compileRed_eval_eqR`, against every stateful challenger answering inside `A` on `Inv`, from every
`Inv` state. -/
theorem compileRed_eval_eqR_stateful {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesR w M enc A E EC R rc ws InvN Reach x qFuel) (hw : 23 * w + 30 ≤ 128 * 28)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hA : AnswersInSInv (chal ∘ₛ wireBridge I) A Inv) (s : σ) (hs : Inv s) :
    (simulateQ chal ((compileRed w E EC R rc).eval w M ws Adv x qFuel)).run s =
      (simulateQ chal (R.eval Adv x)).run s :=
  let ⟨h1, h2, h3⟩ := h.phases hw
  transducer_eval_eq_phasesR_stateful R w M enc A _ _ _ _ _ _ ws hbr InvN Reach x qFuel
    h.reachInit h.reachStep h1 h2 h3 Adv hQ chal Inv hA s hs

end Red

/-! ## 3. Description length -/

section Size

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

theorem compilePhase_length (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    (compilePhase w E EC pc cm).length =
      pc.pre.length + (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length +
        pc.suf.length + 1 := by
  simp only [compilePhase, phaseProg, List.length_append, List.length_singleton]
  omega

/-- Program bits from a length cap `L` and a wide-field cap `Wd` (small fields `≤ N`). -/
theorem ramProgramBits_le_caps {p : RAMProgram numRegs} {L N Wd : Nat} (hL : p.length ≤ L)
    (hW : wideSum N p ≤ Wd) :
    ramProgramBits p ≤ 28 * (L + 2) * bits (L + numRegs + N) + 5 * Wd := by
  have h := ramProgramBits_le_wide N p
  have hb : bits (p.length + numRegs + N) ≤ bits (L + numRegs + N) := bits_mono (by omega)
  have hm : 28 * (p.length + 2) * bits (p.length + numRegs + N) ≤
      28 * (L + 2) * bits (L + numRegs + N) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hb
  omega

/-- **Description length of the compiled transducer.** If the compiled body of every
computation has length `≤ cL * compSize` (`hlen`), each phase's codec code has length
`≤ cP` (`hpre`), each phase's `compSize` is `≤ K`, and each phase program has wide-field
cost `≤ Wd` at small-field cap `N` (`hwide`), then
`descBits ≤ 3 (28 (L + 2) bits (L + numRegs + N) + 5 Wd)` with `L = cP + cL K + 1`. -/
theorem compileRed_descBits_le (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) {cL cP K N Wd : Nat}
    (hlen : ∀ (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length ≤ cL * compSize cm)
    (hpre : ∀ pc ∈ [rc.init, rc.step, rc.fin], pc.pre.length + pc.suf.length ≤ cP)
    (hK : compSize R.init ≤ K ∧ compSize R.handle ≤ K ∧ compSize R.finish ≤ K)
    (hwide : wideSum N (compilePhase w E EC rc.init R.init) ≤ Wd ∧
      wideSum N (compilePhase w E EC rc.step R.handle) ≤ Wd ∧
      wideSum N (compilePhase w E EC rc.fin R.finish) ≤ Wd) :
    (compileRed w E EC R rc).descBits ≤
      3 * (28 * (cP + cL * K + 1 + 2) * bits (cP + cL * K + 1 + numRegs + N) + 5 * Wd) := by
  have hL : ∀ (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      pc.pre.length + pc.suf.length ≤ cP → compSize cm ≤ K →
      (compilePhase w E EC pc cm).length ≤ cP + cL * K + 1 := by
    intro pc Γ t cm hp hk
    rw [compilePhase_length]
    have := hlen pc cm
    have : cL * compSize cm ≤ cL * K := Nat.mul_le_mul_left _ hk
    omega
  have h1 := ramProgramBits_le_caps (hL rc.init R.init (hpre _ (by simp)) hK.1) hwide.1
  have h2 := ramProgramBits_le_caps (hL rc.step R.handle (hpre _ (by simp)) hK.2.1) hwide.2.1
  have h3 := ramProgramBits_le_caps (hL rc.fin R.finish (hpre _ (by simp)) hK.2.2) hwide.2.2
  simp only [OracleRAMTransducer.descBits, compileRed, mkTransducer]
  omega

end Size

end Computational.Proofs.WordRAM.Compile.CompileRed
