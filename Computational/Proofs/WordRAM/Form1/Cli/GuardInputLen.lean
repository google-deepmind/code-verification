/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM -- proof-setup: allow-public-import (ModelPrimArgs, modelCls in API)
public import Computational.Proofs.WordRAM.Form1.ModelRunSim -- proof-setup: allow-public-import (SimBound in API)
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import (AllGameQueries in API)

/-!
# Untrusted input-length guard for 1-stage word-RAM transducers (`guardInputLen`, SC6)

Untrusted. `CliAdapterRAMOK` conjunct 3 (`Specifications/LibsignalCli/HeadlineRAM.lean`) quantifies
over **all** source adversaries `A` within the per-kind query counts `cnt i`, without assuming
`AllGameQueriesFit n (A ())`. For an unguarded compiled transducer, an adversary query `t` with
`HB * w < |game.encQ t| < 2 ^ w` passes `ramLoad` and overwrites the heap, so `RedHolesRB` cannot
hold at `Q_in := fun _ => True`.

`guardInputLen n R` wraps any `R : OracleRAMTransducer` with three fresh status/scratch registers
(`rZ = R.r`, `rLen = R.r + 1`, `rOk = R.r + 2`) and zero TCB changes:
* `initP'` sets `regs[rOk] := 1` (1 step) and runs `R.initP` shifted by `+1`; if `R.initP` faults
  or times out, `evalRAMPhase` resets the snapshot to `RAMSnapshot.empty`, leaving `regs[rOk] = 0`;
* `handleP'` checks `regs[rOk] ≠ 0` and `mem[0] ≤ n` (`mem[0] = |bs|` installed by `ramLoad`) in 5
  pure instructions; if either check fails (or `ramLoad` itself faults on `|bs| ≥ 2 ^ w`), the
  phase faults with **0 oracle queries**, resetting the snapshot to `RAMSnapshot.empty` where
  `regs[rOk] = 0` poisons all subsequent `handleP'` and `finishP'` calls;
* `finishP'` checks `regs[rOk] ≠ 0` in 2 pure instructions before running `R.finishP` shifted by
  `+2`, faulting with **0 oracle queries** when poisoned.

Main results:
* **All-adversary query dominance**: for **every** `R`, `wd`, `n`, `M`, `wt` (with `unifBridge`)
  and **every** `Adv` (without `AllGameQueriesFit`), both `SimBound` (class 1) and any non-coin
  `IsQueryBoundP` of `simulateQ (MP.sim W) ((guardInputLen n R).eval … Adv x qFuel)` are bounded
  by those of `R.eval … (fun a => clampFit wt.game n wt.cAOut.defaultVal (Adv a)) x qFuel`, where
  `clampFit` aborts to `defaultVal` at the first oversize query and therefore unconditionally
  satisfies `AllGameQueries (fun t => (wt.game.encQ t).length ≤ n)` while preserving every
  `IsQueryBoundP` of `Adv`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCond RAMInstr RAMProgram RAMData RAMCfg RAMStep RAMMacros
  RAMSnapshot GameWireCodec WireCodec TargetWireBridge TransducerWireSpec OracleRAMTransducer
  stepFuel runnerIOK wordsFor packBits unpackWords writeWords ramLiftCoins ramStep ramInstrPreCost
  ramStepWithin ramRunWithin ramLoad ramRunPhase evalRAMPhase runRAMHandleLoop)
open _root_.MainSecurity.RAMBound (unifBridge)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs modelCls)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim run_simulateQ_cntSim_query_bind
  run_simulateQ_cntSim_eq isQueryBoundP_bind_congr_of_imp)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)

namespace Computational.Proofs.WordRAM.Form1.Cli.GuardInputLen

/-! ## 3. The `guardInputLen` transducer combinator -/

/-- Scratch register `r` (holds `0` or `n`). -/
@[expose] def rZ (r : Nat) : Fin (r + 3) := ⟨r, by omega⟩

/-- Scratch register `r + 1` (holds `mem[0] = |bs|`). -/
@[expose] def rLen (r : Nat) : Fin (r + 3) := ⟨r + 1, by omega⟩

/-- Poison/live status register `r + 2` (`1` = healthy, `0` = poisoned). -/
@[expose] def rOk (r : Nat) : Fin (r + 3) := ⟨r + 2, by omega⟩

@[simp] theorem rOk_ne_rZ (r : Nat) : rOk r ≠ rZ r := by
  intro h; have := congrArg Fin.val h; simp [rOk, rZ] at this

@[simp] theorem rZ_ne_rOk (r : Nat) : rZ r ≠ rOk r := Ne.symm (rOk_ne_rZ r)

@[simp] theorem rOk_ne_rLen (r : Nat) : rOk r ≠ rLen r := by
  intro h; have := congrArg Fin.val h; simp [rOk, rLen] at this

@[simp] theorem rLen_ne_rOk (r : Nat) : rLen r ≠ rOk r := Ne.symm (rOk_ne_rLen r)

@[simp] theorem rLen_ne_rZ (r : Nat) : rLen r ≠ rZ r := by
  intro h; have := congrArg Fin.val h; simp [rLen, rZ] at this

@[simp] theorem rZ_ne_rLen (r : Nat) : rZ r ≠ rLen r := Ne.symm (rLen_ne_rZ r)

/-- Lift a `RAMInstr r` into `RAMInstr (r + 3)` and shift all jump/branch targets by `k`. -/
@[expose] def shiftInstr {r : Nat} (k : Nat) : RAMInstr r → RAMInstr (r + 3)
  | .const d v => .const (Fin.castAdd 3 d) v
  | .copy d s => .copy (Fin.castAdd 3 d) (Fin.castAdd 3 s)
  | .bin f d i j => .bin f (Fin.castAdd 3 d) (Fin.castAdd 3 i) (Fin.castAdd 3 j)
  | .load d a => .load (Fin.castAdd 3 d) (Fin.castAdd 3 a)
  | .store a s => .store (Fin.castAdd 3 a) (Fin.castAdd 3 s)
  | .jump t => .jump (k + t)
  | .branch (.eq i j) t => .branch (.eq (Fin.castAdd 3 i) (Fin.castAdd 3 j)) (k + t)
  | .branch (.lt i j) t => .branch (.lt (Fin.castAdd 3 i) (Fin.castAdd 3 j)) (k + t)
  | .rand d s => .rand (Fin.castAdd 3 d) (Fin.castAdd 3 s)
  | .query p l o m => .query (Fin.castAdd 3 p) (Fin.castAdd 3 l) (Fin.castAdd 3 o) (Fin.castAdd 3 m)
  | .macro id p l o m =>
      .macro id (Fin.castAdd 3 p) (Fin.castAdd 3 l) (Fin.castAdd 3 o) (Fin.castAdd 3 m)
  | .halt p l => .halt (Fin.castAdd 3 p) (Fin.castAdd 3 l)

/-- Lift and PC-shift a program by `k`. -/
@[expose] def shiftProg {r : Nat} (k : Nat) (p : RAMProgram r) : RAMProgram (r + 3) :=
  p.map (shiftInstr k)

/-- Guarded init program: sets `regs[rOk] := 1` and runs `R.initP`. -/
@[expose] def guardInitP (R : OracleRAMTransducer) : RAMProgram (R.r + 3) :=
  [.const (rOk R.r) 1] ++ shiftProg 1 R.initP

/-- Guarded handle program: faults in `≤ 5` pure instructions (0 queries) if `regs[rOk] = 0` or
`mem[0] > n`, and otherwise runs `R.handleP`. -/
@[expose] def guardHandleP (n : Nat) (R : OracleRAMTransducer) : RAMProgram (R.r + 3) :=
  let faultPC := 5 + R.handleP.length
  [.const (rZ R.r) 0,
   .branch (.eq (rOk R.r) (rZ R.r)) faultPC,
   .load (rLen R.r) (rZ R.r),
   .const (rZ R.r) n,
   .branch (.lt (rZ R.r) (rLen R.r)) faultPC] ++ shiftProg 5 R.handleP

/-- Guarded finish program: faults in `≤ 2` pure instructions (0 queries) if `regs[rOk] = 0`, and
otherwise runs `R.finishP`. -/
@[expose] def guardFinishP (R : OracleRAMTransducer) : RAMProgram (R.r + 3) :=
  let faultPC := 2 + R.finishP.length
  [.const (rZ R.r) 0,
   .branch (.eq (rOk R.r) (rZ R.r)) faultPC] ++ shiftProg 2 R.finishP

/-- **Input-length guarded transducer**: wraps `R` so any oversize game query (`|encQ t| > n`)
halts/faults with 0 oracle queries and poisons `rOk := 0` for the remainder of the run. -/
@[expose] def guardInputLen (n : Nat) (R : OracleRAMTransducer) : OracleRAMTransducer where
  r := R.r + 3
  initP := guardInitP R
  handleP := guardHandleP n R
  finishP := guardFinishP R
  tInit := R.tInit + 1
  tStep := R.tStep + 5
  tFin := R.tFin + 2
  tStepK := R.tStepK.map (· + 5)

@[simp] theorem guardInputLen_tStepK_length (n : Nat) (R : OracleRAMTransducer) :
    (guardInputLen n R).tStepK.length = R.tStepK.length :=
  List.length_map _

theorem getD_map_add_five (l : List Nat) (k d : Nat) :
    (l.map (· + 5)).getD k (d + 5) = l.getD k d + 5 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

/-- `stepFuel` of `guardInputLen n R` is `stepFuel` of `R` plus `5` for every query `t`. -/
theorem stepFuel_guardInputLen {ιG : Type} {G : OracleSpec ιG} (w n : Nat)
    (R : OracleRAMTransducer) (game : GameWireCodec G) (t : G.Domain) :
    stepFuel w (guardInputLen n R).tStep (guardInputLen n R).tStepK game t =
      stepFuel w R.tStep R.tStepK game t + 5 := by
  simp only [guardInputLen, stepFuel]
  cases h : R.tStepK with
  | nil => rfl
  | cons a l =>
    simp only [List.map_cons]
    have hget := getD_map_add_five (a :: l) (game.kind t) R.tStep
    simp only [List.map_cons] at hget
    rw [hget]
    omega

/-! ## 4. Shifted-program step simulation and poisoned/oversize 0-query faults -/

section PhaseSim

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Project a `(r + 3)`-register snapshot onto its low `r` registers. -/
@[expose] def projSnap {r : Nat} (s : RAMSnapshot (r + 3)) : RAMSnapshot r where
  data := ⟨fun i => s.data.regs (Fin.castAdd 3 i), s.data.mem⟩
  touched := s.touched

/-- Healthy snapshot relation: `s'` projects to `s` and has `rOk = 1`. -/
@[expose] def SnapRel {r : Nat} (s' : RAMSnapshot (r + 3)) (s : RAMSnapshot r) : Prop :=
  (∀ i : Fin r, s'.data.regs (Fin.castAdd 3 i) = s.data.regs i) ∧
  s'.data.regs (rOk r) = 1 ∧
  s'.data.mem = s.data.mem ∧
  s'.touched = s.touched

/-- Running configuration relation at PC/time shift `k`. -/
@[expose] def CfgRel {r : Nat} (k : Nat) (c' : RAMCfg (r + 3)) (c : RAMCfg r) : Prop :=
  c'.pc = k + c.pc ∧
  (∀ i : Fin r, c'.data.regs (Fin.castAdd 3 i) = c.data.regs i) ∧
  c'.data.regs (rOk r) = 1 ∧
  c'.data.mem = c.data.mem ∧
  c'.time = k + c.time ∧
  c'.queries = c.queries ∧
  c'.touched = c.touched

theorem castAdd3_ne_rOk {r : Nat} (d : Fin r) : Fin.castAdd 3 d ≠ rOk r := by
  intro h
  have := congrArg Fin.val h
  simp [rOk] at this
  omega

theorem castAdd3_inj {r : Nat} {i j : Fin r} (h : Fin.castAdd 3 i = Fin.castAdd 3 j) : i = j := by
  ext; simpa [Fin.castAdd] using congrArg Fin.val h

theorem set_castAdd3_rel {r : Nat} {d' : RAMData (r + 3)} {d : RAMData r}
    (hregs : ∀ i : Fin r, d'.regs (Fin.castAdd 3 i) = d.regs i)
    (hok : d'.regs (rOk r) = 1) (hmem : d'.mem = d.mem) (j : Fin r) (v : Nat) :
    (∀ i : Fin r, (d'.set (Fin.castAdd 3 j) v).regs (Fin.castAdd 3 i) = (d.set j v).regs i) ∧
      (d'.set (Fin.castAdd 3 j) v).regs (rOk r) = 1 ∧
      (d'.set (Fin.castAdd 3 j) v).mem = (d.set j v).mem := by
  refine ⟨fun i => ?_, ?_, hmem⟩
  · simp only [RAMData.set, Function.update_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : Fin.castAdd 3 i ≠ Fin.castAdd 3 j := fun h => hij (castAdd3_inj h)
      simp [hij, hij', hregs i]
  · simp [RAMData.set, Ne.symm (castAdd3_ne_rOk j), hok]

theorem ramInstrPreCost_shift {r : Nat} (w : Nat) (M : RAMMacros) (k : Nat) (ins : RAMInstr r)
    {regs' : Fin (r + 3) → Nat} {regs : Fin r → Nat}
    (hregs : ∀ i : Fin r, regs' (Fin.castAdd 3 i) = regs i) :
    ramInstrPreCost w M (shiftInstr k ins) regs' = ramInstrPreCost w M ins regs := by
  cases ins with
  | branch c _ => cases c <;> rfl
  | query _ len _ _ => simp [shiftInstr, ramInstrPreCost, hregs len]
  | «macro» _ _ len _ _ => simp [shiftInstr, ramInstrPreCost, hregs len]
  | halt _ len => simp [shiftInstr, ramInstrPreCost, hregs len]
  | _ => rfl

/-- One guarded step of `hdr ++ shiftProg k p` (with `hdr.length = k`) simulates `p` in lockstep. -/
theorem ramRunWithin_const_ok {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (maxTime f : Nat) (c : RAMCfg r) (d : Fin r) (v : Nat)
    (hp : p[c.pc]? = some (.const d v)) (hv : Fits w v) (ht : c.time + 1 ≤ maxTime) :
    ramRunWithin (spec := spec) w M p maxTime (f + 1) c =
      ramRunWithin (spec := spec) w M p maxTime f
        { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 } := by
  simp [ramRunWithin, ramStepWithin, ramInstrPreCost, ramStep, hp, hv, ht]

theorem ramRunWithin_const_fault {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (maxTime f : Nat) (c : RAMCfg r) (d : Fin r) (v : Nat)
    (hp : p[c.pc]? = some (.const d v)) (hv : ¬ Fits w v) :
    ramRunWithin (spec := spec) w M p maxTime (f + 1) c = pure none := by
  by_cases ht : c.time + 1 ≤ maxTime <;>
    simp [ramRunWithin, ramStepWithin, ramInstrPreCost, ramStep, hp, hv, ht]

theorem ramRunWithin_load_ok {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (maxTime f : Nat) (c : RAMCfg r) (d a : Fin r)
    (hp : p[c.pc]? = some (.load d a)) (ht : c.time + 1 ≤ maxTime) :
    ramRunWithin (spec := spec) w M p maxTime (f + 1) c =
      ramRunWithin (spec := spec) w M p maxTime f
        { c with pc := c.pc + 1
                 data := c.data.set d (c.data.mem (c.data.regs a))
                 time := c.time + 1
                 touched := insert (c.data.regs a) c.touched } := by
  simp [ramRunWithin, ramStepWithin, ramInstrPreCost, ramStep, hp, ht]

theorem ramRunWithin_branch_eq_ok {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (maxTime f : Nat) (c : RAMCfg r) (i j : Fin r) (t : Nat)
    (hp : p[c.pc]? = some (.branch (.eq i j) t)) (ht : c.time + 1 ≤ maxTime) :
    ramRunWithin (spec := spec) w M p maxTime (f + 1) c =
      ramRunWithin (spec := spec) w M p maxTime f
        { c with pc := if c.data.regs i = c.data.regs j then t else c.pc + 1
                 time := c.time + 1 } := by
  simp [ramRunWithin, ramStepWithin, ramInstrPreCost, ramStep, hp, ht]

theorem ramRunWithin_branch_lt_ok {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (maxTime f : Nat) (c : RAMCfg r) (i j : Fin r) (t : Nat)
    (hp : p[c.pc]? = some (.branch (.lt i j) t)) (ht : c.time + 1 ≤ maxTime) :
    ramRunWithin (spec := spec) w M p maxTime (f + 1) c =
      ramRunWithin (spec := spec) w M p maxTime f
        { c with pc := if c.data.regs i < c.data.regs j then t else c.pc + 1
                 time := c.time + 1 } := by
  simp [ramRunWithin, ramStepWithin, ramInstrPreCost, ramStep, hp, ht]

theorem ramRunWithin_none {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (maxTime f : Nat) (c : RAMCfg r) (hp : p[c.pc]? = none) :
    ramRunWithin (spec := spec) w M p maxTime f c = pure none := by
  cases f <;> simp [ramRunWithin, ramStepWithin, hp]

/-- `guardHandleP` returns `pure none` whenever `regs[rOk] = 0` or `n < bs.length`. -/
theorem ramRunPhase_guardHandleP_poison_or_long (w n : Nat) (M : RAMMacros)
    (R : OracleRAMTransducer) (fuel : Nat) (snap : RAMSnapshot (R.r + 3)) (bs : List Bool)
    (h : snap.data.regs (rOk R.r) = 0 ∨ n < bs.length) :
    ramRunPhase (spec := spec) w M (guardHandleP n R) fuel snap bs = pure none := by
  unfold ramRunPhase
  dsimp only [ramLoad]
  split_ifs with hfit
  · have hw0 : Fits w 0 := Nat.pos_of_ne_zero (by positivity)
    have hp0 : (guardHandleP n R)[0]? = some (.const (rZ R.r) 0) := rfl
    have hp1 : (guardHandleP n R)[1]? =
        some (.branch (.eq (rOk R.r) (rZ R.r)) (5 + R.handleP.length)) := rfl
    have hp_end : (guardHandleP n R)[5 + R.handleP.length]? = none :=
      List.getElem?_eq_none (by simp [guardHandleP, shiftProg]; omega)
    by_cases hok0 : snap.data.regs (rOk R.r) = 0
    · rcases fuel with _ | _ | f2
      · rfl
      · dsimp only
        simp [ramRunWithin, ramStepWithin, hp0, ramInstrPreCost, ramStep, hw0]
      · dsimp only
        rw [ramRunWithin_const_ok w M (guardHandleP n R) (f2 + 2) (f2 + 1) _ _ _ hp0 hw0 (by dsimp; omega),
            ramRunWithin_branch_eq_ok w M (guardHandleP n R) (f2 + 2) f2 _ _ _ _ hp1 (by dsimp; omega)]
        exact ramRunWithin_none w M (guardHandleP n R) (f2 + 2) f2 _ (by simp [RAMData.set, hok0, hp_end])
    · have hlong : n < bs.length := h.resolve_left hok0
      have hfitn : Fits w n := Nat.lt_trans hlong hfit.1
      have hmem0 : writeWords snap.data.mem 0 (bs.length :: packBits w bs) 0 = bs.length := by
        simp [writeWords]
      have hp2 : (guardHandleP n R)[2]? = some (.load (rLen R.r) (rZ R.r)) := rfl
      have hp3 : (guardHandleP n R)[3]? = some (.const (rZ R.r) n) := rfl
      have hp4 : (guardHandleP n R)[4]? =
          some (.branch (.lt (rZ R.r) (rLen R.r)) (5 + R.handleP.length)) := rfl
      have hne1 : Function.update snap.data.regs (rZ R.r) 0 (rOk R.r) ≠ 0 := by
        simpa using hok0
      rcases fuel with _ | _ | _ | _ | _ | f5
      · rfl
      · dsimp only
        simp [ramRunWithin, ramStepWithin, hp0, ramInstrPreCost, ramStep, hw0]
      · dsimp only
        rw [ramRunWithin_const_ok w M (guardHandleP n R) 2 1 _ _ _ hp0 hw0 (by dsimp; omega),
            ramRunWithin_branch_eq_ok w M (guardHandleP n R) 2 0 _ _ _ _ hp1 (by dsimp; omega)]
        rfl
      · dsimp only
        rw [ramRunWithin_const_ok w M (guardHandleP n R) 3 2 _ _ _ hp0 hw0 (by dsimp; omega),
            ramRunWithin_branch_eq_ok w M (guardHandleP n R) 3 1 _ _ _ _ hp1 (by dsimp; omega)]
        simp only [RAMData.set, Function.update_self, hne1, ↓reduceIte]
        rw [ramRunWithin_load_ok w M (guardHandleP n R) 3 0 _ _ _ hp2 (by dsimp; omega)]
        rfl
      · dsimp only
        rw [ramRunWithin_const_ok w M (guardHandleP n R) 4 3 _ _ _ hp0 hw0 (by dsimp; omega),
            ramRunWithin_branch_eq_ok w M (guardHandleP n R) 4 2 _ _ _ _ hp1 (by dsimp; omega)]
        simp only [RAMData.set, Function.update_self, hne1, ↓reduceIte]
        rw [ramRunWithin_load_ok w M (guardHandleP n R) 4 1 _ _ _ hp2 (by dsimp; omega),
            ramRunWithin_const_ok w M (guardHandleP n R) 4 0 _ _ _ hp3 hfitn (by dsimp; omega)]
        rfl
      · dsimp only
        rw [ramRunWithin_const_ok w M (guardHandleP n R) (f5 + 5) (f5 + 4) _ _ _ hp0 hw0 (by dsimp; omega),
            ramRunWithin_branch_eq_ok w M (guardHandleP n R) (f5 + 5) (f5 + 3) _ _ _ _ hp1 (by dsimp; omega)]
        simp only [RAMData.set, Function.update_self, hne1, ↓reduceIte]
        rw [ramRunWithin_load_ok w M (guardHandleP n R) (f5 + 5) (f5 + 2) _ _ _ hp2 (by dsimp; omega)]
        simp only [RAMData.set, Function.update_self, hmem0]
        rw [ramRunWithin_const_ok w M (guardHandleP n R) (f5 + 5) (f5 + 1) _ _ _ hp3 hfitn (by dsimp; omega),
            ramRunWithin_branch_lt_ok w M (guardHandleP n R) (f5 + 5) f5 _ _ _ _ hp4 (by dsimp; omega)]
        exact ramRunWithin_none w M (guardHandleP n R) (f5 + 5) f5 _
          (by simp [RAMData.set, hlong, hp_end])
  · rfl

/-- `guardFinishP` returns `pure none` whenever `regs[rOk] = 0`. -/
theorem ramRunPhase_guardFinishP_poison (w : Nat) (M : RAMMacros)
    (R : OracleRAMTransducer) (fuel : Nat) (snap : RAMSnapshot (R.r + 3)) (bs : List Bool)
    (hok0 : snap.data.regs (rOk R.r) = 0) :
    ramRunPhase (spec := spec) w M (guardFinishP R) fuel snap bs = pure none := by
  unfold ramRunPhase
  dsimp only [ramLoad]
  split_ifs with hfit
  · have hw0 : Fits w 0 := Nat.pos_of_ne_zero (by positivity)
    have hp0 : (guardFinishP R)[0]? = some (.const (rZ R.r) 0) := rfl
    have hp1 : (guardFinishP R)[1]? =
        some (.branch (.eq (rOk R.r) (rZ R.r)) (2 + R.finishP.length)) := rfl
    have hp_end : (guardFinishP R)[2 + R.finishP.length]? = none :=
      List.getElem?_eq_none (by simp [guardFinishP, shiftProg]; omega)
    rcases fuel with _ | _ | f2
    · rfl
    · dsimp only
      simp [ramRunWithin, ramStepWithin, hp0, ramInstrPreCost, ramStep, hw0]
    · dsimp only
      rw [ramRunWithin_const_ok w M (guardFinishP R) (f2 + 2) (f2 + 1) _ _ _ hp0 hw0 (by dsimp; omega),
          ramRunWithin_branch_eq_ok w M (guardFinishP R) (f2 + 2) f2 _ _ _ _ hp1 (by dsimp; omega)]
      exact ramRunWithin_none w M (guardFinishP R) (f2 + 2) f2 _
        (by simp [RAMData.set, hok0, hp_end])
  · rfl

end PhaseSim

end Computational.Proofs.WordRAM.Form1.Cli.GuardInputLen
