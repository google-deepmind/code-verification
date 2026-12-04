/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.LiftModelCaps  -- proof-setup: allow-public-import liftRestRed, BridgeCompatJ and modelE appear in exported signatures
public import Computational.Proofs.WordRAM.Form1.LiftCapTransfer2  -- proof-setup: allow-public-import capQ and RedHoles2NYB appear in exported signatures
public import Computational.Proofs.WordRAM.Form1.KindFuelSim  -- proof-setup: allow-public-import withKindFuels and PhaseOKG appear in exported signatures
public import Computational.Proofs.WordRAM.Form1.QueryCountSim  -- proof-setup: allow-public-import countImpl appears in exported signatures

/-!
# Fuel-truncated adversary transfer, `withKindFuels` bridge, and `addRest` `Φ` trick (SC1)

Untrusted, proofs only. Generic Form-1 query-bound and `SimBound` transfer helpers for transducers
whose callers do **not** have a total game-query bound `qFuel` on the source adversary `Adv` (e.g.
`CliAdapterRAMOK`, where the sum of per-kind bounds can exceed `qTot`) and/or attach per-kind
handler fuels via `KindFuel.withKindFuels` over `J = Iface.addRest (withOpQ …) Rt`:

1. **`truncGame dflt oa fuel`**: truncates an adversary tree `oa` after `fuel` `.inr` game queries
   (returning `pure dflt`, while forwarding `.inl` coin queries without consuming fuel).
   * `runRAMHandleLoop_truncGame`, `evalKernel_truncGame`, `eval_truncGame`: `Rram.eval … qFuel`
     is unchanged when `Adv` is replaced by `truncGame wt.cAOut.defaultVal (Adv ·) qFuel`.
   * `isQueryBoundP_truncGame_isRight`: the truncated tree satisfies `isRight ≤ fuel`.
   * `allGameQueries_truncGame`, `isQueryBoundP_truncGame_of`: preserves `AllGameQueries Q_in` and
     every `IsQueryBoundP _ P k` (e.g. per-kind source bounds).
2. **Stateless `countImpl` guard & kernel-level `IsQueryBoundP` transfer**:
   * `answersInSInv_countImpl`: stateless answer-support validity `himpl` on `ans` discharges
     `AnswersInSInv (((countImpl p) ∘ₛ ans) ∘ₛ wireBridge J) A (fun _ => True)`.
   * `isQueryBoundP_of_kernel_eq`, `isQueryBoundP_of_kernel_eq_liftRest`: transfers any `p`-bound
     from `R.eval` to `simulateQ ans (Rram.eval …)` for any `Rram` (including `withKindFuels`).
   * `withKindFuels_compileRedB_kernel_eq_of_phases`: `implA` kernel equality for
     `withKindFuels (compileRedB …) ks` from per-query `fS t ≤ stepFuel`.
   * `modelRun_of_kernel_eq_liftRest_trunc`: one-stop `MP.run` query-bound transfer with **no**
     `hQ` bound on `Adv`, discharging the primitive `SimBound` from `1x` `R.totalCost qFuel ≤ c`
     and leaving class `0` (`W` cap `qW`) arbitrary via `modelRun_isQueryBoundP_of_sim_prim`.
3. **`liftRest2_capQ_stage2_isQueryBoundP`**: the two-stage capped `Φ`-trick transfer over
   `liftRestRed2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.TruncKindTransfer

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot GameWireCodec WireCodec
  OracleRAMTransducer TransducerWireSpec TwoStageWireSpec runRAMHandleLoop stepFuel capQ)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction TwoStageCostedReduction)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs modelCls)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl withOpQ liftRed AnsOK
  simulateQ_liftRed_eval RestQ Iface.addRest inlRed_eval)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge wireEval AnsPred
  gsupp)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA answersIn_implA
  transducer_eval_eq_stateful_of_kernel)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compileRedB AllGameQueries)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B RedHoles2NYB)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso eval_transport)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ liftRestRed liftRestRed2
  liftRest2_capQ_game_eq)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindFuelSim (kernel_eq_phasesR_qIn_kind)
open Computational.Proofs.WordRAM.Form1.QueryCountSim (countImpl run_simulateQ_countImpl_query_bind)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (simBound_of_isQueryBoundP)
open Computational.Proofs.WordRAM.Form1.LiftCapTransfer2 (onR isQueryBoundP_bind_of_zero
  isQueryBoundP_of_bind_of_zero)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (liftRed_modelCls1_bound)

/-! ## 1. Fuel-truncating an adversary tree (`truncGame`) -/

section TruncGame

variable {ιG α : Type} {G : OracleSpec ιG}

/-- Truncate `oa : OracleComp (unifSpec + G) α` after `fuel` `.inr` game queries (returning
`pure dflt` on exhaustion, while forwarding `.inl` coin queries without consuming fuel). -/
@[expose] def truncGame (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ℕ → OracleComp (unifSpec + G) α :=
  OracleComp.construct
    (C := fun _ => ℕ → OracleComp (unifSpec + G) α)
    (fun b _ => pure b)
    (fun q _ rec fuel =>
      match q with
      | .inl u =>
          (liftM ((unifSpec + G).query (.inl u)) :
            OracleComp (unifSpec + G) (unifSpec.Range u)) >>= fun r => rec r fuel
      | .inr t =>
          match fuel with
          | 0 => pure dflt
          | fuel' + 1 =>
              (liftM ((unifSpec + G).query (.inr t)) :
                OracleComp (unifSpec + G) (G.Range t)) >>= fun r => rec r fuel')
    oa

@[simp] theorem truncGame_pure (dflt b : α) (fuel : ℕ) :
    truncGame (G := G) dflt (pure b) fuel = pure b := by
  simp [truncGame]

@[simp] theorem truncGame_inl (dflt : α) (u : unifSpec.Domain)
    (mx : (unifSpec + G).Range (.inl u) → OracleComp (unifSpec + G) α) (fuel : ℕ) :
    truncGame dflt (liftM ((unifSpec + G).query (.inl u)) >>= mx) fuel =
      (liftM ((unifSpec + G).query (.inl u)) >>= fun r => truncGame dflt (mx r) fuel) := by
  simp [truncGame]

@[simp] theorem truncGame_inr_zero (dflt : α) (t : G.Domain)
    (mx : (unifSpec + G).Range (.inr t) → OracleComp (unifSpec + G) α) :
    truncGame dflt (liftM ((unifSpec + G).query (.inr t)) >>= mx) 0 = pure dflt := by
  simp [truncGame]

@[simp] theorem truncGame_inr_succ (dflt : α) (t : G.Domain)
    (mx : (unifSpec + G).Range (.inr t) → OracleComp (unifSpec + G) α) (fuel : ℕ) :
    truncGame dflt (liftM ((unifSpec + G).query (.inr t)) >>= mx) (fuel + 1) =
      (liftM ((unifSpec + G).query (.inr t)) >>= fun r => truncGame dflt (mx r) fuel) := by
  simp [truncGame]

/-- **`runRAMHandleLoop` ignores game queries beyond `fuel`.** -/
theorem runRAMHandleLoop_truncGame {ιW : Type} {W_chal : OracleSpec ιW}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec α) (oa : OracleComp (unifSpec + G) α)
    (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
        (truncGame cAOut.defaultVal oa fuel) fuel snap =
      runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa fuel snap := by
  induction oa using OracleComp.inductionOn generalizing fuel snap with
  | pure b => simp [runRAMHandleLoop]
  | query_bind q mx ih =>
    rcases q with u | t
    · rw [truncGame_inl]
      simp only [runRAMHandleLoop, construct_query_bind]
      exact bind_congr fun r => ih r fuel snap
    · cases fuel with
      | zero =>
        rw [truncGame_inr_zero]
        simp [runRAMHandleLoop]
      | succ fuel' =>
        rw [truncGame_inr_succ]
        simp only [runRAMHandleLoop, construct_query_bind]
        exact bind_congr fun p => ih (game.decR t p.1) fuel' p.2

/-- **`evalKernel` is unchanged under `truncGame` at `qFuel`.** -/
theorem evalKernel_truncGame {ιW ιT : Type} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (Rram : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TransducerWireSpec G W_chal T In aIn α Out)
    (Adv : aIn → OracleComp (unifSpec + G) α) (x : In) (qFuel : Nat) :
    Rram.evalKernel wd M w (fun a => truncGame w.cAOut.defaultVal (Adv a) qFuel) x qFuel =
      Rram.evalKernel wd M w Adv x qFuel := by
  unfold OracleRAMTransducer.evalKernel
  refine bind_congr ?_
  rintro ⟨aBits, snap₀⟩
  dsimp only
  rw [runRAMHandleLoop_truncGame]

/-- **`eval` is unchanged under `truncGame` at `qFuel`.** -/
theorem eval_truncGame {ιW ιT : Type} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (Rram : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TransducerWireSpec G W_chal T In aIn α Out)
    (Adv : aIn → OracleComp (unifSpec + G) α) (x : In) (qFuel : Nat) :
    Rram.eval wd M w (fun a => truncGame w.cAOut.defaultVal (Adv a) qFuel) x qFuel =
      Rram.eval wd M w Adv x qFuel := by
  unfold OracleRAMTransducer.eval
  rw [evalKernel_truncGame]

/-- **`truncGame` makes at most `fuel` game queries.** -/
theorem isQueryBoundP_truncGame_isRight (dflt : α) (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) :
    IsQueryBoundP (truncGame dflt oa fuel) (fun q => q.isRight = true) fuel := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure b => simp
  | query_bind q mx ih =>
    rcases q with u | t
    · rw [truncGame_inl, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp), fun r => by simpa using ih r fuel⟩
    · cases fuel with
      | zero =>
        rw [truncGame_inr_zero]
        simp
      | succ fuel' =>
        rw [truncGame_inr_succ, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr (Nat.succ_pos _), fun r => by simpa using ih r fuel'⟩

/-- **`truncGame` preserves `AllGameQueries`.** -/
theorem allGameQueries_truncGame {Q_in : G.Domain → Prop} (dflt : α)
    {oa : OracleComp (unifSpec + G) α} (hG : AllGameQueries Q_in oa) (fuel : ℕ) :
    AllGameQueries Q_in (truncGame dflt oa fuel) := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure b => simp [AllGameQueries]
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hG
    rcases q with u | t
    · rw [truncGame_inl]
      simp only [AllGameQueries, construct_query_bind]
      exact fun r => ih r (hG r) fuel
    · cases fuel with
      | zero =>
        rw [truncGame_inr_zero]
        simp [AllGameQueries]
      | succ fuel' =>
        rw [truncGame_inr_succ]
        simp only [AllGameQueries, construct_query_bind]
        exact ⟨hG.1, fun r => ih r (hG.2 r) fuel'⟩

/-- **`truncGame` preserves every query bound** (truncating a branch to `pure dflt` only drops
queries). -/
theorem isQueryBoundP_truncGame_of {P : (unifSpec + G).Domain → Prop} [DecidablePred P]
    (dflt : α) {oa : OracleComp (unifSpec + G) α} {k : ℕ} (hP : IsQueryBoundP oa P k) (fuel : ℕ) :
    IsQueryBoundP (truncGame dflt oa fuel) P k := by
  induction oa using OracleComp.inductionOn generalizing fuel k with
  | pure b => simp
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hP
    rcases q with u | t
    · rw [truncGame_inl, isQueryBoundP_query_bind_iff]
      exact ⟨hP.1, fun r => ih r (hP.2 r) fuel⟩
    · cases fuel with
      | zero =>
        rw [truncGame_inr_zero]
        exact isQueryBoundP_pure P dflt k
      | succ fuel' =>
        rw [truncGame_inr_succ, isQueryBoundP_query_bind_iff]
        exact ⟨hP.1, fun r => ih r (hP.2 r) fuel'⟩

end TruncGame

/-! ## 2. Stateless `countImpl` guard, `withKindFuels` kernel bridge, and `MP.run` transfer -/

section KernelCountTransfer

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {J : Iface S T'} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {ιS' : Type} {S' : OracleSpec ιS'} [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

omit [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)] in
/-- **`implA` wire-kernel equality for `withKindFuels (compileRedB B w E EC R rc) ks`** from
per-query handle fuel `fS t ≤ stepFuel …` (`KindFuelSim.kernel_eq_phasesR_qIn_kind`). -/
theorem withKindFuels_compileRedB_kernel_eq_of_phases {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O J}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (rc : RedCode) (ks : List Nat)
    (ws : TransducerWireSpec G (wireSpec J) T' rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (fS : G.Domain → Nat)
    (hfS : ∀ t : G.Domain, Q_in t →
      fS t ≤ stepFuel w (phaseFuel B rc.step R.handle) ks ws.game t)
    (hRinit : ∀ v ∈ gsupp J A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A (compilePhase w E EC rc.init R.init) (phaseFuel B rc.init R.init)
      (RAMSnapshot.empty numRegs) (ws.cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG w M enc A (compilePhase w E EC rc.step R.handle) (fS t) snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOKG w M enc A (compilePhase w E EC rc.fin R.finish) (phaseFuel B rc.fin R.finish) snap
        (ws.cAOut.encode b) R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a)) :
    simulateQ (implA J A)
        ((withKindFuels (compileRedB B w E EC R rc) ks).evalKernel w M ws Adv x qFuel) =
      simulateQ (implA J A) (wireRedR R Adv x) :=
  kernel_eq_phasesR_qIn_kind R w M enc A Q_in _ _ _ _ _ _ ks ws InvN Reach x qFuel fS hfS
    hRinit hRstep hinit hstep hfin Adv hQ hG (implA J A) (answersIn_implA A)


end KernelCountTransfer

end Computational.Proofs.WordRAM.Form1.TruncKindTransfer
