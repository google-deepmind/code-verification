/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqSingleStage  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.IoHonest
import Computational.Proofs.ReductionDsl.CostAlg.RedHonest
import Computational.Proofs.WordRAM.Compile.MacroE2E
import Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd
import Computational.Proofs.WordRAM.Compile.PqQueriesIn2
public import Computational.Proofs.WordRAM.Compile.MacroWordListCodec  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBounds
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBounds
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
-- proof-setup: allow-public-import (`compIteChkR`, `pqAnyB`, `pqLenB` in the `PqResid*` statements)
public import Computational.Proofs.WordRAM.Compile.PqIteNatSafe
public import Computational.Proofs.WordRAM.Compile.PqXV  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileTimeOfSum
public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.SitesBudgetV
import Computational.Proofs.WordRAM.Compile.NatRangePq
import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets
import Computational.Proofs.WordRAM.Compile.BlobAIQ

/-!
# T1 draft: PQXDH compiled-program headline (`PqHeadlineT1`)

Untrusted, proof-side only. **Draft, not final.** For a single-stage (resp. two-stage) PQXDH
reduction `R` over a `PqShape` interface, the compiled word-RAM program `pqProg1` (resp.
`pqProg2`) satisfies, for every `64 ≤ w ≤ 192`:

* **(time)** `P.tInit + q * P.tStep + P.tFin ≤ 576 * 31162 * timeBudget c W + K * (q + 1) * (2 * W + 1) + 15`
  (two-stage: `tInit + q * max tPre tPost + max tCD tRes + tFin`), with `c = stepCostBudget S b`,
  `q = b.q_total` and the explicit run width `W = 2 * (c + q + 1) * (B_A + 1)`;
* **(sim)** the trusted `OracleRAMTransducer.eval` (resp. `TwoStageRAMTransducer.eval1/eval2`) of
  `P` agrees with the trusted `CostedReduction.eval` (resp. `eval1/eval2`) of `R` under every
  stateful challenger that answers inside the answer guard `fsWordA w B_A I`, for every adversary
  that makes `≤ q` game queries all inside the query guard `Q_in`.

Residual hypotheses are explicit: the G4 fits/reach/layout/codec fields (`PqResid1`/`PqResid2`),
the codec time bound `hcc` at the fixed `n := 2 * W`, the answer guard (`AnswersInSInv … (fsWordA
w B_A I) …`) and the query guard (`AllGameQueries Q_in`).

**Choice of `n`.** `ramTime`'s / the codec's size parameter is fixed to `n := W₂ := 2 * W =
runWidth c q (2 * B_A + 1)`, the doubled run width. Every value handled during a run (inputs,
phase-boundary states, game queries/answers, outputs) satisfies `Ty.Fits W₂` (leaf bit-size
`≤ W₂`): boundary values fit `runWidth c q B_A` (`Env.Fits W0`, `W0 ≤ W`, supplied by the
`env*` residual fields), and intra-phase growth is absorbed by doubling (`phaseWidth_le`). The codec
fuel `cc.tD + cc.tS` is therefore required to be linear in `W₂ + 1` (`hcc`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqHeadlineT1

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (SiteW.honestV)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (runWidth runWidth_two_mul_succ)

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros RAMSnapshot OracleRAMTransducer TransducerWireSpec
  TargetWireBridge TwoStageRAMTransducer TwoStageWireSpec wordBits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction pqAtomicSig pqAtomicOps atomicBaseSamplers wordSigmaCodec wordAnsCodec
  timeBudget IoHonest)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval wireBridge AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (InvN Hmax WidthOK LayoutOK InOK DesOK SerOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 compileRed35 AllGameQueries
  CodecHolesRB CodecHolesR35 SerOKP compileRedB_eval_eqR_stateful)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK compileRed235 CodecHoles2NYB
  CodecHoles2NY35 ReachOK2QY SimAgrees2QY)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (codecRC2 Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode PqShape)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqM pqE pqEC pq_codecSide)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA)
open Computational.Proofs.WordRAM.Compile.MacroWordListCodec (ListsLe)
open Computational.Proofs.WordRAM.Compile.MacroE2E (kappa54)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB)
open Computational.Proofs.WordRAM.Compile.PqIteNatSafe (compIteChkR pqAnyB pqLenB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)

private theorem costBudget_le_timeBudget_run {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    (hIo : IoHonest O I C) (R : CostedReduction O I G C rIn aIn aOut out) {c q : ℕ}
    (hc : R.totalCost q ≤ c) (B_A : ℕ) :
    kappa54 * (R.totalCost q + R.ioTotal q (runWidth c q (2 * B_A + 1))) ≤
      16 * kappa54 * timeBudget c (runWidth c q B_A) := by
  have h := R.time_le_timeBudget_of_ioHonest hIo hc (runWidth c q (2 * B_A + 1))
  rw [runWidth_two_mul_succ] at h ⊢
  have h2 := Nat.mul_le_mul_left kappa54 (h.trans (Computational.Proofs.ReductionDsl.CostAlg.RunCalls.timeBudget_two_mul_le c (runWidth c q B_A)))
  calc kappa54 * _ ≤ kappa54 * (16 * timeBudget c (runWidth c q B_A)) := h2
    _ = 16 * kappa54 * timeBudget c (runWidth c q B_A) := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]

private theorem valFitsW_of_desOK {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : MainSecurity.RAMProgram Interface.numRegs} {o len HB tD : Nat} {t : Ty S}
    {In : List Bool → t.denote → Prop} (hD : DesOK (spec := spec) w M enc p o len HB tD t In)
    {bs : List Bool} {v : t.denote} (hIn : In bs v) (hOK : InOK w HB bs)
    (h0 : 0 < HB) (hF : MainSecurity.Fits w (HB + tD)) : Interface.ValFitsW w enc t v := by
  obtain ⟨g, hg⟩ := hD bs v hIn
  let c : MainSecurity.RAMCfg Interface.numRegs :=
    { pc := o, data := ⟨fun _ => HB, fun i => (bs.length :: MainSecurity.packBits w bs).getD i 0⟩
      time := 0, queries := 0, touched := ∅ }
  obtain ⟨⟨_, hpost⟩, _⟩ := hg.post c ⟨rfl, fun _ _ => rfl, hOK.2, h0, le_rfl, hF⟩ (g c) (by simp)
  exact Phase.Repr_valFitsW w enc _ _ _ t v _ hpost.1

private theorem baseFits_of_fits {S : Sig} {B : Nat} :
    ∀ (t : Ty S) (v : t.denote), t.Fits B v → t.BaseFits B v
  | .base _, _, h => h
  | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, none, _ => trivial
  | .opt t, some a, h => baseFits_of_fits t a h
  | .prod t u, v, h => ⟨baseFits_of_fits t v.1 h.1, baseFits_of_fits u v.2 h.2⟩
  | .sum t _, .inl a, h => baseFits_of_fits t a h
  | .sum _ u, .inr b, h => baseFits_of_fits u b h
  | .list t, _, h => fun x hx => baseFits_of_fits t x (h.2 x hx)
  | .tbl t, m, h => fun i => baseFits_of_fits t (m i) (h i)

private theorem pq_fsWordA_baseFits {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (hS : PqShape I) (w B_A : Nat) (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote)
    (hy : fsWordA w B_A I g x y) : (I.cod g).BaseFits (B_A + w + 66) y :=
  _root_.ReductionDsl.Ty.baseFits_mono (by omega) _ _
    (baseFits_of_fits _ _ (GsuppFiniteA.fsWordA_fits w B_A I (fun g => PqSingleStage.wfit_of_pbTy _ (hS.cod g)) g x y hy))

private theorem compSum_honestV_le_honest {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (hS : ∀ b, Monotone (S.ioCap b)) (κ : Nat) {Wb Wn Wl W : Nat}
    (hb : Wb ≤ W) (hn : Wn ≤ W) (hl : Wl ≤ W) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compSum (SiteW.honestV κ Wb Wn Wl) cm ≤ compSum (SiteW.honest κ W) cm := by
  have hT : ∀ u : Ty S, Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.Ty.ioCapV Wb Wn Wl u ≤ u.ioCap W := fun u =>
    (SitesBudgetV.Ty.ioCapV_mono hS hb hn hl u).trans (le_of_eq (Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.Ty.ioCapV_same W u))
  refine Computational.Proofs.ReductionDsl.CostAlg.CompSites.compSum_mono (fun s => ?_) (fun g => ?_) cm
    (Computational.Proofs.ReductionDsl.CostAlg.RunCalls.compExprs_of_forall (fun e => ?_) cm)
  · simp only [SiteW.honestV, SiteW.honest, SiteW.smul, SiteW.add, SiteW.costSites,
      Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.SiteW.ioSitesV, SiteW.ioSites]
    have := hT (I.smp.sDom s); have := hT (I.smp.sTy s); exact Nat.mul_le_mul_left κ (by omega)
  · simp only [SiteW.honestV, SiteW.honest, SiteW.smul, SiteW.add, SiteW.costSites,
      Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.SiteW.ioSitesV, SiteW.ioSites]
    have := hT (I.dom g); have := hT (I.cod g); exact Nat.mul_le_mul_left κ (by omega)
  · simp only [SiteW.honestV, SiteW.honest, SiteW.smul, SiteW.add, SiteW.costSites,
      Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.SiteW.ioSitesV, SiteW.ioSites]
    have h1 := Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.opCharge_mono (SitesBudgetV.capWV_mono (O := O) hS hb hn hl) e
    have h2 := Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.opCharge_capWV_le_ioCharge (O := O) W e
    exact Nat.mul_le_mul_left κ (by omega)

/-! ## 1. Bridge from trusted field equalities -/

section Bridge

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- The trusted bridge hypothesis, stated with `Iface` fields only: coins via `I.fwdU`, a wire
query `⟨g, x⟩` via `I.dec g x <$> query (I.enc g x)`. -/
@[expose] def BridgeIsIface (I : Iface S T) (b : TargetWireBridge (wireSpec I) T) : Prop :=
  (∀ u, b.fwdUnif u = I.fwdU u) ∧
    ∀ (g : I.Tag) (x : (I.dom g).denote),
      b.fwdChal ⟨g, x⟩ = I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _)

theorem toQueryImpl_eq_of_bridgeIsIface {b : TargetWireBridge (wireSpec I) T}
    (h : BridgeIsIface I b) : b.toQueryImpl = wireBridge I := by
  funext t
  rcases t with u | ⟨g, x⟩
  · exact h.1 u
  · exact h.2 g x

end Bridge

/-! ## 2. Generic residual-hole structures (G4 fields) -/

/-- Codec guard on serialized values: size `≤ Wb` (`Ty.Fits`, trusted) and every list of length
`≤ L` (`ListsLe`, proof-side). -/
@[expose] def FitsL {S : Sig} (Wb L : Nat) (t : Ty S) (v : t.denote) : Prop :=
  t.Fits Wb v ∧ ListsLe L t v

section Resid1

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Single-stage residual holes (G4).** The fields of `CodecHolesRB` other than `extOK`, `gen`
and `xInit/xStep/xFin` (all three discharged by `pq_codecSide`), plus the boundary-width facts
`envInit/envStep/envFin` (`Env.Fits W0` with `W0 ≤ Wb`) from which the `x*` fields follow, and the
leaf block bounds `blobInit/blobStep/blobFin` (`Ty.BaseFits Kb`; `t1_*` take `Kb := B_A + w + 66`). -/
structure PqResid1 (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF Δ : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : Nat → R.σ.denote → Prop) (x : rIn.denote) (qFuel Wb L Kb : Nat)
    (opB qa ql : O.Op → Bool) : Prop where
  envInit : ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons x .nil)
  envStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w enc HB Δ qFuel R.σ (n + 1) snap s →
    Reach (n + 1) s → ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons (Cd.qenc q) .nil))
  envFin : ∀ n snap s (b : aOut.denote), n ≤ qFuel → InvN w enc HB Δ qFuel R.σ n snap s → Reach n s →
    ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons b .nil))
  blobInit : rIn.BaseFits Kb x
  blobStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w enc HB Δ qFuel R.σ (n + 1) snap s →
    Reach (n + 1) s → R.σ.BaseFits Kb s ∧ Cd.Q.BaseFits Kb (Cd.qenc q)
  blobFin : ∀ n snap s (b : aOut.denote), n ≤ qFuel → InvN w enc HB Δ qFuel R.σ n snap s →
    Reach n s → R.σ.BaseFits Kb s ∧ aOut.BaseFits Kb b
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layStep : LayoutOK FB HB dst (compReq E EC R.handle)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  width : WidthOK w HB Δ qFuel cc.tS
  ΔInit : cc.tD + (35 * R.init.cost + xI) ≤ Δ
  ΔStep : cc.tD + (35 * R.handle.cost + xS) ≤ Δ
  ΔFin : cc.tD + (35 * R.finish.cost + xF) ≤ Δ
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
  /-- Codec side: serialize every output of size `≤ Wb`, lists `≤ L` (`FitsL Wb L`). -/
  serFin : ∃ Out : List Bool → out.denote → Prop,
    SerOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish)
      (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) HB
      (Hmax HB Δ qFuel) cc.tS out (FitsL Wb L out) Out ∧
    ∀ bs v, FitsL Wb L out v → Out bs v → ws.cOut.decodeOut bs = v
  /-- G4 side: every reachable finish output fits `Wb`. -/
  outFits : ∀ n s b, n ≤ qFuel → Reach n s →
    ∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), FitsL Wb L out v
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w enc HB Δ qFuel R.σ (n + 1) snap s →
    Reach (n + 1) s → compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc q) .nil))
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN w enc HB Δ qFuel R.σ n snap s → Reach n s →
    compFitsW w enc A R.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2
  /-- Syntactic op allowlist `opB` and ite-arm / fold nat-safety check `compIteChkR qa ql` of each
  phase (closed by kernel `rfl` per reduction; `t1_*` take `opBlobB 2`, `pqAnyB`, `pqLenB`). -/
  opsInit : compOpsB opB R.init = true ∧ compIteChkR qa ql R.init = true
  opsStep : compOpsB opB R.handle = true ∧ compIteChkR qa ql R.handle = true
  opsFin : compOpsB opB R.finish = true ∧ compIteChkR qa ql R.finish = true

/-- The deserializer heap bound `Fits w (HB + tD)` from the width condition and `tD ≤ Δ`. -/
theorem fits_HB_tD {w HB Δ qF tS tD : Nat} (hW : WidthOK w HB Δ qF tS) (h : tD ≤ Δ) :
    _root_.MainSecurity.Fits w (HB + tD) := by
  refine Computational.Proofs.WordRAM.Compile.Phase.fits_mono ?_ hW.2.1
  have : Δ ≤ (qF + 2) * Δ := Nat.le_mul_of_pos_left _ (by omega)
  unfold Hmax
  omega

/-- Assemble `CodecHolesR35` from the residual holes and the `pq_codecSide` facts. -/
theorem PqResid1.toHoles {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {cc : CodecCode S} {FB HB dst xI xS xF Δ : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {Reach : Nat → R.σ.denote → Prop} {x : rIn.denote} {qFuel Wb L Kb : Nat}
    {opB qa ql : O.Op → Bool}
    (r : PqResid1 w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws Reach x qFuel Wb L Kb opB qa ql)
    (hE : ExtOK w M enc 35 E) (hG : RedGenOK1 35 w M enc A E EC R)
    (hXI : ∃ X', CompXB A E EC R.init X' ∧ ∀ ρ, EnvFitsW w enc ρ → Env.BaseFits Kb ρ →
      compFitsW w enc A R.init ρ → X' ρ ≤ xI)
    (hXS : ∃ X', CompXB A E EC R.handle X' ∧ ∀ ρ, EnvFitsW w enc ρ → Env.BaseFits Kb ρ →
      compFitsW w enc A R.handle ρ → X' ρ ≤ xS)
    (hXF : ∃ X', CompXB A E EC R.finish X' ∧ ∀ ρ, EnvFitsW w enc ρ → Env.BaseFits Kb ρ →
      compFitsW w enc A R.finish ρ → X' ρ ≤ xF) :
    CodecHolesR35 w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws Reach x qFuel :=
  { r with
    extOK := hE
    gen := fun _ _ => hG
    serFin := fun n s b hn hR =>
      let ⟨Out, hS, hO⟩ := r.serFin
      ⟨FitsL Wb L out, Out, r.outFits n s b hn hR, hS,
        fun bs v hv => hO bs v (r.outFits n s b hn hR v hv)⟩
    xInit :=
      let ⟨X, hX, hb⟩ := hXI; let ⟨_, hD, hIn, hOK⟩ := r.desInit
      ⟨X, hX, hb _ ⟨valFitsW_of_desOK hD hIn hOK r.layInit.2.1
        (fits_HB_tD r.width (by have := r.ΔInit; omega)), trivial⟩ ⟨r.blobInit, trivial⟩ r.fitsInit⟩
    xStep :=
      let ⟨X, hX, hb⟩ := hXS; let ⟨_, hD, hIn⟩ := r.desStep
      ⟨X, hX, fun n q snap s hn hq hI hR =>
        let hBf := r.blobStep n q snap s hn hq hI hR
        hb _ ⟨Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2,
          valFitsW_of_desOK hD (hIn q hq).1 (hIn q hq).2 r.layStep.2.1
            (fits_HB_tD r.width (by have := r.ΔStep; omega)), trivial⟩
          ⟨hBf.1, hBf.2, trivial⟩ (r.fitsStep n q snap s hn hq hI hR)⟩
    xFin :=
      let ⟨X, hX, hb⟩ := hXF; let ⟨_, hD, hIn⟩ := r.desFin
      ⟨X, hX, fun n snap s b hn hI hR =>
        let hBf := r.blobFin n snap s b hn hI hR
        hb _ ⟨Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2,
          valFitsW_of_desOK hD (hIn b).1 (hIn b).2 r.layFin.2.1
            (fits_HB_tD r.width (by have := r.ΔFin; omega)), trivial⟩
          ⟨hBf.1, hBf.2, trivial⟩ (r.fitsFin n snap s b hn hI hR)⟩ }

end Resid1

/-! ## 3. Single-stage T1 -/

section Single

variable {ι : Type} {T : OracleSpec ι} {κ : Type} {G : OracleSpec κ}
  {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}

/-- Per-sort-width honest site weights (the compiled fuel budgets `xI/xS/xF`): blob sorts at
`B_A + w + 66` blocks, `.nat` values at `w` bits, list sites at their static unit charge. -/
abbrev pqSw (I : Iface pqAtomicSig T) (B_A w : Nat) :=
  SiteW.honestV (O := pqAtomicOps) (I := I) kappa54 (B_A + w + 66) w 0

/-- Width side condition: `B_A + w + 66 ≤ runWidth c q (2 * B_A + 1)` once `w ≤ 192` and
`64 ≤ c`. -/
private theorem kb_le_runWidth {w B_A c q : Nat} (hw : w ≤ 192) (hc : 64 ≤ c) :
    B_A + w + 66 ≤ runWidth c q (2 * B_A + 1) := by
  have h : 65 * (B_A + 1) ≤ (c + q + 1) * (B_A + 1) := Nat.mul_le_mul_right _ (by omega)
  show B_A + w + 66 ≤ 2 * (c + q + 1) * (2 * B_A + 1 + 1)
  have : 2 * (c + q + 1) * (2 * B_A + 1 + 1) = 4 * ((c + q + 1) * (B_A + 1)) := by ring
  rw [this]
  omega

/-- `64 ≤ stepCostBudget S b`. -/
private theorem stepCostBudget_ge64 (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    64 ≤ SignalPqxdh.Security.stepCostBudget S b := by
  have h1 : 64 ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) := by
    rw [Nat.mul_assoc]
    exact le_trans (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _)
  exact le_trans h1 (Nat.le_add_right_of_le (Nat.le_add_right_of_le
    (Nat.le_add_right_of_le (Nat.le_add_right _ _))))

/-- **`pqSw_le_honest`.** Under the `t1_*` premises (`w ≤ 192`, `c := stepCostBudget S b`,
`q := b.q_total`), every compiled `pqSw` fuel budget is at most the run-width honest budget at
`runWidth c q (2 * B_A + 1) = 2 * W`, the width at which the `t1_*` time conclusions are stated. -/
private theorem pqSw_le_honest (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (I : Iface pqAtomicSig T) {w : Nat} (hw' : w ≤ 192) (B_A : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    compSum (pqSw I B_A w) cm ≤
      compSum (SiteW.honest (O := pqAtomicOps) (I := I) kappa54
        (runWidth (SignalPqxdh.Security.stepCostBudget S b) b.q_total (2 * B_A + 1))) cm := by
  have hc := stepCostBudget_ge64 S b
  exact compSum_honestV_le_honest
    (fun b _ _ h => Computational.Proofs.WordRAM.Compile.NatRangePq.atomicSort_ioCap_mono b h)
    kappa54 (kb_le_runWidth hw' hc) (le_trans (by omega) (kb_le_runWidth (q := b.q_total) hw' hc))
    (Nat.zero_le _) cm

/-- The `PqR` reach guard at every charged site, from the boundary facts (`EnvFitsW`,
`Env.BaseFits`), `compFitsW`, and the per-phase checks `compOpsB (opBlobB 2)` and
`compIteChkR pqAnyB pqLenB`. -/
theorem pq_sitesOK_pqR {I : Iface pqAtomicSig T} (hS : PqShape I)
    (hI : I.smp = atomicBaseSamplers 0 Empty) {w : Nat} (hw : 64 ≤ w) (B_A : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) (ρ : Env Γ)
    (hρ : EnvFitsW w sEnc ρ) (hBf : Env.BaseFits (B_A + w + 66) ρ)
    (hf : compFitsW w sEnc (fsWordA w B_A I) cm ρ)
    (hb : compOpsB (opBlobB 2) cm = true) (hi : compIteChkR pqAnyB pqLenB cm = true) :
    Computational.Proofs.WordRAM.Compile.CompXBExact.SitesOK (fsWordA w B_A I)
      (fun e ρ => Computational.Proofs.WordRAM.Compile.PqXV.PqR B_A w e ρ) cm ρ := by
  have hQ := Computational.Proofs.WordRAM.Compile.BlobAI.sitesOK_calls_of_compOps
    (fsWordA w B_A I) cm (Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOps_of_B
      (opBlobB 2) cm hb) ρ
  have hN := Computational.Proofs.WordRAM.Compile.PqIteNatSafe.pq_compIteChkR_sitesOK hw
    (fsWordA w B_A I) cm ρ hρ hf hb hi
  have hQN := Computational.Proofs.WordRAM.Compile.BlobAI.sitesOK_mono (fsWordA w B_A I)
    (R' := fun e ρ => Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls
        (Computational.Proofs.WordRAM.Compile.PqBlobOps.pqQ 2 w) e ρ ∧
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls
        (Computational.Proofs.WordRAM.Compile.PqIteNatSafe.NatsCallG (O := pqAtomicOps) w) e ρ)
    (fun e ρ h => ⟨Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp
      (fun o x hx => ⟨hx.1, Computational.Proofs.WordRAM.Compile.PqIteNatSafe.pq_varQ_of_natsLe
        o x hx.2.1⟩) e ρ
      (Computational.Proofs.WordRAM.Compile.PqFitsSites.ExprCalls.and e ρ h.1 h.2), h.2⟩) cm ρ
    (Computational.Proofs.WordRAM.Compile.BlobAI.sitesOK_and _ cm ρ hQ hN)
  have hBl := Computational.Proofs.WordRAM.Compile.BlobAIQ.sitesOK_blobQ
    (Computational.Proofs.WordRAM.Compile.PqBlobOps.pq_opsBaseBoundedQ 2 w)
    (hI ▸ Computational.Proofs.WordRAM.Compile.PqBlobOps.pq_sampBaseBounded)
    (Computational.Proofs.WordRAM.Compile.PqBlobOps.wop_le_Kb (B_A := B_A) (by omega) hw le_rfl)
    Computational.Proofs.WordRAM.Compile.PqBlobOps.wsamp_le_Kb (fsWordA w B_A I)
    (pq_fsWordA_baseFits hS w B_A) cm ρ
    (Computational.Proofs.WordRAM.Compile.BlobAI.sitesOK_mono _ (fun _ _ h => h.1) cm ρ hQN) hBf
  exact Computational.Proofs.WordRAM.Compile.BlobAI.sitesOK_mono _
    (fun _ _ h => ⟨h.2.1, h.1.2, h.2.2⟩) cm ρ
    (Computational.Proofs.WordRAM.Compile.BlobAI.sitesOK_and _ cm ρ hQN hBl)

/-- The per-phase fuel bound in the `PqResid1.toHoles` / `PqResid2.toHoles` form. -/
theorem pq_xBound {I : Iface pqAtomicSig T} (hS : PqShape I)
    (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag) {w : Nat} (hw : 64 ≤ w)
    (hw' : w ≤ 192) (B_A : Nat) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t)
    (hops : compOpsB (opBlobB 2) cm = true ∧ compIteChkR pqAnyB pqLenB cm = true) :
    ∃ X', CompXB (fsWordA w B_A I) (pqE w hw) (pqEC I hI tc w B_A) cm X' ∧
      ∀ ρ, EnvFitsW w sEnc ρ → Env.BaseFits (B_A + w + 66) ρ →
        compFitsW w sEnc (fsWordA w B_A I) cm ρ → X' ρ ≤ compSum (pqSw I B_A w) cm := by
  obtain ⟨X, hX, hb⟩ := Computational.Proofs.WordRAM.Compile.PqXV.pq_xV hS hI tc w hw hw' B_A cm
  exact ⟨X, hX, fun ρ hρ hBf hf => hb ρ (pq_sitesOK_pqR hS hI hw B_A cm ρ hρ hBf hf hops.1 hops.2)⟩

set_option linter.unusedVariables false in
/-- **The compiled single-stage PQXDH program** (part of the program definition: macro table
`pqM w`, base `ExtCode` `pqE`, control `ExtCodeC` `pqEC`, codec `cc`, layout `FB HB dst`, and the
fuel budgets `compSum (pqSw …)`). -/
@[expose] def pqProg1 (I : Iface pqAtomicSig T) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat)
    (hw : 64 ≤ w) (B_A c q : Nat) (cc : CodecCode pqAtomicSig) (FB HB dst : Nat) :
    OracleRAMTransducer :=
  compileRed35 w (pqE w hw) (pqEC I hI tc w B_A) R
    (codecRC w (pqE w hw) (pqEC I hI tc w B_A) R cc FB HB dst
      (compSum (pqSw I B_A w) R.init) (compSum (pqSw I B_A w) R.handle)
      (compSum (pqSw I B_A w) R.finish))

/-- Per-component cost/query bounds from `totalCost q ≤ c` (`1 ≤ q`). -/
theorem comps_le_of_totalCost {I : Iface pqAtomicSig T}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) {c q : Nat} (hq : 1 ≤ q)
    (hc : R.totalCost q ≤ c) :
    (R.init.cost ≤ c ∧ R.init.nq ≤ c) ∧ (R.handle.cost ≤ c ∧ R.handle.nq ≤ c) ∧
      (R.finish.cost ≤ c ∧ R.finish.nq ≤ c) := by
  have hI := CryptoVerification.E2E.Costed.Comp.nq_le_cost R.init
  have hH := CryptoVerification.E2E.Costed.Comp.nq_le_cost R.handle
  have hF := CryptoVerification.E2E.Costed.Comp.nq_le_cost R.finish
  have hm : R.handle.cost ≤ q * max I.uCost (R.handle.cost + Cd.codecCost) :=
    (Nat.le_add_right _ _).trans ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ hq))
  simp only [CostedReduction.totalCost] at hc
  omega

/-- **T1, single-stage (draft).** -/
theorem t1_single (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (hq : 1 ≤ b.q_total)
    {I : Iface pqAtomicSig T} (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (hIo : IoHonest pqAtomicOps I Cd)
    (hc : R.totalCost b.q_total ≤ SignalPqxdh.Security.stepCostBudget S b)
    (w : Nat) (hw : 64 ≤ w) (hw' : w ≤ 192) (hU : RedQueriesIn (TagSmall w tc.enc) R)
    (B_A : Nat) (hB : B_A < 2 ^ w)
    (cc : CodecCode pqAtomicSig) (FB HB dst cC cC0 L : Nat)
    (hcc : cc.tD + cc.tS ≤
      cC * (2 * (2 * (SignalPqxdh.Security.stepCostBudget S b + b.q_total + 1) * (B_A + 1)) + 1) +
        cC0) :
    let c := SignalPqxdh.Security.stepCostBudget S b
    let q := b.q_total
    let W := 2 * (c + q + 1) * (B_A + 1)
    let P := pqProg1 I hI tc R w hw B_A c q cc FB HB dst
    P.tInit + q * P.tStep + P.tFin ≤
        36 * 31162 * (R.totalCost q + R.ioTotal q (2 * W)) +
          (2 * cC + 2 * cC0 + 18) * (q + 1) * (2 * W + 1) + 15 ∧
    P.tInit + q * P.tStep + P.tFin ≤
        576 * 31162 * timeBudget c W + (2 * cC + 2 * cC0 + 18) * (q + 1) * (2 * W + 1) + 15 ∧
      (letI := wordSigmaCodec w I.dom tc.enc tc.dec
       letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
         wordAnsCodec w I.dom I.cod tc.enc tc.dec
       ∀ (Q_in : G.Domain → Prop)
         (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote),
         BridgeIsIface I ws.bridge →
         ∀ (Δ : Nat) (x : rIn.denote) (Reach : Nat → R.σ.denote → Prop),
           PqResid1 w (pqM w) sEnc (fsWordA w B_A I) Q_in (pqE w hw) (pqEC I hI tc w B_A) R cc
             FB HB dst (compSum (pqSw I B_A w) R.init) (compSum (pqSw I B_A w) R.handle)
             (compSum (pqSw I B_A w) R.finish) Δ ws Reach x q W L (B_A + w + 66)
              (opB := opBlobB 2) (qa := pqAnyB) (ql := pqLenB) →
           ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {σ : Type}
             (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop),
             AnswersInSInv (chal ∘ₛ wireBridge I) (fsWordA w B_A I) Inv →
             ∀ (s₀ : σ), Inv s₀ →
             ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
               (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
               (∀ a, AllGameQueries Q_in (Adv a)) →
               (simulateQ chal (P.eval w (pqM w) ws Adv x q)).run s₀ =
                 (simulateQ chal (R.eval Adv x)).run s₀) := by
  intro c q W P
  obtain ⟨hcI, hcS, hcF⟩ := comps_le_of_totalCost R hq hc
  obtain ⟨hgen, hext, -, -, -, -⟩ := pq_codecSide hS hI tc R w hw hw' B_A hB hU c q hcI hcS hcF
  obtain ⟨-, -, -, hsum, -⟩ :=
    Computational.Proofs.WordRAM.Compile.PqSingleStage.pq_g5 hS hI tc R w hw hw' B_A c q hcI hcS hcF
  have hsum' : compSum (pqSw I B_A w) R.init + q * compSum (pqSw I B_A w) R.handle +
      compSum (pqSw I B_A w) R.finish ≤
      kappa54 * (R.totalCost q + R.ioTotal q (runWidth c q (2 * B_A + 1))) :=
    le_trans (Nat.add_le_add (Nat.add_le_add
      (pqSw_le_honest S b I hw' B_A R.init)
      (Nat.mul_le_mul_left q
        (pqSw_le_honest S b I hw' B_A R.handle)))
      (pqSw_le_honest S b I hw' B_A R.finish)) hsum
  have hcost : R.totalCost q ≤
      kappa54 * (R.totalCost q + R.ioTotal q (runWidth c q (2 * B_A + 1))) :=
    le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by unfold kappa54; decide))
  have htime := Computational.Proofs.WordRAM.Compile.CompileTimeOfSum.time_of_sum w (pqE w hw)
    (pqEC I hI tc w B_A) R q _ _ _ _ hsum' hcost
  have h3 : runWidth c q (2 * B_A + 1) = 2 * W := runWidth_two_mul_succ c q B_A
  have htight : P.tInit + q * P.tStep + P.tFin ≤
      36 * 31162 * (R.totalCost q + R.ioTotal q (2 * W)) +
        (2 * cC + 2 * cC0 + 18) * (q + 1) * (2 * W + 1) + 15 := by
    have h1 := (htime cc FB HB dst cC cC0 (2 * W) hcc).1
    refine le_trans h1 (le_of_eq ?_)
    simp only [kappa54, h3]
    ring
  have h2 := costBudget_le_timeBudget_run (c := c) (q := q) hIo R hc B_A
  have h3' : runWidth c q B_A = W := rfl
  simp only [kappa54, h3, h3'] at h2
  refine ⟨htight, le_trans htight (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _), ?_⟩
  · have h4 := Nat.mul_le_mul_left 36 h2
    exact le_trans (le_of_eq (by ring)) (le_trans h4 (le_of_eq (by ring)))
  · let := wordSigmaCodec w I.dom tc.enc tc.dec
    let : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
      wordAnsCodec w I.dom I.cod tc.enc tc.dec
    intro Q_in ws hbr Δ x Reach hR ι' spec' σ chal Inv hA s₀ hs₀ Adv hQ hG
    have hH := hR.toHoles hext hgen (pq_xBound hS hI tc hw hw' B_A _ hR.opsInit)
      (pq_xBound hS hI tc hw hw' B_A _ hR.opsStep) (pq_xBound hS hI tc hw hw' B_A _ hR.opsFin)
    exact compileRedB_eval_eqR_stateful R _ ws _ Reach x q (hH.toR35 (by omega)) (by omega)
      (by omega) (toQueryImpl_eq_of_bridgeIsIface hbr) Adv hQ hG chal Inv hA s₀ hs₀

end Single

/-! ## 4. Two-stage residual holes and T1 -/

section Resid2

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Two-stage residual holes (G4).** The fields of `CodecHoles2NYB 35` other than `extOK`, `gen`
and the six `x*` fields (discharged by `pq_codecSide2`), plus boundary-width facts `env*`
(`Env.Fits W0`, `W0 ≤ Wb`) from which the `x*` fields follow, and the leaf block bounds `blob*`
(`Ty.BaseFits Kb`; `t1_*` take `Kb := B_A + w + 66`). -/
structure PqResid2 (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF Δ : Nat)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) (Wb L Kb : Nat) (opB qa ql : O.Op → Bool) : Prop where
  envInit : ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons x .nil)
  envPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1N w enc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach1 (n + 1) s → ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons (Cd.qenc t) .nil))
  envCD : ∀ n snap s (b : aOut.denote), n ≤ q₁ → Inv1N w enc HB Δ q₁ q₂ R.σ n snap s →
    Reach1 n s → ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons b .nil))
  envRes : ∀ snap pv s (y : rIn2.denote), YOK y → InvPN w enc HB Δ q₁ q₂ R.π R.σ snap pv s →
    ReachP pv s → ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons pv (.cons y .nil)))
  envPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2N w enc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach2 (n + 1) s → ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons (Cd.qenc t) .nil))
  envFin : ∀ n snap s (b : aOut.denote) (y : rIn2.denote), YOK y → n ≤ q₂ →
    Inv2N w enc HB Δ q₁ q₂ R.σ n snap s → Reach2 n s →
    ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons b (.cons y .nil)))
  blobInit : rIn.BaseFits Kb x
  blobPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1N w enc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach1 (n + 1) s → R.σ.BaseFits Kb s ∧ Cd.Q.BaseFits Kb (Cd.qenc t)
  blobCD : ∀ n snap s (b : aOut.denote), n ≤ q₁ → Inv1N w enc HB Δ q₁ q₂ R.σ n snap s →
    Reach1 n s → R.σ.BaseFits Kb s ∧ aOut.BaseFits Kb b
  blobRes : ∀ snap pv s (y : rIn2.denote), YOK y → InvPN w enc HB Δ q₁ q₂ R.π R.σ snap pv s →
    ReachP pv s → R.σ.BaseFits Kb s ∧ R.π.BaseFits Kb pv ∧ rIn2.BaseFits Kb y
  blobPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2N w enc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach2 (n + 1) s → R.σ.BaseFits Kb s ∧ Cd.Q.BaseFits Kb (Cd.qenc t)
  blobFin : ∀ n snap s (b : aOut.denote) (y : rIn2.denote), YOK y → n ≤ q₂ →
    Inv2N w enc HB Δ q₁ q₂ R.σ n snap s → Reach2 n s →
    R.σ.BaseFits Kb s ∧ aOut.BaseFits Kb b ∧ rIn2.BaseFits Kb y
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layPre : LayoutOK FB HB dst (compReq E EC R.handlePre)
  layCD : LayoutOK FB HB dst (compReq E EC R.chDone)
  layRes : LayoutOK FB HB dst (compReq E EC R.resume)
  layPost : LayoutOK FB HB dst (compReq E EC R.handlePost)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  hdst : 2 < dst
  width : WidthOK w HB Δ (q₁ + q₂ + 1) cc.tS
  ΔInit : cc.tD + (35 * R.init.cost + xI) ≤ Δ
  ΔPre : cc.tD + (35 * R.handlePre.cost + xP) + 2 ≤ Δ
  ΔCD : cc.tD + (35 * R.chDone.cost + xC) ≤ Δ
  ΔRes : cc.tD + (35 * R.resume.cost + xR) ≤ Δ
  ΔPost : cc.tD + (35 * R.handlePost.cost + xO) ≤ Δ
  ΔFin : cc.tD + (35 * R.finish.cost + xF) ≤ Δ
  desInit : ∃ InD : List Bool → rIn.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).init R.init) 1
      (cc.desLen rIn) HB cc.tD rIn InD ∧
    InD (ws.cIn₁.encode x) x ∧ InOK w HB (ws.cIn₁.encode x)
  desPre : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).pre R.handlePre) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD ∧
    ∀ t, Q_in t → InD (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  desCD : ∃ InD : List Bool → aOut.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).cd R.chDone) 0
      (cc.desLen aOut) HB cc.tD aOut InD ∧
    ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  desRes : ∃ InD : List Bool → rIn2.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).res R.resume) 0
      (cc.desLen rIn2) HB cc.tD rIn2 InD ∧
    ∀ y, YOK y → InD (ws.cIn₂.encode y) y ∧ InOK w HB (ws.cIn₂.encode y)
  desPost : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).post R.handlePost) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD ∧
    ∀ t, Q_in t → InD (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  desFin : ∃ InD : List Bool → (Ty.prod aOut rIn2).denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).fin R.finish) 0
      (cc.desLen (.prod aOut rIn2)) HB cc.tD (.prod aOut rIn2) InD ∧
    ∀ b y, YOK y → InD (ws.cAOut.encode b ++ ws.cIn₂.encode y) (b, y) ∧
      InOK w HB (ws.cAOut.encode b ++ ws.cIn₂.encode y)
  serInit : ∃ Out : List Bool → aIn.denote → Prop,
    SerOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) HB
      (Hmax HB Δ (q₁ + q₂ + 1)) cc.tS aIn Out ∧
    ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r
  /-- Codec side: serialize every `handlePre` output of size `≤ Wb`, lists `≤ L` (`FitsL Wb L`). -/
  serPre : ∀ t, Q_in t → ∃ Out : List Bool → (Ty.sum Cd.R ch).denote → Prop,
    SerOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).pre R.handlePre)
      (cc.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2) (cc.serLen (.sum Cd.R ch)) HB
      (Hmax HB Δ (q₁ + q₂ + 1)) cc.tS (.sum Cd.R ch) (FitsL Wb L (Ty.sum Cd.R ch)) Out ∧
    (∀ bs r, FitsL Wb L Cd.R r → Out bs (.inl r) →
      ∃ resp, bs = wordBits w 0 ++ resp ∧
        ws.game.decR t (resp ++ List.replicate (w - 1) false) = Cd.rdec t r) ∧
    (∀ bs c, FitsL Wb L ch c → Out bs (.inr c) →
      ∃ chBits, bs = wordBits w 1 ++ chBits ∧
        ws.cCh.decodeOut (chBits ++ List.replicate (w - 1) false) = c)
  /-- Codec side: serialize every challenge of size `≤ Wb`. -/
  serCD : ∃ Out : List Bool → ch.denote → Prop,
    SerOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).cd R.chDone)
      (cc.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2) (cc.serLen ch) HB
      (Hmax HB Δ (q₁ + q₂ + 1)) cc.tS ch (FitsL Wb L ch) Out ∧
    ∀ bs c, FitsL Wb L ch c → Out bs c → ws.cCh.decodeOut bs = c
  /-- Codec side: serialize every `resume` response of size `≤ Wb`. -/
  serRes : ∀ t, Q_in t → ∃ Out : List Bool → Cd.R.denote → Prop,
    SerOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).res R.resume)
      (cc.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2) (cc.serLen Cd.R) HB
      (Hmax HB Δ (q₁ + q₂ + 1)) cc.tS Cd.R (FitsL Wb L Cd.R) Out ∧
    ∀ bs r, FitsL Wb L Cd.R r → Out bs r → ws.game.decR t bs = Cd.rdec t r
  /-- Codec side: serialize every `handlePost` response of size `≤ Wb`. -/
  serPost : ∀ t, Q_in t → ∃ Out : List Bool → Cd.R.denote → Prop,
    SerOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).post R.handlePost)
      (cc.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2) (cc.serLen Cd.R) HB
      (Hmax HB Δ (q₁ + q₂ + 1)) cc.tS Cd.R (FitsL Wb L Cd.R) Out ∧
    ∀ bs r, FitsL Wb L Cd.R r → Out bs r → ws.game.decR t bs = Cd.rdec t r
  /-- Codec side: serialize every output of size `≤ Wb`. -/
  serFin : ∃ Out : List Bool → out.denote → Prop,
    SerOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).fin R.finish)
      (cc.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2) (cc.serLen out) HB
      (Hmax HB Δ (q₁ + q₂ + 1)) cc.tS out (FitsL Wb L out) Out ∧
    ∀ bs o, FitsL Wb L out o → Out bs o → ws.cOut.decodeOut bs = o
  /-- G4 side: every reachable `handlePre` response fits `Wb`. -/
  respFitsPre : ∀ n t s, Q_in t → n < q₁ → Reach1 (n + 1) s →
    ∀ r s', Sum.inl (r, s') ∈
      gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → FitsL Wb L Cd.R r
  /-- G4 side: every reachable `handlePre` challenge fits `Wb`. -/
  chFitsPre : ∀ n t s, Q_in t → n < q₁ → Reach1 (n + 1) s →
    ∀ c pv s', Sum.inr (c, pv, s') ∈
      gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → FitsL Wb L ch c
  /-- G4 side: every reachable `chDone` challenge fits `Wb`. -/
  chFitsCD : ∀ n s b, n ≤ q₁ → Reach1 n s →
    ∀ v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))), FitsL Wb L ch v
  /-- G4 side: every reachable `resume` response fits `Wb`. -/
  respFitsRes : ∀ pv s y, YOK y → ReachP pv s →
    ∀ v ∈ gsupp I A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), FitsL Wb L Cd.R v.1
  /-- G4 side: every reachable `handlePost` response fits `Wb`. -/
  respFitsPost : ∀ n t s, Q_in t → n < q₂ → Reach2 (n + 1) s →
    ∀ v ∈ gsupp I A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), FitsL Wb L Cd.R v.1
  /-- G4 side: every reachable finish output fits `Wb`. -/
  outFits : ∀ n s b y, YOK y → n ≤ q₂ → Reach2 n s →
    ∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b (.cons y .nil)))), FitsL Wb L out v
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1N w enc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach1 (n + 1) s → compFitsW w enc A R.handlePre (.cons s (.cons (Cd.qenc t) .nil))
  fitsCD : ∀ n snap s b, n ≤ q₁ → Inv1N w enc HB Δ q₁ q₂ R.σ n snap s → Reach1 n s →
    compFitsW w enc A R.chDone (.cons s (.cons b .nil))
  fitsRes : ∀ snap pv s y, YOK y → InvPN w enc HB Δ q₁ q₂ R.π R.σ snap pv s → ReachP pv s →
    compFitsW w enc A R.resume (.cons s (.cons pv (.cons y .nil)))
  fitsPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2N w enc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach2 (n + 1) s → compFitsW w enc A R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
  fitsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2N w enc HB Δ q₁ q₂ R.σ n snap s → Reach2 n s →
    compFitsW w enc A R.finish (.cons s (.cons b (.cons y .nil)))
  reach : ReachOK2QY R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x
  /-- Syntactic op allowlist `opB` and ite-arm / fold nat-safety check `compIteChkR qa ql` of each
  phase (closed by kernel `rfl` per reduction; `t1_*` take `opBlobB 2`, `pqAnyB`, `pqLenB`). -/
  opsInit : compOpsB opB R.init = true ∧ compIteChkR qa ql R.init = true
  opsPre : compOpsB opB R.handlePre = true ∧ compIteChkR qa ql R.handlePre = true
  opsCD : compOpsB opB R.chDone = true ∧ compIteChkR qa ql R.chDone = true
  opsRes : compOpsB opB R.resume = true ∧ compIteChkR qa ql R.resume = true
  opsPost : compOpsB opB R.handlePost = true ∧ compIteChkR qa ql R.handlePost = true
  opsFin : compOpsB opB R.finish = true ∧ compIteChkR qa ql R.finish = true

/-- Assemble `CodecHoles2NY35` from the residual holes and the `pq_codecSide2` facts. -/
theorem PqResid2.toHoles {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    {R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out} {cc : CodecCode S}
    {FB HB dst xI xP xC xR xO xF Δ : Nat}
    {ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote}
    {Reach1 Reach2 : Nat → R.σ.denote → Prop} {ReachP : R.π.denote → R.σ.denote → Prop}
    {q₁ q₂ : Nat} {x : rIn.denote} {Wb L Kb : Nat} {opB qa ql : O.Op → Bool}
    (r : PqResid2 w M enc A Q_in YOK E EC R cc FB HB dst xI xP xC xR xO xF Δ ws Reach1 Reach2
      ReachP q₁ q₂ x Wb L Kb opB qa ql)
    (hE : ExtOK w M enc 35 E) (hG : RedGenOK 35 w M enc A E EC R)
    (hXI : ∃ X', CompXB A E EC R.init X' ∧ ∀ ρ, EnvFitsW w enc ρ → Env.BaseFits Kb ρ →
      compFitsW w enc A R.init ρ → X' ρ ≤ xI)
    (hXP : ∃ X', CompXB A E EC R.handlePre X' ∧ ∀ ρ, EnvFitsW w enc ρ → Env.BaseFits Kb ρ →
      compFitsW w enc A R.handlePre ρ → X' ρ ≤ xP)
    (hXC : ∃ X', CompXB A E EC R.chDone X' ∧ ∀ ρ, EnvFitsW w enc ρ → Env.BaseFits Kb ρ →
      compFitsW w enc A R.chDone ρ → X' ρ ≤ xC)
    (hXR : ∃ X', CompXB A E EC R.resume X' ∧ ∀ ρ, EnvFitsW w enc ρ → Env.BaseFits Kb ρ →
      compFitsW w enc A R.resume ρ → X' ρ ≤ xR)
    (hXO : ∃ X', CompXB A E EC R.handlePost X' ∧ ∀ ρ, EnvFitsW w enc ρ → Env.BaseFits Kb ρ →
      compFitsW w enc A R.handlePost ρ → X' ρ ≤ xO)
    (hXF : ∃ X', CompXB A E EC R.finish X' ∧ ∀ ρ, EnvFitsW w enc ρ → Env.BaseFits Kb ρ →
      compFitsW w enc A R.finish ρ → X' ρ ≤ xF) :
    CodecHoles2NY35 w M enc A Q_in YOK E EC R cc FB HB dst xI xP xC xR xO xF Δ ws
      Reach1 Reach2 ReachP q₁ q₂ x :=
  { r with
    extOK := hE
    gen := fun _ _ => hG
    serPre := fun n t s ht hn hR =>
      let ⟨Out, hS, hL, hRr⟩ := r.serPre t ht
      ⟨FitsL Wb L (Ty.sum Cd.R ch), Out, r.respFitsPre n t s ht hn hR,
        r.chFitsPre n t s ht hn hR, hS,
        fun bs r' s' hv => hL bs r' (r.respFitsPre n t s ht hn hR r' s' hv),
        fun bs c pv s' hv => hRr bs c (r.chFitsPre n t s ht hn hR c pv s' hv)⟩
    serCD := fun n s b hn hR =>
      let ⟨Out, hS, hO⟩ := r.serCD
      ⟨FitsL Wb L ch, Out, r.chFitsCD n s b hn hR, hS,
        fun bs v hv => hO bs v (r.chFitsCD n s b hn hR v hv)⟩
    serRes := fun pv s t y ht hy hR =>
      let ⟨Out, hS, hO⟩ := r.serRes t ht
      ⟨FitsL Wb L Cd.R, Out, r.respFitsRes pv s y hy hR, hS,
        fun bs v hv => hO bs v.1 (r.respFitsRes pv s y hy hR v hv)⟩
    serPost := fun n t s ht hn hR =>
      let ⟨Out, hS, hO⟩ := r.serPost t ht
      ⟨FitsL Wb L Cd.R, Out, r.respFitsPost n t s ht hn hR, hS,
        fun bs v hv => hO bs v.1 (r.respFitsPost n t s ht hn hR v hv)⟩
    serFin := fun n s b y hy hn hR =>
      let ⟨Out, hS, hO⟩ := r.serFin
      ⟨FitsL Wb L out, Out, r.outFits n s b y hy hn hR, hS,
        fun bs v hv => hO bs v (r.outFits n s b y hy hn hR v hv)⟩
    xInit :=
      let ⟨X, hX, hb⟩ := hXI; let ⟨_, hD, hIn, hOK⟩ := r.desInit
      ⟨X, hX, hb _ ⟨valFitsW_of_desOK hD hIn hOK r.layInit.2.1
        (fits_HB_tD r.width (by have := r.ΔInit; omega)), trivial⟩ ⟨r.blobInit, trivial⟩ r.fitsInit⟩
    xPre :=
      let ⟨X, hX, hb⟩ := hXP; let ⟨_, hD, hIn⟩ := r.desPre
      ⟨X, hX, fun n t snap s ht hn hI hR =>
        let hBf := r.blobPre n t snap s ht hn hI hR
        hb _ ⟨Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2,
          valFitsW_of_desOK hD (hIn t ht).1 (hIn t ht).2 r.layPre.2.1
            (fits_HB_tD r.width (by have := r.ΔPre; omega)), trivial⟩
          ⟨hBf.1, hBf.2, trivial⟩ (r.fitsPre n t snap s ht hn hI hR)⟩
    xCD :=
      let ⟨X, hX, hb⟩ := hXC; let ⟨_, hD, hIn⟩ := r.desCD
      ⟨X, hX, fun n snap s b hn hI hR =>
        let hBf := r.blobCD n snap s b hn hI hR
        hb _ ⟨Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2,
          valFitsW_of_desOK hD (hIn b).1 (hIn b).2 r.layCD.2.1
            (fits_HB_tD r.width (by have := r.ΔCD; omega)), trivial⟩
          ⟨hBf.1, hBf.2, trivial⟩ (r.fitsCD n snap s b hn hI hR)⟩
    xRes :=
      let ⟨X, hX, hb⟩ := hXR; let ⟨_, hD, hIn⟩ := r.desRes
      ⟨X, hX, fun snap pv s y hy hI hR =>
        let hBf := r.blobRes snap pv s y hy hI hR
        let hP := Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2
        hb _ ⟨hP.2, hP.1, valFitsW_of_desOK hD (hIn y hy).1 (hIn y hy).2 r.layRes.2.1
            (fits_HB_tD r.width (by have := r.ΔRes; omega)), trivial⟩
          ⟨hBf.1, hBf.2.1, hBf.2.2, trivial⟩ (r.fitsRes snap pv s y hy hI hR)⟩
    xPost :=
      let ⟨X, hX, hb⟩ := hXO; let ⟨_, hD, hIn⟩ := r.desPost
      ⟨X, hX, fun n t snap s ht hn hI hR =>
        let hBf := r.blobPost n t snap s ht hn hI hR
        hb _ ⟨Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2,
          valFitsW_of_desOK hD (hIn t ht).1 (hIn t ht).2 r.layPost.2.1
            (fits_HB_tD r.width (by have := r.ΔPost; omega)), trivial⟩
          ⟨hBf.1, hBf.2, trivial⟩ (r.fitsPost n t snap s ht hn hI hR)⟩
    xFin :=
      let ⟨X, hX, hb⟩ := hXF; let ⟨_, hD, hIn⟩ := r.desFin
      ⟨X, hX, fun n snap s b y hy hn hI hR =>
        let hBf := r.blobFin n snap s b y hy hn hI hR
        let hP := valFitsW_of_desOK hD (hIn b y hy).1 (hIn b y hy).2 r.layFin.2.1
          (fits_HB_tD r.width (by have := r.ΔFin; omega))
        hb _ ⟨Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2, hP.1, hP.2, trivial⟩
          ⟨hBf.1, hBf.2.1, hBf.2.2, trivial⟩ (r.fitsFin n snap s b y hy hn hI hR)⟩ }

end Resid2

section Two

variable {ι : Type} {T : OracleSpec ι} {κ : Type} {G : OracleSpec κ}
  {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}

set_option linter.unusedVariables false in
/-- **The compiled two-stage PQXDH program.** -/
@[expose] def pqProg2 (I : Iface pqAtomicSig T) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (w : Nat) (hw : 64 ≤ w) (B_A c q : Nat) (cc : CodecCode pqAtomicSig) (FB HB dst : Nat) :
    TwoStageRAMTransducer :=
  compileRed235 w (pqE w hw) (pqEC I hI tc w B_A) R
    (codecRC2 w (pqE w hw) (pqEC I hI tc w B_A) R cc FB HB dst
      (compSum (pqSw I B_A w) R.init) (compSum (pqSw I B_A w) R.handlePre)
      (compSum (pqSw I B_A w) R.chDone) (compSum (pqSw I B_A w) R.resume)
      (compSum (pqSw I B_A w) R.handlePost) (compSum (pqSw I B_A w) R.finish))

end Two

/-! ## 5. Trusted-vocabulary restatement (`*_tv`) -/

/-- The game-query guard `AllGameQueries Q_in` is the VCVio structural bound
`IsQueryBound oa () (fun t _ => Sum.elim (fun _ => True) Q_in t) (fun _ _ => ())`. -/
theorem allGameQueries_iff_isQueryBound {κ : Type} {G : OracleSpec κ} (Q_in : G.Domain → Prop)
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    AllGameQueries Q_in oa ↔
      IsQueryBound oa () (fun t _ => Sum.elim (fun _ => True) Q_in t) (fun _ _ => ()) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind q _ ih =>
    rcases q with u | t
    · simp only [AllGameQueries, construct_query_bind, isQueryBound_query_bind_iff,
        Sum.elim_inl, true_and] at ih ⊢
      exact forall_congr' ih
    · simp only [AllGameQueries, construct_query_bind, isQueryBound_query_bind_iff,
        Sum.elim_inr] at ih ⊢
      exact and_congr_right fun _ => forall_congr' ih

/-- Transport of the answer codec from the inline wire spec to `wireSpec I` (definitionally
equal), so that the untrusted `PqResid*` hypotheses elaborate under the trusted-vocabulary
`letI`. Used only to elaborate residual hypotheses. -/
@[expose, reducible] def wireAnsOfCod {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [h : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (I.cod q.1).denote)] :
    BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) := h

attribute [local instance] wireAnsOfCod

section SingleTV

variable {ι : Type} {T : OracleSpec ι} {κ : Type} {G : OracleSpec κ}
  {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}

/-- **T1, single-stage, trusted-vocabulary form (draft).** Untrusted names appear only in the
compiled program `pqProg1` and in the discharged-later hypotheses (`PqShape`, `TagCode`,
`RedQueriesIn`/`TagSmall`, `CodecCode`, `PqResid1`). -/
theorem t1_single_tv (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (hq : 1 ≤ b.q_total)
    {I : Iface pqAtomicSig T} (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (hIo : IoHonest pqAtomicOps I Cd)
    (hc : R.totalCost b.q_total ≤ SignalPqxdh.Security.stepCostBudget S b)
    (w : Nat) (hw : 64 ≤ w) (hw' : w ≤ 192) (hU : RedQueriesIn (TagSmall w tc.enc) R)
    (B_A : Nat) (hB : B_A < 2 ^ w)
    (cc : CodecCode pqAtomicSig) (FB HB dst cC cC0 L : Nat)
    (hcc : cc.tD + cc.tS ≤
      cC * (2 * (2 * (SignalPqxdh.Security.stepCostBudget S b + b.q_total + 1) * (B_A + 1)) + 1) +
        cC0) :
    let c := SignalPqxdh.Security.stepCostBudget S b
    let q := b.q_total
    let W := 2 * (c + q + 1) * (B_A + 1)
    let P := pqProg1 I hI tc R w hw B_A c q cc FB HB dst
    P.tInit + q * P.tStep + P.tFin ≤
        36 * 31162 * (R.totalCost q + R.ioTotal q (2 * W)) +
          (2 * cC + 2 * cC0 + 18) * (q + 1) * (2 * W + 1) + 15 ∧
    P.tInit + q * P.tStep + P.tFin ≤
        576 * 31162 * timeBudget c W + (2 * cC + 2 * cC0 + 18) * (q + 1) * (2 * W + 1) + 15 ∧
      (letI := wordSigmaCodec w I.dom tc.enc tc.dec
       letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (I.cod q.1).denote) :=
         wordAnsCodec w I.dom I.cod tc.enc tc.dec
       ∀ (Q_in : G.Domain → Prop)
         (ws : TransducerWireSpec G (fun q : (Σ g : I.Tag, (I.dom g).denote) => (I.cod q.1).denote)
           T rIn.denote aIn.denote aOut.denote out.denote),
         (∀ u, ws.bridge.fwdUnif u = I.fwdU u) →
         (∀ (g : I.Tag) (x : (I.dom g).denote),
           ws.bridge.fwdChal ⟨g, x⟩ = I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _)) →
         ∀ (Δ : Nat) (x : rIn.denote) (Reach : Nat → R.σ.denote → Prop),
           PqResid1 w (pqM w) sEnc (fsWordA w B_A I) Q_in (pqE w hw) (pqEC I hI tc w B_A) R cc
             FB HB dst (compSum (pqSw I B_A w) R.init) (compSum (pqSw I B_A w) R.handle)
             (compSum (pqSw I B_A w) R.finish) Δ ws Reach x q W L (B_A + w + 66)
              (opB := opBlobB 2) (qa := pqAnyB) (ql := pqLenB) →
           ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {σ : Type}
             (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop),
             (∀ (u : unifSpec.Domain) (s : σ), Inv s →
               ∀ p ∈ support ((simulateQ chal (I.fwdU u)).run s), Inv p.2) →
             (∀ (g : I.Tag) (x : (I.dom g).denote) (s : σ), Inv s →
               ∀ p ∈ support ((simulateQ chal
                   (I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _))).run s),
                 (@BitCodec.encode _ ((I.cod g).wordCodec w) p.1).length ≤ B_A ∧ Inv p.2) →
             ∀ (s₀ : σ), Inv s₀ →
             ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
               (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
               (∀ a, IsQueryBound (Adv a) () (fun t _ => Sum.elim (fun _ => True) Q_in t)
                 (fun _ _ => ())) →
               (simulateQ chal (P.eval w (pqM w) ws Adv x q)).run s₀ =
                 (simulateQ chal (R.eval Adv x)).run s₀) := by
  intro c q W P
  obtain ⟨ht0, ht, hs⟩ := t1_single S b hq hS hI tc R hIo hc w hw hw' hU B_A hB cc FB HB dst cC cC0
    L hcc
  refine ⟨ht0, ht, ?_⟩
  intro Q_in ws hb1 hb2 Δ x Reach hR ι' spec' σ chal Inv hA1 hA2 s₀ hs₀ Adv hQ hG
  exact hs Q_in ws ⟨hb1, hb2⟩ Δ x Reach hR chal Inv ⟨hA1, hA2⟩ s₀ hs₀ Adv hQ
    (fun a => (allGameQueries_iff_isQueryBound Q_in (Adv a)).2 (hG a))

end SingleTV

end Computational.Proofs.WordRAM.Compile.PqHeadlineT1
