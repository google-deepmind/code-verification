/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.LiftModelCapsAtomic  -- proof-setup: allow-public-import ModelTblOK, modelE, liftRestRed2 and atomicFamily appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import SampFn, reSampI, reSampR and reSampR2 appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import unifSampR and atomicBaseRand appear in exported signatures
import Computational.Proofs.WordRAM.Form1.LiftCapTransfer2
import Computational.Proofs.LibsignalCli.GenericGameModel

/-!
# Macro-Free Re-Sampled `ModelRAMLink` & `modelCls` Cap Wrappers (`ReSampModelLink`, SC1)

Untrusted, proofs only. Under `RAMMacros.none` and `RAMWordWindow w` (`64 ≤ w ≤ 192`), `.rand`
draws `w`-bit words (`UnifSampRandAtomic.atomicSampCodeR_ok35'`), so `compileRedB` / `compileRed2B`
simulates **`ReSamp.reSampR (atomicSampFn ℓ Pt w hw) Re.kindRed`** and
**`ReSamp.reSampR2 (atomicSampFn ℓ Pt w hw) (Re.prefixRed k)`**, which agree with `Re` **in
distribution (`=ᵈ`)** rather than as raw `OracleComp` syntax trees.

This module bridges that distributional gap end-to-end with zero TCB or statement changes:

1. **`atomicSampFn` & `ansOK_reSampI`**:
   * `atomicSampFn ℓ Pt w hw`: `fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) s`,
     along with `atomicSampFn_deq`.
   * `ansOK_reSampI`: `AnsOK` transfers from `I` to `reSampI I f` whenever `stbl _ = none`.
2. **`reSampR` / `reSampR2` `modelCls` cap wrappers** (`![2 * qTot, c]`, `![0, c]`, `![qTot, c]`):
   * Generic wrappers over `liftRed` / `liftRestRed` / `liftRed2` / `liftRestRed2` (`reSampR` and
     `reSampR2` preserve `totalCost`, `totalQueries`, and per-phase `queries`).
   * Concrete wrappers on any `CompositionCostedReductionsBounded` bundle and directly on
     `atomicFamily Pt S ℓ` (`concreteCompositionRedsAtomicV2`).
3. **Tree-level coin-swap coupling (`CoinSwap`) & distributional transfers**:
   * `reSampR_isQueryBoundP_iff`, `reSampR2_eval2_isQueryBoundP_iff`,
     `reSampR_keyInd_queryBounded_iff`, `reSampR2_makesAtMostQueries_iff`: `.inr` game-query bounds
     (`QueryBounded`, `MakesAtMostQueries`) are identical between `reSampR`/`reSampR2` and `R`.
   * `stageOneAsProbComp_eval1_reSampR2_deq`, `support_stageOneAsProbComp_eval1_reSampR2`:
     `stageOneAsProbComp` distributions and supports agree on `reSampR2.eval1` vs `R.eval1`.
   * `keyIndAdv_reSampR_eq`, `stageOne_gameR_reSampR2_evalDist_eq`: `KeyIndAdvantageForHandshake`
     and stage-1-mixed `SM.gameR` output distributions agree on `reSampR`/`reSampR2` vs `R`.
4. **`modelRAMLink_of_reSampSimEq`, `modelRAMLink_atomic_of_reSampSimEq`, and
   `modelSecureRAM_of_reSampSimLinked`**:
   * Builds `ModelRAMLink` (and `ModelSecureRAM S ℓ`) directly from simulation equalities against
     `reSampR (atomicSampFn ℓ Pt w hw) Re.kindRed` and
     `reSampR2 (atomicSampFn ℓ Pt w hw) (Re.prefixRed k)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.ReSampModelLink

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec OracleRAMTransducer TwoStageRAMTransducer
  RAMMacros RAMWordWindow ramWireMax RAMWidthOK AllGameQueriesFit)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid iterM findML anyML mapML consumeFirstML foldML handlerImpl runFuel
  AtomicBaseUnif atomicBaseSamplers atomicE2EOps e2eKeyIndTargetIface e2eSessionTargetIface)
open CryptoGames (SMSchemeR)
open CryptoGames.LibsignalSession (Crypto PublicKey GhostState)
open CryptoGames.SM (MakesAtMostQueries ConfigR runR gameR)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes bhTargetGameSpec CompositionCostedReductions
  CompositionCostedReductionsBounded stageOneAsProbComp keyIndReductionBudget
  KeyIndAdvantageForHandshake pqxdhKeyIndExpForHandshake bhE2ECostBudget bhE2EExpWithKi
  paramsIdsWithSpqr sessionSchemeFixedSpk configRefuseEarlyBobCorr modelIface modelAdvRun
  ComposedAdvantage)
open CryptoVerification.E2E.RAM (MPrimG SessG BhG PrefixCtx ModelPrimArgs ModelRAMReds
  ModelRAMFamily ModelRAMRedsOK modelCls kindWire kindAdv prefixStage1 prefixStage2 modelRAMTime
  modelRAMTimeByKind modelWireMin ModelSecureRAM)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl RestQ withOpQ AnsOK liftRed
  liftRed2 inlRed_eval)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR reSampR2
  queries_reSampC totalCost_reSampR totalQueries_reSampR totalCost_reSampR2 totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif eval_reSampR eval1_reSampR2
  eval2_reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.WordRAM.Form1.LiftCapTransfer2 (isQueryBoundP_bind_of_zero
  isQueryBoundP_of_bind_of_zero)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (ModelTblOK liftRed_modelCls_bounds
  liftRed2_eval1_modelCls_bounds liftRed2_eval2_modelCls_bounds
  liftRestRed2_eval1_modelCls_bounds liftRestRed2_eval2_modelCls_bounds)
open Computational.Proofs.WordRAM.Form1.LiftModelCapsAtomic (fwdU_e2eKeyIndTargetIface_wQ
  fwdU_e2eSessionTargetIface_wQ bhTargetAdvPerInstanceBounded_isRight)
open Computational.Proofs.WordRAM.Form1.Composition.Assembly (ModelRAMLink atomicFamily)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded
  bhTargetAdvPerInstanceBounded_modelAdvRun)
open Computational.Proofs.E2E.Dsl.M4AtomicWitness (concreteCompositionFamilyAtomic_bounded
  concreteCompositionRedsAtomic_spec)

/-! ## 1. Atomic macro-free sampler function & `AnsOK` transfer -/

/-- Macro-free word-by-word atomic base sampler function (`w`-bit `.rand` draws, low bits kept). -/
@[expose] def atomicSampFn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hw : 0 < w) :
    (s : (atomicBaseSamplers ℓ Pt).Samp) → ((atomicBaseSamplers ℓ Pt).sDom s).denote →
      ProbComp ((atomicBaseSamplers ℓ Pt).sTy s).denote :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) s

/-- `atomicSampFn ℓ Pt w hw` agrees in distribution (`=ᵈ`) with `atomicBaseSamplers ℓ Pt`. -/
theorem atomicSampFn_deq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hw : 0 < w) :
    ∀ s x, atomicSampFn ℓ Pt w hw s x =ᵈ (atomicBaseSamplers ℓ Pt).samp s x :=
  atomicSampR_deq w hw

/-! ## 2. `reSampR` / `reSampR2` `modelCls` cap wrappers -/

section GenericCaps

variable {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
  {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- Generic 1-stage `![qW, c]` `modelCls` cap bound on `liftRed (reSampI I f) … (reSampR f R)`. -/
theorem liftRed_reSampR_modelCls_bounds (f : SampFn I)
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl (reSampI I f) (unifSpec + (MPrimG ℓ Pt + W))}
    (htbl : ModelTblOK (W := W) tbl)
    (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    (hfwd : ∀ n, (I.fwdU n).IsQueryBoundP (wQ ιW) 0)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    {q qW c : ℕ}
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun i => i.isRight = true) q)
    (hW : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qW)
    (hc : R.totalCost q ≤ c) (x : rIn.denote) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRed (reSampI I f) (modelE ℓ Pt W) tbl stbl (reSampR f R)).eval Adv x)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW, c] j) :=
  liftRed_modelCls_bounds htbl hstbl hfwd (reSampR f R) Adv hQ
    (by
      have hq : (reSampR f R).totalQueries (I := reSampI I f) (fun _ => 1) (fun _ => 0) q =
          R.totalQueries (fun _ => 1) (fun _ => 0) q :=
        totalQueries_reSampR f R (fun _ => 1) (fun _ => 0) q
      omega)
    (by rw [totalCost_reSampR f R q]; exact hc) x

/-- `liftRestRed2.eval1` version of `liftRed2_reSampR2_eval1_modelCls_bounds`. -/
theorem liftRestRed2_reSampR2_eval1_modelCls_bounds (f : SampFn I)
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl (reSampI I f) (unifSpec + (MPrimG ℓ Pt + W))}
    {Rt : RestQ S (unifSpec + (MPrimG ℓ Pt + W))}
    (htbl : ModelTblOK (W := W) tbl)
    (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    (hfwd : ∀ n, (I.fwdU n).IsQueryBoundP (wQ ιW) 0)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    {q₁ qW₁ c : ℕ} (x : rIn.denote) (dflt : aOut.denote)
    (hW₁ : R.init.queries (fun _ => 1) (fun _ => 0) +
      q₁ * R.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R.chDone.queries (fun _ => 1) (fun _ => 0) ≤ qW₁)
    (hc : R.totalCost q₁ ≤ c) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRestRed2 (reSampI I f) (modelE ℓ Pt W) tbl stbl Rt (reSampR2 f R)).eval1 Adv x q₁ dflt)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW₁, c] j) :=
  liftRestRed2_eval1_modelCls_bounds htbl hstbl hfwd (reSampR2 f R) Adv x dflt
    (by
      have h1 : (reSampC f R.init).queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) =
          R.init.queries (fun _ => 1) (fun _ => 0) :=
        queries_reSampC f (fun _ => 1) (fun _ => 0) R.init
      have h2 : (reSampC f R.handlePre).queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) =
          R.handlePre.queries (fun _ => 1) (fun _ => 0) :=
        queries_reSampC f (fun _ => 1) (fun _ => 0) R.handlePre
      have h3 : (reSampC f R.chDone).queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) =
          R.chDone.queries (fun _ => 1) (fun _ => 0) :=
        queries_reSampC f (fun _ => 1) (fun _ => 0) R.chDone
      show (reSampC f R.init).queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) +
          q₁ * (reSampC f R.handlePre).queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) +
          (reSampC f R.chDone).queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) ≤ qW₁
      rw [h1, h2, h3]
      exact hW₁)
    (by rw [totalCost_reSampR2 f R q₁]; exact hc)

/-- `liftRestRed2.eval2` version of `liftRed2_reSampR2_eval2_modelCls_bounds`. -/
theorem liftRestRed2_reSampR2_eval2_modelCls_bounds (f : SampFn I)
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl (reSampI I f) (unifSpec + (MPrimG ℓ Pt + W))}
    {Rt : RestQ S (unifSpec + (MPrimG ℓ Pt + W))}
    (htbl : ModelTblOK (W := W) tbl)
    (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    (hfwd : ∀ n, (I.fwdU n).IsQueryBoundP (wQ ιW) 0)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {q₂ qW₂ c : ℕ}
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (y : rIn2.denote) (dflt : aOut.denote)
    (hW₂ : R.totalQueries (fun _ => 1) (fun _ => 0) q₂ ≤ qW₂)
    (hc : R.totalCost q₂ ≤ c) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRestRed2 (reSampI I f) (modelE ℓ Pt W) tbl stbl Rt (reSampR2 f R)).eval2 m y q₂ dflt)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW₂, c] j) :=
  liftRestRed2_eval2_modelCls_bounds htbl hstbl hfwd (reSampR2 f R) m y dflt
    (by
      have hq : (reSampR2 f R).totalQueries (I := reSampI I f) (fun _ => 1) (fun _ => 0) q₂ =
          R.totalQueries (fun _ => 1) (fun _ => 0) q₂ :=
        totalQueries_reSampR2 f R (fun _ => 1) (fun _ => 0) q₂
      omega)
    (by rw [totalCost_reSampR2 f R q₂]; exact hc)

end GenericCaps

section AtomicCaps

variable {Pt : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
  {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem} {qep : ℕ}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}

/-- **`hY` (`![2 * qTot, c]`) on `liftRed … (reSampR f R.kindRed)`** for any bounded `R`. -/
theorem bounded_reSampR_kindRed_modelCls_bounds
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    {tbl : OpQTbl (atomicE2EOps ℓ P C K decT encT)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    {stbl : SampQTbl (reSampI (e2eKeyIndTargetIface S ℓ Pt) f)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    (htbl : ModelTblOK (W := SignalPqxdh.keyIndSpec S) tbl)
    (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    {R : CompositionCostedReductions S ℓ P C K qep decT encT}
    (hR : CompositionCostedReductionsBounded P C K qep decT encT b qStart qs R)
    {B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    (hB : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRed (reSampI (e2eKeyIndTargetIface S ℓ Pt) f)
        (modelE ℓ Pt (SignalPqxdh.keyIndSpec S)) tbl stbl (reSampR f R.kindRed)).eval
        (fun _ => B_A) ())
      (fun i => modelCls ℓ Pt (SignalPqxdh.KeyIndQuery S) j i = true) (![2 * qTot, c] j) :=
  liftRed_reSampR_modelCls_bounds f htbl hstbl (fwdU_e2eKeyIndTargetIface_wQ S ℓ Pt) R.kindRed
    (fun _ => B_A) (fun _ => bhTargetAdvPerInstanceBounded_isRight hB) hR.1.1.2.2.1 hR.1.1.1 ()

/-- `liftRestRed` version of `bounded_reSampR_kindRed_modelCls_bounds`. -/
theorem bounded_reSampR_kindRed_liftRest_modelCls_bounds
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    {tbl : OpQTbl (atomicE2EOps ℓ P C K decT encT)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    {stbl : SampQTbl (reSampI (e2eKeyIndTargetIface S ℓ Pt) f)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    {Rt : RestQ (_root_.ReductionDsl.atomicSig ℓ Pt)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    (htbl : ModelTblOK (W := SignalPqxdh.keyIndSpec S) tbl)
    (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    {R : CompositionCostedReductions S ℓ P C K qep decT encT}
    (hR : CompositionCostedReductionsBounded P C K qep decT encT b qStart qs R)
    {B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    (hB : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRestRed (reSampI (e2eKeyIndTargetIface S ℓ Pt) f)
        (modelE ℓ Pt (SignalPqxdh.keyIndSpec S)) tbl stbl Rt (reSampR f R.kindRed)).eval
        (fun _ => B_A) ())
      (fun i => modelCls ℓ Pt (SignalPqxdh.KeyIndQuery S) j i = true) (![2 * qTot, c] j) := by
  simpa only [liftRestRed, inlRed_eval] using
    bounded_reSampR_kindRed_modelCls_bounds f htbl hstbl hR hB

/-- `liftRestRed2.eval1` version of `bounded_reSampR2_prefixRed_eval1_modelCls_bounds`. -/
theorem bounded_reSampR2_prefixRed_liftRest_eval1_modelCls_bounds
    (f : SampFn (e2eSessionTargetIface ℓ Pt))
    {tbl : OpQTbl (atomicE2EOps ℓ P C K decT encT) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {stbl : SampQTbl (reSampI (e2eSessionTargetIface ℓ Pt) f)
      (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {Rt : RestQ (_root_.ReductionDsl.atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (htbl : ModelTblOK (W := SessG ℓ) tbl)
    (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    {R : CompositionCostedReductions S ℓ P C K qep decT encT}
    (hR : CompositionCostedReductionsBounded P C K qep decT encT b qStart qs R)
    {k : ℕ} (hk : k < qStart)
    (Adv : Unit → OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (x : Unit) (dflt : Bool) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRestRed2 (reSampI (e2eSessionTargetIface ℓ Pt) f) (modelE ℓ Pt (SessG ℓ)) tbl stbl Rt
        (reSampR2 f (R.prefixRed k))).eval1 Adv x qTot dflt)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![0, c] j) := by
  have h0 : (R.prefixRed k).init.queries (fun _ => 1) (fun _ => 0) +
      (R.prefixRed k).handlePre.queries (fun _ => 1) (fun _ => 0) +
      (R.prefixRed k).chDone.queries (fun _ => 1) (fun _ => 0) = 0 :=
    (hR.1.2 k hk).2.2.1
  have hab := Nat.eq_zero_of_add_eq_zero_right h0
  have ha := Nat.eq_zero_of_add_eq_zero_right hab
  have hb := Nat.eq_zero_of_add_eq_zero_left hab
  have hc0 := Nat.eq_zero_of_add_eq_zero_left h0
  exact liftRestRed2_reSampR2_eval1_modelCls_bounds f htbl hstbl
    (fwdU_e2eSessionTargetIface_wQ ℓ Pt) (R.prefixRed k) Adv x dflt
    (by rw [ha, hb, hc0]; simp) (hR.1.2 k hk).1

/-- `liftRestRed2.eval2` version of `bounded_reSampR2_prefixRed_eval2_modelCls_bounds`. -/
theorem bounded_reSampR2_prefixRed_liftRest_eval2_modelCls_bounds
    (f : SampFn (e2eSessionTargetIface ℓ Pt))
    {tbl : OpQTbl (atomicE2EOps ℓ P C K decT encT) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {stbl : SampQTbl (reSampI (e2eSessionTargetIface ℓ Pt) f)
      (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {Rt : RestQ (_root_.ReductionDsl.atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (htbl : ModelTblOK (W := SessG ℓ) tbl)
    (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    {R : CompositionCostedReductions S ℓ P C K qep decT encT}
    (hR : CompositionCostedReductionsBounded P C K qep decT encT b qStart qs R)
    {k : ℕ} (hk : k < qStart)
    (m : Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (R.prefixRed k).π.denote
      (R.prefixRed k).σ.denote (_root_.ReductionDsl.prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
    (y dflt : Bool) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRestRed2 (reSampI (e2eSessionTargetIface ℓ Pt) f) (modelE ℓ Pt (SessG ℓ)) tbl stbl Rt
        (reSampR2 f (R.prefixRed k))).eval2 m y qTot dflt)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![qTot, c] j) :=
  liftRestRed2_reSampR2_eval2_modelCls_bounds f htbl hstbl (fwdU_e2eSessionTargetIface_wQ ℓ Pt)
    (R.prefixRed k) m y dflt (hR.1.2 k hk).2.2.2.1 (hR.1.2 k hk).1

end AtomicCaps

section AtomicFamilyCaps

variable {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
  (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
  (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

/-- **`hY` (`![2 * qTot, c]`) directly on `reSampR f (atomicFamily …).kindRed` (`liftRestRed`).** -/
theorem atomicFamily_reSampR_kindRed_liftRest_modelCls_bounds
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    {tbl : OpQTbl (atomicE2EOps ℓ P C K decT encT)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    {stbl : SampQTbl (reSampI (e2eKeyIndTargetIface S ℓ Pt) f)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    {Rt : RestQ (_root_.ReductionDsl.atomicSig ℓ Pt)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S))}
    (htbl : ModelTblOK (W := SignalPqxdh.keyIndSpec S) tbl)
    (hstbl : ∀ s, stbl s = none := by intro _; rfl)
    {B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    (hB : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRestRed (reSampI (e2eKeyIndTargetIface S ℓ Pt) f)
        (modelE ℓ Pt (SignalPqxdh.keyIndSpec S)) tbl stbl Rt
        (reSampR f (atomicFamily Pt S ℓ P C K qep decT encT b qStart qDR qInst).kindRed)).eval
        (fun _ => B_A) ())
      (fun i => modelCls ℓ Pt (SignalPqxdh.KeyIndQuery S) j i = true) (![2 * qTot, c] j) :=
  bounded_reSampR_kindRed_liftRest_modelCls_bounds f htbl hstbl
    (concreteCompositionFamilyAtomic_bounded (Pt := Pt) S ℓ P C K qep decT encT b qStart qs) hB

end AtomicFamilyCaps

/-! ## 3. Tree-level coin-swap coupling (`CoinSwap`) & game-query bound invariance -/

section CoinSwap

variable {ιW : Type} {W : OracleSpec ιW}

/-- Coin-forwarding implementation into the left `.inl` summand of `unifSpec + W`. -/
@[expose] def inlCoins : QueryImpl unifSpec (OracleComp (unifSpec + W)) :=
  fun n => liftM ((unifSpec + W).query (.inl n))

/-- Every coin-only computation forwarded along `inlCoins` makes `0` queries to any predicate `P`
that vanishes on `.inl`. -/
theorem isQueryBoundP_inlCoins {α : Type} {P : (unifSpec + W).Domain → Prop} [DecidablePred P]
    (hP : ∀ n, ¬ P (.inl n)) (p : ProbComp α) :
    IsQueryBoundP (simulateQ (inlCoins (W := W)) p) P 0 := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n oa ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, inlCoins]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (hP n), fun u => ?_⟩
    simp [hP n, ih u]

/-- Support of `simulateQ inlCoins p` equals `support p`. -/
theorem support_inlCoins {α : Type} (p : ProbComp α) :
    support (simulateQ (inlCoins (W := W)) p) = support p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n oa ih =>
    ext a
    simp only [simulateQ_bind, simulateQ_spec_query, inlCoins, mem_support_bind_iff,
      mem_support_query, true_and, ih]

/-- Tree-level coupling on `OracleComp (unifSpec + W)` allowing coin-only `.inl` subcomputations
to be swapped whenever their supports coincide. Preserves `IsQueryBoundP` for **every** predicate
`P` vanishing on `.inl`. -/
inductive CoinSwap : {α : Type} → OracleComp (unifSpec + W) α → OracleComp (unifSpec + W) α → Prop
  | pure {α : Type} (x : α) : CoinSwap (pure x) (pure x)
  | query_bind {α : Type} (t : (unifSpec + W).Domain)
      {ka kb : (unifSpec + W).Range t → OracleComp (unifSpec + W) α} :
      (∀ u, CoinSwap (ka u) (kb u)) →
      CoinSwap ((liftM ((unifSpec + W).query t) : OracleComp (unifSpec + W) _) >>= ka)
        ((liftM ((unifSpec + W).query t) : OracleComp (unifSpec + W) _) >>= kb)
  | coin_bind {α β : Type} (p q : ProbComp β) (hsupp : support p = support q)
      {ka kb : β → OracleComp (unifSpec + W) α} :
      (∀ x, CoinSwap (ka x) (kb x)) →
      CoinSwap (simulateQ (inlCoins (W := W)) p >>= ka) (simulateQ (inlCoins (W := W)) q >>= kb)

theorem CoinSwap.refl {α : Type} (oa : OracleComp (unifSpec + W) α) : CoinSwap oa oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact .pure x
  | query_bind t oa ih => exact .query_bind t ih

theorem CoinSwap.bind {α β : Type} {a b : OracleComp (unifSpec + W) α}
    {f g : α → OracleComp (unifSpec + W) β}
    (h : CoinSwap a b) (hfg : ∀ x, CoinSwap (f x) (g x)) : CoinSwap (a >>= f) (b >>= g) := by
  induction h with
  | pure x => simpa using hfg x
  | query_bind t _ ih =>
    rw [bind_assoc, bind_assoc]
    exact .query_bind t ih
  | coin_bind p q hsupp _ ih =>
    rw [bind_assoc, bind_assoc]
    exact .coin_bind p q hsupp ih

theorem CoinSwap.map {α β : Type} {a b : OracleComp (unifSpec + W) α}
    (h : CoinSwap a b) (f : α → β) : CoinSwap (f <$> a) (f <$> b) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun _ => .pure _

theorem CoinSwap.coin {α : Type} {p q : ProbComp α} (h : p =ᵈ q) :
    CoinSwap (simulateQ (inlCoins (W := W)) p) (simulateQ (inlCoins (W := W)) q) := by
  rw [← bind_pure (simulateQ (inlCoins (W := W)) p), ← bind_pure (simulateQ (inlCoins (W := W)) q)]
  exact .coin_bind p q (OracleComp.support_eq_of_evalDistEq h) fun x => .pure x

/-- **`CoinSwap` preserves `IsQueryBoundP` for every predicate `P` vanishing on `.inl`.** -/
theorem CoinSwap.isQueryBoundP_iff {α : Type} {a b : OracleComp (unifSpec + W) α}
    (h : CoinSwap a b) {P : (unifSpec + W).Domain → Prop} [DecidablePred P]
    (hP : ∀ n, ¬ P (.inl n)) :
    ∀ k : ℕ, IsQueryBoundP a P k ↔ IsQueryBoundP b P k := by
  induction h with
  | pure _ => intro _; exact Iff.rfl
  | query_bind t _ ih =>
    intro k
    rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
    exact and_congr Iff.rfl (forall_congr' fun u => ih u _)
  | coin_bind p q hsupp _ ih =>
    intro k
    have hp0 := isQueryBoundP_inlCoins (W := W) hP p
    have hq0 := isQueryBoundP_inlCoins (W := W) hP q
    refine ⟨fun hL => isQueryBoundP_bind_of_zero hq0 fun x hx => ?_,
      fun hR => isQueryBoundP_bind_of_zero hp0 fun x hx => ?_⟩
    · rw [support_inlCoins, ← hsupp, ← support_inlCoins (W := W)] at hx
      exact (ih x k).1 (isQueryBoundP_of_bind_of_zero hp0 hL x hx)
    · rw [support_inlCoins, hsupp, ← support_inlCoins (W := W)] at hx
      exact (ih x k).2 (isQueryBoundP_of_bind_of_zero hq0 hR x hx)

theorem CoinSwap.iterM {α : Type} {f g : α → OracleComp (unifSpec + W) α}
    (h : ∀ a, CoinSwap (f a) (g a)) :
    ∀ (n : ℕ) (a : α), CoinSwap (iterM f n a) (iterM g n a)
  | 0, _ => by simp only [ReductionDsl.iterM]; exact .refl _
  | n + 1, a => by simp only [ReductionDsl.iterM]; exact (h a).bind fun b => CoinSwap.iterM h n b

theorem CoinSwap.findML {α : Type} {p q : α → OracleComp (unifSpec + W) Bool}
    (h : ∀ a, CoinSwap (p a) (q a)) :
    ∀ l : List α, CoinSwap (findML p l) (findML q l)
  | [] => by simp only [ReductionDsl.findML]; exact .refl _
  | x :: xs => by
    simp only [ReductionDsl.findML]
    refine (h x).bind fun b => ?_
    cases b
    · simpa using CoinSwap.findML h xs
    · simpa using .refl _

theorem CoinSwap.anyML {α : Type} {p q : α → OracleComp (unifSpec + W) Bool}
    (h : ∀ a, CoinSwap (p a) (q a)) :
    ∀ l : List α, CoinSwap (anyML p l) (anyML q l)
  | [] => by simp only [ReductionDsl.anyML]; exact .refl _
  | x :: xs => by
    simp only [ReductionDsl.anyML]
    refine (h x).bind fun b => ?_
    cases b
    · simpa using CoinSwap.anyML h xs
    · simpa using .refl _

theorem CoinSwap.mapML {α β : Type} {f g : α → OracleComp (unifSpec + W) β}
    (h : ∀ a, CoinSwap (f a) (g a)) :
    ∀ l : List α, CoinSwap (mapML f l) (mapML g l)
  | [] => by simp only [ReductionDsl.mapML]; exact .refl _
  | x :: xs => by
    simp only [ReductionDsl.mapML]
    exact (h x).bind fun _ => (CoinSwap.mapML h xs).bind fun _ => .refl _

theorem CoinSwap.consumeFirstML {α : Type} {p q : α → OracleComp (unifSpec + W) Bool}
    (mark : α → α) (h : ∀ a, CoinSwap (p a) (q a)) :
    ∀ l : List α, CoinSwap (consumeFirstML p mark l) (consumeFirstML q mark l)
  | [] => by simp only [ReductionDsl.consumeFirstML]; exact .refl _
  | x :: xs => by
    simp only [ReductionDsl.consumeFirstML]
    refine (h x).bind fun b => ?_
    cases b
    · simpa using (CoinSwap.consumeFirstML mark h xs).map _
    · simpa using .refl _

theorem CoinSwap.foldML {α β : Type} {f g : α → β → OracleComp (unifSpec + W) β}
    (h : ∀ a b, CoinSwap (f a b) (g a b)) :
    ∀ (b : β) (l : List α), CoinSwap (foldML f b l) (foldML g b l)
  | _, [] => by simp only [ReductionDsl.foldML]; exact .refl _
  | b, x :: xs => by
    simp only [ReductionDsl.foldML]
    exact (h x b).bind fun b' => CoinSwap.foldML h b' xs

theorem CoinSwap.simulateQ_run {κ' : Type} {G' : OracleSpec κ'} {σ' : Type}
    {impl₁ impl₂ : QueryImpl G' (StateT σ' (OracleComp (unifSpec + W)))}
    (h : ∀ q s, CoinSwap ((impl₁ q).run s) ((impl₂ q).run s)) {α : Type}
    (oa : OracleComp G' α) (s : σ') :
    CoinSwap ((simulateQ impl₁ oa).run s) ((simulateQ impl₂ oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => exact .refl _
  | query_bind t oa ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    exact (h t s).bind fun p => ih p.1 p.2

variable {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)} (f : SampFn I)

theorem coinSwap_eval_reSampC (hfwd : (fun n => I.fwdU n) = inlCoins (W := W))
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (ρ : Env Γ) :
    CoinSwap ((reSampC f c).eval ρ) (c.eval ρ) := by
  induction c with
  | ret _ => exact .refl _
  | bind c k ihc ihk => exact (ihc ρ).bind fun x => ihk (.cons x ρ)
  | ite b c d ihc ihd =>
    simp only [reSampC, Comp.eval]
    split
    · exact ihc ρ
    · exact ihd ρ
  | caseOpt e n s ihn ihs =>
    simp only [reSampC, Comp.eval]
    split
    · exact ihn ρ
    · exact ihs _
  | caseSum e l r ihl ihr =>
    simp only [reSampC, Comp.eval]
    split
    · exact ihl _
    · exact ihr _
  | sample s e =>
    simp only [reSampC, Comp.eval, Iface.liftP, reSampI, hfwd]
    exact CoinSwap.coin (hf s (e.eval ρ))
  | query _ _ => exact .refl _
  | iter n e body ih => exact CoinSwap.iterM (fun a => ih (.cons a ρ)) n (e.eval ρ)
  | findM K l p ih => exact CoinSwap.findML (fun x => ih (.cons x ρ)) _
  | anyM K l p ih => exact CoinSwap.anyML (fun x => ih (.cons x ρ)) _
  | mapM K l g ih => exact CoinSwap.mapML (fun x => ih (.cons x ρ)) _
  | consumeFirstM K l p mk ih => exact CoinSwap.consumeFirstML _ (fun x => ih (.cons x ρ)) _
  | foldM K l z g ih => exact CoinSwap.foldML (fun x acc => ih (.cons x (.cons acc ρ))) _ _

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

theorem coinSwap_eval_reSampR (hfwd : (fun n => I.fwdU n) = inlCoins (W := W))
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    CoinSwap ((reSampR f R).eval Adv x) (R.eval Adv x) := by
  refine (coinSwap_eval_reSampC f hfwd hf R.init _).bind fun p => ?_
  rcases p with ⟨a, s⟩
  refine (CoinSwap.simulateQ_run (fun q s₀ => ?_) (Adv a) s).bind fun p' => ?_
  · rcases q with _ | _
    · exact .refl _
    · exact (coinSwap_eval_reSampC f hfwd hf R.handle _).bind fun _ => .refl _
  · rcases p' with ⟨b, s'⟩
    exact coinSwap_eval_reSampC f hfwd hf R.finish _

theorem coinSwap_runFuel_reSampC (hfwd : (fun n => I.fwdU n) = inlCoins (W := W))
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) {σ : Ty S}
    (h : Comp O I [σ, Cd.Q] (.prod Cd.R σ)) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) (s : σ.denote) :
    CoinSwap (runFuel (C := Cd) (reSampC f h) dflt oa fuel s) (runFuel (C := Cd) h dflt oa fuel s) := by
  induction oa using OracleComp.inductionOn generalizing fuel s with
  | pure _ => exact .refl _
  | query_bind t k ih =>
    rcases t with _ | _
    · exact (CoinSwap.refl _).bind fun u => ih u fuel s
    · cases fuel with
      | zero => exact .refl _
      | succ fuel => exact (coinSwap_eval_reSampC f hfwd hf h _).bind fun p => ih _ fuel p.2

theorem coinSwap_eval2_reSampR2 (hfwd : (fun n => I.fwdU n) = inlCoins (W := W))
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    CoinSwap ((reSampR2 f R).eval2 m y fuel dflt) (R.eval2 m y fuel dflt) := by
  rcases m with ⟨b, s⟩ | ⟨t, c, p, s, k⟩
  · exact coinSwap_eval_reSampC f hfwd hf R.finish _
  · unfold TwoStageCostedReduction.eval2
    refine (coinSwap_eval_reSampC f hfwd hf R.resume _).bind fun q => ?_
    rcases q with ⟨v, s'⟩
    refine (coinSwap_runFuel_reSampC f hfwd hf R.handlePost dflt _ fuel s').bind fun r => ?_
    rcases r with ⟨b, s''⟩
    exact coinSwap_eval_reSampC f hfwd hf R.finish _

/-- **1-stage `.inr` query-bound invariance** between `(reSampR f R).eval` and `R.eval`. -/
theorem reSampR_isQueryBoundP_iff (hfwd : (fun n => I.fwdU n) = inlCoins (W := W))
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    {P : (unifSpec + W).Domain → Prop} [DecidablePred P] (hP : ∀ n, ¬ P (.inl n)) (k : ℕ) :
    IsQueryBoundP ((reSampR f R).eval Adv x) P k ↔ IsQueryBoundP (R.eval Adv x) P k :=
  (coinSwap_eval_reSampR f hfwd hf R Adv x).isQueryBoundP_iff hP k

/-- **2-stage Stage-2 `.inr` query-bound invariance** between `(reSampR2 f R).eval2` and `R.eval2`. -/
theorem reSampR2_eval2_isQueryBoundP_iff (hfwd : (fun n => I.fwdU n) = inlCoins (W := W))
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote)
    {P : (unifSpec + W).Domain → Prop} [DecidablePred P] (hP : ∀ n, ¬ P (.inl n)) (k : ℕ) :
    IsQueryBoundP ((reSampR2 f R).eval2 m y fuel dflt) P k ↔
      IsQueryBoundP (R.eval2 m y fuel dflt) P k :=
  (coinSwap_eval2_reSampR2 f hfwd hf R m y fuel dflt).isQueryBoundP_iff hP k

end CoinSwap

/-! ## 4. Distributional & query-bound transfers on `KeyInd` and `SM` (`stageOneAsProbComp`, `gameR`) -/

section TargetGames

/-- **`SignalPqxdh.QueryBounded` invariance** under `reSampR` on `e2eKeyIndTargetIface`. -/
theorem reSampR_keyInd_queryBounded_iff {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (_root_.ReductionDsl.atomicSig ℓ Pt)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (_root_.ReductionDsl.atomicSig ℓ Pt) G}
    {rIn aIn aOut : Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (R : CostedReduction O (e2eKeyIndTargetIface S ℓ Pt) G Cd rIn aIn aOut .bool)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (b : SignalPqxdh.QueryBudget) :
    SignalPqxdh.QueryBounded (⟨(reSampR f R).eval Adv x⟩ : SignalPqxdh.KeyIndAdversary S) b ↔
      SignalPqxdh.QueryBounded (⟨R.eval Adv x⟩ : SignalPqxdh.KeyIndAdversary S) b := by
  have h1 := reSampR_isQueryBoundP_iff f rfl hf R Adv x
    (P := SignalPqxdh.isKeyIndRoQuery) (fun _ => by simp [SignalPqxdh.isKeyIndRoQuery]) b.q_ro
  have h2 := reSampR_isQueryBoundP_iff f rfl hf R Adv x
    (P := SignalPqxdh.isKeyIndSendQuery) (fun _ => by simp [SignalPqxdh.isKeyIndSendQuery])
    S.N_send_tot
  have h3 := reSampR_isQueryBoundP_iff f rfl hf R Adv x
    (P := SignalPqxdh.isKeyIndRecvQuery) (fun _ => by simp [SignalPqxdh.isKeyIndRecvQuery])
    S.N_recv_tot
  have h4 := reSampR_isQueryBoundP_iff f rfl hf R Adv x
    (P := fun q => SignalPqxdh.isGameQuery q = true)
    (fun _ => by simp [SignalPqxdh.isGameQuery]) b.q_total
  have h5 := reSampR_isQueryBoundP_iff f rfl hf R Adv x
    (P := SignalPqxdh.isKeyIndOnlineQuery) (fun _ => by simp [SignalPqxdh.isKeyIndOnlineQuery])
    b.q_on
  exact and_congr h1 (and_congr h2 (and_congr h3 (and_congr h4 h5)))

/-- **`MakesAtMostQueries` invariance** under `reSampR2` on `e2eSessionTargetIface`. -/
theorem reSampR2_makesAtMostQueries_iff {ℓ : ℕ} {Pt : Type}
    {O : Ops (_root_.ReductionDsl.atomicSig ℓ Pt)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (_root_.ReductionDsl.atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 : Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (f : SampFn (e2eSessionTargetIface ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eSessionTargetIface ℓ Pt).smp.samp s x)
    (R : TwoStageCostedReduction O (e2eSessionTargetIface ℓ Pt) G Cd rIn aIn aOut ch rIn2 .bool)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) (q : ℕ) :
    MakesAtMostQueries ((reSampR2 f R).eval2 m y fuel dflt) q ↔
      MakesAtMostQueries (R.eval2 m y fuel dflt) q := by
  unfold MakesAtMostQueries
  exact reSampR2_eval2_isQueryBoundP_iff f rfl hf R m y fuel dflt
    (fun _ => by simp) q

/-- **`stageOneAsProbComp` distributional equality** on `(reSampR2 f R).eval1` vs `R.eval1`. -/
theorem stageOneAsProbComp_eval1_reSampR2_deq {ℓ : ℕ} {Pt : Type}
    {O : Ops (_root_.ReductionDsl.atomicSig ℓ Pt)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (_root_.ReductionDsl.atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (f : SampFn (e2eSessionTargetIface ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eSessionTargetIface ℓ Pt).smp.samp s x)
    (R : TwoStageCostedReduction O (e2eSessionTargetIface ℓ Pt) G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    stageOneAsProbComp ((reSampR2 f R).eval1 Adv x fuel dflt) =ᵈ
      stageOneAsProbComp (R.eval1 Adv x fuel dflt) := by
  unfold stageOneAsProbComp
  exact (eval1_reSampR2 f hf R Adv x fuel dflt).probComp _ fun n => by
    simp [ProbComp.uniformFin_def]

/-- **Support equality of `stageOneAsProbComp`** on `(reSampR2 f R).eval1` vs `R.eval1`. -/
theorem support_stageOneAsProbComp_eval1_reSampR2 {ℓ : ℕ} {Pt : Type}
    {O : Ops (_root_.ReductionDsl.atomicSig ℓ Pt)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (_root_.ReductionDsl.atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (f : SampFn (e2eSessionTargetIface ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eSessionTargetIface ℓ Pt).smp.samp s x)
    (R : TwoStageCostedReduction O (e2eSessionTargetIface ℓ Pt) G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    support (stageOneAsProbComp ((reSampR2 f R).eval1 Adv x fuel dflt)) =
      support (stageOneAsProbComp (R.eval1 Adv x fuel dflt)) :=
  OracleComp.support_eq_of_evalDistEq (stageOneAsProbComp_eval1_reSampR2_deq f hf R Adv x fuel dflt)

/-- **`KeyIndAdvantageForHandshake` invariance** under `reSampR` on `e2eKeyIndTargetIface`. -/
theorem keyIndAdv_reSampR_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    {O : Ops (_root_.ReductionDsl.atomicSig ℓ Pt)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (_root_.ReductionDsl.atomicSig ℓ Pt) G}
    {rIn aIn aOut : Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (R : CostedReduction O (e2eKeyIndTargetIface S ℓ Pt) G Cd rIn aIn aOut .bool)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    KeyIndAdvantageForHandshake S P ki ⟨(reSampR f R).eval Adv x⟩ =
      KeyIndAdvantageForHandshake S P ki ⟨R.eval Adv x⟩ := by
  have hc : CoinUnif (fun n => (e2eKeyIndTargetIface S ℓ Pt).fwdU n)
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (SignalPqxdh.KeyIndState S) ProbComp) + ki) := fun n s => by
    simp [QueryImpl.liftTarget, ProbComp.uniformFin_def, map_eq_bind_pure_comp]
  have hexp : pqxdhKeyIndExpForHandshake S P ki ⟨(reSampR f R).eval Adv x⟩ =ᵈ
      pqxdhKeyIndExpForHandshake S P ki ⟨R.eval Adv x⟩ := by
    unfold pqxdhKeyIndExpForHandshake
    refine EvalDistEq.bind (EvalDistEq.refl _) fun secb => ?_
    exact EvalDistEq.bind
      ((eval_reSampR f hf R Adv x) _ _ hc (SignalPqxdh.KeyIndState.empty S secb))
      fun _ => EvalDistEq.refl _
  unfold KeyIndAdvantageForHandshake
  rw [hexp.evalDist_eq]

end TargetGames

/-! ## 5. `ModelRAMLink` and `ModelSecureRAM` from re-sampled simulation equalities -/

section ModelLink

/-- Single-session `SM` adversary type (definitionally equal to `Composition.Link.SmAdv ℓ`). -/
abbrev SmAdv (ℓ : ℕ) : Type :=
  CryptoGames.SM.Adversary (GhostState Bytes) (CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes

/-- Kind simulation equality at `kindWire` (definitionally equal to `Composition.Link.KindSimEq`). -/
@[expose] def KindSimEqAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ)
    (Rk : OracleRAMTransducer) (X : OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) Bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : Prop :=
  MP.run (SignalPqxdh.keyIndSpec S) (fun _ => SignalPqxdh.KeyIndResponse.noneResp) (2 * qTot) c
    (Rk.eval w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot) = X


end ModelLink

end Computational.Proofs.WordRAM.Form1.ReSampModelLink
