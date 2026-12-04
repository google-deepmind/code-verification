/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueryTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileTimeSharp
import Computational.Proofs.WordRAM.Compile.NatRangePq
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.ReductionDsl.CostAlg.RunCalls
import Computational.Proofs.WordRAM.Compile.PqXV

/-!
# Single-stage T1 with the tight query code (`PqHeadlineTight`, E8.3 (b))

Untrusted, proof-side only. `pqProg1LinT` is `pqProg1Lin` with the tight query code `pqECT`
(`PqQueryTight`) and fuel budgets at `pqSwLinT κq` (query width slope `κq`, e.g. `813` on
`64 ≤ w ≤ 192`, instead of `kappaQ = 17408`).

**Primary (per-phase, per-kind) interface:** with
`phXT κq cm := 1377 · cm.cost + compSum (ioSitesVK 1377 1377 κq Kb w 0) cm` (`Kb = B_A + w + 66`),

* `t1_single_tight`: `time ≤ 35 · totalCost q + (phXT init + q · phXT handle + phXT finish) +
    (2cC + 2cC0 + 18)(q + 1)(n + 1) + 15`, plus the simulation equality of `t1_single_lin`.

**Loose (trusted `ioTotal`) corollary** (`κq ≤ 1377`): `time ≤ 1412 · totalCost q +
1377 · ioTotal q W + …` (`t1_single_tight_io`); the width slope is now set by the operator sites
(`kappaLin = 1377`), not by queries.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqHeadlineTight

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (SiteW.ioSitesV)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (runWidth runWidth_two_mul_succ)

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec OracleRAMTransducer TransducerWireSpec)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction pqAtomicSig
  pqAtomicOps atomicBaseSamplers wordSigmaCodec wordAnsCodec)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireBridge EnvFitsW)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRed35 AllGameQueries
  compileRedB_eval_eqR_stateful)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode PqShape)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqM pqE pq_extOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB)
open Computational.Proofs.WordRAM.Compile.PqIteNatSafe (compIteChkR pqAnyB pqLenB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1 (PqResid1 toQueryImpl_eq_of_bridgeIsIface
  BridgeIsIface pq_sitesOK_pqR)
open Computational.Proofs.WordRAM.Compile.MacroOpSlope (kappaLin)
open Computational.Proofs.WordRAM.Compile.CompileTimeSharp (time_of_sum_sharp)
open Computational.Proofs.WordRAM.Compile.PqQueryTight (pqECT pq_genT pqSwLinT pq_xV_linT)

private theorem compSum_ioSitesV_le_ioCharge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Wb Wn Wl W : Nat} (hb : Wb ≤ W) (hn : Wn ≤ W) (hl : Wl ≤ W)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    compSum (SiteW.ioSitesV (O := pqAtomicOps) (I := I) Wb Wn Wl) cm ≤ cm.ioCharge W := by
  have hS : ∀ b, Monotone (pqAtomicSig.ioCap b) := fun b _ _ h =>
    Computational.Proofs.WordRAM.Compile.NatRangePq.atomicSort_ioCap_mono b h
  have hT : ∀ u : Ty pqAtomicSig,
      Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.Ty.ioCapV Wb Wn Wl u ≤ u.ioCap W :=
    fun u => (Computational.Proofs.WordRAM.Compile.SitesBudgetV.Ty.ioCapV_mono hS hb hn hl u).trans
      (le_of_eq (Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.Ty.ioCapV_same W u))
  rw [← Computational.Proofs.ReductionDsl.CostAlg.CompSites.compSum_ioSites W cm]
  refine Computational.Proofs.ReductionDsl.CostAlg.CompSites.compSum_mono (fun s => ?_) (fun g => ?_) cm
    (Computational.Proofs.ReductionDsl.CostAlg.RunCalls.compExprs_of_forall (fun e => ?_) cm)
  · simp only [SiteW.ioSitesV, Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW.ioSites]
    have := hT (I.smp.sDom s); have := hT (I.smp.sTy s); omega
  · simp only [SiteW.ioSitesV, Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW.ioSites]
    have := hT (I.dom g); have := hT (I.cod g); omega
  · simp only [SiteW.ioSitesV, Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW.ioSites]
    have h1 := Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.opCharge_mono
      (Computational.Proofs.WordRAM.Compile.SitesBudgetV.capWV_mono (O := pqAtomicOps) hS hb hn hl) e
    have h2 := Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.opCharge_capWV_le_ioCharge
      (O := pqAtomicOps) W e
    omega

variable {ι : Type} {T : OracleSpec ι}

/-! ## 1. Per-phase fuel bound -/

/-- The per-phase fuel bound at `pqSwLinT κq` in the `PqResid1.toHoles` form. -/
theorem pq_xBoundLinT {I : Iface pqAtomicSig T} (hS : PqShape I)
    (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag) {w : Nat} (hw : 64 ≤ w)
    (B_A κq : Nat) (hq1 : 2 * w + 429 ≤ κq) (hq2 : 2 * w + 1065 ≤ 2 * κq)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t)
    (hops : compOpsB (opBlobB 2) cm = true ∧ compIteChkR pqAnyB pqLenB cm = true) :
    ∃ X', CompXB (fsWordA w B_A I) (pqE w hw) (pqECT I hI tc w B_A) cm X' ∧
      ∀ ρ, EnvFitsW w sEnc ρ → Env.BaseFits (B_A + w + 66) ρ →
        compFitsW w sEnc (fsWordA w B_A I) cm ρ → X' ρ ≤ compSum (pqSwLinT I κq B_A w) cm := by
  obtain ⟨X, hX, hb⟩ := pq_xV_linT hS hI tc w hw B_A κq hq1 hq2 cm
  exact ⟨X, hX, fun ρ hρ hBf hf => hb ρ (pq_sitesOK_pqR hS hI hw B_A cm ρ hρ hBf hf hops.1 hops.2)⟩

/-! ## 2. Per-phase charges -/

/-- Per-phase, per-kind charge at `Kb = B_A + w + 66` (query width slope `κq`). -/
@[expose] def phXT (I : Iface pqAtomicSig T) (κq B_A w : Nat) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) : Nat :=
  1377 * cm.cost + compSum (Computational.Proofs.WordRAM.Compile.PqQueryTight.SiteW.ioSitesVK
    (O := pqAtomicOps) (I := I) 1377 1377 κq (B_A + w + 66) w 0) cm

theorem compSum_pqSwLinT_le_phXT (I : Iface pqAtomicSig T) (κq B_A w : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    compSum (pqSwLinT I κq B_A w) cm ≤ phXT I κq B_A w cm :=
  Computational.Proofs.WordRAM.Compile.PqQueryTight.compSum_splitV_le
    (O := pqAtomicOps) (I := I) kappaLin kappaLin kappaLin κq (B_A + w + 66) w 0 cm

/-- For `κq ≤ 1377`, `phXT ≤ 1377 · cost + 1377 · ioCharge W` (`B_A + w + 66 ≤ W`, `w ≤ W`). -/
theorem phXT_le_ioCharge (I : Iface pqAtomicSig T) {κq B_A w W : Nat} (hκ : κq ≤ 1377)
    (hb : B_A + w + 66 ≤ W) (hn : w ≤ W)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    phXT I κq B_A w cm ≤ 1377 * cm.cost + 1377 * cm.ioCharge W := by
  have h1 := Computational.Proofs.WordRAM.Compile.PqQueryTight.compSum_ioSitesVK_le
    (O := pqAtomicOps) (I := I) (κe := 1377) (κs := 1377) (κq := κq) (κ := 1377)
    le_rfl le_rfl hκ (B_A + w + 66) w 0 cm
  have h2 := compSum_ioSitesV_le_ioCharge (I := I) hb hn (Nat.zero_le _) cm
  unfold phXT
  have h3 := Nat.mul_le_mul_left 1377 h2
  omega

/-! ## 3. Single-stage T1 with the tight query code -/

section Single

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut out : Ty pqAtomicSig}

set_option linter.unusedVariables false in
/-- **The compiled single-stage PQXDH program with the tight query code** at `pqSwLinT κq`. -/
@[expose] def pqProg1LinT (I : Iface pqAtomicSig T) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat)
    (hw : 64 ≤ w) (B_A κq : Nat) (cc : CodecCode pqAtomicSig) (FB HB dst : Nat) :
    OracleRAMTransducer :=
  compileRed35 w (pqE w hw) (pqECT I hI tc w B_A) R
    (codecRC w (pqE w hw) (pqECT I hI tc w B_A) R cc FB HB dst
      (compSum (pqSwLinT I κq B_A w) R.init) (compSum (pqSwLinT I κq B_A w) R.handle)
      (compSum (pqSwLinT I κq B_A w) R.finish))

/-- **Sharp single-stage time with the tight query code, per-kind `Kb`-level (primary).** -/
theorem t1_single_tight_kb (I : Iface pqAtomicSig T) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat)
    (hw : 64 ≤ w) (B_A κq q : Nat) (cc : CodecCode pqAtomicSig) (FB HB dst cC cC0 n : Nat)
    (hcc : cc.tD + cc.tS ≤ cC * (n + 1) + cC0) :
    let P := pqProg1LinT I hI tc R w hw B_A κq cc FB HB dst
    P.tInit + q * P.tStep + P.tFin ≤
      35 * R.totalCost q +
        (phXT I κq B_A w R.init + q * phXT I κq B_A w R.handle + phXT I κq B_A w R.finish) +
        (2 * cC + 2 * cC0 + 18) * (q + 1) * (n + 1) + 15 := by
  have hi := compSum_pqSwLinT_le_phXT I κq B_A w R.init
  have hh := Nat.mul_le_mul_left q (compSum_pqSwLinT_le_phXT I κq B_A w R.handle)
  have hf := compSum_pqSwLinT_le_phXT I κq B_A w R.finish
  exact time_of_sum_sharp w _ _ R q _ _ _ _ (by omega) cc FB HB dst cC cC0 n hcc

/-- **Reduction-level tight sum** (`κq ≤ 1377`):
`phXT init + q · phXT handle + phXT finish ≤ 1377 · totalCost q + 1377 · ioTotal q W`. -/
theorem phXT_sum_le (I : Iface pqAtomicSig T) {κq B_A w W : Nat} (hκ : κq ≤ 1377)
    (hb : B_A + w + 66 ≤ W) (hn : w ≤ W)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (q : Nat) :
    phXT I κq B_A w R.init + q * phXT I κq B_A w R.handle + phXT I κq B_A w R.finish ≤
      1377 * R.totalCost q + 1377 * R.ioTotal q W := by
  have hi := phXT_le_ioCharge I hκ hb hn R.init
  have hh := phXT_le_ioCharge I hκ hb hn R.handle
  have hf := phXT_le_ioCharge I hκ hb hn R.finish
  have hHc : R.handle.cost ≤ max I.uCost (R.handle.cost + Cd.codecCost) :=
    (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hHio : R.handle.ioCharge W ≤ R.handle.ioCharge W + Cd.Q.ioCap W + Cd.R.ioCap W := by omega
  have hh' := hh.trans (Nat.add_le_add (Nat.mul_le_mul_left 1377 hHc)
    (Nat.mul_le_mul_left 1377 hHio))
  have hq := Nat.mul_le_mul_left q hh'
  unfold ReductionDsl.CostedReduction.totalCost ReductionDsl.CostedReduction.ioTotal
  generalize max I.uCost (R.handle.cost + Cd.codecCost) = M at *
  generalize R.handle.ioCharge W + Cd.Q.ioCap W + Cd.R.ioCap W = Y at *
  have e1 : q * (1377 * M + 1377 * Y) = 1377 * (q * M) + 1377 * (q * Y) := by ring
  have e2 : 1377 * (R.init.cost + q * M + R.finish.cost) =
      1377 * R.init.cost + 1377 * (q * M) + 1377 * R.finish.cost := by ring
  have e3 : 1377 * (R.init.ioCharge W + q * Y + R.finish.ioCharge W) =
      1377 * R.init.ioCharge W + 1377 * (q * Y) + 1377 * R.finish.ioCharge W := by ring
  rw [e1] at hq
  rw [e2, e3]
  omega

/-- **Sharp single-stage time with the tight query code against the trusted `ioTotal`.** -/
theorem t1_single_tight_io (I : Iface pqAtomicSig T) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat)
    (hw : 64 ≤ w) (B_A κq q W : Nat) (hκ : κq ≤ 1377) (hb : B_A + w + 66 ≤ W) (hn : w ≤ W)
    (cc : CodecCode pqAtomicSig) (FB HB dst cC cC0 n : Nat)
    (hcc : cc.tD + cc.tS ≤ cC * (n + 1) + cC0) :
    let P := pqProg1LinT I hI tc R w hw B_A κq cc FB HB dst
    P.tInit + q * P.tStep + P.tFin ≤
      1412 * R.totalCost q + 1377 * R.ioTotal q W +
        (2 * cC + 2 * cC0 + 18) * (q + 1) * (n + 1) + 15 := by
  have h := t1_single_tight_kb I hI tc R w hw B_A κq q cc FB HB dst cC cC0 n hcc
  have hs := phXT_sum_le I hκ hb hn R q
  dsimp only at h ⊢
  omega

/-- **Simulation equality for `pqProg1LinT`** (as `t1_single_lin`'s second conjunct, with the
tight query code; `2w + 429 ≤ κq`, `2w + 1065 ≤ 2κq`). -/
theorem t1_single_tight_sim {I : Iface pqAtomicSig T} (hS : PqShape I)
    (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (w : Nat) (hw : 64 ≤ w) (hw' : w ≤ 192) (hU : RedQueriesIn (TagSmall w tc.enc) R)
    (B_A : Nat) (hB : B_A < 2 ^ w) (κq : Nat) (hq1 : 2 * w + 429 ≤ κq)
    (hq2 : 2 * w + 1065 ≤ 2 * κq)
    (cc : CodecCode pqAtomicSig) (FB HB dst q W L : Nat) :
    let P := pqProg1LinT I hI tc R w hw B_A κq cc FB HB dst
    letI := wordSigmaCodec w I.dom tc.enc tc.dec
    letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
      wordAnsCodec w I.dom I.cod tc.enc tc.dec
    ∀ (Q_in : G.Domain → Prop)
      (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote),
      BridgeIsIface I ws.bridge →
      ∀ (Δ : Nat) (x : rIn.denote) (Reach : Nat → R.σ.denote → Prop),
        PqResid1 w (pqM w) sEnc (fsWordA w B_A I) Q_in (pqE w hw) (pqECT I hI tc w B_A) R cc
          FB HB dst (compSum (pqSwLinT I κq B_A w) R.init) (compSum (pqSwLinT I κq B_A w) R.handle)
          (compSum (pqSwLinT I κq B_A w) R.finish) Δ ws Reach x q W L (B_A + w + 66)
           (opB := opBlobB 2) (qa := pqAnyB) (ql := pqLenB) →
        ∀ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {σ : Type}
          (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : σ → Prop),
          AnswersInSInv (chal ∘ₛ wireBridge I) (fsWordA w B_A I) Inv →
          ∀ (s₀ : σ), Inv s₀ →
          ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
            (∀ a, IsQueryBoundP (Adv a) (fun t => t.isRight = true) q) →
            (∀ a, AllGameQueries Q_in (Adv a)) →
            (simulateQ chal (P.eval w (pqM w) ws Adv x q)).run s₀ =
              (simulateQ chal (R.eval Adv x)).run s₀ := by
  intro P
  let := wordSigmaCodec w I.dom tc.enc tc.dec
  let : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tc.enc tc.dec
  intro Q_in ws hbr Δ x Reach hR ι' spec' σ chal Inv hA s₀ hs₀ Adv hQ hG
  have hgen := pq_genT hS hI tc R w hw hw' B_A hB hU
  have hext := pq_extOK w hw
  have hH := hR.toHoles hext hgen (pq_xBoundLinT hS hI tc hw B_A κq hq1 hq2 _ hR.opsInit)
    (pq_xBoundLinT hS hI tc hw B_A κq hq1 hq2 _ hR.opsStep)
    (pq_xBoundLinT hS hI tc hw B_A κq hq1 hq2 _ hR.opsFin)
  exact compileRedB_eval_eqR_stateful R _ ws _ Reach x q (hH.toR35 (by omega)) (by omega)
    (by omega) (toQueryImpl_eq_of_bridgeIsIface hbr) Adv hQ hG chal Inv hA s₀ hs₀

end Single

end Computational.Proofs.WordRAM.Compile.PqHeadlineTight
