/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimDynClose -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimInv
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

/-!
# `Auth.ck` (`#17 PQ-AU-SIM-ck`) Compiler Core Helpers (`AuthCkSimCore0`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Internal arithmetic / `gsupp` / `compQFit` / `phaseFuel` helper lemmas for `AuthCkSimCore`
(split out for the file-length cap; not part of the frozen `AuthCkSimCore` interface).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec GameWireCodec RAMMacros RAMProgram RAMSnapshot runnerIOK stepFuel
  wordsFor)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckWire)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (regLen)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolSer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolSer_tS_le natHandlePC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (canonAuCkNatRC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n
  pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonDelta pqCanonTSMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
theorem gsupp_mem_pure {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α : Type} (a : α) :
    a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by
  simp [gsupp]

theorem gsupp_mem_bind {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (g : α → OracleComp (unifSpec + wireSpec I) β) (x : α) {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (g x)) :
    y ∈ gsupp I A (oa >>= g) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff] at hx hy ⊢
  exact ⟨some x, hx, hy⟩

theorem phaseOKG_mono_rel {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₁)
    (hImp : ∀ pq b, Rel₁ pq b → Rel₂ pq b) :
    PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, fun v c' hpc hfd hvg =>
      let ⟨hp1, hp2, hp3, hp4⟩ := h9 v c' hpc hfd hvg
      ⟨hp1, hp2, hp3, hImp _ _ hp4⟩⟩

def compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (isVar : I₁.Tag → Bool) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Comp O₁ I₁ Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => !isVar g
  | _, _, .bind m k | _, _, .ite _ m k | _, _, .caseOpt _ m k | _, _, .caseSum _ m k =>
      compNoVarTag isVar m && compNoVarTag isVar k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compNoVarTag isVar b

theorem compQFit_of_compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (isVar : I₁.Tag → Bool) (hQ : ∀ g x, isVar g = false → Q g x)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    ∀ (ρ : Env Γ), compNoVarTag isVar c = true → compQFit A Q c ρ := by
  induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e =>
      intro ρ h
      simp only [compNoVarTag, Bool.not_eq_true'] at h
      exact hQ g (e.eval ρ) h
  | bind m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      exact ⟨ihm ρ h.1, fun x _ => ihk (.cons x ρ) h.2⟩
  | ite b m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]
      split_ifs
      · exact ihm ρ h.1
      · exact ihk ρ h.2
  | caseOpt e m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]
      cases e.eval ρ
      · exact ihm ρ h.1
      · exact ihk _ h.2
  | caseSum e m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]
      cases e.eval ρ
      · exact ihm _ h.1
      · exact ihk _ h.2
  | iter _ _ _ ih =>
      intro ρ h _ _ a _; exact ih (.cons a ρ) h
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro ρ h x _; exact ih (.cons x ρ) h
  | foldM _ _ _ _ ih =>
      intro ρ h _ _ x _ acc _; exact ih (.cons x (.cons acc ρ)) h

theorem compNoVarTag_false {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compNoVarTag (fun _ => false) c = true := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compNoVarTag, ih1, ih2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih

theorem compQFit_true {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ) :
    compQFit A (fun _ _ => True) c ρ :=
  compQFit_of_compNoVarTag A (fun _ _ => True) (fun _ => false) (fun _ _ _ => trivial) c ρ
    (compNoVarTag_false c)

theorem wordsFor_mono_len {w a b : ℕ} (hw : 0 < w) (hab : a ≤ b) :
    wordsFor w a ≤ wordsFor w b := by
  have hw0 : w ≠ 0 := by omega
  simp only [wordsFor, hw0, ↓reduceIte]
  exact Nat.div_le_div_right (by omega)

theorem compilePhase_natHandlePC_indep_t {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (hw : 0 < w) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB room xMax lB tD₁ tS₁ tD₂ tS₂ : ℕ) {Qt Rt : Ty S₀}
    (LQ : Computational.Proofs.WordRAM.Native.Layout.Lay Qt)
    (hLQ : Computational.Proofs.WordRAM.Native.Des.LayW w LQ)
    (SR : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc regLen Rt []) (dst : ℕ)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    compilePhase w E EC (natHandlePC hw FB room xMax lB tD₁ tS₁ LQ hLQ SR dst) cm =
      compilePhase w E EC (natHandlePC hw FB room xMax lB tD₂ tS₂ LQ hLQ SR dst) cm :=
  rfl

theorem auCk_tB_on_sum_le (cOn m0 n : ℕ) :
    1925 * cOn + (8800 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) ≤
      10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1) := by
  omega

theorem auCk_tB_off_sum_le (cOff n : ℕ) :
    35 * cOff + (10800 * cOff + 30 * (n + 1) + 400000000) ≤
      10835 * cOff + 30 * (n + 1) + 400000000 := by
  omega

theorem auCk_tB_on_le_delta0 (S : Setup) (b : QueryBudget) (n tB : ℕ)
    (hb : tB ≤ 10725 * (canonAuthSplitNums S b).ck.cOn +
      4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1)) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).ck 0 := by
  dsimp only [pqCanonDelta]
  generalize (canonAuthSplitNums S b).ck.cOn = cOn at hb ⊢
  generalize authKindCounts b 0 = m0 at hb ⊢
  omega

theorem auCk_tB_off_le_delta1 (S : Setup) (b : QueryBudget) (n tB : ℕ)
    (hb : tB ≤ 10835 * (canonAuthSplitNums S b).ck.cOff + 30 * (n + 1) + 400000000) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).ck 1 := by
  dsimp only [pqCanonDelta]
  generalize (canonAuthSplitNums S b).ck.cOff = cOff at hb ⊢
  omega

theorem phaseFuel_canonAuCkNatRC_step (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) :
    phaseFuel 35 (canonAuCkNatRC S b hw64 n (canonAuthHeadlineFuels S b n)).step cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 :=
  rfl

theorem canonAuthHeadlineFuels_ckKs (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonAuthHeadlineFuels S b n).ckKs =
      pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).ck :=
  rfl

theorem stepFuel_pqCanonKindList_zero {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk0 : game.kind t = 0) :
    stepFuel w tStep (pqCanonKindList mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOn + 4000000000 * (mOn + 1) + k0 * (n + 1) + cA) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindList]
  rw [hk0]
  rfl

theorem stepFuel_pqCanonKindList_one {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk1 : game.kind t = 1) :
    stepFuel w tStep (pqCanonKindList mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOff + 400000000 + k1 * (n + 1) + 400000) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindList]
  rw [hk1]
  rfl

theorem auCk_stepFuel_on_arith (hCost qTot cOn m0 n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 5800000000 + 150 * (n + 1)))
        (10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) +
      (7 + (2 + 2 * 480005010)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOn + 4000000000 * (m0 + 1) + 280 * (n + 1) + 6800050000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 5800000000 + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 5800000000 + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
  exact le_min (by omega) (by omega)

theorem auCk_stepFuel_off_arith (hCost qTot cOff n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10835 * cOff + 30 * (n + 1) + 400000000) +
      (7 + (2 + 2 * 150000)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10835 * cOff + 30 * (n + 1) + 400000000)
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10835 * cOff + 30 * (n + 1) + 400000000)
  exact le_min (by omega) (by omega)

theorem auCk_tSF_max_le (nIO : ℕ) :
    100 * (nIO + 1) + 40000000 ≤ pqCanonTSMax nIO := by
  unfold pqCanonTSMax; omega

theorem auCk_cAOut_len_le {S : Setup} {n : ℕ} (hn_min : authWireMin ≤ n) (bv : Bool) :
    ((ckWire (authGame S)).cAOut.encode bv).length ≤ authNIO n := by
  have h1 : ((ckWire (authGame S)).cAOut.encode bv).length = 1 := by cases bv <;> rfl
  have h512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hn_min
  have hn := authNIO_ge_n n
  omega

theorem auCk_boolSer_tS_le (w nIO : ℕ) (o : Bool) :
    5 + (boolSer w []).time o + 5 ≤ 100 * (nIO + 1) + 40000000 :=
  le_trans (boolSer_tS_le w nIO o) (by omega)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0
