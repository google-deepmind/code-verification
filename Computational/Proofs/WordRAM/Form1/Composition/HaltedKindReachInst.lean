/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import

/-!
# `InvN` / `Reach` / `fS` of `HaltedKindRedCodeResidualWide` (`HaltedKindReachInst`, ADV, #66 P2)

Untrusted, proofs only (`Computational/Proofs/`). These are the shared definitions that the #66
`phases_sim` / `phases_halt` / `reach_ok` packages (P2–P6) target, at `rc := kindNatRC`
(`HaltedKindCostInst`):

* `kindQTot := b.q_total + qStart + ∑ i ∈ range qStart, qs i` (the residual's `qTot`).
* `kindReach m s := KindReach S ℓ nIO b qStart kindQTot m s ∧ KindGsInv S ℓ s`
  (`HaltedKindSimExpr`, `HaltedKindGsInvDef`, `#67` option B′).
* `kindΔ`: the per-phase heap growth bound. It is
  `compNatTDI w + compNatTDS w nIO + 35 * (Rk.init.cost + Rk.handle.cost) + rc.init.xMax + rc.step.xMax`,
  which dominates the init budget and the uniform step budget (`kindΔ_init_le` and `kindΔ_step_le`).
* `kindInvN := Phase.InvN w sEnc (compNatHB nIO) kindΔ kindQTot Rk.σ`.
* `kindFS t := stepFuel w (phaseFuel 35 rc.step Rk.handle) [kindF0, kindF1] ws.game t`. With this
  definition the `fS ≤ stepFuel` conjunct of `phases_sim` holds by `le_rfl` (`kindFS_le_stepFuel`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst

open scoped BigOperators
open _root_.MainSecurity (BitCodec RAMSnapshot RAMWordWindow stepFuel)
open _root_.ReductionDsl (atomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.RAM (BhG kindWire)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode phaseFuel)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp numRegs wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatHB compNatTDI
  compNatTDS)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (TwoUncoveredInlineOps
  CompKindQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore (FinishStartReachOK
  HaltedStepReachOK KindReach.prin_pk_le kindReach_handle_of_arms kindReach_init_holds)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC kindF0 kindF1)

section Wide

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

/-- The residual's `qTot`. -/
@[expose] def kindQTot : ℕ := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i

/-- `Reach` field: canonical `KindReach` strengthened with `KindGsInv` (`#67` option B′) at
`nIO := sessionIOBound ℓ qep n`, `qTot := kindQTot`. -/
@[expose] def kindReach (m : ℕ)
    (s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote) : Prop :=
  KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) m s ∧
    KindGsInv S ℓ s

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindReach_iff (m : ℕ)
    (s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote) :
    kindReach S ℓ MP qep w n hWin b qStart qs m s ↔
      KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) m s ∧
        KindGsInv S ℓ s := Iff.rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Consumer interface of `kindReach`.** Consumers (P3/P4/P5) must use `kindReach` ONLY through
this projection (and further projection lemmas added next to it), never by unfolding: `kindReach`
carries extra inductive conjuncts (`KindGsInv`, `#67` option B′). -/
theorem kindReach_base {m : ℕ}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (h : kindReach S ℓ MP qep w n hWin b qStart qs m s) :
    KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) m s := h.1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`KindGsInv` projection from `kindReach`** (`#67` option B′). -/
theorem kindReach_gsInv {m : ℕ}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (h : kindReach S ℓ MP qep w n hWin b qStart qs m s) :
    KindGsInv S ℓ s := h.2

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Principal public-key width projection from `kindReach`** (for `kiQueryOk_kindOK` `hPk`):
every registered principal entry `x ∈ s.1.1.1` has byte length `≤ 2 ^ 14` and `≤ 14563`. -/
theorem kindReach_prin_pk_le {m : ℕ}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (h : kindReach S ℓ MP qep w n hWin b qStart qs m s) :
    ∀ x ∈ s.1.1.1,
      List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ 14563 :=
  KindReach.prin_pk_le (kindReach_base S ℓ MP qep w n hWin b qStart qs h)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- At full remaining fuel `qTot` (`k = qTot - qTot = 0`), `KindReach` bounds `insts.length ≤ 0`,
so `KindGsInv` holds vacuously. -/
theorem kindGsInv_of_kindReach_qTot {nIO qTot : ℕ}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (h : KindReach S ℓ nIO b qStart qTot qTot s) :
    KindGsInv S ℓ s := by
  have hlen : List.length s.1.2.2.2.1 ≤
      min (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (qTot - qTot) :=
    h.2.1.2.2.2.1.1
  have hnil : s.1.2.2.2.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  intro d hd
  rw [hnil] at hd
  exact absurd hd List.not_mem_nil

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Init clause of `reach_ok` (H1 — 100% unconditional, for any `qcs.A`):** every `gsupp` output
of `Rk.init` satisfies `kindReach` (including `KindGsInv`) at `kindQTot`. -/
theorem kindReach_init :
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
    ∀ v ∈ gsupp J qcs.A (wireEval Rk.init (.cons () .nil)),
      kindReach S ℓ MP qep w n hWin b qStart qs (kindQTot b qStart qs) v.2 := by
  intro J Rk v hv
  have h0 := kindReach_init_holds S ℓ (mpArgsOfBundle MP) qep w (sessionIOBound ℓ qep n) hWin b
    qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
    (kindQTot b qStart qs) qcs.A v hv
  exact ⟨h0, kindGsInv_of_kindReach_qTot S ℓ MP qep w hWin b qStart qs h0⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Step clause of `reach_ok`** reduced to `FinishStartReachOK`, `HaltedStepReachOK`, and
`KindGsInv` preservation (`ki`/`mirror`, `ki` skip, and `start = none` `KindReach` discharged
unconditionally). -/
theorem kindReach_handle_of
    (hS : SetupFits32 S)
    (hA : ∀ g x y, qcs.A g x y →
      compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17) g x y)
    (hFinStart : FinishStartReachOK S ℓ w Pt (mpArgsOfBundle MP) hWin b
      (sessionIOBound ℓ qep n) qStart (kindQTot b qStart qs))
    (hStepSm : HaltedStepReachOK S ℓ w Pt (mpArgsOfBundle MP) hWin b
      (sessionIOBound ℓ qep n) qStart (Finset.sup (Finset.range qStart) qs) qep
      (kindQTot b qStart qs))
    (hGsInv : ∀ m s, m < kindQTot b qStart qs →
      kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s →
      ∀ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n →
        ∀ v ∈ gsupp (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.A
            (wireEval (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
              (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle
              (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
          KindGsInv S ℓ v.2) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    ∀ m s, m < qTot → kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s →
      ∀ t, Q_in t →
        ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
          kindReach S ℓ MP qep w n hWin b qStart qs m v.2 := fun m s hm hR t ht v hv =>
  ⟨kindReach_handle_of_arms S hS ℓ (mpArgsOfBundle MP) qep w (sessionIOBound ℓ qep n) hWin b
      qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
      (kindQTot b qStart qs) qcs.A hA hFinStart hStepSm m s hm hR.1 t ht v hv,
   hGsInv m s hm hR t ht v hv⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Full `reach_ok` field of `HaltedKindRedCodeResidualWide`** at `Reach := kindReach`,
from `FinishStartReachOK`, `HaltedStepReachOK`, and `KindGsInv` handle preservation. -/
theorem kindReach_ok_of
    (hS : SetupFits32 S)
    (hA : ∀ g x y, qcs.A g x y →
      compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17) g x y)
    (hFinStart : FinishStartReachOK S ℓ w Pt (mpArgsOfBundle MP) hWin b
      (sessionIOBound ℓ qep n) qStart (kindQTot b qStart qs))
    (hStepSm : HaltedStepReachOK S ℓ w Pt (mpArgsOfBundle MP) hWin b
      (sessionIOBound ℓ qep n) qStart (Finset.sup (Finset.range qStart) qs) qep
      (kindQTot b qStart qs))
    (hGsInv : ∀ m s, m < kindQTot b qStart qs →
      kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s →
      ∀ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n →
        ∀ v ∈ gsupp (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.A
            (wireEval (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
              (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle
              (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
          KindGsInv S ℓ v.2) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    (∀ v ∈ gsupp J qcs.A (wireEval Rk.init (.cons () .nil)),
      kindReach S ℓ MP qep w n hWin b qStart qs qTot v.2) ∧
    (∀ m s, m < qTot → kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s →
      ∀ t, Q_in t →
        ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
          kindReach S ℓ MP qep w n hWin b qStart qs m v.2) :=
  ⟨kindReach_init S ℓ MP qep w n hWin b qStart qs qcs,
   kindReach_handle_of S ℓ MP qep w n hWin b qStart qs qcs hS hA hFinStart hStepSm hGsInv⟩

/-- Per-phase heap growth bound `Δ`: dominates the init budget and the uniform step budget. -/
@[expose] def kindΔ : ℕ :=
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  compNatTDI w + compNatTDS w (sessionIOBound ℓ qep n) + 35 * (Rk.init.cost + Rk.handle.cost) +
    rc.init.xMax + rc.step.xMax

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `kindΔ` covers the init phase: `tD_init + (35 * Rk.init.cost + rc.init.xMax) ≤ Δ`. -/
theorem kindΔ_init_le :
    compNatTDI w + (35 * (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init.cost +
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).init.xMax) ≤
      kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  unfold kindΔ
  dsimp only
  omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `kindΔ` covers the step phase uniformly: if the dynamic step cost is at most `Rk.handle.cost`
and the step extra cost is at most `rc.step.xMax`, then `tD_step + (35 * c + x) ≤ Δ`. -/
theorem kindΔ_step_le {c x : ℕ}
    (hc : c ≤ (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle.cost)
    (hx : x ≤ (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.xMax) :
    compNatTDS w (sessionIOBound ℓ qep n) + (35 * c + x) ≤
      kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  unfold kindΔ
  dsimp only
  omega

/-- `InvN` field: `Phase.InvN` at `HB := compNatHB nIO`, `Δ := kindΔ`, `qFuel := kindQTot`. -/
@[expose] def kindInvN : ℕ → RAMSnapshot numRegs →
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop :=
  Computational.Proofs.WordRAM.Compile.Phase.InvN w (@sEnc (atomicSig ℓ Pt) _)
    (compNatHB (sessionIOBound ℓ qep n)) (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindQTot b qStart qs)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ

/-- `fS` field: the kind-split step fuel at `f0 := kindF0`, `f1 := kindF1`. -/
@[expose] def kindFS (t : (BhG S ℓ).Domain) : ℕ :=
  stepFuel w
    (phaseFuel 35 (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle)
    [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b] (kindWire S ℓ Pt).game t

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- The `fS ≤ stepFuel` conjunct of `phases_sim` at `fS := kindFS`, `[f0, f1] := [kindF0, kindF1]`. -/
theorem kindFS_le_stepFuel (t : (BhG S ℓ).Domain) :
    kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs t ≤
      stepFuel w
        (phaseFuel 35 (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step
          (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
            (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle)
        [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b] (kindWire S ℓ Pt).game t :=
  le_rfl

end Wide

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
