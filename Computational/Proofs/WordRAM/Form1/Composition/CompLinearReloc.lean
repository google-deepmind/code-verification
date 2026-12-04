/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (compileRedB appears in public theorem signatures)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (compileRed2B appears in public theorem signatures)
public import Computational.Proofs.WordRAM.Compile.CompileSim2
-- proof-setup: allow-public-import (KindRelocLinearOK, PrefRelocLinearOK, kindPhaseLenSum, prefPhaseLenSum appear in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
-- proof-setup: allow-public-import (compTwoOpsInst, compKindQueryCodecSpec17, kindNatRC, prefixLiftQueryCodecSpecInst, guardedRC2Of appear in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
-- proof-setup: allow-public-import (HaltedKindRedCodeResidualWide, haltedKindWideTransducer appear in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
-- proof-setup: allow-public-import (extraTblOfTwoOps appears in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
-- proof-setup: allow-public-import (haltedPurePrefixRed2Guarded appears in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
-- proof-setup: allow-public-import (withKindFuels2 appears in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

/-!
# Exact Raw-Program `length`, `descBits`, and Linear-Relocation Closers (`CompLinearReloc`)

**Untrusted, proofs only** (`Computational/Proofs/` only, `std3` axioms only).

Combines:
1. **`CompTightCompilerBounds`** (`kindTransducer_raw_stats_of_uCompG`,
   `prefixGuarded_raw_stats_of_uCompG`),
2. **`CompTightDescBits`** (`redsHalted_kindRed_cresLe`, `redsHalted_prefixRed_cresLe`),
3. **`CompPlainProg`** (`compilePhase_counts_le`, `plainExt_compFullEMFInst`,
   `plainGen_atomicSampCodeR`, `queryCountsOK_compKindQueryCode17`,
   `queryCountsOK_prefixLiftQueryCode`, `plainProg_comp*PC`), and
4. **`CompRelocWeight`** (`KindRelocLinearOK`, `PrefRelocLinearOK`),

to export sharp raw-program `length` / `descBits` upper bounds AND Phase-2 linear-relocation
contracts for BOTH composition transducers across **all** `ℓ : ℕ` and `64 ≤ w ≤ 192`:

* **`haltedKindWideTransducer_raw_len_and_descBits`** (`#66 kindRed`):
  - `kindPhaseLenSum R_kind ≤ 600203`
  - `R_kind.descBits ≤ 64030312 ≤ 2 ^ 26` (`8 MiB`)
  - `KindRelocLinearOK R_kind (2 ^ 26)` (`97 * 600203 + 5210220 + 2500 * 83 + 300 * 86 + 2 ^ 18 = 63,925,355 ≤ 2 ^ 26`)
* **`haltedPrefixGuarded_raw_len_and_descBits`** (`#67 prefixRedG`):
  - `prefPhaseLenSum R ≤ 2183506`
  - `R.descBits ≤ 229691774 ≤ 2 ^ 28` (`32 MiB`)
  - `PrefRelocLinearOK R (2 ^ 28)` (`93 * 2183506 + 15707790 + 1500 * 1211 + 300 * 1212 + 140 * 770 + 2 ^ 21 = 223,158,550 ≤ 2 ^ 28`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc

open scoped BigOperators
open _root_.ReductionDsl (atomicPureOps)
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMInstr RAMProgram RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (ModelPrimArgs modelRAMTime modelRAMTimeByKind)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (compNatRC compNatRC2SaveQ)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (compilePhase_counts_le kindMTag
  kindQTag plainExt_compFullEMFInst plainGen_atomicSampCodeR plainProg_compCdPC
  plainProg_compFin2PC plainProg_compFinishPC plainProg_compHandlePC plainProg_compInitPC
  plainProg_compPreSaveQPC plainProg_compResPairPC prefHTag prefMTag prefQTag
  queryCountsOK_compKindQueryCode17 queryCountsOK_prefixLiftQueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (KindRelocLinearOK
  PrefRelocLinearOK fmaxInstr kindPhaseLenSum kindPhaseRelocWeight25 kindTransducerRelocWeight25
  prefPhaseHaltSum prefPhaseLenSum prefPhaseQuerySum prefPhaseRelocWeight25
  prefTransducerRelocWeight25 progHaltCount progMacroCount progQueryCount wideBitsAt wideSumAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
  (kindTransducer_raw_stats_of_uCompG prefixGuarded_raw_stats_of_uCompG)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits (redsHalted_kindRed_cresLe
  redsHalted_prefixRed_cresLe)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
  (HaltedKindRedCodeResidualWide compTwoOpsInst haltedKindWideBaseTransducer
  haltedKindWideTransducer)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose (guardedRC2Of)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
  (haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindSampCode hwPos zeroStepAtZero)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixSampCode)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)

private theorem fmaxInstr_eq_fmax {r : ℕ} (i : RAMInstr r) :
    fmaxInstr i = Computational.Proofs.WordRAM.Compile.CodeSize.fmax i := by
  cases i with
  | branch c _ => cases c <;> rfl
  | _ => rfl

private theorem wideSumAt_eq_wideSum {r : ℕ} (N : ℕ) (p : RAMProgram r) :
    wideSumAt N p = Computational.Proofs.WordRAM.Compile.CodeSize.wideSum N p := by
  induction p with
  | nil => rfl
  | cons i tl ih =>
      simp only [wideSumAt, Computational.Proofs.WordRAM.Compile.CodeSize.wideSum,
        List.map_cons, List.sum_cons, wideBitsAt,
        Computational.Proofs.WordRAM.Compile.CodeSize.wideBits, fmaxInstr_eq_fmax] at ih ⊢
      omega

private theorem zeroStepAtZero_apply_eq (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer)
    (f : _root_.MainSecurity.OracleRAMTransducer → ℕ)
    (h : f { R with tStep := 0 } = f R) :
    f (zeroStepAtZero qTot R) = f R := by
  unfold zeroStepAtZero
  by_cases hq : qTot = 0
  · simp only [hq, ↓reduceIte]; exact h
  · simp only [hq, ↓reduceIte]

private theorem zeroStepAtZero_r (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer) :
    (zeroStepAtZero qTot R).r = R.r :=
  zeroStepAtZero_apply_eq qTot R (fun X => X.r) rfl

private theorem zeroStepAtZero_initP_q (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer) :
    progQueryCount (zeroStepAtZero qTot R).initP = progQueryCount R.initP :=
  zeroStepAtZero_apply_eq qTot R (fun X => progQueryCount X.initP) rfl

private theorem zeroStepAtZero_handleP_q (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer) :
    progQueryCount (zeroStepAtZero qTot R).handleP = progQueryCount R.handleP :=
  zeroStepAtZero_apply_eq qTot R (fun X => progQueryCount X.handleP) rfl

private theorem zeroStepAtZero_finishP_q (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer) :
    progQueryCount (zeroStepAtZero qTot R).finishP = progQueryCount R.finishP :=
  zeroStepAtZero_apply_eq qTot R (fun X => progQueryCount X.finishP) rfl

private theorem zeroStepAtZero_initP_h (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer) :
    progHaltCount (zeroStepAtZero qTot R).initP = progHaltCount R.initP :=
  zeroStepAtZero_apply_eq qTot R (fun X => progHaltCount X.initP) rfl

private theorem zeroStepAtZero_handleP_h (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer) :
    progHaltCount (zeroStepAtZero qTot R).handleP = progHaltCount R.handleP :=
  zeroStepAtZero_apply_eq qTot R (fun X => progHaltCount X.handleP) rfl

private theorem zeroStepAtZero_finishP_h (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer) :
    progHaltCount (zeroStepAtZero qTot R).finishP = progHaltCount R.finishP :=
  zeroStepAtZero_apply_eq qTot R (fun X => progHaltCount X.finishP) rfl

private theorem zeroStepAtZero_initP_m (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer) :
    progMacroCount (zeroStepAtZero qTot R).initP = progMacroCount R.initP :=
  zeroStepAtZero_apply_eq qTot R (fun X => progMacroCount X.initP) rfl

private theorem zeroStepAtZero_handleP_m (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer) :
    progMacroCount (zeroStepAtZero qTot R).handleP = progMacroCount R.handleP :=
  zeroStepAtZero_apply_eq qTot R (fun X => progMacroCount X.handleP) rfl

private theorem zeroStepAtZero_finishP_m (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer) :
    progMacroCount (zeroStepAtZero qTot R).finishP = progMacroCount R.finishP :=
  zeroStepAtZero_apply_eq qTot R (fun X => progMacroCount X.finishP) rfl

/-- **Public `#66` (`kindRed`) raw `length`, raw `descBits`, and Phase-2 linear-relocation
contract at `2 ^ 26` (`8 MiB`)** across all `ℓ : ℕ` and `64 ≤ w ≤ 192` under `RAMWidthOK`:
* `kindPhaseLenSum R_kind ≤ 600203`
* `R_kind.descBits ≤ 64030312 ≤ 2 ^ 26`
* `KindRelocLinearOK R_kind (2 ^ 26)`. -/
theorem haltedKindWideTransducer_raw_len_and_descBits {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hrc : res.rc = kindNatRC S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res
    kindPhaseLenSum R_kind ≤ 600203 ∧
    R_kind.descBits ≤ 64030312 ∧
    R_kind.descBits ≤ 2 ^ 26 ∧
    R_kind.descBits ≤ 2 ^ 50 ∧
    KindRelocLinearOK R_kind (2 ^ 26) := by
  dsimp only [haltedKindWideTransducer, haltedKindWideBaseTransducer]
  rw [hrc]
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
    (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [res.f0, res.f1])
  change kindPhaseLenSum R_kind ≤ 600203 ∧ R_kind.descBits ≤ 64030312 ∧
    R_kind.descBits ≤ 2 ^ 26 ∧ R_kind.descBits ≤ 2 ^ 50 ∧ KindRelocLinearOK R_kind (2 ^ 26)
  obtain ⟨hLen, hWide, hDesc, hQW⟩ := kindTransducer_raw_stats_of_uCompG S ℓ MP qep w n hWin hLaw
    hPtW b qStart qs hW qTot res.f0 res.f1
    (redsHalted_kindRed_cresLe (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst)
  change R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 at hLen
  change Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 25) R_kind.initP +
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 25) R_kind.handleP +
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 25) R_kind.finishP ≤ 5210220 at hWide
  change R_kind.descBits ≤ 64030312 at hDesc
  have hE : CompPlainProg.PlainExt E := plainExt_compFullEMFInst ℓ Pt w hWin
  have hS : ∀ s, CompPlainProg.PlainGen
      ((compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).gS s) :=
    fun s => plainGen_atomicSampCodeR (hwPos hWin) rfl s
  have hQ : CompPlainProg.QueryCountsOK qcs.qc
      (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (kindMTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) :=
    queryCountsOK_compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin)
  have hP1 := plainProg_compInitPC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compNatHB (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC Rk.init)
    HaltedKindCostInst.kindXI
    (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC Rk.init)
    (HaltedPhaseWrappers.compNatTDI w) HaltedPhaseWrappers.compNatTSI 3
  have hP2 := plainProg_compHandlePC S ℓ w Pt (hwFour hWin)
    (compNatFB (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC Rk.handle)
    (HaltedKindCostInst.kindXS
      ((Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C
        MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed.handle.cost)
      (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC Rk.handle)
    (HaltedPhaseWrappers.compNatTDS w (sessionIOBound ℓ qep n))
    (HaltedPhaseWrappers.compNatTSS ℓ) 3
  have hP3 := plainProg_compFinishPC ℓ w Pt (hwPos hWin)
    (compNatFB (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC Rk.finish)
    (HaltedKindCostInst.kindXF
      ((Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C
        MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed.finish.cost))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC Rk.finish)
    (HaltedPhaseWrappers.compNatTDF w) HaltedPhaseWrappers.compNatTSF 3
  obtain ⟨hQ1, hH1, hM1⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.init hP1.1 hP1.2 Rk.init
  obtain ⟨hQ2, hH2, hM2⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.step hP2.1 hP2.2 Rk.handle
  obtain ⟨hQ3, hH3, hM3⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.fin hP3.1 hP3.2 Rk.finish
  have hQSum := hQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) 1 1
    (fun _ _ => le_rfl) (fun _ => le_rfl)
  have hMSum := hQW (kindMTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) 0 0
    (fun _ _ => le_rfl) (fun _ => le_rfl)
  change CompTightCompilerBounds.compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.init +
      CompTightCompilerBounds.compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.handle +
      CompTightCompilerBounds.compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.finish ≤
      80 * 1 + 3 * 1 at hQSum
  change CompTightCompilerBounds.compQW (kindMTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.init +
      CompTightCompilerBounds.compQW (kindMTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.handle +
      CompTightCompilerBounds.compQW (kindMTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.finish ≤
      80 * 0 + 3 * 0 at hMSum
  have hQ1eq : progQueryCount R_kind.initP = progQueryCount (compilePhase w E EC rc.init Rk.init) :=
    zeroStepAtZero_initP_q qTot _
  have hQ2eq : progQueryCount R_kind.handleP = progQueryCount (compilePhase w E EC rc.step Rk.handle) :=
    zeroStepAtZero_handleP_q qTot _
  have hQ3eq : progQueryCount R_kind.finishP = progQueryCount (compilePhase w E EC rc.fin Rk.finish) :=
    zeroStepAtZero_finishP_q qTot _
  have hH1eq : progHaltCount R_kind.initP = progHaltCount (compilePhase w E EC rc.init Rk.init) :=
    zeroStepAtZero_initP_h qTot _
  have hH2eq : progHaltCount R_kind.handleP = progHaltCount (compilePhase w E EC rc.step Rk.handle) :=
    zeroStepAtZero_handleP_h qTot _
  have hH3eq : progHaltCount R_kind.finishP = progHaltCount (compilePhase w E EC rc.fin Rk.finish) :=
    zeroStepAtZero_finishP_h qTot _
  have hM1eq : progMacroCount R_kind.initP = progMacroCount (compilePhase w E EC rc.init Rk.init) :=
    zeroStepAtZero_initP_m qTot _
  have hM2eq : progMacroCount R_kind.handleP = progMacroCount (compilePhase w E EC rc.step Rk.handle) :=
    zeroStepAtZero_handleP_m qTot _
  have hM3eq : progMacroCount R_kind.finishP = progMacroCount (compilePhase w E EC rc.fin Rk.finish) :=
    zeroStepAtZero_finishP_m qTot _
  have hrLe : R_kind.r ≤ 256 := by
    rw [zeroStepAtZero_r qTot _]; change numRegs ≤ 256; decide
  have hWideAt : wideSumAt (2 ^ 25) R_kind.initP + wideSumAt (2 ^ 25) R_kind.handleP +
      wideSumAt (2 ^ 25) R_kind.finishP ≤ 5210220 := by
    rw [wideSumAt_eq_wideSum, wideSumAt_eq_wideSum, wideSumAt_eq_wideSum]
    exact hWide
  refine ⟨hLen, hDesc, by omega, by omega,
    ⟨hrLe, by omega, by unfold kindPhaseLenSum; omega, ?_⟩⟩
  unfold kindTransducerRelocWeight25 kindPhaseRelocWeight25
  rw [hQ1eq, hQ2eq, hQ3eq, hH1eq, hH2eq, hH3eq, hM1eq, hM2eq, hM3eq]
  dsimp only [EC]
  omega

/-- **Public `#67` (`prefixRedG`) raw `length`, raw `descBits`, and Phase-2 linear-relocation
contract at `2 ^ 28` (`32 MiB`)** across all `ℓ : ℕ` and `64 ≤ w ≤ 192` under `RAMWidthOK`:
* `prefPhaseLenSum R ≤ 2183506`
* `R.descBits ≤ 229691774 ≤ 2 ^ 28`
* `PrefRelocLinearOK R (2 ^ 28)`. -/
theorem haltedPrefixGuarded_raw_len_and_descBits {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (k : ℕ) (hk : k < qStart)
    (xP xO xF a₁ b₁ a₂ b₂ : ℕ) :
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    prefPhaseLenSum R ≤ 2183506 ∧
    R.descBits ≤ 229691774 ∧
    R.descBits ≤ 2 ^ 28 ∧
    R.descBits ≤ 2 ^ 50 ∧
    PrefRelocLinearOK R (2 ^ 28) := by
  intro MP_args twoOps qcs qDR qInst Rp' E EC rc R
  obtain ⟨hLen, hWide, hDesc, hQW⟩ := prefixGuarded_raw_stats_of_uCompG S ℓ P C K qep decT encT
    Dh encPt hLaw hPtW hP hSpqr b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂
    (redsHalted_prefixRed_cresLe (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst k)
  change R.initP.length + R.handlePreP.length + R.chDoneP.length +
      R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 2183506 at hLen
  change Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 25) R.initP +
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 25) R.handlePreP +
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 25) R.chDoneP +
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 25) R.resumeP +
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 25) R.handlePostP +
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 25) R.finishP ≤ 15707790 at hWide
  change R.descBits ≤ 229691774 at hDesc
  have hE : CompPlainProg.PlainExt E := plainExt_compFullEMFInst ℓ Pt w hWin
  have hS : ∀ s, CompPlainProg.PlainGen
      ((prefixSampCode ℓ Pt MP_args w (hwPos hWin)).gS s) :=
    fun s => plainGen_atomicSampCodeR (hwPos hWin) rfl s
  have hQ : CompPlainProg.QueryCountsOK qcs.qc
      (prefQTag ℓ Pt MP_args w (hwPos hWin))
      (prefHTag ℓ Pt MP_args w (hwPos hWin))
      (prefMTag ℓ Pt MP_args w (hwPos hWin)) :=
    queryCountsOK_prefixLiftQueryCode ℓ Pt MP_args w (hwPos hWin) (hwFour hWin)
      (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
  have hP1 := plainProg_compInitPC ℓ w Pt (hwPos hWin)
    (compNatFB (sessionIOBound ℓ qep n))
    (compNatHB (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC Rp'.init) 0
    (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC Rp'.init)
    (HaltedPhaseWrappers.compNatTDI w) HaltedPhaseWrappers.compNatTSI 3
  have hP2 := plainProg_compPreSaveQPC S ℓ w Pt (hwFour hWin)
    (compNatFB (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC Rp'.handlePre) xP
    (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC Rp'.handlePre)
    (HaltedPrefixGuardedClose.guardedTDS w (sessionIOBound ℓ qep n))
    (HaltedPrefixGuardedClose.guardedTSP (sessionIOBound ℓ qep n)) 3
  have hP3 := plainProg_compCdPC ℓ w Pt (hwPos hWin)
    (compNatFB (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC Rp'.chDone) 250000
    (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC Rp'.chDone)
    (HaltedPhaseWrappers.compNatTDC w) HaltedPhaseWrappers.compNatTSC 3
  have hP4 := plainProg_compResPairPC S ℓ w Pt (hwPos hWin)
    (compNatFB (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC Rp'.resume) 0
    (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC Rp'.resume)
    (HaltedPhaseWrappers.compNatTDR w) HaltedPrefixGuardedClose.guardedTSR 4
  have hP5 := plainProg_compHandlePC S ℓ w Pt (hwFour hWin)
    (compNatFB (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC Rp'.handlePost) xO
    (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC Rp'.handlePost)
    (HaltedPrefixGuardedClose.guardedTDS w (sessionIOBound ℓ qep n))
    (HaltedPrefixGuardedClose.guardedTSO (sessionIOBound ℓ qep n)) 3
  have hP6 := plainProg_compFin2PC ℓ w Pt (hwPos hWin)
    (compNatFB (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC Rp'.finish) xF
    (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC Rp'.finish)
    (HaltedPhaseWrappers.compNatTDF w) HaltedPhaseWrappers.compNatTSF 3
  obtain ⟨hQ1, hH1, hM1⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.init hP1.1 hP1.2 Rp'.init
  obtain ⟨hQ2, hH2, hM2⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.pre hP2.1 hP2.2 Rp'.handlePre
  obtain ⟨hQ3, hH3, hM3⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.cd hP3.1 hP3.2 Rp'.chDone
  obtain ⟨hQ4, hH4, hM4⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.res hP4.1 hP4.2 Rp'.resume
  obtain ⟨hQ5, hH5, hM5⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.post hP5.1 hP5.2 Rp'.handlePost
  obtain ⟨hQ6, hH6, hM6⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.fin hP6.1 hP6.2 Rp'.finish
  have hQSum := hQW (prefQTag ℓ Pt MP_args w (hwPos hWin)) 1 155
    (fun _ _ => le_rfl) (fun g => by cases g <;> (dsimp only [prefQTag]; omega))
  have hHSum := hQW (prefHTag ℓ Pt MP_args w (hwPos hWin)) 1 154
    (fun _ _ => le_rfl) (fun g => by cases g <;> (dsimp only [prefHTag]; omega))
  have hMSum := hQW (prefMTag ℓ Pt MP_args w (hwPos hWin)) 0 154
    (fun _ _ => le_rfl) (fun g => by cases g <;> (dsimp only [prefMTag]; omega))
  change CompTightCompilerBounds.compQW (prefQTag ℓ Pt MP_args w (hwPos hWin)) Rp'.init +
      CompTightCompilerBounds.compQW (prefQTag ℓ Pt MP_args w (hwPos hWin)) Rp'.handlePre +
      CompTightCompilerBounds.compQW (prefQTag ℓ Pt MP_args w (hwPos hWin)) Rp'.chDone +
      CompTightCompilerBounds.compQW (prefQTag ℓ Pt MP_args w (hwPos hWin)) Rp'.resume +
      CompTightCompilerBounds.compQW (prefQTag ℓ Pt MP_args w (hwPos hWin)) Rp'.handlePost +
      CompTightCompilerBounds.compQW (prefQTag ℓ Pt MP_args w (hwPos hWin)) Rp'.finish ≤
      436 * 1 + 5 * 155 at hQSum
  change CompTightCompilerBounds.compQW (prefHTag ℓ Pt MP_args w (hwPos hWin)) Rp'.init +
      CompTightCompilerBounds.compQW (prefHTag ℓ Pt MP_args w (hwPos hWin)) Rp'.handlePre +
      CompTightCompilerBounds.compQW (prefHTag ℓ Pt MP_args w (hwPos hWin)) Rp'.chDone +
      CompTightCompilerBounds.compQW (prefHTag ℓ Pt MP_args w (hwPos hWin)) Rp'.resume +
      CompTightCompilerBounds.compQW (prefHTag ℓ Pt MP_args w (hwPos hWin)) Rp'.handlePost +
      CompTightCompilerBounds.compQW (prefHTag ℓ Pt MP_args w (hwPos hWin)) Rp'.finish ≤
      436 * 1 + 5 * 154 at hHSum
  change CompTightCompilerBounds.compQW (prefMTag ℓ Pt MP_args w (hwPos hWin)) Rp'.init +
      CompTightCompilerBounds.compQW (prefMTag ℓ Pt MP_args w (hwPos hWin)) Rp'.handlePre +
      CompTightCompilerBounds.compQW (prefMTag ℓ Pt MP_args w (hwPos hWin)) Rp'.chDone +
      CompTightCompilerBounds.compQW (prefMTag ℓ Pt MP_args w (hwPos hWin)) Rp'.resume +
      CompTightCompilerBounds.compQW (prefMTag ℓ Pt MP_args w (hwPos hWin)) Rp'.handlePost +
      CompTightCompilerBounds.compQW (prefMTag ℓ Pt MP_args w (hwPos hWin)) Rp'.finish ≤
      436 * 0 + 5 * 154 at hMSum
  have hWideAt : wideSumAt (2 ^ 25) R.initP + wideSumAt (2 ^ 25) R.handlePreP +
      wideSumAt (2 ^ 25) R.chDoneP + wideSumAt (2 ^ 25) R.resumeP +
      wideSumAt (2 ^ 25) R.handlePostP + wideSumAt (2 ^ 25) R.finishP ≤ 15707790 := by
    rw [wideSumAt_eq_wideSum, wideSumAt_eq_wideSum, wideSumAt_eq_wideSum,
        wideSumAt_eq_wideSum, wideSumAt_eq_wideSum, wideSumAt_eq_wideSum]
    exact hWide
  have hrLe : R.r ≤ 256 := by change numRegs ≤ 256; decide
  refine ⟨hLen, hDesc, by omega, by omega,
    ⟨hrLe, by omega, by unfold prefPhaseLenSum; omega, ?_, ?_, ?_⟩⟩
  · unfold prefPhaseQuerySum
    change progQueryCount (compilePhase w E EC rc.init Rp'.init) +
      progQueryCount (compilePhase w E EC rc.pre Rp'.handlePre) +
      progQueryCount (compilePhase w E EC rc.cd Rp'.chDone) +
      progQueryCount (compilePhase w E EC rc.res Rp'.resume) +
      progQueryCount (compilePhase w E EC rc.post Rp'.handlePost) +
      progQueryCount (compilePhase w E EC rc.fin Rp'.finish) ≤ 2000
    dsimp only [EC]
    omega
  · unfold prefPhaseHaltSum
    change progHaltCount (compilePhase w E EC rc.init Rp'.init) +
      progHaltCount (compilePhase w E EC rc.pre Rp'.handlePre) +
      progHaltCount (compilePhase w E EC rc.cd Rp'.chDone) +
      progHaltCount (compilePhase w E EC rc.res Rp'.resume) +
      progHaltCount (compilePhase w E EC rc.post Rp'.handlePost) +
      progHaltCount (compilePhase w E EC rc.fin Rp'.finish) ≤ 2000
    dsimp only [EC]
    omega
  · unfold prefTransducerRelocWeight25 prefPhaseRelocWeight25
    change (93 * (compilePhase w E EC rc.init Rp'.init).length + wideSumAt (2 ^ 25) R.initP +
        1500 * progQueryCount (compilePhase w E EC rc.init Rp'.init) +
        300 * progHaltCount (compilePhase w E EC rc.init Rp'.init) +
        140 * progMacroCount (compilePhase w E EC rc.init Rp'.init)) +
      (93 * (compilePhase w E EC rc.pre Rp'.handlePre).length + wideSumAt (2 ^ 25) R.handlePreP +
        1500 * progQueryCount (compilePhase w E EC rc.pre Rp'.handlePre) +
        300 * progHaltCount (compilePhase w E EC rc.pre Rp'.handlePre) +
        140 * progMacroCount (compilePhase w E EC rc.pre Rp'.handlePre)) +
      (93 * (compilePhase w E EC rc.cd Rp'.chDone).length + wideSumAt (2 ^ 25) R.chDoneP +
        1500 * progQueryCount (compilePhase w E EC rc.cd Rp'.chDone) +
        300 * progHaltCount (compilePhase w E EC rc.cd Rp'.chDone) +
        140 * progMacroCount (compilePhase w E EC rc.cd Rp'.chDone)) +
      (93 * (compilePhase w E EC rc.res Rp'.resume).length + wideSumAt (2 ^ 25) R.resumeP +
        1500 * progQueryCount (compilePhase w E EC rc.res Rp'.resume) +
        300 * progHaltCount (compilePhase w E EC rc.res Rp'.resume) +
        140 * progMacroCount (compilePhase w E EC rc.res Rp'.resume)) +
      (93 * (compilePhase w E EC rc.post Rp'.handlePost).length + wideSumAt (2 ^ 25) R.handlePostP +
        1500 * progQueryCount (compilePhase w E EC rc.post Rp'.handlePost) +
        300 * progHaltCount (compilePhase w E EC rc.post Rp'.handlePost) +
        140 * progMacroCount (compilePhase w E EC rc.post Rp'.handlePost)) +
      (93 * (compilePhase w E EC rc.fin Rp'.finish).length + wideSumAt (2 ^ 25) R.finishP +
        1500 * progQueryCount (compilePhase w E EC rc.fin Rp'.finish) +
        300 * progHaltCount (compilePhase w E EC rc.fin Rp'.finish) +
        140 * progMacroCount (compilePhase w E EC rc.fin Rp'.finish)) +
      2 ^ 21 ≤ 2 ^ 28
    change (compilePhase w E EC rc.init Rp'.init).length +
      (compilePhase w E EC rc.pre Rp'.handlePre).length +
      (compilePhase w E EC rc.cd Rp'.chDone).length +
      (compilePhase w E EC rc.res Rp'.resume).length +
      (compilePhase w E EC rc.post Rp'.handlePost).length +
      (compilePhase w E EC rc.fin Rp'.finish).length ≤ 2183506 at hLen
    dsimp only [EC] at hLen ⊢
    omega

end Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
