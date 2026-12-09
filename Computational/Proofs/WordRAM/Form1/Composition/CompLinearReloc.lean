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
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

/-!
# Exact Raw-Program `length`, `descBits`, and Linear-Relocation Closers (`CompLinearReloc`)

Untrusted, proofs only (`std3` axioms only).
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
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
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

private theorem wideSumAt_eq_wideSum {r : ℕ} (N : ℕ) (p : RAMProgram r) :
    wideSumAt N p = Computational.Proofs.WordRAM.Compile.CodeSize.wideSum N p := by
  have hf : ∀ i : RAMInstr r, fmaxInstr i = Computational.Proofs.WordRAM.Compile.CodeSize.fmax i := by
    intro i; cases i with | branch c _ => cases c <;> rfl | _ => rfl
  induction p with
  | nil => rfl
  | cons i tl ih =>
    simp only [wideSumAt, Computational.Proofs.WordRAM.Compile.CodeSize.wideSum,
      List.map_cons, List.sum_cons, wideBitsAt,
      Computational.Proofs.WordRAM.Compile.CodeSize.wideBits, hf] at ih ⊢
    omega

private theorem zeroStepAtZero_apply_eq (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer)
    (f : _root_.MainSecurity.OracleRAMTransducer → ℕ)
    (h : f { R with tStep := 0 } = f R) : f (zeroStepAtZero qTot R) = f R := by
  unfold zeroStepAtZero; split_ifs <;> [exact h; rfl]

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
  dsimp only [haltedKindWideTransducer, haltedKindWideBaseTransducer]; rw [hrc]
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
  have hE := plainExt_compFullEMFInst ℓ Pt w hWin
  have hS : ∀ s, CompPlainProg.PlainGen
      ((compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).gS s) :=
    fun s => plainGen_atomicSampCodeR (hwPos hWin) rfl s
  have hQ := queryCountsOK_compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin)
  have hP1 := plainProg_compInitPC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compNatHB (sessionIOBound ℓ qep n)) (compReq E EC Rk.init) HaltedKindCostInst.kindXI
    (compLen E EC Rk.init) (HaltedPhaseWrappers.compNatTDI w) HaltedPhaseWrappers.compNatTSI 3
  have hP2 := plainProg_compHandlePC S ℓ w Pt (hwFour hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rk.handle)
    (HaltedKindCostInst.kindXS
      ((Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C
        MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed.handle.cost)
      (sessionIOBound ℓ qep n)) (compLen E EC Rk.handle)
    (HaltedPhaseWrappers.compNatTDS w (sessionIOBound ℓ qep n)) (HaltedPhaseWrappers.compNatTSS ℓ) 3
  have hP3 := plainProg_compFinishPC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rk.finish)
    (HaltedKindCostInst.kindXF
      ((Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C
        MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed.finish.cost))
    (compLen E EC Rk.finish) (HaltedPhaseWrappers.compNatTDF w) HaltedPhaseWrappers.compNatTSF 3
  obtain ⟨hQ1, hH1, hM1⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.init hP1.1 hP1.2 Rk.init
  obtain ⟨hQ2, hH2, hM2⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.step hP2.1 hP2.2 Rk.handle
  obtain ⟨hQ3, hH3, hM3⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.fin hP3.1 hP3.2 Rk.finish
  have hQSum := hQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) 1 1 (fun _ _ => le_rfl) (fun _ => le_rfl)
  have hMSum := hQW (kindMTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) 0 0 (fun _ _ => le_rfl) (fun _ => le_rfl)
  have hrLe : R_kind.r ≤ 256 := by
    rw [zeroStepAtZero_apply_eq qTot _ (fun X => X.r) rfl]; change numRegs ≤ 256; decide
  have hWideAt : wideSumAt (2 ^ 25) R_kind.initP + wideSumAt (2 ^ 25) R_kind.handleP +
      wideSumAt (2 ^ 25) R_kind.finishP ≤ 5210220 := by
    rw [wideSumAt_eq_wideSum, wideSumAt_eq_wideSum, wideSumAt_eq_wideSum]; exact hWide
  have hLen' : kindPhaseLenSum R_kind ≤ 600203 := hLen
  have hDesc' : R_kind.descBits ≤ 64030312 := hDesc
  refine ⟨hLen', hDesc', by omega, by omega,
    ⟨hrLe, by omega, by unfold kindPhaseLenSum at hLen' ⊢; omega, ?_⟩⟩
  unfold kindTransducerRelocWeight25 kindPhaseRelocWeight25
  unfold kindPhaseLenSum at hLen'
  let hZ := zeroStepAtZero_apply_eq qTot
    (withKindFuels (compileRedB 35 w E EC Rk rc) [res.f0, res.f1])
  rw [hZ (fun X => progQueryCount X.initP) rfl, hZ (fun X => progQueryCount X.handleP) rfl,
    hZ (fun X => progQueryCount X.finishP) rfl, hZ (fun X => progHaltCount X.initP) rfl,
    hZ (fun X => progHaltCount X.handleP) rfl, hZ (fun X => progHaltCount X.finishP) rfl,
    hZ (fun X => progMacroCount X.initP) rfl, hZ (fun X => progMacroCount X.handleP) rfl,
    hZ (fun X => progMacroCount X.finishP) rfl]
  dsimp only [withKindFuels, compileRedB,
    Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer, EC, Rk, qDR, qInst] at *
  omega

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
  have hE := plainExt_compFullEMFInst ℓ Pt w hWin
  have hS : ∀ s, CompPlainProg.PlainGen
      ((prefixSampCode ℓ Pt MP_args w (hwPos hWin)).gS s) :=
    fun s => plainGen_atomicSampCodeR (hwPos hWin) rfl s
  have hQ := queryCountsOK_prefixLiftQueryCode ℓ Pt MP_args w (hwPos hWin) (hwFour hWin)
    (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
  have hP1 := plainProg_compInitPC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compNatHB (sessionIOBound ℓ qep n)) (compReq E EC Rp'.init) 0 (compLen E EC Rp'.init)
    (HaltedPhaseWrappers.compNatTDI w) HaltedPhaseWrappers.compNatTSI 3
  have hP2 := plainProg_compPreSaveQPC S ℓ w Pt (hwFour hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rp'.handlePre) xP (compLen E EC Rp'.handlePre)
    (HaltedPrefixGuardedClose.guardedTDS w (sessionIOBound ℓ qep n))
    (HaltedPrefixGuardedClose.guardedTSP (sessionIOBound ℓ qep n)) 3
  have hP3 := plainProg_compCdPC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rp'.chDone) 250000 (compLen E EC Rp'.chDone)
    (HaltedPhaseWrappers.compNatTDC w) HaltedPhaseWrappers.compNatTSC 3
  have hP4 := plainProg_compResPairPC S ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rp'.resume) 0 (compLen E EC Rp'.resume)
    (HaltedPhaseWrappers.compNatTDR w) HaltedPrefixGuardedClose.guardedTSR 4
  have hP5 := plainProg_compHandlePC S ℓ w Pt (hwFour hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rp'.handlePost) xO (compLen E EC Rp'.handlePost)
    (HaltedPrefixGuardedClose.guardedTDS w (sessionIOBound ℓ qep n))
    (HaltedPrefixGuardedClose.guardedTSO (sessionIOBound ℓ qep n)) 3
  have hP6 := plainProg_compFin2PC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rp'.finish) xF (compLen E EC Rp'.finish)
    (HaltedPhaseWrappers.compNatTDF w) HaltedPhaseWrappers.compNatTSF 3
  obtain ⟨hQ1, hH1, hM1⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.init hP1.1 hP1.2 Rp'.init
  obtain ⟨hQ2, hH2, hM2⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.pre hP2.1 hP2.2 Rp'.handlePre
  obtain ⟨hQ3, hH3, hM3⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.cd hP3.1 hP3.2 Rp'.chDone
  obtain ⟨hQ4, hH4, hM4⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.res hP4.1 hP4.2 Rp'.resume
  obtain ⟨hQ5, hH5, hM5⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.post hP5.1 hP5.2 Rp'.handlePost
  obtain ⟨hQ6, hH6, hM6⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.fin hP6.1 hP6.2 Rp'.finish
  have hQSum := hQW (prefQTag ℓ Pt MP_args w (hwPos hWin)) 1 155 (fun _ _ => le_rfl)
    (fun g => by cases g <;> (dsimp only [prefQTag]; omega))
  have hHSum := hQW (prefHTag ℓ Pt MP_args w (hwPos hWin)) 1 154 (fun _ _ => le_rfl)
    (fun g => by cases g <;> (dsimp only [prefHTag]; omega))
  have hMSum := hQW (prefMTag ℓ Pt MP_args w (hwPos hWin)) 0 154 (fun _ _ => le_rfl)
    (fun g => by cases g <;> (dsimp only [prefMTag]; omega))
  have hWideAt : wideSumAt (2 ^ 25) R.initP + wideSumAt (2 ^ 25) R.handlePreP +
      wideSumAt (2 ^ 25) R.chDoneP + wideSumAt (2 ^ 25) R.resumeP +
      wideSumAt (2 ^ 25) R.handlePostP + wideSumAt (2 ^ 25) R.finishP ≤ 15707790 := by
    rw [wideSumAt_eq_wideSum, wideSumAt_eq_wideSum, wideSumAt_eq_wideSum,
        wideSumAt_eq_wideSum, wideSumAt_eq_wideSum, wideSumAt_eq_wideSum]; exact hWide
  have hLen' : prefPhaseLenSum R ≤ 2183506 := hLen
  have hDesc' : R.descBits ≤ 229691774 := hDesc
  have hrLe : R.r ≤ 256 := by change numRegs ≤ 256; decide
  refine ⟨hLen', hDesc', by omega, by omega,
    ⟨hrLe, by omega, by unfold prefPhaseLenSum at hLen' ⊢; omega, ?_, ?_, ?_⟩⟩
  · unfold prefPhaseQuerySum
    dsimp only [R, withKindFuels2, compileRed2B,
      Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage, EC, Rp', MP_args, qDR, qInst] at *
    omega
  · unfold prefPhaseHaltSum
    dsimp only [R, withKindFuels2, compileRed2B,
      Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage, EC, Rp', MP_args, qDR, qInst] at *
    omega
  · unfold prefTransducerRelocWeight25 prefPhaseRelocWeight25
    unfold prefPhaseLenSum at hLen'
    dsimp only [R, withKindFuels2, compileRed2B,
      Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage, EC, Rp', MP_args, qDR, qInst] at *
    omega

end Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
