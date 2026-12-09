/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindFuel

/-!
# `PCCaps` Program-Size Closures & Query-Indexed Paused Couplings (`HaltedPCCapsChain`)

Untrusted, proofs only (`Computational/Proofs/`). Provides `pccaps1_descBits_le_two_pow_50`,
`pccaps2_descBits_le_two_pow_50`, `compReq_haltedPureKindRedSat_le`, and re-exports of the
query-indexed paused 2-stage kernel couplings from `HaltedCompNativeChain`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain

open scoped BigOperators
open OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMWidthOK RAMWordWindow
  TwoStageRAMTransducer ramProgramBits)
open _root_.MainSecurity.RAMBound (adviceBudget)
open _root_.ReductionDsl (Comp CostedReduction GameCodec Iface Ops Sig TwoStageCostedReduction Ty)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR QueryW SampCode SampL
  SampR SampW compReq_concreteExtCodeC_le_nodes concreteExtCodeC concreteExtCodeC_extWC)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_R)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn
  compFullEMF_extBounds_193 compLen_concreteExtCodeC_le_nodes_size_on
  compilePhase_bits16_le_size_193 haltedPureKindRedCd_size_and_nodes_le nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (haltedPureKindRedSat_eq_cd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_len extraTblOfTwoOps_req
  extraTblOfTwoOps_w)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindSampCode hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)

/-! ## §1. `PCCaps` Program-Size (`≤ 2 ^ 50`) & Concrete Frame-Window (`compReq`) Closures -/

section PCCapsDescBits

private theorem pccaps_phase_bits16 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} {w cP C Wop : Nat} {U : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (pc : PhaseCode) (c : Comp O I Γ t)
    (hw192 : w ≤ 192)
    (hEW : ExtWOp (2 ^ 193) (fun o => Wop + 54 * O.opSize o) E)
    (hEL : ExtLSize C E) (hER : ExtR 7 E)
    (hscW : SampW (2 ^ 193) sc) (hscL : SampL C sc) (hscR : SampR 7 sc)
    (hqcW : QueryW (2 ^ 193) qc) (hqcL : QueryLOn C U qc) (hqcR : QueryR 7 qc)
    (hU : QueriesIn U c) (hc : PCCaps (2 ^ 193) cP pc) (hd : pc.dst ≤ 2 ^ 192)
    (hC104 : 104 ≤ C) (hC : C ≤ 16384) (hcP : cP ≤ 2 ^ 20)
    (hN : compNodes c ≤ 108000000) (hSz : c.size ≤ 108000000) :
    let EC := concreteExtCodeC sc qc
    ramProgramBits (compilePhase w E EC pc c) ≤
      402 + 434 * (cP + (C * compNodes c + c.size) + 1) + 58 * c.size + Wop * compNodes c := by
  intro EC
  have h15 : 15 ≤ (2 : Nat) ^ 193 := by norm_num
  have hw : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hECW := concreteExtCodeC_extWC (O := O) sc qc h15 hscW hqcW
  have hL : compLen E EC c ≤ C * compNodes c + c.size :=
    compLen_concreteExtCodeC_le_nodes_size_on E sc qc hC104 hEL hscL hqcL c hU
  have hR : compReq E EC c ≤ 7 * compNodes c :=
    compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR c
  have hpre : pc.pre.length ≤ cP := le_trans (Nat.le_add_right _ _) hc.1
  have hCN : C * compNodes c ≤ 16384 * 108000000 := Nat.mul_le_mul hC hN
  have h193 : 2 ^ 20 + (16384 * 108000000 + 108000000) + 1 ≤ 2 ^ 193 := by norm_num
  have hReq193 : (2 : Nat) ^ 192 + 7 * 108000000 ≤ 2 ^ 193 := by norm_num
  have hp := compilePhase_bits16_le_size_193 E EC hw hEW hECW pc c hc.1 hc.2.1 hc.2.2
    (by omega) (by linarith) (by linarith)
  simp only [Nat.reduceAdd] at hp
  have h434 := Nat.mul_le_mul_left 434 (show cP + compLen E EC c + 1 ≤ cP + (C * compNodes c + c.size) + 1 by omega)
  linarith

private theorem descBits_tri_of_le_50 {d : Nat} (hd : d ≤ 2 ^ 50) :
    d ≤ 2 ^ 50 ∧ 256 * d ≤ 2 ^ 58 ∧ d < adviceBudget := by
  refine ⟨hd, ?_, ?_⟩
  · have : 256 * 2 ^ 50 = (2 : Nat) ^ 58 := by norm_num
    omega
  · unfold adviceBudget
    have : (2 : Nat) ^ 50 < 2 ^ 64 := by norm_num
    omega

/-- **2-stage `descBits ≤ 2 ^ 50` + `256 * descBits ≤ modelAdviceBudget` + `< adviceBudget`** for
`withKindFuels2 (compileRed2B B w E (concreteExtCodeC sc qc) R rc) ksPre ksPost` from
`PCCaps (2 ^ 193) cP` and `dst ≤ 2 ^ 192` on all 6 phases of `rc : RedCode2`. -/
theorem pccaps2_descBits_le_two_pow_50 {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀} {B w cP C Knodes Ksize Wop : Nat} {U : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (ksPre ksPost : List Nat)
    (hw192 : w ≤ 192)
    (hEW : ExtWOp (2 ^ 193) (fun o => Wop + 54 * O.opSize o) E)
    (hEL : ExtLSize C E) (hER : ExtR 7 E)
    (hscW : SampW (2 ^ 193) sc) (hscL : SampL C sc) (hscR : SampR 7 sc)
    (hqcW : QueryW (2 ^ 193) qc) (hqcL : QueryLOn C U qc) (hqcR : QueryR 7 qc)
    (hU : RedQueriesIn2 U R)
    (hc1 : PCCaps (2 ^ 193) cP rc.init)
    (hc2 : PCCaps (2 ^ 193) cP rc.pre)
    (hc3 : PCCaps (2 ^ 193) cP rc.cd)
    (hc4 : PCCaps (2 ^ 193) cP rc.res)
    (hc5 : PCCaps (2 ^ 193) cP rc.post)
    (hc6 : PCCaps (2 ^ 193) cP rc.fin)
    (hd1 : rc.init.dst ≤ 2 ^ 192)
    (hd2 : rc.pre.dst ≤ 2 ^ 192)
    (hd3 : rc.cd.dst ≤ 2 ^ 192)
    (hd4 : rc.res.dst ≤ 2 ^ 192)
    (hd5 : rc.post.dst ≤ 2 ^ 192)
    (hd6 : rc.fin.dst ≤ 2 ^ 192)
    (hC104 : 104 ≤ C) (hC : C ≤ 16384) (hcP : cP ≤ 2 ^ 20) (hWop : Wop ≤ 190000)
    (hNodes : compNodes R.init + compNodes R.handlePre + compNodes R.chDone + compNodes R.resume +
      compNodes R.handlePost + compNodes R.finish ≤ Knodes)
    (hKnodes : Knodes ≤ 108000000)
    (hSz : R.size ≤ Ksize) (hKsize : Ksize ≤ 108000000) :
    let EC := concreteExtCodeC sc qc
    let P := withKindFuels2 (compileRed2B B w E EC R rc) ksPre ksPost
    P.descBits ≤ 2 ^ 50 ∧ 256 * P.descBits ≤ 2 ^ 58 ∧ P.descBits < adviceBudget := by
  intro EC P
  have hszEq : R.init.size + R.handlePre.size + R.chDone.size + R.resume.size +
      R.handlePost.size + R.finish.size = R.size := rfl
  have p1 := pccaps_phase_bits16 E sc qc rc.init R.init hw192 hEW hEL hER hscW hscL hscR
    hqcW hqcL hqcR hU.init hc1 hd1 hC104 hC hcP (by omega) (by omega)
  have p2 := pccaps_phase_bits16 E sc qc rc.pre R.handlePre hw192 hEW hEL hER hscW hscL hscR
    hqcW hqcL hqcR hU.handlePre hc2 hd2 hC104 hC hcP (by omega) (by omega)
  have p3 := pccaps_phase_bits16 E sc qc rc.cd R.chDone hw192 hEW hEL hER hscW hscL hscR
    hqcW hqcL hqcR hU.chDone hc3 hd3 hC104 hC hcP (by omega) (by omega)
  have p4 := pccaps_phase_bits16 E sc qc rc.res R.resume hw192 hEW hEL hER hscW hscL hscR
    hqcW hqcL hqcR hU.resume hc4 hd4 hC104 hC hcP (by omega) (by omega)
  have p5 := pccaps_phase_bits16 E sc qc rc.post R.handlePost hw192 hEW hEL hER hscW hscL hscR
    hqcW hqcL hqcR hU.handlePost hc5 hd5 hC104 hC hcP (by omega) (by omega)
  have p6 := pccaps_phase_bits16 E sc qc rc.fin R.finish hw192 hEW hEL hER hscW hscL hscR
    hqcW hqcL hqcR hU.finish hc6 hd6 hC104 hC hcP (by omega) (by omega)
  have hCK : C * (compNodes R.init + compNodes R.handlePre + compNodes R.chDone +
      compNodes R.resume + compNodes R.handlePost + compNodes R.finish) ≤ 16384 * 108000000 :=
    Nat.mul_le_mul hC (hNodes.trans hKnodes)
  have hWn : Wop * (compNodes R.init + compNodes R.handlePre + compNodes R.chDone +
      compNodes R.resume + compNodes R.handlePost + compNodes R.finish) ≤ 190000 * 108000000 :=
    Nat.mul_le_mul hWop (hNodes.trans hKnodes)
  simp only [Nat.mul_add] at hCK hWn p1 p2 p3 p4 p5 p6
  have h50 : 6 * 402 + 434 * (6 * 2 ^ 20 + (16384 * 108000000 + 108000000) + 6) +
      58 * 108000000 + 190000 * 108000000 ≤ 2 ^ 50 := by norm_num
  refine descBits_tri_of_le_50 ?_
  dsimp only [P, withKindFuels2, compileRed2B, mkTwoStage, TwoStageRAMTransducer.descBits]
  linarith

/-- Concrete `compReq ≤ 7 * 50,000,000` bound on `haltedPureKindRedSat` for `LayoutOK` proofs. -/
theorem compReq_haltedPureKindRedSat_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    compReq E EC Rk.init + compReq E EC Rk.handle + compReq E EC Rk.finish ≤ 7 * 50000000 := by
  intro qDR qInst Rk E EC
  obtain ⟨hER, _, _⟩ := compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2
    (nine_ell_le_of_ramWidthOK hWin.2 hW) (extraTblOfTwoOps twoOps)
    (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)
  have hscR : SampR 7 (compKindSampCode S ℓ Pt MP_args w (hwPos hWin)) :=
    atomicSampCodeR_R (hwPos hWin) (by decide) rfl
  have hSzNodes := haltedPureKindRedCd_size_and_nodes_le S ℓ Pt MP_args qep w
    (sessionIOBound ℓ qep n) hWin b qStart qs (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hW
  dsimp only at hSzNodes
  rw [← haltedPureKindRedSat_eq_cd S ℓ MP_args qep w hWin b qStart qDR qInst] at hSzNodes
  have rI := compReq_concreteExtCodeC_le_nodes E _ qcs.qc (le_refl 7) hER hscR qcs.qc_r Rk.init
  have rS := compReq_concreteExtCodeC_le_nodes E _ qcs.qc (le_refl 7) hER hscR qcs.qc_r Rk.handle
  have rF := compReq_concreteExtCodeC_le_nodes E _ qcs.qc (le_refl 7) hER hscR qcs.qc_r Rk.finish
  have h7 : 7 * (compNodes Rk.init + compNodes Rk.handle + compNodes Rk.finish) ≤ 7 * 50000000 :=
    Nat.mul_le_mul_left 7 hSzNodes.2
  simp only [Nat.mul_add] at h7
  dsimp only [EC]
  omega

end PCCapsDescBits

/-! ## §2. Query-Indexed Paused 2-Stage Kernel Couplings -/

section PausedQueryIndexedKernels

abbrev MidRelQPausedT := @HaltedCompNativeChain.MidRelQPausedT
abbrev eval1Kernel_coup_phases_kind_pausedT :=
  @HaltedCompNativeChain.eval1Kernel_coup_phases_kind_pausedT
abbrev eval2Kernel_eq_phases_kind_pausedT :=
  @HaltedCompNativeChain.eval2Kernel_eq_phases_kind_pausedT

end PausedQueryIndexedKernels

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
