/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.BitsRdBase

/-!
# Unconditional `CompGameDesSer` Phase Wrappers, `PCCaps`, Layout & Width Closers (`HaltedPhaseWrappers`)

Untrusted, proofs only (`Computational/Proofs/`). Provides layout/width parameters (`compNatFB`,
`compNatHB`, `compNatT*`), `PCCaps (2 ^ 193) 16000` and `phaseOverhead` bounds for `compNatRC`,
and canonical `DesSerOKG` / flexible-`Δ` finish wrappers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers

open scoped BigOperators
open OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRangeCodec RAMMacros RAMProgram RAMSnapshot
  RAMWidthOK RAMWordWindow ShortAnsAt nativeWire ramTime wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env Iface Ops Sig Ty atomicPureOps atomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Abstract (sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs bhGame modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampL concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK InvN LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesLen bhQueryTD
  bhRespPairSer bhRespPairSer_len_le bhRespPairSer_tS_le boolLayA boolLayA_layMaxK boolLayA_noList
  boolLayA_phaseDesLen boolSerA compFinishPC compFinish_dsFin compHandlePC compHandlePC_size_wide
  compHandle_dsStep_strong compInitPC compNatRC pcCaps_of_bhPhase_wide sp_boolSerA sp_unitSerA
  unitLayA unitLayA_layMaxK unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn
  compFullEMF_extBounds_193 compLen_concreteExtCodeC_le_nodes_size_on
  haltedPureKindRedCd_size_and_nodes_le nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindStepRelCanon
  haltedPureKindRedSat_eq_cd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_len extraTblOfTwoOps_req
  extraTblOfTwoOps_w fits_and_succ_le_193_of_ramWidthOK queryLOn_of_queryL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
  (compReq_haltedPureKindRedSat_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindSampCode
  e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK natFinishPC_size_wide
  natInitPC_size_wide pcCaps_of_init_wide pcCaps_of_step_wide)

local instance instBhGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

/-! ## §1. Concrete `w = 64` & `w = 192` Layout, `InOK`, Answer-Budget, and `S_R` Width Bounds -/

@[expose] def compNatFB (nIO : ℕ) : ℕ := nIO + 8
@[expose] def compNatHB (nIO : ℕ) : ℕ := nIO + 756000016
@[expose] def compNatTDI (w : ℕ) : ℕ := w + 25
@[expose] def compNatTSI : ℕ := 10
@[expose] def compNatTDS (w nIO : ℕ) : ℕ := bhQueryTD w nIO
@[expose] def compNatTSS (ℓ : ℕ) : ℕ := 64 * (18 * ℓ + 2 ^ 26) + 38000
@[expose] def compNatTDC (w : ℕ) : ℕ := w + 50
@[expose] def compNatTSC : ℕ := 37210
@[expose] def compNatTDR (w : ℕ) : ℕ := w + 50
@[expose] def compNatTDF (w : ℕ) : ℕ := w + 90
@[expose] def compNatTSF : ℕ := 23

theorem two_pow_28_le_sessionIOBound (ℓ qep n : ℕ) :
    2 ^ 28 + 2 ^ 23 ≤ sessionIOBound ℓ qep n := by
  dsimp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; omega

theorem bhAnsBudgetTight_le_bound (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ t ≤ 18 * ℓ + 2 ^ 26 := by
  rcases t with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> dsimp only [bhAnsBudgetTight] <;> omega

theorem bhAnsBudgetTight_le_sessionIOBound (S : Setup) (ℓ qep n : ℕ) (t : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ t ≤ sessionIOBound ℓ qep n := by
  have h1 := bhAnsBudgetTight_le_bound S ℓ t
  dsimp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; omega

theorem compNat_layoutOK_of_req_le (nIO dst room : ℕ) (hdst1 : 1 < dst) (hdst4 : dst ≤ 4)
    (hroom : room ≤ 7 * 108000000) :
    LayoutOK (compNatFB nIO) (compNatHB nIO) dst room := by
  refine ⟨hdst1, ?_, ?_⟩ <;> dsimp only [compNatFB, compNatHB] <;> omega

theorem compNat_layoutOK_kind {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt MP w (hwPos hWin)) qcs.qc
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rk.init) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rk.handle) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rk.finish) := by
  intro nIO qDR qInst Rk E EC
  have r := compReq_haltedPureKindRedSat_le S ℓ MP qep w n hWin b qStart qs hW twoOps qcs
  change compReq E EC Rk.init + compReq E EC Rk.handle + compReq E EC Rk.finish ≤ 7 * 50000000 at r
  exact ⟨compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega),
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega),
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega)⟩

theorem compNat_inOK {w nIO : ℕ} (hw : 0 < w) (hFits : Fits w nIO) {bs : List Bool}
    (hlen : bs.length ≤ nIO) : InOK w (compNatHB nIO) bs := by
  refine ⟨fits_mono hlen hFits, ?_⟩
  rw [packBits_length hw]
  have hwle := wordsFor_le_self hw bs.length
  dsimp only [compNatHB]; omega

theorem compNat_sR_fits_w (S : Setup) (ℓ qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    let T := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)
    let S_R := T + nIO + 2
    Fits w nIO ∧ Fits w S_R ∧ compNatHB nIO + modelRAMTime S ℓ qep b qStart qs nIO < S_R := by
  intro nIO T S_R
  have hw64 : 64 ≤ w := hWin.1
  have hLtPow : (T + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mp
      (by dsimp only [T, nIO]; unfold RAMWidthOK at hW; omega)
  have hFitsSR : Fits w S_R := lt_of_le_of_lt (by dsimp only [S_R]; nlinarith) hLtPow
  have hn28 : 268435456 ≤ nIO := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n
    have : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
    change 2 ^ 28 + 2 ^ 23 ≤ nIO at h; omega
  have hMR : 1024 * (nIO + 1) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    dsimp only [modelRAMTime, ramTime, _root_.MainSecurity.RAMBound.ramTimeK,
      _root_.MainSecurity.RAMBound.ramQueryIOK, _root_.MainSecurity.RAMBound.ramTime0]
    have := Nat.mul_le_mul_right (nIO + 1) (show 1 ≤ b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k + 1 by omega)
    omega
  exact ⟨fits_mono (by dsimp only [S_R]; omega) hFitsSR, hFitsSR,
    by dsimp only [compNatHB, S_R, T]; omega⟩

/-! ## §2. Unconditional `PCCaps (2 ^ 193) 16000` & `dst ≤ 2 ^ 192` for `compNatRC` -/

private theorem boolSerA_len_eq (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl

private theorem unitSerA_len_eq (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []).len = 0 := rfl

private theorem compInitPC_pccaps_193 {ℓ w FB HB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natInitPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB HB room xMax lB tD tS (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial unitLayA_noList
    (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, unitSerA_len_eq]; omega)
  rw [unitLayA_phaseDesLen, unitSerA_len_eq] at hsz; have hlen := hsz.1
  exact pcCaps_of_init_wide hHB hFB (by dsimp only [compInitPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compFinishPC_pccaps_193 {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natFinishPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolLayA_phaseDesLen, boolSerA_len_eq]; omega)
  rw [boolLayA_phaseDesLen, boolSerA_len_eq] at hsz; have hlen := hsz.1
  exact pcCaps_of_step_wide hFB (by dsimp only [compFinishPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compHandlePC_pccaps_193 (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compHandlePC_size_wide S ℓ w (2 ^ 193) Pt hw4 h512 hwN FB room xMax lB tD tS hdst
    (by rw [hbhLen]; omega)
  exact pcCaps_of_bhPhase_wide h15 hFB h8ℓ hsz.1 hsz.2.1 hsz.2.2.1

private theorem compNatRC_pccaps_of_size_nodes {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {P : I.Tag → Prop} (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hEL : ExtLSize 16384 E) (hscL : SampL 16384 sc) (hqcL : QueryLOn 16384 P qc)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (hU : RedQueriesIn P R) (hSz : R.size ≤ 108000000)
    (hNodes : compNodes R.init + compNodes R.handle + compNodes R.finish ≤ 108000000)
    {FB HB : ℕ} (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (xI xS xF tDI tSI tDS tSS tDF tSF : ℕ) :
    let rc := compNatRC hw4 E (concreteExtCodeC sc qc) R FB HB xI xS xF tDI tSI tDS tSS tDF tSF
    (PCCaps (2 ^ 193) 16000 rc.init ∧ PCCaps (2 ^ 193) 16000 rc.step ∧ PCCaps (2 ^ 193) 16000 rc.fin) ∧
    (rc.init.dst ≤ 2 ^ 192 ∧ rc.step.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192) := by
  have hszEq : R.init.size + R.handle.size + R.finish.size = R.size := rfl
  have lI := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384) hEL hscL hqcL R.init hU.init
  have lS := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384) hEL hscL hqcL R.handle hU.handle
  have lF := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384) hEL hscL hqcL R.finish hU.finish
  have mI : 16384 * compNodes R.init ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have mS : 16384 * compNodes R.handle ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have mF : 16384 * compNodes R.finish ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have hdst3 : (3 : ℕ) ≤ 2 ^ 192 := by norm_num
  have hdst193 : (3 : ℕ) ≤ 2 ^ 193 := by norm_num
  exact ⟨⟨compInitPC_pccaps_193 Pt (by omega) hw192 hFB hHB hdst193 (le_trans lI (by omega)),
    compHandlePC_pccaps_193 S Pt hw4 hw192 hFB h8ℓ hdst193 (le_trans lS (by omega)),
    compFinishPC_pccaps_193 Pt (by omega) hw192 hFB hdst193 (le_trans lF (by omega))⟩,
    ⟨hdst3, hdst3, hdst3⟩⟩

theorem compNatRC_pccaps_193 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xI xS xF tDI tSI tDS tSS tDF tSF : ℕ) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let hw4 : 4 ≤ w := by have := hWin.1; omega
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt MP w (hwPos hWin)) qcs.qc
    let rc := compNatRC hw4 E EC Rk (compNatFB nIO) (compNatHB nIO) xI xS xF
      tDI tSI tDS tSS tDF tSF
    (PCCaps (2 ^ 193) 16000 rc.init ∧
      PCCaps (2 ^ 193) 16000 rc.step ∧
      PCCaps (2 ^ 193) 16000 rc.fin) ∧
    (rc.init.dst ≤ 2 ^ 192 ∧ rc.step.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192) := by
  intro nIO qDR qInst hw4 Rk E EC rc
  have h9ell := nine_ell_le_of_ramWidthOK hWin.2 hW
  have h8ell : 8 * ℓ ≤ 2 ^ 193 := le_trans (by omega) h9ell
  have hn192 : nIO < 2 ^ 192 := lt_of_lt_of_le (fits_and_succ_le_193_of_ramWidthOK hWin hW).1
    (Nat.pow_le_pow_right (by decide) hWin.2)
  have htwo : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
  have hFB : compNatFB nIO ≤ 2 ^ 193 := by
    have hc1 : (8 : ℕ) < 2 ^ 192 := by norm_num
    exact (Nat.add_le_add (Nat.le_of_lt hn192) (Nat.le_of_lt hc1)).trans_eq htwo
  have hHB : compNatHB nIO ≤ 2 ^ 193 := by
    have hc2 : (756000016 : ℕ) < 2 ^ 192 := by norm_num
    exact (Nat.add_le_add (Nat.le_of_lt hn192) (Nat.le_of_lt hc2)).trans_eq htwo
  obtain ⟨_, hEL8, _⟩ := compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2 h9ell
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps)
    (extraTblOfTwoOps_w twoOps)
  have hSzNodes : Rk.size ≤ 50000000 ∧
      compNodes Rk.init + compNodes Rk.handle + compNodes Rk.finish ≤ 50000000 := by
    have h0 := haltedPureKindRedCd_size_and_nodes_le S ℓ Pt MP qep w nIO hWin b qStart qs
      (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hW
    dsimp only at h0
    rw [← haltedPureKindRedSat_eq_cd S ℓ MP qep w hWin b qStart qDR qInst] at h0
    exact h0
  exact compNatRC_pccaps_of_size_nodes hw4 hWin.2 h8ell E (compKindSampCode S ℓ Pt MP w (hwPos hWin))
    qcs.qc (hEL8.mono (by decide)) (atomicSampCodeR_L (by have := hWin.1; omega) (by decide) rfl)
    (queryLOn_of_queryL (by decide) qcs.qc_l) Rk
    (haltedPureKindRedSat_queriesIn_active S ℓ MP qep w hWin b qStart qDR qInst)
    (hSzNodes.1.trans (by decide)) (hSzNodes.2.trans (by decide)) hFB hHB xI xS xF tDI tSI tDS tSS tDF tSF

/-! ## §3. Unconditional `phaseOverhead` Bounds at Concrete Wrapper Time Parameters -/

theorem compNatRC_phaseOverhead_bounds {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (qep n xI xS xF : ℕ) :
    let nIO := sessionIOBound ℓ qep n
    let rc := compNatRC hw4 E EC R (compNatFB nIO) (compNatHB nIO) xI xS xF
      (compNatTDI w) compNatTSI (compNatTDS w nIO) (compNatTSS ℓ) (compNatTDF w) compNatTSF
    phaseOverhead rc.init + phaseOverhead rc.fin ≤ xI + xF + 592 ∧
    phaseOverhead rc.step ≤ xS + 2304 * ℓ + 247 * (nIO + 1) := by
  intro nIO rc
  have hn28 : 276824064 ≤ nIO := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n
    have : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
    change 2 ^ 28 + 2 ^ 23 ≤ nIO at h; omega
  have hi : phaseOverhead rc.init = (1 + (compNatTDI w + 5)) + (7 + (2 + 2 * compNatTSI)) + xI + 1 := rfl
  have hf : phaseOverhead rc.fin = (compNatTDF w + 5) + (3 + (2 + 2 * compNatTSF)) + xF + 1 := rfl
  have hs : phaseOverhead rc.step = (compNatTDS w nIO + 5) + (14 + (3 + 2 * compNatTSS ℓ)) + xS + 1 := rfl
  rw [hi, hf, hs]
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  refine ⟨by dsimp only [compNatTDI, compNatTSI, compNatTDF, compNatTSF]; omega, ?_⟩
  dsimp only [compNatTDS, compNatTSS, bhQueryTD]; rw [h26]; omega

/-! ## §4. Canonical `DesSerOKG` Wrappers & Flexible-`Δ` `finish` Lemma -/

private theorem addOracleSigma_encode_eq {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    [OracleRangeCodec W₁] [OracleRangeCodec W₂]
    (h₁ : ∀ q (r : W₁.Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : W₁.Domain, W₁.Range q') =
        BitCodec.encode q ++ @BitCodec.encode (W₁.Range q) (OracleRangeCodec.codec q) r)
    (h₂ : ∀ q (r : W₂.Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : W₂.Domain, W₂.Range q') =
        BitCodec.encode q ++ @BitCodec.encode (W₂.Range q) (OracleRangeCodec.codec q) r) :
    ∀ q (r : (W₁ + W₂).Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : (W₁ + W₂).Domain, (W₁ + W₂).Range q') =
        BitCodec.encode q ++ @BitCodec.encode ((W₁ + W₂).Range q) (OracleRangeCodec.codec q) r
  | .inl q, r => by
      change false :: BitCodec.encode (⟨q, r⟩ : Σ q' : W₁.Domain, W₁.Range q') =
        (false :: BitCodec.encode q) ++ @BitCodec.encode (W₁.Range q) (OracleRangeCodec.codec q) r
      rw [h₁ q r, List.cons_append]
  | .inr q, r => by
      change true :: BitCodec.encode (⟨q, r⟩ : Σ q' : W₂.Domain, W₂.Range q') =
        (true :: BitCodec.encode q) ++ @BitCodec.encode (W₂.Range q) (OracleRangeCodec.codec q) r
      rw [h₂ q r, List.cons_append]

private theorem singleOracleSigma_encode_eq {Q R : Type} [BitCodec Q] [BitCodec R] [Inhabited R]
    (q : (Q →ₒ R).Domain) (r : (Q →ₒ R).Range q) :
    BitCodec.encode (⟨q, r⟩ : Σ q' : (Q →ₒ R).Domain, (Q →ₒ R).Range q') =
      BitCodec.encode q ++
        @BitCodec.encode ((Q →ₒ R).Range q) (OracleRangeCodec.codec q) r := rfl

private theorem sessG_sigma_encode_eq (ℓ : ℕ) :
    ∀ (sq : (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Domain)
      (r : (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Range sq),
      BitCodec.encode (⟨sq, r⟩ : Σ q' : (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Domain,
          (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Range q') =
        BitCodec.encode sq ++
          @BitCodec.encode ((_root_.CryptoVerification.E2E.RAM.SessG ℓ).Range sq)
            (OracleRangeCodec.codec sq) r :=
  addOracleSigma_encode_eq
    (addOracleSigma_encode_eq
      (addOracleSigma_encode_eq
        (addOracleSigma_encode_eq singleOracleSigma_encode_eq singleOracleSigma_encode_eq)
        singleOracleSigma_encode_eq)
      singleOracleSigma_encode_eq)
    singleOracleSigma_encode_eq

private theorem bhG_sigma_encode_eq (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) (r : (BhG S ℓ).Range t) :
    BitCodec.encode (⟨t, r⟩ : Σ q : (BhG S ℓ).Domain, (BhG S ℓ).Range q) =
      BitCodec.encode t ++ @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t) r := by
  refine addOracleSigma_encode_eq (addOracleSigma_encode_eq (fun _ _ => rfl) singleOracleSigma_encode_eq)
    (fun ⟨i, sq⟩ r => ?_) t r
  change BitCodec.encode i ++ BitCodec.encode (⟨sq, r⟩ :
      Σ q' : (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Domain,
        (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Range q') =
    (BitCodec.encode i ++ BitCodec.encode sq) ++
      @BitCodec.encode ((_root_.CryptoVerification.E2E.RAM.SessG ℓ).Range sq)
        (OracleRangeCodec.codec sq) r
  rw [sessG_sigma_encode_eq ℓ sq r, List.append_assoc]

theorem encode_bhG_range_le_of_shortAnsAt {S : Setup} {ℓ : ℕ} {B : (BhG S ℓ).Domain → ℕ}
    (t : (BhG S ℓ).Domain) (r : (BhG S ℓ).Range t) (h : ShortAnsAt (BhG S ℓ) B t r) :
    (@BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t) r).length ≤ B t := by
  unfold ShortAnsAt at h; rw [bhG_sigma_encode_eq S ℓ t r, List.length_append] at h; omega

theorem desSerOKG_mono_gsupp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₁)
    (hImp : ∀ v ∈ gsupp I Ans (wireEval cm ρ), ∀ pr, Rel₁ pr (m v) → Rel₂ pr (m v)) :
    DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hbP, hfP, hbS, hexit⟩ := h
  refine ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hbP, hfP, hbS, fun tm htm v c' hpc hfd hv => ?_⟩
  obtain ⟨hp1, hp2, hp3, hrel⟩ := hexit tm htm v c' hpc hfd hv
  exact ⟨hp1, hp2, hp3, hImp v hv _ hrel⟩

theorem compHandle_dsStep_canon {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw0))
    (FB HB dst room Δ qFuel xMax lB tB tD tS : ℕ)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw0) (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {n : ℕ} (hn : n < qFuel) {snap : RAMSnapshot numRegs} {s : Rk.σ.denote}
    {t : (BhG S ℓ).Domain}
    (hAns : ∀ v ∈ gsupp (compKindIface S ℓ Pt MP w hw0) A (wireEval Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
          ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1) ∧
        BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1))
    (htS_bound : compNatTSS ℓ ≤ tS)
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : InvN w (@sEnc (atomicSig ℓ Pt) _) HB Δ qFuel Rk.σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG (compKindIface S ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) Rk.handle
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
      (KindStepRelCanon S ℓ MP w hw0 Rk t
        (InvN w (@sEnc (atomicSig ℓ Pt) _) HB Δ qFuel Rk.σ n)) := by
  have hResp : ∀ v ∈ gsupp (compKindIface S ℓ Pt MP w hw0) A (wireEval Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS := fun v hv => by
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt t v.1
      ((encode_bhG_range_le_of_shortAnsAt t _ (hAns v hv).1).trans (bhAnsBudgetTight_le_bound S ℓ t))
    have hqEq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hqEq] at ht1
    have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
    dsimp only [compNatTSS] at htS_bound; rw [h26] at htS_bound ht1; omega
  refine desSerOKG_mono_gsupp (compHandle_dsStep_strong (I := compKindIface S ℓ Pt MP w hw0)
    hw4 RAMMacros.none A FB HB dst room Δ qFuel xMax lB tB tD tS body hlB Rk.handle hn
    hResp hW hL hΔ hinv hin htD) fun v hv p ⟨⟨hEnc0, hNe, hDec0⟩, hInv'⟩ => ?_
  have hEnc : p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1) := hEnc0
  have hDec : (bhGame S ℓ).decR t p.1 = (e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1 := hDec0
  obtain ⟨hSh0, hWF⟩ := hAns v hv
  have hSh := encode_bhG_range_le_of_shortAnsAt t _ hSh0
  exact ⟨hNe, by dsimp only [id]; rw [bhG_sigma_encode_eq S ℓ t _, ← hEnc], hDec, by rw [hEnc]; exact hSh, hWF, hInv'⟩

theorem compFinish_dsFin_flex {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ_loop qFuel xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool)
    {s : σ.denote} {b : Bool} {n : ℕ} (hn : n ≤ qFuel) {snap : RAMSnapshot numRegs}
    (hFits : Fits w (HB + 2 * max ((qFuel + 1) * Δ_loop) (tD + tB) + tS))
    (hL : LayoutOK FB HB dst room)
    (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ_loop qFuel σ n snap s)
    (hin : InOK w HB ((nativeWire false).encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap ((nativeWire false).encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        (nativeWire false).decodeOut p.1 = o) := by
  let Δ_fin := max ((qFuel + 1) * Δ_loop) (tD + tB)
  have hinv' : InvN w (aEnc ℓ Pt) HB Δ_fin 0 σ 0 snap s := by
    obtain ⟨h1, h2, h3⟩ := hinv
    have hmul : (qFuel - n + 1) * Δ_loop ≤ (qFuel + 1) * Δ_loop := Nat.mul_le_mul_right _ (by omega)
    have hle : (qFuel + 1) * Δ_loop ≤ Δ_fin := le_max_left _ _
    exact ⟨h1, by change snap.data.regs regHp ≤ HB + (qFuel - n + 1) * Δ_loop at h2; omega, h3⟩
  exact compFinish_dsFin hw M A FB HB dst room Δ_fin 0 xMax lB tB tD tS body hlB cm
    (nativeWire false) (nativeWire false) rfl rfl (le_refl 0) ⟨hw, hFits⟩ hL (le_max_right _ _) htD htS
    hinv' hin

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
