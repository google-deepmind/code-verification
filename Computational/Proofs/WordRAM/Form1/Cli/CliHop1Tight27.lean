/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
-- proof-setup: allow-public-import (numRegs in raw transducer bound signatures)
public import Computational.Proofs.WordRAM.Compile.Interface
-- proof-setup: allow-public-import (cliHop1PhaseResidual_of_ramWidthOK in raw bound signatures)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
-- proof-setup: allow-public-import (cliHop1Transducer in raw bound signatures)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
-- proof-setup: allow-public-import (cliHop1QueryCodecSpecTotal in raw bound signatures)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.KindFuel

/-!
# Sharp Raw Hop-1 CLI Adapter Phase Length & `descBits` Bounds (`CliHop1Tight27`)

**Not trusted.** Proofs-only (`Computational/Proofs/` only, `std3` axioms only).
Exports `cliHop1Transducer_raw_len_and_descBits_le` (`L_R ≤ 91,721`, `descBits ≤ 9,388,312 < 2 ^ 24`)
and its convenience projections for `FU-FLAT-LINK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1Tight27

open scoped BigOperators
open _root_.MainSecurity (RAMInstr RAMProgram RAMWordWindow RAMWidthOK natFieldBits
  ramInstrBits ramProgramBits ramTime)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E.Abstract (cliAdapterStepCostMin sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG)
open _root_.ReductionDsl (Comp CostedReduction Iface Ops Sig Ty atomicPureOps)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW fmax wideBits wideSum
  wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp compOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_two_pow)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW SampCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (ramProgramBits16_le)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (cliHop1PhaseResidual_of_ramWidthOK
  cliHop1PhaseResidual_of_ramWidthOK_rc_caps27)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseResidual NoSamples
  adapterCompileIfaceR adapterSampCodeR cliAdapterHop1PureSat
  cliAdapterHop1PureSat_queriesIn_active cliHop1Transducer e2eBhAdapterCodecSat hop1ActiveTag
  hop1EMF hop1KFuel0 hop1KFuel1 qStart_and_width_bounds)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc (cliAdapterHop1Prog_tight_bounds
  cliAdapterHop1PureSat_tight_eq cliHop1QueryCodeTotal_queryW_27 compLen_hop1_le
  compileComp_genW_op_noSamples hop1EMF_extWOp_27 hop1OpLen hop1OpW hop1TagLen tightCompLen)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)

section RawBounds27

private theorem ramProgramBits16_le_27 {p : RAMProgram numRegs} (hlen : p.length ≤ 2 ^ 27) :
    ramProgramBits p ≤ 70 + 102 * p.length + wideSum (2 ^ 27) p := by
  have h := ramProgramBits16_le (by norm_num : 15 ≤ (2 : ℕ) ^ 27) hlen
  rw [show natFieldBits (2 ^ 27) = 58 by simpa using natFieldBits_two_pow 27] at h
  omega

private theorem compilePhase_len_and_bits16_le_27 {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {w : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hw : w ≤ 2 ^ 27) (hEW : ExtWOp (2 ^ 27) opW E) (hQW : QueryW (2 ^ 27) qc)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (hNs : NoSamples cm)
    {cP cL Wpc : ℕ}
    (hLenP : pc.pre.length + pc.suf.length ≤ cP)
    (hWideP : wideSum (2 ^ 27) pc.pre + wideSum (2 ^ 27) pc.suf ≤ Wpc)
    (hOffs : ∀ k ∈ pc.offs, k ≤ 2 ^ 27)
    (hd : pc.dst + compReq E (concreteExtCodeC sc qc) cm ≤ 2 ^ 27)
    (hcL : compLen E (concreteExtCodeC sc qc) cm ≤ cL)
    (hl : cP + cL + 1 ≤ 2 ^ 27) :
    (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 ∧
    ramProgramBits (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤
      70 + 102 * (cP + cL + 1) + Wpc + compLitW cm + compOpW opW cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW_op_noSamples E sc qc (by norm_num : 15 ≤ (2 : ℕ) ^ 27)
    hw hEW hQW cm hNs pc.offs pc.dst pc.pre.length hOffs hd (by omega)
  have hlen : (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 := by
    rw [compilePhase_length, h1]; omega
  have hh : wideBits (2 ^ 27) (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := by simpa [numRegs] using pc.ptr.isLt
    have hq : pc.len.val < 16 := by simpa [numRegs] using pc.len.isLt
    dsimp only [wideBits, fmax]
    exact ite_eq_left_iff.2 fun h => absurd (max_le (le_trans (Nat.le_of_lt hp) (by norm_num))
      (le_trans (Nat.le_of_lt hq) (by norm_num))) h
  have hwide : wideSum (2 ^ 27) (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤
      Wpc + compLitW cm + compOpW opW cm := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh,
      show wideSum (2 ^ 27) ([] : List (RAMInstr numRegs)) = 0 from rfl]
    omega
  have hprog := ramProgramBits16_le_27 (hlen.trans hl)
  have hmul : 102 * (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤
      102 * (cP + cL + 1) := Nat.mul_le_mul_left 102 hlen
  exact ⟨hlen, by omega⟩

private theorem abstract_raw_len_and_descBits_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (rc : RedCode)
    (hCaps27 :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
        wideSum (2 ^ 27) rc.init.pre + wideSum (2 ^ 27) rc.init.suf ≤ 780 ∧
        (∀ k ∈ rc.init.offs, k ≤ 2 ^ 27) ∧
        rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 27) ∧
      (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
        wideSum (2 ^ 27) rc.step.pre + wideSum (2 ^ 27) rc.step.suf ≤ 390 ∧
        (∀ k ∈ rc.step.offs, k ≤ 2 ^ 27) ∧
        rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 27) ∧
      (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
        wideSum (2 ^ 27) rc.fin.pre + wideSum (2 ^ 27) rc.fin.suf ≤ 390 ∧
        (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 27) ∧
        rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 27))
    (hU : Computational.Proofs.WordRAM.Compile.CompileSimOn.RedQueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (hNsI : NoSamples P_sat.init) (hNsH : NoSamples P_sat.handle) (hNsF : NoSamples P_sat.finish)
    (hTlI : tightCompLen hop1OpLen hop1TagLen P_sat.init ≤ 300)
    (hTlH : tightCompLen hop1OpLen hop1TagLen P_sat.handle ≤ 76000)
    (hTlF : tightCompLen hop1OpLen hop1TagLen P_sat.finish ≤ 50)
    (hOpW : compOpW hop1OpW P_sat.init + compOpW hop1OpW P_sat.handle +
      compOpW hop1OpW P_sat.finish ≤ 26000)
    (hLitW : compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 5000) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    let R := withKindFuels (compileRedB 35 w E EC P_sat rc)
      [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    R.r = numRegs ∧
    R.initP.length ≤ 340 ∧
    R.handleP.length ≤ 91267 ∧
    R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 ∧
    R.descBits ≤ 9388312 ∧
    (R.initP.map ramInstrBits).sum + (R.handleP.map ramInstrBits).sum +
      (R.finishP.map ramInstrBits).sum ≤ 9388312 := by
  intro hw0 qcSpec E EC nIO R
  obtain ⟨⟨hILenP, hIWideP, hIOffs, hIDst⟩, ⟨hSLenP, hSWideP, hSOffs, hSDst⟩,
    ⟨hFLenP, hFWideP, hFOffs, hFDst⟩⟩ := hCaps27
  have hw27 : w ≤ 2 ^ 27 := hwWin.2.trans (by norm_num)
  have hEW := hop1EMF_extWOp_27 ℓ w hwWin.1 hwWin.2 hℓ
  have hQW := cliHop1QueryCodeTotal_queryW_27 S hwWin hℓ
  obtain ⟨pILen, pIBits⟩ := compilePhase_len_and_bits16_le_27 E (adapterSampCodeR S ℓ w hw0)
    qcSpec.qc hw27 hEW hQW rc.init P_sat.init hNsI hILenP hIWideP hIOffs hIDst
    ((compLen_hop1_le hwWin hℓ _ P_sat.init hNsI hU.init).trans hTlI) (by norm_num)
  obtain ⟨pHLen, pHBits⟩ := compilePhase_len_and_bits16_le_27 E (adapterSampCodeR S ℓ w hw0)
    qcSpec.qc hw27 hEW hQW rc.step P_sat.handle hNsH hSLenP hSWideP hSOffs hSDst
    ((compLen_hop1_le hwWin hℓ _ P_sat.handle hNsH hU.handle).trans hTlH) (by norm_num)
  obtain ⟨pFLen, pFBits⟩ := compilePhase_len_and_bits16_le_27 E (adapterSampCodeR S ℓ w hw0)
    qcSpec.qc hw27 hEW hQW rc.fin P_sat.finish hNsF hFLenP hFWideP hFOffs hFDst
    ((compLen_hop1_le hwWin hℓ _ P_sat.finish hNsF hU.finish).trans hTlF) (by norm_num)
  have hIL : R.initP.length ≤ 340 := pILen
  have hHL : R.handleP.length ≤ 91267 := pHLen
  have hFL : R.finishP.length ≤ 114 := pFLen
  have pIBits' : ramProgramBits (compilePhase w E EC rc.init P_sat.init) ≤
      70 + 102 * (39 + 300 + 1) + 780 + compLitW P_sat.init + compOpW hop1OpW P_sat.init := pIBits
  have pHBits' : ramProgramBits (compilePhase w E EC rc.step P_sat.handle) ≤
      70 + 102 * (15266 + 76000 + 1) + 390 + compLitW P_sat.handle + compOpW hop1OpW P_sat.handle :=
    pHBits
  have pFBits' : ramProgramBits (compilePhase w E EC rc.fin P_sat.finish) ≤
      70 + 102 * (63 + 50 + 1) + 390 + compLitW P_sat.finish + compOpW hop1OpW P_sat.finish := pFBits
  have hDescEq : R.descBits = ramProgramBits (compilePhase w E EC rc.init P_sat.init) +
      ramProgramBits (compilePhase w E EC rc.step P_sat.handle) +
      ramProgramBits (compilePhase w E EC rc.fin P_sat.finish) := rfl
  have hDescLe : R.descBits ≤ 9388312 := by rw [hDescEq]; omega
  have hInstrLe : (R.initP.map ramInstrBits).sum + (R.handleP.map ramInstrBits).sum +
      (R.finishP.map ramInstrBits).sum ≤ R.descBits := by
    unfold _root_.MainSecurity.OracleRAMTransducer.descBits ramProgramBits
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
      (Nat.le_add_left _ _)
  exact ⟨rfl, hIL, hHL, hFL, by omega, hDescLe, hInstrLe.trans hDescLe⟩

private theorem cliHop1Transducer_raw_of_rc_caps27 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    (H : CliHop1PhaseResidual S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ))
    (hCaps27 :
      let rc := H.w0.rc
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
      (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
        wideSum (2 ^ 27) rc.init.pre + wideSum (2 ^ 27) rc.init.suf ≤ 780 ∧
        (∀ k ∈ rc.init.offs, k ≤ 2 ^ 27) ∧
        rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 27) ∧
      (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
        wideSum (2 ^ 27) rc.step.pre + wideSum (2 ^ 27) rc.step.suf ≤ 390 ∧
        (∀ k ∈ rc.step.offs, k ≤ 2 ^ 27) ∧
        rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 27) ∧
      (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
        wideSum (2 ^ 27) rc.fin.pre + wideSum (2 ^ 27) rc.fin.suf ≤ 390 ∧
        (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 27) ∧
        rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 27)) :
    let R := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    R.r = numRegs ∧
    R.initP.length ≤ 340 ∧
    R.handleP.length ≤ 91267 ∧
    R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 ∧
    R.descBits ≤ 9388312 ∧
    (R.initP.map ramInstrBits).sum + (R.handleP.map ramInstrBits).sum +
      (R.finishP.map ramInstrBits).sum ≤ 9388312 := by
  obtain ⟨_, hq192, _, _⟩ := qStart_and_width_bounds hwWin hℓ hW
  obtain ⟨⟨nsI, nsH, nsF⟩, ⟨tlI, tlH, tlF⟩, ⟨owI, owH, owF⟩, ⟨lwI, lwH, lwF⟩, _⟩ :=
    cliAdapterHop1PureSat_tight_eq S ℓ b qStart w (hwPos hwWin)
  obtain ⟨pLenI, pLenH, pLenF, pOpW, pLitW⟩ := cliAdapterHop1Prog_tight_bounds hS ℓ b hq192
  have hU := cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)
  have hOpW : compOpW hop1OpW (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).init +
      compOpW hop1OpW (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).handle +
      compOpW hop1OpW (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).finish ≤ 26000 := by
    rw [owI, owH, owF]; exact pOpW
  have hLitW : compLitW (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).init +
      compLitW (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).handle +
      compLitW (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).finish ≤ 5000 := by
    rw [lwI, lwH, lwF]; exact pLitW
  exact abstract_raw_len_and_descBits_le S ℓ qep b qStart w n hwWin hℓ
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) H.w0.rc hCaps27 hU
    nsI nsH nsF (le_of_eq_of_le tlI pLenI) (le_of_eq_of_le tlH pLenH) (le_of_eq_of_le tlF pLenF)
    hOpW hLitW

private theorem compLen_triple_le_24 (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hU : Computational.Proofs.WordRAM.Compile.CompileSimOn.RedQueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (hNsI : NoSamples P_sat.init) (hNsH : NoSamples P_sat.handle) (hNsF : NoSamples P_sat.finish)
    (hTlI : tightCompLen hop1OpLen hop1TagLen P_sat.init ≤ 300)
    (hTlH : tightCompLen hop1OpLen hop1TagLen P_sat.handle ≤ 76000)
    (hTlF : tightCompLen hop1OpLen hop1TagLen P_sat.finish ≤ 50) :
    compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.init ≤ 2 ^ 24 ∧
    compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.handle ≤ 2 ^ 24 ∧
    compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.finish ≤ 2 ^ 24 :=
  ⟨((compLen_hop1_le hwWin hℓ _ P_sat.init hNsI hU.init).trans hTlI).trans (by norm_num),
   ((compLen_hop1_le hwWin hℓ _ P_sat.handle hNsH hU.handle).trans hTlH).trans (by norm_num),
   ((compLen_hop1_le hwWin hℓ _ P_sat.finish hNsF hU.finish).trans hTlF).trans (by norm_num)⟩

/-- **Sharp Raw Hop-1 Transducer Length & `descBits` Bounds (`L_R ≤ 91,721`, `descBits ≤ 9,388,312 < 2 ^ 24`)**:
explicitly exported for `FU-FLAT-LINK` flat linking. -/
theorem cliHop1Transducer_raw_len_and_descBits_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    R.r = numRegs ∧
    R.initP.length ≤ 340 ∧
    R.handleP.length ≤ 91267 ∧
    R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 ∧
    R.descBits ≤ 9388312 ∧
    (R.initP.map ramInstrBits).sum + (R.handleP.map ramInstrBits).sum +
      (R.finishP.map ramInstrBits).sum ≤ 9388312 := by
  obtain ⟨_, hq192, _, _⟩ := qStart_and_width_bounds hwWin hℓ hW
  obtain ⟨⟨nsI, nsH, nsF⟩, ⟨tlI, tlH, tlF⟩, _, _, _⟩ :=
    cliAdapterHop1PureSat_tight_eq S ℓ b qStart w (hwPos hwWin)
  obtain ⟨pLenI, pLenH, pLenF, _, _⟩ := cliAdapterHop1Prog_tight_bounds hS ℓ b hq192
  obtain ⟨hlI24, hlH24, hlF24⟩ := compLen_triple_le_24 S ℓ w hwWin hℓ
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
    (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin))
    nsI nsH nsF (le_of_eq_of_le tlI pLenI) (le_of_eq_of_le tlH pLenH) (le_of_eq_of_le tlF pLenF)
  exact cliHop1Transducer_raw_of_rc_caps27 S ℓ qep b qStart qs w n hwWin hS hℓ hW
    (cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW)
    (cliHop1PhaseResidual_of_ramWidthOK_rc_caps27 S ℓ qep b qStart qs w n hwWin hS hℓ hW
      hlI24 hlH24 hlF24)

end RawBounds27

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1Tight27
