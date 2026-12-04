/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSpkCompiledRedsTight appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap appears in exported theorem types
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUQueryCaps
import Computational.Proofs.WordRAM.Session.SpkLeakUSessStaticOK
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceQC

/-!
# Tight Static Advice Cap for `spkLeakRedU` (`TightAdviceS1`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Proves the `SessChainBudget.tight36` **`XS`** static `(ramProgramBits, length)` cap (`100M` bits,
`140k` instrs) for `spkLeakRedU` (`spkLeakRedU_tight36`). The sharper S1 caps for `epoch0Red`,
`uniformStartRed`, `spkLeakRed`, `hop2PrgRedK`, and `hop2PrfRedK` are proved in
`TightAdviceSpk` and `TightAdviceSitesBaseEpoch0`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (PtPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (atomicSessionOps extractPtPrfBaseIface)

namespace Computational.Proofs.WordRAM.Session.TightAdviceS1

open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp compOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC asmExtRC asmExtWC
  concreteCompMapCfmCode concreteCompMapCfmCode_R concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSpkCompiledRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureExtCode_extR)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (nativeRC_pcCaps)
open Computational.Proofs.WordRAM.Session.SpkCompile (compilePureRestAdv)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC preReSampAtomicSampCode
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.SpkLeakUQueryCaps (spkPureRestQueryCode_queryW)
open Computational.Proofs.WordRAM.Session.SpkLeakUSessStaticOK (flatPtCodecCode_small
  flatPt_desLen_bool flatPt_desLen_PtT flatPt_desLen_unit flatPt_serLen_bool flatPt_serLen_bv256
  preReSampAtomicSampCode_sessRest_L preReSampAtomicSampCode_sessRest_W)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (liftRestRed_spkLeakU_eq spkLeakUCap
  spkLeakUPreReSampProg spkLeakRedUParams spkPhaseSlack spkPureRestQueryCode)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (ExtCodeCLBy ExtOpLen
  asmExtCodeC_extCodeCLBy compLen_le_tightCompLen compileRedB_tight_cap sessOpLenTight
  sessOpWTight sessPureExtCode_extOpLen sessPureExtCode_extWOp_tight tightCompLen tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (spkPureRestQueryCode_queryLBy)

/-- **`XS` tight static cap** (`100M` bits, `140k` instrs) for `spkLeakRedU`. -/
theorem spkLeakRedU_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1StaticCap 100000000 140000
      (dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spkLeakRedU := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcapW : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  have h512 : 512 ≤ 2 ^ 192 + 2 ^ 37 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 + 2 ^ 37 := by omega
  have hℓN : 8 * ℓ ≤ 2 ^ 192 + 2 ^ 37 := by omega
  have hcapU : spkLeakUCap ≤ 2 ^ 192 + 2 ^ 37 := by unfold spkLeakUCap; norm_num
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode
      (J := Computational.Proofs.ReductionDsl.OpQuerySess.sessIface ℓ Pt (PtPrfG Pt)
        C K Dh encPt encT decT lam
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      rfl w hw0)
    (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap)
    concreteCompMapCfmCode
  have hEL : ExtOpLen sessOpLenTight E :=
    sessPureExtCode_extOpLen C K Dh encPt encT decT lam hw64
  have hEW : ExtWOp (2 ^ 192 + 2 ^ 37) (sessOpWTight ℓ) E :=
    sessPureExtCode_extWOp_tight C K Dh encPt encT decT lam hw64 (by norm_num) hwN
  have hER : ExtR 7 E :=
    sessPureExtCode_extR ℓ Pt C K Dh encPt encT decT lam w hw64
  have hECW : ExtWC (2 ^ 192 + 2 ^ 37) EC :=
    asmExtWC _ _ _ (by norm_num) (preReSampAtomicSampCode_sessRest_W hw0 (by norm_num) hcapW h512)
      (spkPureRestQueryCode_queryW hw0 hwN h512 hPtN hℓN hcapU)
      (concreteCompMapCfmCode_W (by norm_num))
  have hECL : ExtCodeCLBy 75 (fun _ => 120) EC :=
    asmExtCodeC_extCodeCLBy _ _
      (preReSampAtomicSampCode_sessRest_L hw0 (by omega) le_rfl)
      (spkPureRestQueryCode_queryLBy hw0)
  have hERC : ExtRC 7 EC :=
    asmExtRC _ _ _ (by decide) ⟨fun _ => by change 1 + 2 ≤ 7; decide⟩
      ⟨fun _ => by change 1 + 2 ≤ 7; decide⟩ (concreteCompMapCfmCode_R le_rfl)
  have hRw := liftRestRed_spkLeakU_eq ℓ Pt C K Dh encPt encT decT lam
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
  let Rp := spkLeakUPreReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
  have hLI : compLen E EC Rp.init ≤ 200 :=
    (compLen_le_tightCompLen hEL hECL Rp.init).trans (by
      dsimp only [Rp, spkLeakUPreReSampProg, tightCompLen, tightExprLen]; omega)
  have hLS : compLen E EC Rp.handle ≤ 200 :=
    (compLen_le_tightCompLen hEL hECL Rp.handle).trans (by
      dsimp only [Rp, spkLeakUPreReSampProg, tightCompLen, tightExprLen]; omega)
  have hLF : compLen E EC Rp.finish ≤ 200 :=
    (compLen_le_tightCompLen hEL hECL Rp.finish).trans (by
      dsimp only [Rp, spkLeakUPreReSampProg, tightCompLen, tightExprLen]; omega)
  have hW0 : compOpW (sessOpWTight ℓ) Rp.init + compOpW (sessOpWTight ℓ) Rp.handle +
      compOpW (sessOpWTight ℓ) Rp.finish = 0 := rfl
  have hLit0 : compLitW Rp.init + compLitW Rp.handle + compLitW Rp.finish = 0 := rfl
  have nI : compNodes Rp.init = 7 := rfl
  have nS : compNodes Rp.handle = 7 := rfl
  have nF : compNodes Rp.finish = 2 := rfl
  have dU := flatPt_desLen_unit (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have dQ := flatPt_desLen_PtT (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have dB := flatPt_desLen_bool (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have sR := flatPt_serLen_bv256 (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have sB := flatPt_serLen_bool (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  dsimp only [dynSpkCompiledRedsTight]
  unfold compilePureRestAdv
  refine compileRedB_tight_cap (N := 2 ^ 192 + 2 ^ 37) (cP := 1600) (Lbody := 600) (Wtot := 0)
    (opW := sessOpWTight ℓ) E EC _ _ (by norm_num) (by norm_num) hwN hEW hECW ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num)
  · exact nativeRC_pcCaps (cP := 1600) (by norm_num) E EC _ _
      (flatPtCodecCode_small hw0 hwN h512 hPtN hℓN) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dU, sR]; norm_num) (by rw [dQ, sR]; norm_num) (by rw [dB, sB]; norm_num)
      (by rw [hRw, dU, sR]; dsimp only [Rp] at hLI; omega)
      (by rw [hRw, dQ, sR]; dsimp only [Rp] at hLS; omega)
      (by rw [hRw, dB, sB]; dsimp only [Rp] at hLF; omega)
  · rw [hRw]
    have qI := compReq_le_nodes E EC (by decide) hER hERC Rp.init
    have qS := compReq_le_nodes E EC (by decide) hER hERC Rp.handle
    have qF := compReq_le_nodes E EC (by decide) hER hERC Rp.finish
    dsimp only [nativeRC, spkLeakRedUParams, SpkExtCode.initPCN, SpkExtCode.handlePCN,
      SpkExtCode.finishPCN, Rp] at qI qS qF nI nS nF ⊢
    omega
  · rw [hRw]; dsimp only [Rp] at hLI hLS hLF; omega
  · rw [hRw]; dsimp only [Rp] at hW0 hLit0; omega

end Computational.Proofs.WordRAM.Session.TightAdviceS1
