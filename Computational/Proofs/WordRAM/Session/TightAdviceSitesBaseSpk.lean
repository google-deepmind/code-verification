/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSpkCompiledRedsTight / dynSessionRAMRedsTight appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy  -- proof-setup: allow-public-import Red1RelocCap / Red1CoinCap / SessRelocBudget appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy / sessRelocBudget_tight33 appear in exported theorem types
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.TightAdviceBudget
import Computational.Proofs.WordRAM.Session.TightAdviceS1
import Computational.Proofs.WordRAM.Session.TightAdviceSitesCore
import Computational.Proofs.WordRAM.Session.TightAdviceSpk

/-!
# Site-Aware `2 ^ 33` (`1 GiB`) Caps for All 4 SPK Base Reductions (`TightAdviceSitesBaseSpk`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Specifications/` or `Theorems/`).

Proves site-aware `RelocTight` (`2 ^ 33 = 1 GiB`) caps for all 4 SPK fields of
`dynSpkCompiledRedsTight` (definitionally equal to `(dynSessionRAMRedsTight ...).spk`):
* **`spkLeakRed` (`M1`):** `b ≤ 331M`, `l ≤ 762k`, `L_min = 116` (`qSites ≤ 6,568`,
  `hSites ≤ 6,571`) → `relocBits ≤ 710,432,749 ≤ 1,620,000,000`.
* **`spkLeakRedU` (`XS`):** `b ≤ 100M`, `l ≤ 140k`, exact `qSites ≤ 1`, `hSites ≤ 4` →
  `relocBits ≤ 162,274,083 ≤ 170,000,000`.
* **`hop2PrfRedK j` (`M2`):** `b ≤ 832M`, `l ≤ 1,915k`, `L_min = 116` (`qSites ≤ 16,508`,
  `hSites ≤ 16,511`) → `relocBits ≤ 1,785,210,449 ≤ 2,600,000,000`.
* **`hop2PrgRedK j` (`M2`):** `b ≤ 832M`, `l ≤ 1,915k`, `L_min = 114` (`qSites ≤ 16,798`,
  `hSites ≤ 16,801`) → `relocBits ≤ 1,787,048,469 ≤ 2,600,000,000` (and exact legacy
  `10000`-slope `Red1CoinCap tierM2_B 19982000000` reported in `hop2PrgRedK_coinCap_exact`).
-/

public section

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseSpk

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (Comp CostedReduction GameCodec Iface Ops Sig Ty atomicSessionOps)

open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight dynSpkCompiledRedsTight)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (reSampEC)
open Computational.Proofs.WordRAM.Session.SpkCompile (compilePureRestAdv compileSessBaseAdv
  compileSessCoinBase)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC preReSampAtomicSampCode
  reSampEC_sessBase_eq reSampEC_sessCoinBase_eq)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (compileSessBaseAdv_hop2_eq
  compileSessCoinBase_hop2_eq)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (liftRestRed_spkLeakU_eq spkLeakRedUParams)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (mkSpkSessBaseParamsTight)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1CoinCap Red1RelocCap
  SessRelocBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (relocTightPolicy
  sessRelocBudget_tight33)
open Computational.Proofs.WordRAM.Session.TightAdviceS1 (spkLeakRedU_tight36)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesCore (CodecCodeNoQHM ExtNoQHM
  QueryCodeQHLe SampNoQHM codecCodeNoQHM_flatPtCodecCode codecCodeNoQHM_sessGameCodecCode
  compileRedB_sites_gen extNoQHM_hop2ExtCode extNoQHM_sessSpqrExtCode extNoQHM_spkSessPureExtCode
  noQHM_atomicSpqrStateSplitTbl noQHM_finishPCN noQHM_handlePCN noQHM_initPCN
  red1RelocCap_relocTight_of_static_and_lenRatio red1RelocCap_relocTight_of_static_and_sites
  sampNoQHM_atomicSampCodeR sampNoQHM_preReSampAtomicSampCode
  sessBasePtPrfQueryCodeTight_qhLe sessCoinBaseQueryCodeTight_qhLe spkPureRestQueryCode_qhLe)
open Computational.Proofs.WordRAM.Session.TightAdviceSpk (hop2PrfRedK_raw_cap hop2PrgRedK_raw_cap
  spkLeakRed_raw_cap)

/-! ## §1. Generic `nativeRC` Length-Ratio Helper -/

private theorem spk1_reloc33_of_nativeRC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {capB capI b l L_min : ℕ}
    (B w : ℕ) {E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O}
    (hE : ExtNoQHM E)
    {sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode I}
    (hsc : SampNoQHM sc)
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode I}
    (hqc : QueryCodeQHLe L_min qc)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    {cc : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode S}
    (hcc : CodecCodeNoQHM cc)
    (FB HB dst xI xS xF : ℕ)
    (hSt : Red1StaticCap b l
      (compileRedB B w E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)))
    (hLpos : 0 < L_min) (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * (l / L_min) + 1409 * (l / L_min + 3) + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      (compileRedB B w E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)) := by
  have hSites := compileRedB_sites_gen B w hE hsc hqc R
    (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)
    (noQHM_initPCN hcc _ _ _ _ _ _ _ _)
    (noQHM_handlePCN hcc _ _ _ _ _ _ _)
    (noQHM_finishPCN hcc _ _ _ _ _ _ _)
  exact red1RelocCap_relocTight_of_static_and_lenRatio hSt hLpos hSites.2.2 hSites.2.1 hbCap hFit

private theorem spk1_reloc33_of_nativeRC_sites {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {capB capI b l qS L_min : ℕ}
    (B w : ℕ) {E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O}
    (hE : ExtNoQHM E)
    {sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode I}
    (hsc : SampNoQHM sc)
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode I}
    (hqc : QueryCodeQHLe L_min qc)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    {cc : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode S}
    (hcc : CodecCodeNoQHM cc)
    (FB HB dst xI xS xF : ℕ)
    (hSt : Red1StaticCap b l
      (compileRedB B w E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)))
    (hQ : Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries R.init +
        Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries R.handle +
        Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries R.finish ≤ qS)
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * qS + 1409 * (qS + 3) + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      (compileRedB B w E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)) := by
  have hSites := compileRedB_sites_gen B w hE hsc hqc R
    (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)
    (noQHM_initPCN hcc _ _ _ _ _ _ _ _)
    (noQHM_handlePCN hcc _ _ _ _ _ _ _)
    (noQHM_finishPCN hcc _ _ _ _ _ _ _)
  exact red1RelocCap_relocTight_of_static_and_sites hSt (hSites.1.trans hQ)
    (hSites.2.1.trans (Nat.add_le_add_right (hSites.1.trans hQ) 3)) hbCap hFit

/-! ## §2. Exported `2 ^ 33` (`1 GiB`) Caps for All 4 SPK Base Reductions -/

/-- **SPK 1/4 (`spkLeakRed`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`
(`b ≤ 331M`, `l ≤ 762k`, `L_min = 116` → `qSites ≤ 6,568`, `hSites ≤ 6,571`,
`relocBits ≤ 710.43M ≤ 1,620M`, zero AST walk). -/
theorem spk_spkLeakRed_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spkLeakRed := by
  have hSt := spkLeakRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
  dsimp only [dynSpkCompiledRedsTight, compileSessBaseAdv, mkSpkSessBaseParamsTight] at hSt ⊢
  exact spk1_reloc33_of_nativeRC 35 w
    (extNoQHM_sessSpqrExtCode ℓ Pt C K Dh encPt encT decT lam w
      (noQHM_atomicSpqrStateSplitTbl ℓ Pt w))
    (sampNoQHM_preReSampAtomicSampCode rfl w hw0)
    (sessBasePtPrfQueryCodeTight_qhLe ℓ Pt C K Dh encPt encT decT lam w hw0)
    _ (codecCodeNoQHM_sessGameCodecCode ℓ Pt _ w hw0 _ _)
    _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)

/-- **SPK 2/4 (`spkLeakRedU`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`b ≤ 100M`, `l ≤ 140k`, exact `qSites ≤ 1`, `hSites ≤ 4`, `relocBits ≤ 162.27M ≤ 170M`). -/
theorem spk_spkLeakRedU_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spkLeakRedU := by
  have hSt := spkLeakRedU_tight36 (n := n) (qep := qep) (q := q) hWin hℓ hPt C K Dh encPt encT decT lam hw0
  dsimp only [dynSpkCompiledRedsTight, compilePureRestAdv, spkLeakRedUParams] at hSt ⊢
  rw [liftRestRed_spkLeakU_eq] at hSt ⊢
  exact spk1_reloc33_of_nativeRC_sites (qS := 1) 35 w
    (extNoQHM_spkSessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
    (sampNoQHM_preReSampAtomicSampCode rfl w hw0)
    (spkPureRestQueryCode_qhLe ℓ Pt C K Dh encPt encT decT lam w hw0 _)
    _ (codecCodeNoQHM_flatPtCodecCode ℓ Pt w hw0 _ _)
    _ _ _ _ _ _ hSt le_rfl (by decide) (by decide)

/-- **SPK 3/4 (`hop2PrfRedK j`):** `Red1RelocCap relocTightPolicy tierM2_B tierM2_I`
(`b ≤ 832M`, `l ≤ 1,915k`, `L_min = 116` → `qSites ≤ 16,508`, `hSites ≤ 16,511`,
`relocBits ≤ 1,785.21M ≤ 2,600M`, zero AST walk). -/
theorem spk_hop2PrfRedK_reloc33 {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM2_B sessRelocBudget_tight33.tierM2_I
      ((dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).hop2PrfRedK j) := by
  have hSt := hop2PrfRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj
  dsimp only [dynSpkCompiledRedsTight, dynHop2PtPrfParamsTight] at hSt ⊢
  rw [compileSessBaseAdv_hop2_eq hw0 _] at hSt ⊢
  rw [reSampEC_sessBase_eq w hw0 _] at hSt ⊢
  have hqc : QueryCodeQHLe 116
      (I := reSampI _ (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseReSampFn ℓ Pt
        (PtPrfG Pt) C K Dh encPt encT decT lam (_root_.ReductionDsl.extractPtPrfBaseIface ℓ Pt) w hw0))
      { gQ := (Computational.Proofs.WordRAM.Session.SpkSessOKLib.sessBasePtPrfQueryCodeTight ℓ Pt
          C K Dh encPt encT decT lam w hw0).gQ
        lQ := (Computational.Proofs.WordRAM.Session.SpkSessOKLib.sessBasePtPrfQueryCodeTight ℓ Pt
          C K Dh encPt encT decT lam w hw0).lQ
        rQ := (Computational.Proofs.WordRAM.Session.SpkSessOKLib.sessBasePtPrfQueryCodeTight ℓ Pt
          C K Dh encPt encT decT lam w hw0).rQ
        XQ := (Computational.Proofs.WordRAM.Session.SpkSessOKLib.sessBasePtPrfQueryCodeTight ℓ Pt
          C K Dh encPt encT decT lam w hw0).XQ } :=
    fun g offs dst o => sessBasePtPrfQueryCodeTight_qhLe ℓ Pt C K Dh encPt encT decT lam w hw0 g offs dst o
  exact spk1_reloc33_of_nativeRC 35 w
    (extNoQHM_hop2ExtCode ℓ Pt C K Dh encPt encT decT lam w)
    (sampNoQHM_atomicSampCodeR w hw0 rfl)
    hqc _ (codecCodeNoQHM_sessGameCodecCode ℓ Pt _ w hw0 _ _)
    _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)

/-- **SPK 4/4 (`hop2PrgRedK j`, reloc):** `Red1RelocCap relocTightPolicy tierM2_B tierM2_I`
(`b ≤ 832M`, `l ≤ 1,915k`, `L_min = 114` → `qSites ≤ 16,798`, `hSites ≤ 16,801`,
`relocBits ≤ 1,787.05M ≤ 2,600M`, zero AST walk). -/
theorem spk_hop2PrgRedK_reloc33 {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM2_B sessRelocBudget_tight33.tierM2_I
      ((dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).hop2PrgRedK j) := by
  have hSt := hop2PrgRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj
  dsimp only [dynSpkCompiledRedsTight, dynHop2CoinParamsTight] at hSt ⊢
  rw [compileSessCoinBase_hop2_eq hw0 _] at hSt ⊢
  rw [reSampEC_sessCoinBase_eq w hw0 _] at hSt ⊢
  have hqc : QueryCodeQHLe 114
      (I := reSampI _ (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseReSampFn ℓ Pt
        C K Dh encPt encT decT lam w hw0))
      { gQ := (Computational.Proofs.WordRAM.Session.SpkSessOKLib.sessCoinBaseQueryCodeTight ℓ Pt
          C K Dh encPt encT decT lam w hw0).gQ
        lQ := (Computational.Proofs.WordRAM.Session.SpkSessOKLib.sessCoinBaseQueryCodeTight ℓ Pt
          C K Dh encPt encT decT lam w hw0).lQ
        rQ := (Computational.Proofs.WordRAM.Session.SpkSessOKLib.sessCoinBaseQueryCodeTight ℓ Pt
          C K Dh encPt encT decT lam w hw0).rQ
        XQ := (Computational.Proofs.WordRAM.Session.SpkSessOKLib.sessCoinBaseQueryCodeTight ℓ Pt
          C K Dh encPt encT decT lam w hw0).XQ } :=
    fun g offs dst o => sessCoinBaseQueryCodeTight_qhLe ℓ Pt C K Dh encPt encT decT lam w hw0 g offs dst o
  exact spk1_reloc33_of_nativeRC 35 w
    (extNoQHM_hop2ExtCode ℓ Pt C K Dh encPt encT decT lam w)
    (sampNoQHM_atomicSampCodeR w hw0 rfl)
    hqc _ (codecCodeNoQHM_sessGameCodecCode ℓ Pt _ w hw0 _ _)
    _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)

/-- **SPK 4/4 (`hop2PrgRedK j`, exact legacy `10000`-slope coin bound):**
`b ≤ 832M ≤ tierM2_B`, `b + 10000 * l ≤ 19,982,000,000` (note: exceeds `mkTight33.coin1_M2_I = 8.5B`
under the legacy `10000`-slope `Red1CoinCap` because `l ≤ 1,915,000`; `spk_hop2PrgRedK_reloc33`
proves the site-aware `RelocTight` bound `1,787.05M ≤ 2,600M = tierM2_I`). -/
theorem spk_hop2PrgRedK_coinCap_exact {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    Red1CoinCap sessRelocBudget_tight33.tierM2_B 19982000000
      ((dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).hop2PrgRedK j) := by
  have hSt := hop2PrgRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj
  have h1 := hSt.1
  have h2 := hSt.2
  dsimp only [Red1CoinCap, sessRelocBudget_tight33, SessRelocBudget.mkTight33]
  exact ⟨by omega, by omega⟩

/-- Combined `2 ^ 33` (`1 GiB`) `RelocTight` bundle for all 4 SPK fields of
`dynSessionRAMRedsTight` (definitionally equal to `dynSpkCompiledRedsTight`). -/
theorem dynSpkReds_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    let B := sessRelocBudget_tight33
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.spk.spkLeakRed ∧
      Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.spk.spkLeakRedU ∧
      (∀ j < spkSwapHybridCount, Red1RelocCap relocTightPolicy B.tierM2_B B.tierM2_I (D.spk.hop2PrgRedK j)) ∧
      (∀ j < spkSwapHybridCount, Red1RelocCap relocTightPolicy B.tierM2_B B.tierM2_I (D.spk.hop2PrfRedK j)) :=
  ⟨spk_spkLeakRed_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
    spk_spkLeakRedU_reloc33 hWin hℓ hPt C K Dh encPt encT decT lam hw0,
    fun _ hj => spk_hop2PrgRedK_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj,
    fun _ hj => spk_hop2PrfRedK_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj⟩

end Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseSpk
