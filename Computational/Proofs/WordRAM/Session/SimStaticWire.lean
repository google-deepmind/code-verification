/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SimStaticCaps  -- proof-setup: allow-public-import Fig8BaseQCCaps / SessStaticOK / compileDynOuterSessRed appear in the exported wiring theorems
public import Computational.Proofs.WordRAM.Session.DynSimCaps  -- proof-setup: allow-public-import dynSimFig8 / dynSimDeliverForge appear in the exported wiring theorems
import Computational.Proofs.WordRAM.Session.SimQCCaps
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in the exported wiring theorems

/-!
# `simFig8` / `simDeliverForge` static caps of `dynSessionRAMRedsTight` (`#22`)

**Not trusted.** Instantiates `SimStaticCaps.compileDynOuterSessRed_split_static` at the two
outer-session simulator fields. The `RedOps sessSmallHmacOpB` and lifted `sessSpqrOpWK ≤ 160000`
premises are discharged here from `DynSimCaps`. The query-code caps (`Fig8BaseQCCaps`) and the lifted
node / literal-width sums remain explicit premises.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G PtPrfG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (extractPtPrfBaseIface fig8SmIface fig8SmIfaceDF)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.ReSamp (compOps_reSampC)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynSimDeliverForge dynSimFig8)
open Computational.Proofs.WordRAM.Session.DynSimCaps (dynSimDeliverForge_lifted_opWK
  dynSimDeliverForge_redOps_sessSmallHmac dynSimFig8_lifted_opWK dynSimFig8_redOps_sessSmallHmac)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8Compile (liftSessBaseRed sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets (Fig8BaseQCCaps)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfSessQueryCodeAll_opCap
  f8SessQueryCodeAll_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK)
open Computational.Proofs.WordRAM.Session.SimQCCaps (qcSimDF_caps qcSimF8_caps)
open Computational.Proofs.WordRAM.Session.SimStaticCaps (compileDynOuterSessRed_split_static)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)

namespace Computational.Proofs.WordRAM.Session.SimStaticWire

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- **`simFig8` static cap** of `dynSessionRAMRedsTight`. -/
theorem dynSessionRAMRedsTight_simFig8_static
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat))
    (hSums :
      let RL := liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)
      (compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024) ∧
        (compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776)) :
    SessStaticOK
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).simFig8 := by
  have hf := dynSimFig8_lifted_opWK (Pt := Pt) C K Dh encPt encT decT lam hℓ
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0) qep q
  exact compileDynOuterSessRed_split_static (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (fig8SmIface ℓ Pt) _ _
    (dynSimFig8_redOps_sessSmallHmac C K Dh encPt encT decT lam qep q)
    ⟨(compOps_reSampC _ _ _).1 hf.1, (compOps_reSampC _ _ _).1 hf.2.1,
      (compOps_reSampC _ _ _).1 hf.2.2⟩
    hSums.1 hSums.2 hQC

/-- **`simDeliverForge` static cap** of `dynSessionRAMRedsTight`. -/
theorem dynSessionRAMRedsTight_simDeliverForge_static
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat))
    (hSums :
      let RL := liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)
        (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)
      (compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024) ∧
        (compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776)) :
    SessStaticOK
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).simDeliverForge := by
  have hf := dynSimDeliverForge_lifted_opWK (Pt := Pt) C K Dh encPt encT decT lam hℓ
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0) qep q
  exact compileDynOuterSessRed_split_static (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt) _ _
    (dynSimDeliverForge_redOps_sessSmallHmac C K Dh encPt encT decT lam qep q)
    ⟨(compOps_reSampC _ _ _).1 hf.1, (compOps_reSampC _ _ _).1 hf.2.1,
      (compOps_reSampC _ _ _).1 hf.2.2⟩
    hSums.1 hSums.2 hQC

end Computational.Proofs.WordRAM.Session.SimStaticWire
