/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight / dynSpkCompiledRedsTight / dynOuterCoinCompiledTight appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy  -- proof-setup: allow-public-import Red1RelocCap / Red2RelocCap / Red1CoinCap / Red2CoinCap / SessRelocBudget appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy / sessRelocBudget_tight33 appear in exported theorem types
import Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseEpoch0
import Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseFS
import Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseSim
import Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseSpk

/-!
# Site-Aware `2 ^ 33` (`1 GiB`) Base Reduction Caps (`TightAdviceSitesBase`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Specifications/` or `Theorems/`).

Umbrella entry point covering all **17 / 34** base Session reductions at
`sessRelocBudget_tight33` (`D_sess = 2 ^ 33 = 1 GiB`) under `relocTightPolicy`:
SPK (`4 / 4`), FS (`9 / 9`), and Simulators & Epoch0 (`4 / 4`).
-/

public section

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (extractPtPrfBaseIface)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesBase

open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompiledReds)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynOuterCoinCompiledTight
  dynSessionRAMRedsTight dynSpkCompiledRedsTight)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1CoinCap Red1RelocCap
  Red2CoinCap Red2RelocCap)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (relocTightPolicy
  sessRelocBudget_tight33)

/-! ## §1. SPK Base Reductions (`4 / 4`) -/

section SpkBase

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "B33" => sessRelocBudget_tight33

theorem spk_spkLeakRed_reloc33 (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1RelocCap relocTightPolicy (B33).tierM1_B (B33).tierM1_I
      (dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spkLeakRed :=
  TightAdviceSitesBaseSpk.spk_spkLeakRed_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

theorem spk_spkLeakRedU_reloc33 (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1RelocCap relocTightPolicy (B33).tierXS_B (B33).tierXS_I
      (dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spkLeakRedU :=
  TightAdviceSitesBaseSpk.spk_spkLeakRedU_reloc33 hWin hℓ hPt C K Dh encPt encT decT lam hw0

end SpkBase

section SpkBaseHop2

variable {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (hw0 : 0 < w) (hj : j < spkSwapHybridCount)

include hWin hW hℓ hPt hj

local notation "spkReds" => dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
local notation "B33" => sessRelocBudget_tight33

theorem spk_hop2PrfRedK_reloc33 :
    Red1RelocCap relocTightPolicy (B33).tierM2_B (B33).tierM2_I ((spkReds).hop2PrfRedK j) :=
  TightAdviceSitesBaseSpk.spk_hop2PrfRedK_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj

theorem spk_hop2PrgRedK_reloc33 :
    Red1RelocCap relocTightPolicy (B33).tierM2_B (B33).tierM2_I ((spkReds).hop2PrgRedK j) :=
  TightAdviceSitesBaseSpk.spk_hop2PrgRedK_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj

theorem spk_hop2PrgRedK_coinCap_exact :
    Red1CoinCap (B33).tierM2_B 19982000000 ((spkReds).hop2PrgRedK j) :=
  TightAdviceSitesBaseSpk.spk_hop2PrgRedK_coinCap_exact hWin hW hℓ hPt C K Dh encPt encT decT lam
    hw0 hj

end SpkBaseHop2

/-! ## §2. FS Base Reductions (`9 / 9`) -/

section FsBase

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)

include hWin hℓ hW hPt

local notation "fsReds" => dynFsCompiledReds ℓ Pt C encT w hw0 n q
local notation "B33" => sessRelocBudget_tight33

theorem fs_pubRed_reloc33 :
    Red1RelocCap relocTightPolicy (B33).tierXS_B (B33).tierXS_I (fsReds).pubRed :=
  TightAdviceSitesBaseFS.fs_pubRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt

theorem fs_prgRedZero_coin33 (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2CoinCap (B33).tierS_B (B33).coin2_S_I ((fsReds).prgRedZero m) :=
  TightAdviceSitesBaseFS.fs_prgRedZero_coin33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

theorem fs_prgRedZero_reloc33 (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2RelocCap relocTightPolicy (B33).tierS_B (B33).tierS_I ((fsReds).prgRedZero m) :=
  TightAdviceSitesBaseFS.fs_prgRedZero_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

theorem fs_multiRed_reloc33 (la : Bool) :
    Red2RelocCap relocTightPolicy (B33).tierS_B (B33).tierS_I ((fsReds).multiRed la) :=
  TightAdviceSitesBaseFS.fs_multiRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt la

theorem fs_slotSaltRed_reloc33 (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red1RelocCap relocTightPolicy (B33).tierXS_B (B33).tierXS_I ((fsReds).slotSaltRed m) :=
  TightAdviceSitesBaseFS.fs_slotSaltRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

theorem fs_lSaltRed_reloc33 :
    Red1RelocCap relocTightPolicy (B33).tierXS_B (B33).tierXS_I (fsReds).lSaltRed :=
  TightAdviceSitesBaseFS.fs_lSaltRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt

theorem fs_slotWireRed_reloc33 (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red1RelocCap relocTightPolicy (B33).tierXS_B (B33).tierXS_I ((fsReds).slotWireRed m) :=
  TightAdviceSitesBaseFS.fs_slotWireRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

theorem fs_lWireRed_reloc33 :
    Red1RelocCap relocTightPolicy (B33).tierXS_B (B33).tierXS_I (fsReds).lWireRed :=
  TightAdviceSitesBaseFS.fs_lWireRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt

theorem fs_prgRedAuth_coin33 (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2CoinCap (B33).tierS_B (B33).coin2_S_I ((fsReds).prgRedAuth m) :=
  TightAdviceSitesBaseFS.fs_prgRedAuth_coin33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

theorem fs_prgRedAuth_reloc33 (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2RelocCap relocTightPolicy (B33).tierS_B (B33).tierS_I ((fsReds).prgRedAuth m) :=
  TightAdviceSitesBaseFS.fs_prgRedAuth_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

theorem fs_multiRedAuth_reloc33 (la : Bool) :
    Red2RelocCap relocTightPolicy (B33).tierS_B (B33).tierS_I ((fsReds).multiRedAuth la) :=
  TightAdviceSitesBaseFS.fs_multiRedAuth_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt la

end FsBase

/-! ## §3. Simulators & Epoch0 Base Reductions (`4 / 4`) -/

section SimBase

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (hw0 : 0 < w)
  (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
  (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt))
  (xSFig8 : ℕ)

include hWin hℓ hW hPt

local notation "sessReds" =>
  dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    hop2PrgParams hop2PrfParams xSFig8

theorem simFig8_reloc33 :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (sessReds).simFig8 :=
  TightAdviceSitesBaseSim.simFig8_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
    hop2PrgParams hop2PrfParams xSFig8

theorem simDeliverForge_reloc33 :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (sessReds).simDeliverForge :=
  TightAdviceSitesBaseSim.simDeliverForge_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
    hop2PrgParams hop2PrfParams xSFig8

end SimBase

section Epoch0Base

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (hw0 : 0 < w)

include hWin hW hℓ hPt

local notation "ocReds" =>
  dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
local notation "B33" => sessRelocBudget_tight33

theorem epoch0Red_raw_cap : Red1StaticCap 360000000 610000 (ocReds).epoch0Red :=
  TightAdviceSitesBaseEpoch0.epoch0Red_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

theorem epoch0Red_coin33 : Red1CoinCap (B33).tierM1_B (B33).coin1_M1_I (ocReds).epoch0Red :=
  TightAdviceSitesBaseEpoch0.epoch0Red_coin33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

theorem epoch0Red_reloc33 :
    Red1RelocCap relocTightPolicy (B33).tierM1_B (B33).tierM1_I (ocReds).epoch0Red :=
  TightAdviceSitesBaseEpoch0.epoch0Red_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

theorem uniformStartRed_raw_cap : Red1StaticCap 315000000 505000 (ocReds).uniformStartRed :=
  TightAdviceSitesBaseEpoch0.uniformStartRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

theorem uniformStartRed_coin33 : Red1CoinCap (B33).tierM1_B (B33).coin1_M1_I (ocReds).uniformStartRed :=
  TightAdviceSitesBaseEpoch0.uniformStartRed_coin33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

theorem uniformStartRed_reloc33 :
    Red1RelocCap relocTightPolicy (B33).tierM1_B (B33).tierM1_I (ocReds).uniformStartRed :=
  TightAdviceSitesBaseEpoch0.uniformStartRed_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

end Epoch0Base

/-! ## §4. Unified 17 / 34 Base Bundles on `dynSessionRAMRedsTight` -/

section BaseBundles

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (hw0 : 0 < w)

include hWin hW hℓ hPt

/-- **Unified 17 / 34 base bundle at `sessRelocBudget_tight33`** matching all 17 base fields of
`SessRedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33`. -/
theorem dynSessionBase17_tight33 :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    let B := sessRelocBudget_tight33
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.spk.spkLeakRed ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.spk.spkLeakRedU ∧
    (∀ j < spkSwapHybridCount, Red1RelocCap relocTightPolicy B.tierM2_B B.tierM2_I (D.spk.hop2PrgRedK j)) ∧
    (∀ j < spkSwapHybridCount, Red1RelocCap relocTightPolicy B.tierM2_B B.tierM2_I (D.spk.hop2PrfRedK j)) ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.fs.pubRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red2CoinCap B.tierS_B B.coin2_S_I (D.fs.prgRedZero m)) ∧
    (∀ la : Bool, Red2RelocCap relocTightPolicy B.tierS_B B.tierS_I (D.fs.multiRed la)) ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I (D.fs.slotSaltRed m)) ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.fs.lSaltRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I (D.fs.slotWireRed m)) ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.fs.lWireRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red2CoinCap B.tierS_B B.coin2_S_I (D.fs.prgRedAuth m)) ∧
    (∀ la : Bool, Red2RelocCap relocTightPolicy B.tierS_B B.tierS_I (D.fs.multiRedAuth la)) ∧
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.simFig8 ∧
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.simDeliverForge ∧
    Red1CoinCap B.tierM1_B B.coin1_M1_I D.epoch0Red ∧
    Red1CoinCap B.tierM1_B B.coin1_M1_I D.uniformStartRed :=
  ⟨spk_spkLeakRed_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
   spk_spkLeakRedU_reloc33 hWin hℓ hPt C K Dh encPt encT decT lam hw0,
   fun _ hj => spk_hop2PrgRedK_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj,
   fun _ hj => spk_hop2PrfRedK_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj,
   fs_pubRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => fs_prgRedZero_coin33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fun la => fs_multiRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt la,
   fun m hm => fs_slotSaltRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fs_lSaltRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => fs_slotWireRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fs_lWireRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => fs_prgRedAuth_coin33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fun la => fs_multiRedAuth_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt la,
   simFig8_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 _ _ _,
   simDeliverForge_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 _ _ _,
   epoch0Red_coin33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
   uniformStartRed_coin33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0⟩

/-- **All-`RelocTight` 17 / 34 base bundle at `sessRelocBudget_tight33`**. -/
theorem dynSessionBase17_allReloc33 :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    let B := sessRelocBudget_tight33
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.spk.spkLeakRed ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.spk.spkLeakRedU ∧
    (∀ j < spkSwapHybridCount, Red1RelocCap relocTightPolicy B.tierM2_B B.tierM2_I (D.spk.hop2PrgRedK j)) ∧
    (∀ j < spkSwapHybridCount, Red1RelocCap relocTightPolicy B.tierM2_B B.tierM2_I (D.spk.hop2PrfRedK j)) ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.fs.pubRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      Red2RelocCap relocTightPolicy B.tierS_B B.tierS_I (D.fs.prgRedZero m)) ∧
    (∀ la : Bool, Red2RelocCap relocTightPolicy B.tierS_B B.tierS_I (D.fs.multiRed la)) ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I (D.fs.slotSaltRed m)) ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.fs.lSaltRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I (D.fs.slotWireRed m)) ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.fs.lWireRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      Red2RelocCap relocTightPolicy B.tierS_B B.tierS_I (D.fs.prgRedAuth m)) ∧
    (∀ la : Bool, Red2RelocCap relocTightPolicy B.tierS_B B.tierS_I (D.fs.multiRedAuth la)) ∧
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.simFig8 ∧
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.simDeliverForge ∧
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.epoch0Red ∧
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.uniformStartRed :=
  ⟨spk_spkLeakRed_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
   spk_spkLeakRedU_reloc33 hWin hℓ hPt C K Dh encPt encT decT lam hw0,
   fun _ hj => spk_hop2PrgRedK_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj,
   fun _ hj => spk_hop2PrfRedK_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj,
   fs_pubRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => fs_prgRedZero_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fun la => fs_multiRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt la,
   fun m hm => fs_slotSaltRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fs_lSaltRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => fs_slotWireRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fs_lWireRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => fs_prgRedAuth_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fun la => fs_multiRedAuth_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt la,
   simFig8_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 _ _ _,
   simDeliverForge_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 _ _ _,
   epoch0Red_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
   uniformStartRed_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0⟩

end BaseBundles

end Computational.Proofs.WordRAM.Session.TightAdviceSitesBase
