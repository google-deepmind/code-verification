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

* **SPK (`4 / 4`, `TightAdviceSitesBaseSpk`):**
  - `spkLeakRed` (`M1`): `b ≤ 331M`, `l ≤ 762k`, `L_min = 116` (`qSites ≤ 6,568`, `hSites ≤ 6,571`)
    → `relocBits ≤ 710,432,749 ≤ 1,620,000,000`.
  - `spkLeakRedU` (`XS`): `b ≤ 100M`, `l ≤ 140k`, exact `qSites ≤ 1`, `hSites ≤ 4`
    → `relocBits ≤ 162,274,083 ≤ 170,000,000`.
  - `hop2PrfRedK j` (`M2`): `b ≤ 832M`, `l ≤ 1,915k`, `L_min = 116` (`qSites ≤ 16,508`,
    `hSites ≤ 16,511`) → `relocBits ≤ 1,785,210,449 ≤ 2,600,000,000`.
  - `hop2PrgRedK j` (`M2`): `b ≤ 832M`, `l ≤ 1,915k`, `L_min = 114` (`qSites ≤ 16,798`,
    `hSites ≤ 16,801`) → `relocBits ≤ 1,787,048,469 ≤ 2,600,000,000` (and exact legacy
    `10000`-slope `Red1CoinCap tierM2_B 19982000000` in `spk_hop2PrgRedK_coinCap_exact`).
* **FS (`9 / 9`, `TightAdviceSitesBaseFS`):**
  - `pubRed` (`XS`, `L_min = 141`): `qSites ≤ 992`, `hSites ≤ 995` → `relocBits ≤ 168,554,541 ≤ 170M`.
  - `slotSaltRed m` (`XS`, `L_min = 171`): `qSites ≤ 818`, `hSites ≤ 821` → `relocBits ≤ 167,448,329 ≤ 170M`.
  - `lSaltRed` (`XS`, `L_min = 148`): `qSites ≤ 945`, `hSites ≤ 948` → `relocBits ≤ 168,256,645 ≤ 170M`.
  - `slotWireRed m` (`XS`, `L_min = 171`): `qSites ≤ 818`, `hSites ≤ 821` → `relocBits ≤ 167,448,329 ≤ 170M`.
  - `lWireRed` (`XS`, `L_min = 188`): `qSites ≤ 744`, `hSites ≤ 747` → `relocBits ≤ 166,975,217 ≤ 170M`.
  - `multiRed la`, `multiRedAuth la` (`S`, exact AST `qSites ≤ 68`, `hSites ≤ 74`):
    `relocBits ≤ 313,584,474 ≤ 320M`.
  - `prgRedZero m`, `prgRedAuth m` (`S`): `Red2CoinCap` `≤ 3,180M ≤ 3,200M` + bonus
    `Red2RelocCap` (`qSites ≤ 68`, `hSites ≤ 74`) `≤ 313,584,474 ≤ 320M`.
* **Simulators & Epoch0 (`4 / 4`, `TightAdviceSitesBaseSim` + `TightAdviceSitesBaseEpoch0`):**
  - `simFig8` (`M1`, exact AST `qSites ≤ 1,200`, `hSites ≤ 1,203`):
    `relocBits ≤ 1,598,933,345 ≤ 1,620,000,000`.
  - `simDeliverForge` (`M1`, exact AST `qSites ≤ 1,400`, `hSites ≤ 1,403`):
    `relocBits ≤ 1,600,200,945 ≤ 1,620,000,000`.
  - `epoch0Red` (`M1`): `b ≤ 360M`, `l ≤ 610k` → `Red1CoinCap` `≤ 6,460M ≤ 8,500M` + bonus
    `Red1RelocCap` (`L_min = 114`, `qSites ≤ 5,350`, `hSites ≤ 5,353`) `≤ 664,386,045 ≤ 1,620M`.
  - `uniformStartRed` (`M1`): `b ≤ 315M`, `l ≤ 505k` → `Red1CoinCap` `≤ 5,365M ≤ 8,500M` + bonus
    `Red1RelocCap` (`L_min = 114`, `qSites ≤ 4,429`, `hSites ≤ 4,432`) `≤ 567,033,747 ≤ 1,620M`.
-/

public section

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesBase

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (extractPtPrfBaseIface)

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

/-- **SPK 1/4 (`spkLeakRed`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`
(`b ≤ 331M`, `l ≤ 762k`, `qSites ≤ 6,568`, `hSites ≤ 6,571`, `relocBits ≤ 710.43M ≤ 1,620M`). -/
theorem spk_spkLeakRed_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spkLeakRed :=
  TightAdviceSitesBaseSpk.spk_spkLeakRed_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

/-- **SPK 2/4 (`spkLeakRedU`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`b ≤ 100M`, `l ≤ 140k`, exact `qSites ≤ 1`, `hSites ≤ 4`, `relocBits ≤ 162.27M ≤ 170M`). -/
theorem spk_spkLeakRedU_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spkLeakRedU :=
  TightAdviceSitesBaseSpk.spk_spkLeakRedU_reloc33 hWin hℓ hPt C K Dh encPt encT decT lam hw0

/-- **SPK 3/4 (`hop2PrfRedK j`):** `Red1RelocCap relocTightPolicy tierM2_B tierM2_I`
(`b ≤ 832M`, `l ≤ 1,915k`, `qSites ≤ 16,508`, `hSites ≤ 16,511`, `relocBits ≤ 1,785.21M ≤ 2,600M`). -/
theorem spk_hop2PrfRedK_reloc33 {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM2_B sessRelocBudget_tight33.tierM2_I
      ((dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).hop2PrfRedK j) :=
  TightAdviceSitesBaseSpk.spk_hop2PrfRedK_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj

/-- **SPK 4/4 (`hop2PrgRedK j`, reloc):** `Red1RelocCap relocTightPolicy tierM2_B tierM2_I`
(`b ≤ 832M`, `l ≤ 1,915k`, `qSites ≤ 16,798`, `hSites ≤ 16,801`, `relocBits ≤ 1,787.05M ≤ 2,600M`). -/
theorem spk_hop2PrgRedK_reloc33 {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM2_B sessRelocBudget_tight33.tierM2_I
      ((dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).hop2PrgRedK j) :=
  TightAdviceSitesBaseSpk.spk_hop2PrgRedK_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj

/-- **SPK 4/4 (`hop2PrgRedK j`, exact legacy `10000`-slope coin bound):**
`Red1CoinCap tierM2_B 19982000000` (exceeds `mkTight33.coin1_M2_I = 8.5B` under legacy `10000`-slope;
site-aware `RelocTight` fits comfortably at `1,787.05M ≤ 2,600M = tierM2_I`). -/
theorem spk_hop2PrgRedK_coinCap_exact {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    Red1CoinCap sessRelocBudget_tight33.tierM2_B 19982000000
      ((dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).hop2PrgRedK j) :=
  TightAdviceSitesBaseSpk.spk_hop2PrgRedK_coinCap_exact hWin hW hℓ hPt C K Dh encPt encT decT lam
    hw0 hj

/-! ## §2. FS Base Reductions (`9 / 9`) -/

/-- **FS 1/9 (`pubRed`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`qSites ≤ 992`, `hSites ≤ 995`, `relocBits ≤ 168.55M ≤ 170M`). -/
theorem fs_pubRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).pubRed :=
  TightAdviceSitesBaseFS.fs_pubRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt

/-- **FS 2/9 (`prgRedZero m`):** `Red2CoinCap tierS_B coin2_S_I` (`≤ 3,180M ≤ 3,200M`). -/
theorem fs_prgRedZero_coin33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2CoinCap sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.coin2_S_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedZero m) :=
  TightAdviceSitesBaseFS.fs_prgRedZero_coin33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

/-- **FS 2/9 bonus (`prgRedZero m`):** `Red2RelocCap relocTightPolicy tierS_B tierS_I`
(`qSites ≤ 68`, `hSites ≤ 74`, `relocBits ≤ 313.59M ≤ 320M`). -/
theorem fs_prgRedZero_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2RelocCap relocTightPolicy sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.tierS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedZero m) :=
  TightAdviceSitesBaseFS.fs_prgRedZero_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

/-- **FS 3/9 (`multiRed la`):** `Red2RelocCap relocTightPolicy tierS_B tierS_I`
(`qSites ≤ 68`, `hSites ≤ 74`, `relocBits ≤ 313.59M ≤ 320M`). -/
theorem fs_multiRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (la : Bool) :
    Red2RelocCap relocTightPolicy sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.tierS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).multiRed la) :=
  TightAdviceSitesBaseFS.fs_multiRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt la

/-- **FS 4/9 (`slotSaltRed m`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`qSites ≤ 818`, `hSites ≤ 821`, `relocBits ≤ 167.45M ≤ 170M`). -/
theorem fs_slotSaltRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).slotSaltRed m) :=
  TightAdviceSitesBaseFS.fs_slotSaltRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

/-- **FS 5/9 (`lSaltRed`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`qSites ≤ 945`, `hSites ≤ 948`, `relocBits ≤ 168.26M ≤ 170M`). -/
theorem fs_lSaltRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).lSaltRed :=
  TightAdviceSitesBaseFS.fs_lSaltRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt

/-- **FS 6/9 (`slotWireRed m`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`qSites ≤ 818`, `hSites ≤ 821`, `relocBits ≤ 167.45M ≤ 170M`). -/
theorem fs_slotWireRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).slotWireRed m) :=
  TightAdviceSitesBaseFS.fs_slotWireRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

/-- **FS 7/9 (`lWireRed`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`qSites ≤ 744`, `hSites ≤ 747`, `relocBits ≤ 166.98M ≤ 170M`). -/
theorem fs_lWireRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).lWireRed :=
  TightAdviceSitesBaseFS.fs_lWireRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt

/-- **FS 8/9 (`prgRedAuth m`):** `Red2CoinCap tierS_B coin2_S_I` (`≤ 3,180M ≤ 3,200M`). -/
theorem fs_prgRedAuth_coin33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2CoinCap sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.coin2_S_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedAuth m) :=
  TightAdviceSitesBaseFS.fs_prgRedAuth_coin33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

/-- **FS 8/9 bonus (`prgRedAuth m`):** `Red2RelocCap relocTightPolicy tierS_B tierS_I`
(`qSites ≤ 68`, `hSites ≤ 74`, `relocBits ≤ 313.59M ≤ 320M`). -/
theorem fs_prgRedAuth_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2RelocCap relocTightPolicy sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.tierS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedAuth m) :=
  TightAdviceSitesBaseFS.fs_prgRedAuth_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm

/-- **FS 9/9 (`multiRedAuth la`):** `Red2RelocCap relocTightPolicy tierS_B tierS_I`
(`qSites ≤ 68`, `hSites ≤ 74`, `relocBits ≤ 313.59M ≤ 320M`). -/
theorem fs_multiRedAuth_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (la : Bool) :
    Red2RelocCap relocTightPolicy sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.tierS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).multiRedAuth la) :=
  TightAdviceSitesBaseFS.fs_multiRedAuth_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt la

/-! ## §3. Simulators & Epoch0 Base Reductions (`4 / 4`) -/

/-- **Simulator 1/2 (`simFig8`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`
(`b ≤ 900M`, `l ≤ 1,560k`, `qSites ≤ 1,200`, `hSites ≤ 1,203`, `relocBits ≤ 1,598.94M ≤ 1,620M`). -/
theorem simFig8_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).simFig8 :=
  TightAdviceSitesBaseSim.simFig8_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
    hop2PrgParams hop2PrfParams xSFig8

/-- **Simulator 2/2 (`simDeliverForge`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`
(`b ≤ 900M`, `l ≤ 1,560k`, `qSites ≤ 1,400`, `hSites ≤ 1,403`, `relocBits ≤ 1,600.21M ≤ 1,620M`). -/
theorem simDeliverForge_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).simDeliverForge :=
  TightAdviceSitesBaseSim.simDeliverForge_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
    hop2PrgParams hop2PrfParams xSFig8

/-- **Epoch0 1/2 raw cap (`epoch0Red`):** `Red1StaticCap 360000000 610000`. -/
theorem epoch0Red_raw_cap {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1StaticCap 360000000 610000
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red :=
  TightAdviceSitesBaseEpoch0.epoch0Red_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

/-- **Epoch0 1/2 (`epoch0Red`):** `Red1CoinCap tierM1_B coin1_M1_I` (`≤ 6,460M ≤ 8,500M`). -/
theorem epoch0Red_coin33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1CoinCap sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.coin1_M1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red :=
  TightAdviceSitesBaseEpoch0.epoch0Red_coin33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

/-- **Epoch0 1/2 bonus (`epoch0Red`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`
(`qSites ≤ 5,350`, `hSites ≤ 5,353`, `relocBits ≤ 664.39M ≤ 1,620M`). -/
theorem epoch0Red_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red :=
  TightAdviceSitesBaseEpoch0.epoch0Red_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

/-- **Epoch0 2/2 raw cap (`uniformStartRed`):** `Red1StaticCap 315000000 505000`. -/
theorem uniformStartRed_raw_cap {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1StaticCap 315000000 505000
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).uniformStartRed :=
  TightAdviceSitesBaseEpoch0.uniformStartRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

/-- **Epoch0 2/2 (`uniformStartRed`):** `Red1CoinCap tierM1_B coin1_M1_I` (`≤ 5,365M ≤ 8,500M`). -/
theorem uniformStartRed_coin33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1CoinCap sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.coin1_M1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).uniformStartRed :=
  TightAdviceSitesBaseEpoch0.uniformStartRed_coin33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

/-- **Epoch0 2/2 bonus (`uniformStartRed`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`
(`qSites ≤ 4,429`, `hSites ≤ 4,432`, `relocBits ≤ 567.04M ≤ 1,620M`). -/
theorem uniformStartRed_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).uniformStartRed :=
  TightAdviceSitesBaseEpoch0.uniformStartRed_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

/-! ## §4. Unified 17 / 34 Base Bundles on `dynSessionRAMRedsTight` -/

/-- **Unified 17 / 34 base bundle at `sessRelocBudget_tight33`** matching all 17 base fields of
`SessRedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33` (with `hop2PrgRedK` under
site-aware `Red1RelocCap relocTightPolicy tierM2_B tierM2_I`; see `spk_hop2PrgRedK_coinCap_exact`
for the legacy `10000`-slope `Red1CoinCap` number). -/
theorem dynSessionBase17_tight33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    let B := sessRelocBudget_tight33
    -- SPK (4):
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.spk.spkLeakRed ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.spk.spkLeakRedU ∧
    (∀ j < spkSwapHybridCount, Red1RelocCap relocTightPolicy B.tierM2_B B.tierM2_I (D.spk.hop2PrgRedK j)) ∧
    (∀ j < spkSwapHybridCount, Red1RelocCap relocTightPolicy B.tierM2_B B.tierM2_I (D.spk.hop2PrfRedK j)) ∧
    -- FS (9):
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
    -- Simulators & Epoch0 (4):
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

/-- **All-`RelocTight` 17 / 34 base bundle at `sessRelocBudget_tight33`:** proves site-aware
`Red1RelocCap` / `Red2RelocCap relocTightPolicy` for **every single one** of the 17 base
reductions (including the 5 coin-target reductions `hop2PrgRedK`, `prgRedZero`, `prgRedAuth`,
`epoch0Red`, and `uniformStartRed`). -/
theorem dynSessionBase17_allReloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    let B := sessRelocBudget_tight33
    -- SPK (4):
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.spk.spkLeakRed ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I D.spk.spkLeakRedU ∧
    (∀ j < spkSwapHybridCount, Red1RelocCap relocTightPolicy B.tierM2_B B.tierM2_I (D.spk.hop2PrgRedK j)) ∧
    (∀ j < spkSwapHybridCount, Red1RelocCap relocTightPolicy B.tierM2_B B.tierM2_I (D.spk.hop2PrfRedK j)) ∧
    -- FS (9):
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
    -- Simulators & Epoch0 (4):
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

end Computational.Proofs.WordRAM.Session.TightAdviceSitesBase
