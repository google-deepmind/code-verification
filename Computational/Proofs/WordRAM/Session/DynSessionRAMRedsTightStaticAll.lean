/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic  -- proof-setup: allow-public-import DFFig8Static / dynSessionRAMRedsTight appear in the exported structure and theorem
public import Computational.Proofs.WordRAM.Session.SimStaticSums  -- proof-setup: allow-public-import SessStaticOK (generic) appears in the exported structure
import Computational.Proofs.WordRAM.Session.SpkHop2PrfSessStaticOK
import Computational.Proofs.WordRAM.Session.SpkLeakSessStaticOK
import Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK
import Computational.Proofs.WordRAM.Session.SpkLeakUSessStaticOK
import Computational.Proofs.WordRAM.Session.CoinUniformStartSessStaticOK
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic

/-!
# `_static` assembly for `dynSessionRAMRedsTight` (#22)

**Not trusted.** Collects the static program-size caps (`SessStaticOK` / `SessStaticOK2`) of all
`34 / 34` fields of `dynSessionRAMRedsTight` proved in separate modules:

* Outer-DF (7) + `fig8` (10): `DynSessionRAMRedsTightStatic.dynSessionRAMRedsTight_dfFig8Static`;
* `simFig8`, `simDeliverForge` (2): `SimStaticSums.*_static_closed`;
* `spk.spkLeakRed`, `spk.hop2PrgRedK`, `spk.hop2PrfRedK` (3; hop-2 for `j < spkSwapHybridCount`):
  `SpkLeakSessStaticOK.spkLeak_sessStaticOK`, `SpkHop2PrgSessStaticOK.hop2PrgK_sessStaticOK`,
  `SpkHop2PrfSessStaticOK.hop2PrfK_sessStaticOK` (default tight hop-2 params);
* `spk.spkLeakRedU` (1): `SpkLeakUSessStaticOK.spkLeakRedU_sessStaticOK`;
* `fs` (9): `DynFsCompiledRedsStatic.dynFsCompiledReds_static`;
* `epoch0Red` (1): `SpkEpoch0SessStaticOK.dynEpoch0Red_sessStaticOK`;
* `uniformStartRed` (1): `CoinUniformStartSessStaticOK.dynUniformStartRed_sessStaticOK`.

All `34 / 34` fields are fully closed in `dynSessionRAMRedsTight_static`.

Both `SessStaticOK` definitions (`DynSessionRAMRedsTightStatic` and `SessStaticOKGeneric`) have the
same body; `sessStaticOK_toGeneric` converts.
-/

public section

set_option autoImplicit false

open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoGames.CKA (DHFun)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG SessionRAMReds fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec OracleRAMTransducer RAMWidthOK RAMWordWindow)
open ReductionDsl (extractPtPrfBaseIface)

namespace Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStaticAll

open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic (DFFig8Static SessStaticOK2
  dynSessionRAMRedsTight_dfFig8Static)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK)
open Computational.Proofs.WordRAM.Session.SimStaticSums
  (dynSessionRAMRedsTight_simDeliverForge_static_closed dynSessionRAMRedsTight_simFig8_static_closed)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticOK (hop2PrgK_sessStaticOK)
open Computational.Proofs.WordRAM.Session.SpkHop2PrfSessStaticOK (hop2PrfK_sessStaticOK)
open Computational.Proofs.WordRAM.Session.SpkLeakSessStaticOK (spkLeak_sessStaticOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK (dynEpoch0Red_sessStaticOK)
open Computational.Proofs.WordRAM.Session.SpkLeakUSessStaticOK (spkLeakRedU_sessStaticOK)
open Computational.Proofs.WordRAM.Session.CoinUniformStartSessStaticOK (dynUniformStartRed_sessStaticOK)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)


variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- **Outer-DF + `fig8` + `sim` static caps (19 / 34 fields)** of a `SessionRAMReds`. -/
structure DFFig8SimStatic (qep q : ℕ) (R : SessionRAMReds) : Prop where
  dfFig8 : DFFig8Static qep q R
  simFig8 : SessStaticOK R.simFig8
  simDeliverForge : SessStaticOK R.simDeliverForge

/-- **19 / 34 static caps of `dynSessionRAMRedsTight`, fully closed**, for every `hw0`,
`hop2PrgParams`, `hop2PrfParams` and `xSFig8`. -/
theorem dynSessionRAMRedsTight_dfFig8SimStatic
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
    DFFig8SimStatic qep q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8) :=
  { dfFig8 := dynSessionRAMRedsTight_dfFig8Static hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8
    simFig8 := dynSessionRAMRedsTight_simFig8_static_closed hWin hℓ hW hPt C K Dh encPt encT decT
      lam hw0 hop2PrgParams hop2PrfParams xSFig8
    simDeliverForge := dynSessionRAMRedsTight_simDeliverForge_static_closed hWin hℓ hW hPt C K Dh
      encPt encT decT lam hw0 hop2PrgParams hop2PrfParams xSFig8 }

/-- **`spk` static caps** except `spkLeakRedU` (`spkLeakRed`; `hop2PrgRedK`, `hop2PrfRedK` for
`j < spkSwapHybridCount`). -/
structure SpkStatic (R : SessionRAMReds) : Prop where
  spkLeakRed : SessStaticOK R.spk.spkLeakRed
  hop2PrgRedK : ∀ j < spkSwapHybridCount, SessStaticOK (R.spk.hop2PrgRedK j)
  hop2PrfRedK : ∀ j < spkSwapHybridCount, SessStaticOK (R.spk.hop2PrfRedK j)

/-- **`spk` static caps (except `spkLeakRedU`) of `dynSessionRAMRedsTight`** at the default tight
hop-2 params. -/
theorem dynSessionRAMRedsTight_spkStatic
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (xSFig8 : ℕ) :
    SpkStatic
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        (xSFig8 := xSFig8)) :=
  { spkLeakRed := spkLeak_sessStaticOK hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
    hop2PrgRedK := fun _ hj =>
      hop2PrgK_sessStaticOK hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj
    hop2PrfRedK := fun _ hj =>
      hop2PrfK_sessStaticOK hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj }

/-- **`epoch0Red` static cap of `dynSessionRAMRedsTight`.** -/
theorem dynSessionRAMRedsTight_epoch0Red_static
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
    SessStaticOK
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).epoch0Red :=
  dynEpoch0Red_sessStaticOK hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

/-- **`fs` static caps (9 fields)** at the admissible slot range `m < 2 * (fsQ q + maxForwardJumps + 2)`
(2-stage fields via `SessStaticOK2`). -/
structure FsStatic (q : ℕ) (R : SessionRAMReds) : Prop where
  pubRed : DynSessionRAMRedsTightStatic.SessStaticOK R.fs.pubRed
  prgRedZero : ∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK2 (R.fs.prgRedZero m)
  multiRed : ∀ la : Bool, SessStaticOK2 (R.fs.multiRed la)
  slotSaltRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    DynSessionRAMRedsTightStatic.SessStaticOK (R.fs.slotSaltRed m)
  lSaltRed : DynSessionRAMRedsTightStatic.SessStaticOK R.fs.lSaltRed
  slotWireRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    DynSessionRAMRedsTightStatic.SessStaticOK (R.fs.slotWireRed m)
  lWireRed : DynSessionRAMRedsTightStatic.SessStaticOK R.fs.lWireRed
  prgRedAuth : ∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK2 (R.fs.prgRedAuth m)
  multiRedAuth : ∀ la : Bool, SessStaticOK2 (R.fs.multiRedAuth la)

/-- **`fs` static caps (9 / 34 fields) of `dynSessionRAMRedsTight`, fully closed**, for every
`hw0`, `hop2PrgParams`, `hop2PrfParams` and `xSFig8`. -/
theorem dynSessionRAMRedsTight_fsStatic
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
    FsStatic q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8) :=
  let h := dynFsCompiledReds_static (ℓ := ℓ) (Pt := Pt) C encT w hw0 n qep q hWin hℓ hW hPt
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- **All 34 static caps** of a `SessionRAMReds` (`#22` `_static`). -/
structure SessRAMRedsStatic (qep q : ℕ) (R : SessionRAMReds) : Prop where
  dfFig8Sim : DFFig8SimStatic qep q R
  spk : SpkStatic R
  spkLeakRedU : SessStaticOK R.spk.spkLeakRedU
  fs : FsStatic q R
  epoch0Red : SessStaticOK R.epoch0Red
  uniformStartRed : SessStaticOK R.uniformStartRed

/-- **`_static` for `dynSessionRAMRedsTight`** (default tight hop-2 params), modulo the `fs` caps. -/
theorem dynSessionRAMRedsTight_static_of
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (xSFig8 : ℕ)
    (hFs : FsStatic q (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      (xSFig8 := xSFig8))) :
    SessRAMRedsStatic qep q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        (xSFig8 := xSFig8)) :=
  { dfFig8Sim := dynSessionRAMRedsTight_dfFig8SimStatic hWin hℓ hW hPt C K Dh encPt encT decT lam
      hw0 _ _ xSFig8
    spk := dynSessionRAMRedsTight_spkStatic hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 xSFig8
    spkLeakRedU := spkLeakRedU_sessStaticOK hWin hℓ hPt C K Dh encPt encT decT lam hw0
    fs := hFs
    epoch0Red := dynSessionRAMRedsTight_epoch0Red_static hWin hℓ hW hPt C K Dh encPt encT decT lam
      hw0 _ _ xSFig8
    uniformStartRed :=
      dynUniformStartRed_sessStaticOK hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 }

/-- **All `34 / 34` `_static` caps of `dynSessionRAMRedsTight`, fully closed** (default tight hop-2
params). -/
theorem dynSessionRAMRedsTight_static
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (xSFig8 : ℕ) :
    SessRAMRedsStatic qep q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        (xSFig8 := xSFig8)) :=
  dynSessionRAMRedsTight_static_of hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 xSFig8
    (dynSessionRAMRedsTight_fsStatic hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 _ _ xSFig8)

end Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStaticAll
