/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SessBaseTightRuntimeBounds, SessCoinTightRuntimeBounds, mkSpkSessBaseParamsTight, mkSpkSessCoinParamsTight, Hop2InlinePtEqTier1, and SpkOuterCoinSliceTier1 appear in the exported slice holes and constructor
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps

/-!
# Tight `Spk` & Outer-Coin Slice Assembly (`Session/SpkOuterCoinSliceTight`)

**Not trusted.** Re-points the `SC4` master slice constructor `mkSpkOuterCoinSliceTier1` so that
`v1SpkHaltedTier1.spkLeakRed` (`#27`), `v1SessionRedsHaltedClamped.epoch0Red` (`#25`), and
`v1SessionRedsHaltedClamped.uniformStartRed` (`#26`) are all compiled with the **tight** parameter
records `mkSpkSessBaseParamsTight` and `mkSpkSessCoinParamsTight` (fixed
`atomicSpqrStateSplitTbl`, zero `SpqrStateSplitInline` residual):

* `mkOuterCoinParamsTight` / `v1SessionRedsHaltedClamped_outerCoinSimHoles_of_tightRuntime` /
  `v1SessionRedsHaltedClamped_outerCoinAgree_of_tightRuntime`: tight outer-coin slice assembly from
  `SessCoinTightRuntimeBounds` on `epoch0Red` and `uniformStartRed`.
* `mkSpkRedParamsTight` / `v1SpkHaltedTier1_spkLeakRed_simHoles_of_tightRuntime` /
  `v1SpkHaltedTier1_spkLeakRed_agree_of_tightRuntime`: tight `spkLeakRed` assembly from
  `SessBaseTightRuntimeBounds` on `spkLeakRed`.
* `SpkOuterCoinRuntimeHoles` & `mkSpkOuterCoinSliceTier1`: asks for `SessBaseTightRuntimeBounds` on
  `spkLeakRed`, `SessCoinTightRuntimeBounds` on `epoch0Red` and `uniformStartRed`, and
  `Hop2InlinePtEqTier1` on `hop2PrgRedK` / `hop2PrfRedK`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes evalSpkLeakRed spkHopBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (SessG SessPrimArgs gameOf sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open Computational.Proofs.WordRAM.Session.ChainLink (SpkOuterCoinSliceTier1 v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.SpkCompile (OuterCoinCompileAgree OuterCoinRedParams
 OuterCoinSimHoles SessBaseAdvSimHoles SpkRedParams compileOuterCoin compileSpkReds
 extractPtPrfBaseWireBij extractPtPrfBase_fwdU)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (spkLeakRedUParams)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (compileSessBaseAdv_runAdv_of_wOpSamp
  v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit
  v1SessionRedsHaltedClamped_epoch0Red_size_and_costs
  v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit
  v1SessionRedsHaltedClamped_uniformStartRed_size_and_costs
  v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit v1SpkHaltedTier1_spkLeakRed_size_and_costs
  v1SpkHaltedTier1_spkLeakRed_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (Hop2InlinePtEqTier1
 v1SpkHaltedTier1_spkLeakRed_gameQueries_le)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds
  SessCoinTightRuntimeBounds mkSpkSessBaseParamsTight mkSpkSessCoinParamsTight
  sessBaseAdvSimHoles_tight_of_runtime sessCoinBaseSimHoles_tight_of_runtime spkFlatInputTy2048_bv256
  spkFlatInputTy2048_prod_bv256)

namespace Computational.Proofs.WordRAM.Session.SpkOuterCoinSliceTight

/-! ## §1. Tight `OuterCoinRedParams` & `OuterCoinSimHoles` / `OuterCoinCompileAgree` -/

/-- Concrete tight `OuterCoinRedParams` (`mkSpkSessCoinParamsTight` on both outer-coin reds of
`v1SessionRedsHaltedClamped`). -/
@[expose] def mkOuterCoinParamsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ) :
    OuterCoinRedParams ℓ Pt C K Dh encPt encT decT lam :=
  let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  { epoch0Red := mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R.epoch0Red
    uniformStartRed :=
      mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R.uniformStartRed }

/-- **`OuterCoinSimHoles` on `v1SessionRedsHaltedClamped`** at the tight parameter record from
`SessCoinTightRuntimeBounds` on `epoch0Red` and `uniformStartRed` (zero `SpqrStateSplitInline`). -/
theorem v1SessionRedsHaltedClamped_outerCoinSimHoles_of_tightRuntime {ℓ w n qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hEp0 : SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).epoch0Red)
    (hUnif : SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).uniformStartRed) :
    OuterCoinSimHoles (pos_of_ramWordWindow hWin) q
      ((sessionClassesAbs Pt ℓ w n q).sess)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)
      (mkOuterCoinParamsTight ℓ Pt C K idA idB Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n qep q) := by
  obtain ⟨hSzE, hcIE, hcSE, hcFE⟩ :=
    v1SessionRedsHaltedClamped_epoch0Red_size_and_costs hWin hW hℓ C K idA idB Dh encPt encT
      decT lam
  obtain ⟨hSzU, hcIU, hcSU, hcFU⟩ :=
    v1SessionRedsHaltedClamped_uniformStartRed_size_and_costs hWin hW hℓ C K idA idB Dh encPt
      encT decT lam
  exact
    { epoch0Red :=
        sessCoinBaseSimHoles_tight_of_runtime hLaw hPtFixed hWin hW hℓ id
          (spkFlatInputTy2048_prod_bv256 ℓ w n Pt hWin.2) _
          (v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit C K idA idB Dh encPt encT decT
            lam qep q)
          hSzE hcIE hcSE hcFE hEp0
      uniformStartRed :=
        sessCoinBaseSimHoles_tight_of_runtime hLaw hPtFixed hWin hW hℓ id
          (spkFlatInputTy2048_prod_bv256 ℓ w n Pt hWin.2) _
          (v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit C K idA idB Dh encPt encT
            decT lam qep q)
          hSzU hcIU hcSU (hcFU.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))) hUnif }

/-- **`SessBaseAdvSimHoles` for `(v1SpkHaltedTier1 …).spkLeakRed`** at the tight parameter record
from `SessBaseTightRuntimeBounds` (zero `SpqrStateSplitInline`). -/
theorem v1SpkHaltedTier1_spkLeakRed_simHoles_of_tightRuntime {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hRun : SessBaseTightRuntimeBounds n q hLaw hWin
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed) :
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    SessBaseAdvSimHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (SessG ℓ)) (0 : BitVec 256)
      (pos_of_ramWordWindow hWin) q ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n q R_spk.spkLeakRed)
      R_spk.spkLeakRed := by
  intro R_spk
  obtain ⟨hSz, hcI, hcS, hcF⟩ :=
    v1SpkHaltedTier1_spkLeakRed_size_and_costs hWin hW hℓ C K idA idB Dh encPt encT decT lam
  exact sessBaseAdvSimHoles_tight_of_runtime hLaw hPtFixed hWin hW hℓ (0 : BitVec 256)
    (spkFlatInputTy2048_bv256 ℓ w n Pt hWin.2) R_spk.spkLeakRed
    (v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit C K idA idB Dh encPt encT decT lam qep q)
    hSz hcI hcS (hcF.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))) hRun

/-- **Full `AdvEq` agreement (`SpkCompileAgree.spkLeakRed`) on `v1SpkHaltedTier1`** from
`SessBaseTightRuntimeBounds` (`wOpSamp ≤ spkHopBudgetN` and `qOut ≤ q + 1` discharged
unconditionally). -/
theorem v1SpkHaltedTier1_spkLeakRed_agree_of_tightRuntime {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (P : SpkRedParams ℓ Pt C K Dh encPt encT decT 0)
    (hPL : P.spkLeakRed =
      mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
        n q (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).spkLeakRed)
    (hRun : SessBaseTightRuntimeBounds n q hLaw hWin
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).spkLeakRed) :
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      AdvEq
        (((compileSpkReds w R_spk P).toMaps
          (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q qep).spkLeakRed s X)
        (evalSpkLeakRed R_spk.spkLeakRed s X) := by
  intro R_spk s X hX
  dsimp only [CryptoVerification.E2E.RAM.SpkRAMReds.toMaps, compileSpkReds, evalSpkLeakRed]
  rw [hPL]
  exact compileSessBaseAdv_runAdv_of_wOpSamp
    (extractPtPrfBaseWireBij ℓ Pt) (extractPtPrfBase_fwdU ℓ Pt)
    (gameOf (SessG ℓ)) (0 : BitVec 256) (pos_of_ramWordWindow hWin) q (q + 1)
    (spkHopBudgetN q qep ℓ) ((sessionClassesAbs Pt ℓ w n q).sess)
    (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
      n q R_spk.spkLeakRed)
    R_spk.spkLeakRed
    (v1SpkHaltedTier1_spkLeakRed_wOpSamp_le C K idA idB Dh encPt encT decT 0 qep q)
    (v1SpkHaltedTier1_spkLeakRed_gameQueries_le C K idA idB Dh encPt encT decT 0 qep q)
    (v1SpkHaltedTier1_spkLeakRed_simHoles_of_tightRuntime hLaw hPtFixed hWin hW hℓ
      C K idA idB Dh encPt encT decT 0 hRun)
    s X hX

/-! ## §3. Runtime Holes & Master `mkSpkOuterCoinSliceTier1` -/

/-- Remaining named obligations for `SpkOuterCoinSliceTier1` after closing all static AST/codec/
width/layout/`RedGenOK1`/`QueryCodeOKOn`/`wOpSamp`/`spkLeakRedU` obligations:
1. `spkLeakRuntime`: **tight** runtime bounds (`SessBaseTightRuntimeBounds`, fixed
   `atomicSpqrStateSplitTbl`) on `v1SpkHaltedTier1.spkLeakRed` (`#27`),
2. `epoch0Runtime`, `uniformStartRuntime`: **tight** runtime bounds (`SessCoinTightRuntimeBounds`,
   fixed `atomicSpqrStateSplitTbl`) on `v1SessionRedsHaltedClamped.epoch0Red` (`#25`) and
   `v1SessionRedsHaltedClamped.uniformStartRed` (`#26`),
3. `hop2Inline`: inline-`.ptEq` `hop2PrgRedK` and `hop2PrfRedK` bundle (`Hop2InlinePtEqTier1`). -/
structure SpkOuterCoinRuntimeHoles {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) where
  spkLeakRuntime : ∀ (hLaw : LawfulBitCodec Pt),
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        SessBaseTightRuntimeBounds n q hLaw hWin
          (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).spkLeakRed
  epoch0Runtime : ∀ (hLaw : LawfulBitCodec Pt),
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        SessCoinTightRuntimeBounds n q hLaw hWin
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).epoch0Red
  uniformStartRuntime : ∀ (hLaw : LawfulBitCodec Pt),
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        SessCoinTightRuntimeBounds n q hLaw hWin
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep
            q).uniformStartRed
  hop2Inline : Hop2InlinePtEqTier1 (Pt := Pt) ℓ w n hWin

/-- **Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20, Pt = BitVec 256, qep = 105, q = 100`)**: the side
conditions of the tight `spkLeakRed` and outer-coin assemblers hold at maximal `ℓ = 999999`, and
the assemblers instantiate (given the tight runtime bundles) to `SessBaseAdvSimHoles` and
`OuterCoinSimHoles`. -/
theorem spkOuterCoinSliceTight_regimeA_witness
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let hLaw : LawfulBitCodec (BitVec 256) :=
      Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 256
    let hWin : RAMWordWindow 64 := ⟨by decide, by decide⟩
    let R_spk := v1SpkHaltedTier1 (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0 105 100
    RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20) ∧
    (999999 < 10 ^ 6) ∧
    (2 * (100 + 1) + 25002 < 2 ^ 32) ∧
    (∃ k ≤ 512, ∀ p : BitVec 256, (BitCodec.encode p).length = k) ∧
    (SessBaseTightRuntimeBounds (2 ^ 20) 100 hLaw hWin R_spk.spkLeakRed →
      SessBaseAdvSimHoles (extractPtPrfBaseWireBij 999999 (BitVec 256)) (gameOf (SessG 999999))
        (0 : BitVec 256) (pos_of_ramWordWindow hWin) 100
        ((sessionClassesAbs (BitVec 256) 999999 64 (2 ^ 20) 100).sess)
        (mkSpkSessBaseParamsTight 999999 (BitVec 256) C K Dh encPt encT decT 0 64
          (pos_of_ramWordWindow hWin) (2 ^ 20) 100 R_spk.spkLeakRed)
        R_spk.spkLeakRed) ∧
    (SessCoinTightRuntimeBounds (2 ^ 20) 100 hLaw hWin
        (v1SessionRedsHaltedClamped (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0
          105 100).epoch0Red →
      SessCoinTightRuntimeBounds (2 ^ 20) 100 hLaw hWin
        (v1SessionRedsHaltedClamped (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0
          105 100).uniformStartRed →
      OuterCoinSimHoles (pos_of_ramWordWindow hWin) 100
        ((sessionClassesAbs (BitVec 256) 999999 64 (2 ^ 20) 100).sess)
        (v1SessionRedsHaltedClamped (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0
          105 100)
        (mkOuterCoinParamsTight 999999 (BitVec 256) C K idA idB Dh encPt encT decT 0 64
          (pos_of_ramWordWindow hWin) (2 ^ 20) 105 100)) := by
  intro hLaw hWin R_spk
  have hok : RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20) := by
    dsimp only [RAMWidthOK, sessionRAMTimeMax]; decide
  have hPtFixed : ∃ k ≤ 512, ∀ p : BitVec 256, (BitCodec.encode p).length = k :=
    ⟨256, by decide, fun p =>
      Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length p⟩
  exact ⟨hok, by decide, by decide, hPtFixed,
    fun hSpk => v1SpkHaltedTier1_spkLeakRed_simHoles_of_tightRuntime hLaw hPtFixed hWin hok
      (by decide) C K idA idB Dh encPt encT decT 0 hSpk,
    fun hE hU => v1SessionRedsHaltedClamped_outerCoinSimHoles_of_tightRuntime hLaw hPtFixed hWin
      hok (by decide) C K idA idB Dh encPt encT decT 0 hE hU⟩

/-- Alias of `spkOuterCoinSliceTight_regimeA_witness` (`ℓ = 999999`). -/
alias spkOuterCoinSliceTight_regimeA_witness_lmax := spkOuterCoinSliceTight_regimeA_witness

/-- **Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130, Pt = BitVec 256, qep = 2 ^ 30 + 5, q = 2 ^ 30`,
no `ramWireMax`)**: the side conditions of the tight `spkLeakRed` and outer-coin assemblers hold at
maximal `ℓ = 999999` and `q = 2 ^ 30` far above `ramWireMax`, and the assemblers instantiate to
`SessBaseAdvSimHoles` and `OuterCoinSimHoles`. -/
theorem spkOuterCoinSliceTight_regimeB_witness
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let hLaw : LawfulBitCodec (BitVec 256) :=
      Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 256
    let hWin : RAMWordWindow 192 := ⟨by decide, by decide⟩
    let R_spk := v1SpkHaltedTier1 (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0
      (2 ^ 30 + 5) (2 ^ 30)
    RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) ∧
    (999999 < 10 ^ 6) ∧
    (2 * (2 ^ 30 + 1) + 25002 < 2 ^ 32) ∧
    (∃ k ≤ 512, ∀ p : BitVec 256, (BitCodec.encode p).length = k) ∧
    (SessBaseTightRuntimeBounds (2 ^ 130) (2 ^ 30) hLaw hWin R_spk.spkLeakRed →
      SessBaseAdvSimHoles (extractPtPrfBaseWireBij 999999 (BitVec 256)) (gameOf (SessG 999999))
        (0 : BitVec 256) (pos_of_ramWordWindow hWin) (2 ^ 30)
        ((sessionClassesAbs (BitVec 256) 999999 192 (2 ^ 130) (2 ^ 30)).sess)
        (mkSpkSessBaseParamsTight 999999 (BitVec 256) C K Dh encPt encT decT 0 192
          (pos_of_ramWordWindow hWin) (2 ^ 130) (2 ^ 30) R_spk.spkLeakRed)
        R_spk.spkLeakRed) ∧
    (SessCoinTightRuntimeBounds (2 ^ 130) (2 ^ 30) hLaw hWin
        (v1SessionRedsHaltedClamped (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0
          (2 ^ 30 + 5) (2 ^ 30)).epoch0Red →
      SessCoinTightRuntimeBounds (2 ^ 130) (2 ^ 30) hLaw hWin
        (v1SessionRedsHaltedClamped (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0
          (2 ^ 30 + 5) (2 ^ 30)).uniformStartRed →
      OuterCoinSimHoles (pos_of_ramWordWindow hWin) (2 ^ 30)
        ((sessionClassesAbs (BitVec 256) 999999 192 (2 ^ 130) (2 ^ 30)).sess)
        (v1SessionRedsHaltedClamped (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0
          (2 ^ 30 + 5) (2 ^ 30))
        (mkOuterCoinParamsTight 999999 (BitVec 256) C K idA idB Dh encPt encT decT 0 192
          (pos_of_ramWordWindow hWin) (2 ^ 130) (2 ^ 30 + 5) (2 ^ 30))) := by
  intro hLaw hWin R_spk
  have hok :
      RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) := by
    dsimp only [RAMWidthOK, sessionRAMTimeMax]; decide
  have hPtFixed : ∃ k ≤ 512, ∀ p : BitVec 256, (BitCodec.encode p).length = k :=
    ⟨256, by decide, fun p =>
      Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length p⟩
  exact ⟨hok, by decide, by decide, hPtFixed,
    fun hSpk => v1SpkHaltedTier1_spkLeakRed_simHoles_of_tightRuntime hLaw hPtFixed hWin hok
      (by decide) C K idA idB Dh encPt encT decT 0 hSpk,
    fun hE hU => v1SessionRedsHaltedClamped_outerCoinSimHoles_of_tightRuntime hLaw hPtFixed hWin
      hok (by decide) C K idA idB Dh encPt encT decT 0 hE hU⟩

/-- Alias of `spkOuterCoinSliceTight_regimeB_witness` (`ℓ = 999999`). -/
alias spkOuterCoinSliceTight_regimeB_witness_lmax := spkOuterCoinSliceTight_regimeB_witness

end Computational.Proofs.WordRAM.Session.SpkOuterCoinSliceTight
