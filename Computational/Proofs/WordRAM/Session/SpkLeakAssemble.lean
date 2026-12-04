/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSliceTight  -- proof-setup: allow-public-import SessBaseTightRuntimeBounds, SessBaseAdvSimHoles, mkSpkSessBaseParamsTight, and mkSpkRedParamsTight appear in public #27 assembly and Regime A/B witness statements
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkEpoch0SendArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach
import Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms
import Computational.Proofs.WordRAM.Session.SpkLeakSendArm
import Computational.Proofs.WordRAM.Session.SpkLeakSimReach

/-!
# `Session/SpkLeakAssemble` — Ledger Leaf `#27` (`SESS-SPK-3`)

**Not trusted.** Final zero-residual assembly for ledger leaf `#27`
(`v1SpkHaltedTier1.spkLeakRed`, `SpkOuterCoinRuntimeHoles.spkLeakRuntime`):

1. `v1SpkHaltedTier1_spkLeakRed_tightRuntime_lam` /
   `v1SpkHaltedTier1_spkLeakRed_tightRuntime`: combines `SpkLeakSendArm.spkLeakSendArm_cert`,
   `SpkLeakDlInjCrArms.{spkLeakDlArm_cert, spkLeakIjArm_cert, spkLeakCrArm_cert}`,
   `SpkEpoch0SimReach.e0_capFit`, and `SpkEpoch0Side.e0_hnW_of_widthOK` into
   `SessBaseTightRuntimeBounds` matching `SpkOuterCoinRuntimeHoles.spkLeakRuntime` byte-for-byte
   with **zero residual hypotheses**.
2. `v1SpkHaltedTier1_spkLeakRed_simHoles` / `v1SpkHaltedTier1_spkLeakRed_agree`: unconditional
   `SessBaseAdvSimHoles` and `AdvEq` (`SpkCompileAgree.spkLeakRed`) on `v1SpkHaltedTier1` at
   `mkSpkSessBaseParamsTight`.
3. `spkLeakRed_regimeA_witness` (`w = 64, n = 2 ^ 20, ℓ = 256, Pt = BitVec 256, qep = q = 16`)
   and `spkLeakRed_regimeB_witness` (`w = 192, n = 2 ^ 130, ℓ = 256, Pt = BitVec 256,
   qep = q = 2 ^ 20`, **no** `ramWireMax`): named non-vacuity witnesses directly instantiating the
   leaf statement, `SessBaseAdvSimHoles`, and `AdvEq`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes evalSpkLeakRed)
open CryptoVerification.E2E.RAM (SessG SessPrimArgs gameOf sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseAdvSimHoles SpkRedParams
  compileSpkReds extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SendArm (e0SendB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_hnW_of_widthOK e0_leafPremises_regimeA
  e0_leafPremises_regimeB)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (e0_capFit)
open Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms (spkLeakCrArm_cert spkLeakDlArm_cert
  spkLeakDlB_le_XS spkLeakIjArm_cert spkLeakIjB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkLeakSendArm (spkLeakSendArm_cert)
open Computational.Proofs.WordRAM.Session.SpkLeakSimReach (spkLeakRed_tightRuntime_of_arms)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSliceTight
  (v1SpkHaltedTier1_spkLeakRed_agree_of_tightRuntime
  v1SpkHaltedTier1_spkLeakRed_simHoles_of_tightRuntime)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds
  mkSpkSessBaseParamsTight)

namespace Computational.Proofs.WordRAM.Session.SpkLeakAssemble

/-! ## §1. Zero-Residual Leaf `#27` (`SpkOuterCoinRuntimeHoles.spkLeakRuntime`) & `AdvEq` -/

/-- **General-`lam` `#27` (`SESS-SPK-3`)**: `SessBaseTightRuntimeBounds` on
`(v1SpkHaltedTier1 …).spkLeakRed` with **zero residual hypotheses**. -/
noncomputable def v1SpkHaltedTier1_spkLeakRed_tightRuntime_lam {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (_hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessBaseTightRuntimeBounds n q hLaw hWin
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed :=
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk, hEq⟩ := hPtFixed
    exact fun p => (hEq p).trans_le (hk.trans (by decide))
  have hCapFit := e0_capFit ℓ w hWin.1 hℓ
  have hnW := e0_hnW_of_widthOK hℓ hq32 hW
  have hq39 : q < 2 ^ 39 := by omega
  have hqep39 : min qep (q + 4) < 2 ^ 39 := by omega
  spkLeakRed_tightRuntime_of_arms ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    idA idB hℓ hq32 hW
    (spkLeakSendArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      q (min qep (q + 4)) hq39 hqep39)
    (spkLeakDlArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (by omega) hℓ hnW)
    (spkLeakIjArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hq39 hqep39 hℓ hnW)
    (spkLeakCrArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega))
    (fun hq1 =>
      ⟨e0SendB_le_XS ℓ hq1 hℓ, spkLeakDlB_le_XS ℓ hq1 hℓ, spkLeakIjB_le_XS ℓ hq1 hℓ,
        Nat.zero_le _⟩)

/-- **Leaf `#27` (`SESS-SPK-3`) — exact `SpkOuterCoinRuntimeHoles.spkLeakRuntime` discharger**
(`lam = 0`, zero residual hypotheses). -/
noncomputable def v1SpkHaltedTier1_spkLeakRed_tightRuntime {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessBaseTightRuntimeBounds n q hLaw hWin
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).spkLeakRed :=
  v1SpkHaltedTier1_spkLeakRed_tightRuntime_lam hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT
    decT 0 qep q hℓ hq32 hW

/-- **`SessBaseAdvSimHoles` for `(v1SpkHaltedTier1 …).spkLeakRed`** with zero residual hypotheses. -/
theorem v1SpkHaltedTier1_spkLeakRed_simHoles {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    SessBaseAdvSimHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (SessG ℓ)) (0 : BitVec 256)
      (pos_of_ramWordWindow hWin) q ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n q R_spk.spkLeakRed)
      R_spk.spkLeakRed :=
  v1SpkHaltedTier1_spkLeakRed_simHoles_of_tightRuntime hLaw hPtFixed hWin hW hℓ
    C K idA idB Dh encPt encT decT lam
    (v1SpkHaltedTier1_spkLeakRed_tightRuntime_lam hWin hLaw hPtFixed hnMin C K idA idB Dh encPt
      encT decT lam qep q hℓ hq32 hW)

/-- **Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20, Pt = BitVec 256, qep = 105, q = 100`)**: all side
conditions of `v1SpkHaltedTier1_spkLeakRed_tightRuntime` hold simultaneously at maximal `ℓ = 999999`
(`e0_leafPremises_regimeA`) and instantiate the leaf statement
(`Nonempty (SessBaseTightRuntimeBounds …)`) and `SessBaseAdvSimHoles` with zero residual
hypotheses. -/
theorem spkLeakRed_regimeA_witness
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let hLaw : LawfulBitCodec (BitVec 256) := lawfulBitCodec_bitVec 256
    let hWin : RAMWordWindow 64 := ⟨by decide, by decide⟩
    let R_spk := v1SpkHaltedTier1 (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0 105 100
    (∃ k ≤ 512, ∀ p : BitVec 256, (BitCodec.encode p).length = k) ∧
    (sessionWireMin ≤ 2 ^ 20) ∧
    (999999 < 10 ^ 6) ∧
    (2 * (100 + 1) + 25002 < 2 ^ 32) ∧
    RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20) ∧
    Nonempty (SessBaseTightRuntimeBounds (2 ^ 20) 100 hLaw hWin R_spk.spkLeakRed) ∧
    SessBaseAdvSimHoles (extractPtPrfBaseWireBij 999999 (BitVec 256)) (gameOf (SessG 999999))
      (0 : BitVec 256) (pos_of_ramWordWindow hWin) 100
      ((sessionClassesAbs (BitVec 256) 999999 64 (2 ^ 20) 100).sess)
      (mkSpkSessBaseParamsTight 999999 (BitVec 256) C K Dh encPt encT decT 0 64
        (pos_of_ramWordWindow hWin) (2 ^ 20) 100 R_spk.spkLeakRed)
      R_spk.spkLeakRed := by
  intro hLaw hWin R_spk
  obtain ⟨hℓ, hq32, hW⟩ := e0_leafPremises_regimeA
  have hPtFixed : ∃ k ≤ 512, ∀ p : BitVec 256, (BitCodec.encode p).length = k :=
    ⟨256, by decide, fun p => encode_bitVec_length p⟩
  have hnMin : sessionWireMin ≤ 2 ^ 20 := by dsimp only [sessionWireMin]; decide
  exact ⟨hPtFixed, hnMin, hℓ, hq32, hW,
    ⟨v1SpkHaltedTier1_spkLeakRed_tightRuntime hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT
      decT 105 100 hℓ hq32 hW⟩,
    v1SpkHaltedTier1_spkLeakRed_simHoles hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT 0
      105 100 hℓ hq32 hW⟩

/-- Alias of `spkLeakRed_regimeA_witness` (`ℓ = 999999`). -/
alias spkLeakRed_regimeA_witness_lmax := spkLeakRed_regimeA_witness

/-- **Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130, Pt = BitVec 256, qep = 2 ^ 30 + 5, q = 2 ^ 30`,
no `ramWireMax`)**: all side conditions of `v1SpkHaltedTier1_spkLeakRed_tightRuntime` hold
simultaneously at maximal `ℓ = 999999` and `q = 2 ^ 30` far above `ramWireMax`
(`e0_leafPremises_regimeB`) and instantiate the leaf statement
(`Nonempty (SessBaseTightRuntimeBounds …)`) and `SessBaseAdvSimHoles` with zero residual
hypotheses. -/
theorem spkLeakRed_regimeB_witness
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let hLaw : LawfulBitCodec (BitVec 256) := lawfulBitCodec_bitVec 256
    let hWin : RAMWordWindow 192 := ⟨by decide, by decide⟩
    let R_spk := v1SpkHaltedTier1 (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0
      (2 ^ 30 + 5) (2 ^ 30)
    (∃ k ≤ 512, ∀ p : BitVec 256, (BitCodec.encode p).length = k) ∧
    (sessionWireMin ≤ 2 ^ 130) ∧
    (999999 < 10 ^ 6) ∧
    (2 * (2 ^ 30 + 1) + 25002 < 2 ^ 32) ∧
    RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) ∧
    Nonempty (SessBaseTightRuntimeBounds (2 ^ 130) (2 ^ 30) hLaw hWin R_spk.spkLeakRed) ∧
    SessBaseAdvSimHoles (extractPtPrfBaseWireBij 999999 (BitVec 256)) (gameOf (SessG 999999))
      (0 : BitVec 256) (pos_of_ramWordWindow hWin) (2 ^ 30)
      ((sessionClassesAbs (BitVec 256) 999999 192 (2 ^ 130) (2 ^ 30)).sess)
      (mkSpkSessBaseParamsTight 999999 (BitVec 256) C K Dh encPt encT decT 0 192
        (pos_of_ramWordWindow hWin) (2 ^ 130) (2 ^ 30) R_spk.spkLeakRed)
      R_spk.spkLeakRed := by
  intro hLaw hWin R_spk
  obtain ⟨hℓ, hq32, hW⟩ := e0_leafPremises_regimeB
  have hPtFixed : ∃ k ≤ 512, ∀ p : BitVec 256, (BitCodec.encode p).length = k :=
    ⟨256, by decide, fun p => encode_bitVec_length p⟩
  have hnMin : sessionWireMin ≤ 2 ^ 130 := by dsimp only [sessionWireMin]; decide
  exact ⟨hPtFixed, hnMin, hℓ, hq32, hW,
    ⟨v1SpkHaltedTier1_spkLeakRed_tightRuntime hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT
      decT (2 ^ 30 + 5) (2 ^ 30) hℓ hq32 hW⟩,
    v1SpkHaltedTier1_spkLeakRed_simHoles hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT 0
      (2 ^ 30 + 5) (2 ^ 30) hℓ hq32 hW⟩

/-- Alias of `spkLeakRed_regimeB_witness` (`ℓ = 999999`). -/
alias spkLeakRed_regimeB_witness_lmax := spkLeakRed_regimeB_witness

end Computational.Proofs.WordRAM.Session.SpkLeakAssemble
