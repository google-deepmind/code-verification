/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import SessionPrefixChainInLeafClasses appears in public #67 theorem signatures
public import Computational.Proofs.WordRAM.Session.AbstractBridge  -- proof-setup: allow-public-import SessionChainInLeafClasses appears in public #61 theorem signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSpkCoinAgree  -- proof-setup: allow-public-import DynSessionRemaining3HolesTight, DynSessionLinkSlicesTight, dynAssembleWFitsTight, and DynSessionChainInLeafClassesTight appear in public theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.DynFsCongrClose
import Computational.Proofs.WordRAM.Session.DynSessionFig8CongrAgree
import Computational.Proofs.WordRAM.Session.OuterDFDynRestCongrAgree

/-!
# Closed Dynamic Session Congruence & Agreement (`Session/DynSessionLinkClosed`, `#61` & `#67`)

**Not trusted.** Combines all 4 slices of dynamic Session Word-RAM congruence and agreement on
`dynSessionRAMRedsTight` / `dynSessionRAMFamilyTight` with **`0` residual hypotheses** (`0` open
`DynSessionRemainingHoles` / `DynSessionRemaining3HolesTight` anywhere, `0` new exported caps):

1. **`§1` Closed `0`-Binder Real-Hook `X25519Pt` & `BitVec 256` `ℓ = 999999` Witnesses in Regime B
   (`w = 192, n = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 5`) & Regime A (`w = 64, n = 2 ^ 20, q = 100,
   qep = 105`)**:
   * `dynSessionLinkClosed_x25519_witness_regimeB` and `dynSessionLinkClosed_x25519_witness_regimeA`:
     closed `0`-binder ground `X25519Pt` (`cliSessPrimsA 999999`) witnesses inhabiting
     `DynSessionRemaining3HolesTight` and `SessionRAMLinkWAbs` on `dynSessionRAMFamilyTight`.
   * `dynSessionLinkClosed_bitVec256_witness_regimeB` and
     `dynSessionLinkClosed_bitVec256_witness_regimeA`: closed `0`-binder `BitVec 256` `ℓ = 999999`
     witnesses in Regime B (`w = 192, n = 2 ^ 130`) and Regime A (`w = 64, n = 2 ^ 20`).
2. **`§2` Unconditional `DynSessionRemaining3HolesTight`, `DynSessionLinkSlicesTight`, &
   `exists_tightSessionRAMLinkWAbs`**:
   * `dynSessionRemaining3HolesTight`: plugs `#30–#39` (`DynFsCongrClose.dynFs_congr_and_agree`),
     `#42–#49` (`DynSessionFig8CongrAgree.dynSessionRAMRedsTight_fig8_rest_congr_and_agree`), and
     `#51, #52, #54–#59`
     (`OuterDFDynRestCongrAgree.dynSessionRAMRedsTight_outerDF_rest_congr_and_agree`) into
     `DynSessionRemaining3HolesTight Pt ℓ w n hWin` with **zero** unproved hypotheses (on top of
     `#25–#29` + `#38` + `#40` + `#41` + `#53` in `DynSessionSpkCoinAgree`).
   * `dynSessionLinkSlicesTight`, `sessionRAMLinkWAbs_tight`, and unconditional
     `exists_tightSessionRAMLinkWAbs` (plugging directly into `BankedSessionChainTight`).
3. **`§3` Unconditional `#61 SESS-CHAIN-1` & `#67 COMP-SESS-1` Master Closers**:
   * `sessionSecureAbstract_of_tightDynChain` and `sessionSecureAbstract_of_tightChain`: reduces
     `#61` (`SessionSecureAbstract ℓ`) strictly to `#22` (`DynSessionChainInLeafClassesTight` /
     `SessionChainInLeafClasses` on `dynSessionRAMFamilyTight`).
   * `hSessFam_of_tightPrefixChain`: reduces `#67.hSessFam`
     (`HeadlineCloseReduced.SessionLeafFamilyHoles Pt ℓ`) strictly to `#22`
     (`SessionPrefixChainInLeafClasses` on `dynSessionRAMFamilyTight`).
-/

public section

set_option autoImplicit false

open CryptoGames.LibsignalSession (Crypto)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E.Abstract (SessionSecureAbstract SessionSecureAbstractAt cliSessPrimsA
  sessionAdviceBudget)
open CryptoVerification.E2E.RAM (SessionRAMFamily sessionRAMTimeMax sessionWireMin)
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
  (SessionPrefixChainInLeafClasses)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey)
open Computational.Proofs.WordRAM.Session.AbstractBridge (SessionChainInLeafClasses
  slotMultiWireAnsFit)
open Computational.Proofs.WordRAM.Session.DynFsCongrClose (dynFs_congr_and_agree)
open Computational.Proofs.WordRAM.Session.DynSessionFig8CongrAgree
  (dynSessionRAMRedsTight_fig8_rest_congr_and_agree)
open Computational.Proofs.WordRAM.Session.DynSessionSpkCoinAgree (DynSessionChainInLeafClassesTight
  DynSessionLinkSlicesTight DynSessionRemaining3HolesTight dynAssembleWFitsTight
  exists_tightSessionRAMLinkWAbs_of_remaining3
  exists_tightSessionRAMLinkWAbs_slotProps_of_remaining3
  hSessFam_of_remaining3_and_tightPrefixChain
  mkDynSessionLinkSlicesTight sessionRAMLinkWAbs_dynSessionRAMFamilyTight
  sessionSecureAbstract_of_remaining3_and_tightChain
  sessionSecureAbstract_of_remaining3_and_tightDynChain)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMFamilyTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs relaxClassesWF
  sessionClassesAbs sharedWF_df sharedWF_f8 slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW Classes WFits)
open Computational.Proofs.WordRAM.Session.OuterDFDynRestCongrAgree
  (dynSessionRAMRedsTight_outerDF_rest_congr_and_agree)

namespace Computational.Proofs.WordRAM.Session.DynSessionLinkClosed

private theorem lawful_x25519Pt_local : LawfulBitCodec X25519Pt :=
  lawful_bitCodecPt x25519EncT x25519DecT lawful_publicKey
    (fun ⟨pk, h⟩ => by simp [x25519DecT, x25519EncT, h])

private theorem ramWidthOK_of_mul_lt_pow_local {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

private theorem dynSessionRemaining3HolesTight_core {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) :
    DynSessionRemaining3HolesTight Pt ℓ w n hWin where
  fs_congr_and_agree hLaw hPtF hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW :=
    dynFs_congr_and_agree hWin hLaw hPtF hnMin
      (sharedWF_f8 Pt ℓ w n q) (sharedWF_df Pt ℓ w n q)
      C K idA idB Dh encPt encT decT 0 qep q hℓ hq32 hW
  fig8_rest_congr_and_agree hLaw hPtF _hnMin C K idA idB Dh encPt encT decT _qep _q hℓ hq32 hW :=
    dynSessionRAMRedsTight_fig8_rest_congr_and_agree hWin hℓ hq32 hW hLaw hPtF
      C K idA idB Dh encPt encT decT
  outerDF_rest_congr_and_agree hLaw hPtF hnMin C K idA idB Dh encPt encT decT _qep _q hℓ hq32 hW :=
    dynSessionRAMRedsTight_outerDF_rest_congr_and_agree hWin hℓ hq32 hW hLaw hPtF hnMin
      C K idA idB Dh encPt encT decT


/-! ## §1. Closed `0`-Binder Real-Hook `X25519Pt` & `BitVec 256` `ℓ = 999999` Witnesses in Regime B & Regime A -/

/-- **Closed `0`-binder real-hook `X25519Pt` Regime B (`w = 192, n = 2 ^ 130, q = 2 ^ 30,
qep = 2 ^ 30 + 5, ℓ = 999999`) witness** certifying `RAMWordWindow 192`, `sessionWireMin ≤ 2 ^ 130`,
`RAMWidthOK 192`, unconditional `DynSessionRemaining3HolesTight`, and closed `SessionRAMLinkWAbs` on
`dynSessionRAMFamilyTight` (`cliSessPrimsA 999999`). -/
theorem dynSessionLinkClosed_x25519_witness_regimeB :
    let hWin : RAMWordWindow 192 := ⟨by decide, le_rfl⟩
    let sP := cliSessPrimsA 999999
    RAMWordWindow 192 ∧
    sessionWireMin ≤ 2 ^ 130 ∧
    RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) ∧
    DynSessionRemaining3HolesTight X25519Pt 999999 192 (2 ^ 130) hWin ∧
    ∃ (WF : Crypto → ℕ → ℕ → WFits X25519Pt 999999)
      (Kc : Crypto → ℕ → ℕ → Classes X25519Pt 999999),
      SessionRAMLinkWAbs 999999 192 (2 ^ 130) WF
        (dynSessionRAMFamilyTight 999999 X25519Pt 192 (pos_of_ramWordWindow hWin) (2 ^ 130)) Kc ∧
      (∀ t y, (WF sP.C (2 ^ 30 + 5) (2 ^ 30)).wire t y →
        (WF sP.C (2 ^ 30 + 5) (2 ^ 30)).wire t y) := by
  let hWin : RAMWordWindow 192 := ⟨by decide, le_rfl⟩
  have hnMin : sessionWireMin ≤ 2 ^ 130 := by decide
  have hW : RAMWidthOK 192
      (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) :=
    ramWidthOK_of_mul_lt_pow_local (by decide)
  have hRem := dynSessionRemaining3HolesTight_core (Pt := X25519Pt) 999999 192 (2 ^ 130) hWin
  let S := mkDynSessionLinkSlicesTight hWin hRem
  exact ⟨hWin, hnMin, hW, hRem,
    dynAssembleWFitsTight S,
    fun C qep q => relaxClassesWF (dynAssembleWFitsTight S C qep q)
      (sessionClassesAbs X25519Pt 999999 192 (2 ^ 130) q),
    sessionRAMLinkWAbs_dynSessionRAMFamilyTight hWin lawful_x25519Pt_local
      x25519Pt_fixed_width_le_512 hnMin S,
    fun _ _ hy => hy⟩

/-- **Closed `0`-binder real-hook `X25519Pt` Regime A (`w = 64, n = 2 ^ 20, q = 100, qep = 105,
ℓ = 999999`) witness** certifying `RAMWordWindow 64`, `sessionWireMin ≤ 2 ^ 20`, `RAMWidthOK 64`,
unconditional `DynSessionRemaining3HolesTight`, and closed `SessionRAMLinkWAbs` on
`dynSessionRAMFamilyTight` (`cliSessPrimsA 999999`). -/
theorem dynSessionLinkClosed_x25519_witness_regimeA :
    let hWin : RAMWordWindow 64 := ⟨le_rfl, by decide⟩
    let sP := cliSessPrimsA 999999
    RAMWordWindow 64 ∧
    sessionWireMin ≤ 2 ^ 20 ∧
    RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20) ∧
    DynSessionRemaining3HolesTight X25519Pt 999999 64 (2 ^ 20) hWin ∧
    ∃ (WF : Crypto → ℕ → ℕ → WFits X25519Pt 999999)
      (Kc : Crypto → ℕ → ℕ → Classes X25519Pt 999999),
      SessionRAMLinkWAbs 999999 64 (2 ^ 20) WF
        (dynSessionRAMFamilyTight 999999 X25519Pt 64 (pos_of_ramWordWindow hWin) (2 ^ 20)) Kc ∧
      (∀ t y, (WF sP.C 105 100).wire t y → (WF sP.C 105 100).wire t y) := by
  let hWin : RAMWordWindow 64 := ⟨le_rfl, by decide⟩
  have hnMin : sessionWireMin ≤ 2 ^ 20 := by decide
  have hW : RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20) :=
    ramWidthOK_of_mul_lt_pow_local (by decide)
  have hRem := dynSessionRemaining3HolesTight_core (Pt := X25519Pt) 999999 64 (2 ^ 20) hWin
  let S := mkDynSessionLinkSlicesTight hWin hRem
  exact ⟨hWin, hnMin, hW, hRem,
    dynAssembleWFitsTight S,
    fun C qep q => relaxClassesWF (dynAssembleWFitsTight S C qep q)
      (sessionClassesAbs X25519Pt 999999 64 (2 ^ 20) q),
    sessionRAMLinkWAbs_dynSessionRAMFamilyTight hWin lawful_x25519Pt_local
      x25519Pt_fixed_width_le_512 hnMin S,
    fun _ _ hy => hy⟩


/-! ## §2. Unconditional `DynSessionRemaining3HolesTight`, `DynSessionLinkSlicesTight`, & `exists_tightSessionRAMLinkWAbs` -/

/-- **Unconditional `DynSessionRemaining3HolesTight` (`0` residual hypotheses)** combining `#30–#39`
(`DynFsCongrClose.dynFs_congr_and_agree`), `#42–#49`
(`DynSessionFig8CongrAgree.dynSessionRAMRedsTight_fig8_rest_congr_and_agree`), and `#51, #52,
#54–#59` (`OuterDFDynRestCongrAgree.dynSessionRAMRedsTight_outerDF_rest_congr_and_agree`). -/
theorem dynSessionRemaining3HolesTight {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) :
    DynSessionRemaining3HolesTight Pt ℓ w n hWin :=
  dynSessionRemaining3HolesTight_core ℓ w n hWin

/-- **Unconditional `DynSessionLinkSlicesTight` (`0` residual hypotheses)** across all 34 dynamic
Session Word-RAM reductions on `dynSessionRAMRedsTight`. -/
@[expose] def dynSessionLinkSlicesTight {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) :
    DynSessionLinkSlicesTight Pt ℓ w n hWin :=
  mkDynSessionLinkSlicesTight hWin (dynSessionRemaining3HolesTight ℓ w n hWin)

/-- **Unconditional `SessionRAMLinkWAbs` on `dynSessionRAMFamilyTight` (`0` residual hypotheses).** -/
theorem sessionRAMLinkWAbs_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n) :
    let S := dynSessionLinkSlicesTight (Pt := Pt) ℓ w n hWin
    let WF := dynAssembleWFitsTight S
    SessionRAMLinkWAbs ℓ w n WF
      (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)
      (fun C qep q => relaxClassesWF (WF C qep q) (sessionClassesAbs Pt ℓ w n q)) :=
  sessionRAMLinkWAbs_dynSessionRAMFamilyTight hWin hLaw hPtFixed hnMin
    (dynSessionLinkSlicesTight (Pt := Pt) ℓ w n hWin)

/-- **Unconditional `(WF, Kc)` Existential for `SessionRAMLinkWAbs` on `dynSessionRAMFamilyTight`**
(`0` open `DynSessionRemainingHoles` / `DynSessionRemaining3HolesTight` left anywhere — plugs
directly into `BankedSessionChainTight`). -/
theorem exists_tightSessionRAMLinkWAbs {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} :
    ℓ < 10 ^ 6 →
    LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
      (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n →
        SessionRAMLinkWAbs ℓ w n (WF w n)
          (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)
          (Kc w n) :=
  exists_tightSessionRAMLinkWAbs_of_remaining3
    (fun _ _ _ w n hWin => dynSessionRemaining3HolesTight ℓ w n hWin)

/-- **Unconditional `(WF, Kc)` Existential with Multi-Slot Wire Fitness & Query-Fit Props**
on `dynSessionRAMFamilyTight` at any `(w, n)` with `sessionWireMin ≤ n`. -/
theorem exists_tightSessionRAMLinkWAbs_slotProps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ w n : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hnMin : sessionWireMin ≤ n) :
    ∃ (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ),
      SessionRAMLinkWAbs ℓ w n WF
        (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) Kc ∧
      (∀ C qep q, slotMultiWireAnsFit ℓ (WF C qep q).slot) ∧
      (∀ C qep q X, (Kc C qep q).slot X →
        ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀) :=
  exists_tightSessionRAMLinkWAbs_slotProps_of_remaining3
    (fun _ _ _ w n hWin => dynSessionRemaining3HolesTight ℓ w n hWin)
    hℓ hLaw hPtFixed hWin hnMin


/-! ## §3. Unconditional `#61 SESS-CHAIN-1` & `#67 COMP-SESS-1` Closers -/

/-- **Unconditional `#61 SESS-CHAIN-1` (`SessionSecureAbstract ℓ`) Closer** reducing `#61` strictly
to `DynSessionChainInLeafClassesTight sessionAdviceBudget ℓ` (`#22` + `PrimCapGuard`). -/
theorem sessionSecureAbstract_of_tightDynChain {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hDyn : ℓ < 10 ^ 6 → DynSessionChainInLeafClassesTight (Pt := Pt) (2 ^ 60) ℓ) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 60) ℓ :=
  sessionSecureAbstract_of_remaining3_and_tightDynChain
    (fun _ _ _ w n hWin => dynSessionRemaining3HolesTight ℓ w n hWin)
    hDyn


/-- **Unconditional `#67 COMP-SESS-1` (`HeadlineCloseReduced.SessionLeafFamilyHoles Pt ℓ`) Closer**
reducing `#67.hSessFam` strictly to `SessionPrefixChainInLeafClasses sessionAdviceBudget ℓ` on
`dynSessionRAMFamilyTight` (`0` congruence/agreement hypotheses left). -/
theorem hSessFam_of_tightPrefixChain {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hPrefixChain :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      SessionPrefixChainInLeafClasses (2 ^ 60) ℓ
        (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)) :
    ℓ < 10 ^ 6 →
    LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
      (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
      (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
      (∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
      SessionPrefixChainInLeafClasses (2 ^ 60) ℓ D :=
  hSessFam_of_remaining3_and_tightPrefixChain
    (fun _ _ _ w n hWin => dynSessionRemaining3HolesTight ℓ w n hWin)
    hPrefixChain

end Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
