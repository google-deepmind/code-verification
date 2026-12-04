/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Session
public import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink -- proof-setup: allow-public-import SessionPrefixChainInLeafClassesSlack appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessLeafMPrimBoundB appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack -- proof-setup: allow-public-import CompiledHaltedPrefixWordsForNative appears in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import immCapC appears in public SessAffineBudget structure
public import Computational.Proofs.WordRAM.Session.BankedSessionChainTight -- proof-setup: allow-public-import DynSessionChainTightInLeafClasses appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMFamilyTight and dynSessionRAMRedsTight appear in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import SessionRAMLinkWAbs appears in public signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr -- proof-setup: allow-public-import Classes and WFits appear in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import SessChainBudget, SessRedsStaticCapsAt, and sessionAdviceBudgetTight appear in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy -- proof-setup: allow-public-import StageRelocPolicy, SessRelocBudget, SessRedsRelocCapsAt, and SessSlopeBudget appear in public signatures
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.AbstractBridge
import Computational.Proofs.WordRAM.Session.BankedSessionChain
import Computational.Proofs.WordRAM.Session.BankedSessionChainGuard
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
import Computational.Proofs.WordRAM.Session.DynSessionBounded
import Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuard

/-!
# Parametric Tight-Advice Session Chain Wiring (`TightAdviceChainWire`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Computational/Specifications/` or `Computational/Theorems/`).

Wires `TightAdviceBudget.SessChainBudget` / `SessRedsStaticCapsAt` and the generalized
relocation-policy layer `TightAdviceChainPolicy.{StageRelocPolicy, SessRelocBudget,
SessRedsRelocCapsAt}` through `BankedSessionChain` (standalone Lemma 2),
`PrefixChainEnvGuard` (multi-session Lemma 3 / CLI), `BankedSessionSpecsAll` (all 34 dynamic
phase specs already closed), `BankedSessionChainGuard` (`PrimCapGuard` already closed), and
`DynSessionLinkClosed` (`SessionRAMLinkWAbs` already closed), so callers supply **only** the
per-reduction static/relocation caps (`DynSessionStaticCapsAt` or `DynSessionRelocCapsAt`):

1. **Parametric Standalone Session Theorem (Lemma 2, `§2`):**
   - `sessionSecureAbstractAt_of_tightLink_and_dynChain` (arbitrary `D_sess : ℕ`)
   - `dynSessionChainTight_of_relocCaps` & `dynSessionChainTight_of_staticCaps`
   - `sessionSecureAbstractAt_of_relocCaps` (`SessionSecureAbstractAt B.D_sess (Pt := Pt) ℓ`)
   - `sessionSecureAbstractAt_of_staticCaps` (`SessionSecureAbstractAt B.D_sess (Pt := Pt) ℓ`)
   - `sessionSecureAbstractAt_tight36_of_staticCaps` (`D_sess = 2 ^ 36`)
   - `sessionSecureAbstractAt_tight36_x25519_of_staticCaps` (`Pt = X25519Pt`, `D_sess = 2 ^ 36`)
2. **Parametric Multi-Session Prefix Chain Theorem (Lemma 3 / CLI, `§3`):**
   - `SessionLeafFamilySlackHolesAt Pt D_sess ℓ` (exact `hSessFamSlack` signature consumed by
     `ModelTightAdviceClosed.sessLeafMPrimBoundB_tight28_of_sessFamSlack` /
     `ModelTightAdviceClosed.modelSecureAbstractAt_28_of_sess`!)
   - `sessionPrefixChainSlack_of_relocCaps`, `sessionPrefixChainSlack_of_staticCaps`,
     `sessionPrefixChainSlack_tight36_of_staticCaps` (`D_sess = 2 ^ 36`)
   - `hSessFamSlack_of_relocCaps`, `hSessFamSlack_of_staticCaps`,
     `hSessFamSlack_tight36_of_staticCaps` (`D_sess = 2 ^ 36`)
   - `sessLeafMPrimBoundB_of_words_and_relocCaps`,
     `sessLeafMPrimBoundB_of_words_and_staticCaps`,
     `sessLeafMPrimBoundB_tight36_of_words_and_staticCaps` (`D_sess = 2 ^ 36`)
3. **Generalized Slope / Affine & `RelocTight` 1-Line Integration Closers (`§4`):**
   - `SessAffineBudget slopeStep slopeConst` matching `RelocTight.relocTransducer1BitsTight R ≤
     red1Bits R + 5372 * red1Len R + 1518` and `RelocTight.relocTransducer2BitsTight R ≤
     red2Bits R + 5372 * red2Len R + 3036` (`slopeStep = 5372`, `slopeConst = 4000`).
   - `SessAffineBudget.tight35_5372_4000`: immediate **`D_sess = 2 ^ 35`** (`4` GiB) on the
     **exact same** `(B, L)` caps as `SessChainBudget.tight36` (zero new per-reduction proofs!).
   - `sessionSecureAbstractAt_tight35_of_relocPolicy_and_tight36Caps`,
     `sessionPrefixChainSlack_tight35_of_relocPolicy_and_tight36Caps`,
     `hSessFamSlack_tight35_of_relocPolicy_and_tight36Caps` (1-line `RelocTight` → `2 ^ 35`).
   - `sessionSecureAbstractAt_tight33_of_relocPolicy`,
     `sessionPrefixChainSlack_tight33_of_relocPolicy`,
     `hSessFamSlack_tight33_of_relocPolicy` (1-line site-aware `RelocTight` → **`2 ^ 33`** = `1` GiB).
   - Closed `0`-hypothesis end-to-end smoke test `tightAdviceChainWire_smoke_legacy60` at `2 ^ 60`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.TightAdviceChainWire

open scoped ENNReal
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoGames.RFC7748 (X25519Pt)
open _root_.CryptoVerification.E2E (Bytes)
open _root_.CryptoVerification.E2E.Abstract (SessPrimBundle SessionGroupAndKemOK
  SessionSecureAbstractAt evalSessInSecs sessGameAnsBudget sessionAdviceBudget sessionAnsSlack
  sessionDescH sessionGameAnsBound sessionIOBound sessionPrimCap sessionTimeH)
open _root_.CryptoVerification.E2E.RAM (SessPrimArgs SessionRAMFamily SessionRAMReds
  sessionRAMTimeMax sessionWireMin)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec LawfulBitCodec OracleRAMTransducer RAMWidthOK RAMWordWindow
  TwoStageRAMTransducer)
open _root_.SignalPqxdh (Setup)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
  (SessionPrefixChainInLeafClassesSlack)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessLeafMPrimBoundB)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack
  (CompiledHaltedPrefixWordsForNative)
open Computational.Proofs.WordRAM.Link.BankedChainExec (immCapC)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
  (SessMapsPurePreds sessionAdvantageMixAvgGMW_toMaps_pure_le)
open Computational.Proofs.WordRAM.Session.AbstractBridge
  (allGameQueriesFit_of_gameAdvRAMWithinAt ramWidthOK_sessionRAMTimeMax_of_timeH
   sessAbstractLeafPredsEqOn sessLeafPredsBounded_evalSessInSecs_eqOn
   sessionBoundScalar_eq_sessionAbstractBound session_bias_le_GMW_of_agreeW toScalarVals)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (sessGameAnsBudget_le_gameAnsBound
  sessGameAnsBudget_pos sessMapsPurePreds_of_phaseSpecs_reloc
  sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget)
open Computational.Proofs.WordRAM.Session.BankedSessionChainGuard (primCapGuard_of_fixed_width)
open Computational.Proofs.WordRAM.Session.BankedSessionChainTight
  (DynSessionChainTightInLeafClasses sessionRedsPhaseSpecs_of_gameAnsBound_zero)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
  (dynSessionRAMRedsTight_entryPhaseSpecs_closed dynSessionRAMRedsTight_phaseSpecs_closed
   dynSessionRAMRedsTight_prefixPhaseSpecs_zero ramWidthOK_sessionRAMTimeMax_io_of_timeH)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
  (exists_tightSessionRAMLinkWAbs exists_tightSessionRAMLinkWAbs_slotProps)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
  (dynSessionRAMFamilyTight dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt
   dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes WFits)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuard
  (hSessFamSlack_of_phaseSpecs_zero_reloc sessLeafMPrimBoundB_of_words_and_phaseSpecs_zero_reloc
   sessionPrefixChainSlack_of_phaseSpecs_zero_reloc)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget
  (Red1StaticCap Red2StaticCap SessChainBudget SessRedsStaticCapsAt red1Bits red1Len red2Bits
   red2Len sessionAdviceBudgetTight)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy
  (Red1CoinCap Red1RelocCap Red2CoinCap Red2RelocCap SessRelocBudget SessRedsRelocCapsAt
   SessSlopeBudget StageRelocPolicy sessRedsStaticCapsAt_legacy60_of_phaseSpecs)

/-! ## §1. Uniform Cap Interfaces & `D_sess`-Parametric `hSessFamSlack` Signature -/

/-- Uniform policy-parametric cap hypothesis over `dynSessionRAMRedsTight` for any `(w, n_red, qep, q)`
with `RAMWordWindow w`, `sessionWireMin ≤ n_red`, `ℓ < 10 ^ 6`, `2 * (q + 1) + 25002 < 2 ^ 32`,
and `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red`.
A single proof feeds **both** standalone Lemma 2 (`SessionSecureAbstractAt B.D_sess`) and
multi-session Lemma 3 (`SessionPrefixChainInLeafClassesSlack B.D_sess`,
`SessionLeafFamilySlackHolesAt Pt B.D_sess`, `SessLeafMPrimBoundB D_comp B.D_sess`). -/
@[expose] def DynSessionRelocCapsAt (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) {P : StageRelocPolicy} (B : SessRelocBudget P) : Prop :=
  ℓ < 10 ^ 6 →
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n_red : ℕ) (hWin : RAMWordWindow w),
    sessionWireMin ≤ n_red →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red →
    SessRedsRelocCapsAt P B qep q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
        n_red qep q)

/-- Uniform `SessChainBudget` static `(ramProgramBits, length)` cap hypothesis over
`dynSessionRAMRedsTight`: a single proof feeds **both** standalone Lemma 2
(`SessionSecureAbstractAt B.D_sess`) and multi-session Lemma 3
(`SessionPrefixChainInLeafClassesSlack B.D_sess`, `SessionLeafFamilySlackHolesAt Pt B.D_sess`). -/
@[expose] def DynSessionStaticCapsAt (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (B : SessChainBudget) : Prop :=
  ℓ < 10 ^ 6 →
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n_red : ℕ) (hWin : RAMWordWindow w),
    sessionWireMin ≤ n_red →
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red →
    SessRedsStaticCapsAt B qep q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
        n_red qep q)

/-- Embed any `DynSessionStaticCapsAt Pt ℓ B` into `DynSessionRelocCapsAt Pt ℓ
(SessRelocBudget.ofSessChainBudget B)` under `.legacy11500`. -/
theorem DynSessionRelocCapsAt.ofStaticCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} {B : SessChainBudget}
    (hCaps : DynSessionStaticCapsAt Pt ℓ B) :
    DynSessionRelocCapsAt Pt ℓ (SessRelocBudget.ofSessChainBudget B) :=
  fun hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM =>
    SessRedsRelocCapsAt.ofStaticCaps
      (hCaps hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM)

/-- **`D_sess`-parametric `#67` Session RAM leaf-family interface (`SessionLeafFamilySlackHolesAt`):**
exact `hSessFamSlack` signature consumed by
`ModelTightAdviceClosed.sessLeafMPrimBoundB_tight28_of_sessFamSlack` and
`HaltedPrefixPrologueSub.sessLeafMPrimBoundB_of_words_and_sessFamSlack`. -/
@[expose] def SessionLeafFamilySlackHolesAt (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ) : Prop :=
  ℓ < 10 ^ 6 →
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
    (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
    (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
    (∀ (w n : ℕ) (hWin : RAMWordWindow w),
      sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
    SessionPrefixChainInLeafClassesSlack D_sess ℓ D

/-! ## §2. Parametric Standalone Session Theorem (Lemma 2: `SessionSecureAbstractAt`) -/

/-- **`D_sess`-parametric `#61` `SessionSecureAbstractAt D_sess ℓ` closer** on
`dynSessionRAMFamilyTight` combining `SessionRAMLinkWAbs` with
`DynSessionChainTightInLeafClasses D_sess ℓ` (generalizing
`BankedSessionChainTight.sessionSecureAbstract_of_tightLink_and_dynChain` to arbitrary `D_sess`). -/
theorem sessionSecureAbstractAt_of_tightLink_and_dynChain {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess : ℕ) {ℓ : ℕ}
    (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
    (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ)
    (hLink :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n →
        SessionRAMLinkWAbs ℓ w n (WF w n)
          (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)
          (Kc w n))
    (hDyn :
      ℓ < 10 ^ 6 →
      DynSessionChainTightInLeafClasses (Pt := Pt) D_sess ℓ) :
    SessionSecureAbstractAt (Pt := Pt) D_sess ℓ := by
  have _ := hLink
  intro hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK qep q hq32
    w n T_A D_A _nIO hWin hnMin hW hFitsDA A hAq hARAM
  have hℓ : ℓ < 10 ^ 6 := hOK.plain_bound
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk512, hk⟩ := hPtFixed
    exact fun p => (hk p).le.trans hk512
  obtain ⟨WF', Kc', hL, hSlotWF, hKcSlot⟩ :=
    exists_tightSessionRAMLinkWAbs_slotProps (Pt := Pt) hℓ hLaw hPtFixed hWin hnMin
  have hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n :=
    ramWidthOK_sessionRAMTimeMax_of_timeH hW
  have hAfit := allGameQueriesFit_of_gameAdvRAMWithinAt hARAM
  let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let R₀ := (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)
    C K idA idB Dh encPt encT decT 0 qep q
  have hInjEncT : Function.Injective encT := fun a b hab =>
    Option.some.inj ((hOK.dec_enc a).symm.trans (hab ▸ hOK.dec_enc b))
  have hBias := session_bias_le_GMW_of_agreeW ℓ n C K Dh encPt encT decT
    hOK.encaps1_total hOK.sym_roundtrip hOK.plain_bound hOK.dh_commutes hOK.x25519_realizes
    hOK.dec_enc hOK.enc_ne_dummy hOK.dh_zero hOK.dh_ker_uniform qep q hq32 δ_dh hOK.dh_base_coll
    (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A) (fun _ _ => hAq)
    (WF' C qep q) (hSlotWF C qep q) (Kc' C qep q) (hKcSlot C qep q)
    (fun _ => R₀.toMaps P_args w q qep)
    (fun _ _ => hL.congr C K idA idB Dh encPt encT decT qep q hℓ hq32 hWRAM)
    (fun _ _ => hL.agree C K idA idB Dh encPt encT decT qep q hInjEncT hℓ hq32 hWRAM)
    (fun _ _ => hL.pres C K idA idB Dh encPt encT decT qep q hℓ hq32 hWRAM)
    (hL.refuse C qep q)
    (fun _ _ => hL.adv C qep q A hAq hAfit)
  simp only [pure_bind] at hBias
  have hPure0 := hDyn hℓ hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK qep q hq32
    w n T_A D_A hWin hnMin hW hFitsDA A hAq hARAM
  let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let T_H := sessionTimeH ℓ qep q T_A n
  let D_H := sessionDescH D_sess D_A
  let cPrim := sessionPrimCap ℓ qep q
  have hMapsEq : R₀.toMaps P_args w q qep =
      dynSessionMapsAt P_args w q qep idA idB
        (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
          n qep q) :=
    dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt hWin.1 n C K idA idB Dh encPt encT decT 0
      qep q
  have hPure : SessMapsPurePreds idA idB qep q s
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q cPrim)
      (R₀.toMaps P_args w q qep) A := by
    rw [hMapsEq]
    exact hPure0
  have hCollapse := sessionAdvantageMixAvgGMW_toMaps_pure_le C Dh encPt encT R₀ P_args w qep q
    δ_dh idA idB s A
    (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q cPrim)
    (toScalarVals (evalSessInSecs ℓ Pt sP qep q w T_H D_H cPrim))
    hPure
    (sessLeafPredsBounded_evalSessInSecs_eqOn ℓ Pt hPtLe sP qep q w T_H D_H cPrim)
  rw [sessionBoundScalar_eq_sessionAbstractBound] at hCollapse
  exact hBias.trans (add_le_add hCollapse le_rfl)

/-- **Policy-parametric `DynSessionChainTightInLeafClasses B.D_sess ℓ`** from
`DynSessionRelocCapsAt Pt ℓ B` alone (`PrimCapGuard` and all 34 dynamic `SessionRedsPhaseSpecs`
are discharged automatically). -/
theorem dynSessionChainTight_of_relocCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hCaps : DynSessionRelocCapsAt Pt ℓ B)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    DynSessionChainTightInLeafClasses (Pt := Pt) B.D_sess ℓ := by
  intro hLawPt hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK qep q hq32
    w n T_A D_A _nIO hWin hnMin hW hFitsDA A hAq hARAM
  obtain ⟨kPt, hk512, hkEq⟩ := hPtFixed
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkEq p).le.trans hk512
  have hWRAM := ramWidthOK_sessionRAMTimeMax_of_timeH hW
  have hSpecs := sessionRedsPhaseSpecs_of_gameAnsBound_zero n
    (dynSessionRAMRedsTight_phaseSpecs_closed hWin hLawPt ⟨kPt, hk512, hkEq⟩ hnMin
      hOK.plain_bound hq32 hWRAM C K Dh encPt encT decT)
  have hEntry := dynSessionRAMRedsTight_entryPhaseSpecs_closed hWin hLawPt ⟨kPt, hk512, hkEq⟩ hnMin
    hOK.plain_bound hq32 hWRAM C K Dh encPt encT decT
  exact sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget B hLawPt hPtLe
    ⟨C, K, Dh, encPt, encT, decT, 0⟩ idA idB s (sessGameAnsBudget ℓ qep)
    (sessGameAnsBudget_pos ℓ qep) (sessGameAnsBudget_le_gameAnsBound hOK.plain_bound qep n)
    (primCapGuard_of_fixed_width ⟨C, K, Dh, encPt, encT, decT, 0⟩ w ⟨kPt, hk512, hkEq⟩)
    hWin hOK.plain_bound hq32 hnMin hW hFitsDA hAq hARAM hSpecs hEntry
    (hCaps hOK.plain_bound hLawPt ⟨kPt, hk512, hkEq⟩ C K Dh encPt encT decT qep q hq32
      w n hWin hnMin hWRAM) hPrep

/-- **Budget-parametric `DynSessionChainTightInLeafClasses B.D_sess ℓ`** from
`DynSessionStaticCapsAt Pt ℓ B` alone. -/
theorem dynSessionChainTight_of_staticCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (B : SessChainBudget)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    DynSessionChainTightInLeafClasses (Pt := Pt) B.D_sess ℓ :=
  dynSessionChainTight_of_relocCaps (SessRelocBudget.ofSessChainBudget B)
    (DynSessionRelocCapsAt.ofStaticCaps hCaps) hPrep

/-- **Policy-Parametric Standalone Session Theorem (Lemma 2):**
given any `P : StageRelocPolicy`, `B : SessRelocBudget P`, and `DynSessionRelocCapsAt Pt ℓ B`,
concludes `SessionSecureAbstractAt (Pt := Pt) B.D_sess ℓ`. -/
theorem sessionSecureAbstractAt_of_relocCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hCaps : DynSessionRelocCapsAt Pt ℓ B)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessionSecureAbstractAt (Pt := Pt) B.D_sess ℓ := by
  intro hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK
  obtain ⟨WF, Kc, hLink⟩ := exists_tightSessionRAMLinkWAbs (Pt := Pt) (ℓ := ℓ)
    hOK.plain_bound hLaw hPtFixed
  exact (sessionSecureAbstractAt_of_tightLink_and_dynChain B.D_sess WF Kc
    (hLink := fun _ _ _ => hLink)
    (hDyn := fun _ => dynSessionChainTight_of_relocCaps B hCaps hPrep))
    hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK

/-- **Budget-Parametric Standalone Session Theorem (Lemma 2):**
given any `B : SessChainBudget` and `DynSessionStaticCapsAt Pt ℓ B`, concludes
`SessionSecureAbstractAt (Pt := Pt) B.D_sess ℓ`. -/
theorem sessionSecureAbstractAt_of_staticCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (B : SessChainBudget)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessionSecureAbstractAt (Pt := Pt) B.D_sess ℓ :=
  sessionSecureAbstractAt_of_relocCaps (SessRelocBudget.ofSessChainBudget B)
    (DynSessionRelocCapsAt.ofStaticCaps hCaps) hPrep

/-- **Standalone Session Lemma 2 at `D_sess = 2 ^ 36` (`SessChainBudget.tight36`)**,
parametric solely on `DynSessionStaticCapsAt Pt ℓ .tight36`. -/
theorem sessionSecureAbstractAt_tight36_of_staticCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 36) ℓ :=
  sessionSecureAbstractAt_of_staticCaps .tight36 hCaps

/-- **Concrete `X25519Pt` Standalone Session Lemma 2 at `D_sess = 2 ^ 36`**. -/
theorem sessionSecureAbstractAt_tight36_x25519_of_staticCaps {ℓ : ℕ}
    (hCaps : DynSessionStaticCapsAt X25519Pt ℓ .tight36) :
    SessionSecureAbstractAt (Pt := X25519Pt) (2 ^ 36) ℓ :=
  sessionSecureAbstractAt_tight36_of_staticCaps hCaps

/-! ## §3. Parametric Multi-Session Prefix Chain Theorems (Lemma 3 / CLI) -/

private theorem sessionWireMin_le_nIO_wire {ℓ qep n : ℕ} (hn : sessionWireMin ≤ n) :
    sessionWireMin ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  omega

/-- **Policy-Parametric Multi-Session Prefix Chain Theorem (`SessionPrefixChainInLeafClassesSlack`):**
given any `P : StageRelocPolicy`, `B : SessRelocBudget P`, and `DynSessionRelocCapsAt Pt ℓ B`,
concludes `SessionPrefixChainInLeafClassesSlack B.D_sess ℓ` on `dynSessionRAMFamilyTight`. -/
theorem sessionPrefixChainSlack_of_relocCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hCaps : DynSessionRelocCapsAt Pt ℓ B)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessionPrefixChainInLeafClassesSlack B.D_sess ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_phaseSpecs_zero_reloc B
    (hPhaseSpecsZero := dynSessionRAMRedsTight_prefixPhaseSpecs_zero)
    (hCaps := fun hLaw hPtF C K Dh encPt encT decT _δ hOK qep q _qInst hqInst hq32
        w n _T_ki hWin hnMin hW =>
      hCaps hOK.plain_bound hLaw hPtF C K Dh encPt encT decT qep q hq32 w (sessionIOBound ℓ qep n)
        hWin (sessionWireMin_le_nIO_wire hnMin) (ramWidthOK_sessionRAMTimeMax_io_of_timeH hqInst hW))
    hPrep

/-- **Budget-Parametric Multi-Session Prefix Chain Theorem (`SessionPrefixChainInLeafClassesSlack`):**
given any `B : SessChainBudget` and `DynSessionStaticCapsAt Pt ℓ B`, concludes
`SessionPrefixChainInLeafClassesSlack B.D_sess ℓ` on `dynSessionRAMFamilyTight`. -/
theorem sessionPrefixChainSlack_of_staticCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (B : SessChainBudget)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessionPrefixChainInLeafClassesSlack B.D_sess ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_relocCaps (SessRelocBudget.ofSessChainBudget B)
    (DynSessionRelocCapsAt.ofStaticCaps hCaps) hPrep

/-- **Multi-Session Prefix Chain Theorem at `D_sess = 2 ^ 36` (`SessChainBudget.tight36`)**,
parametric solely on `DynSessionStaticCapsAt Pt ℓ .tight36`. -/
theorem sessionPrefixChainSlack_tight36_of_staticCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessionPrefixChainInLeafClassesSlack (2 ^ 36) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_staticCaps .tight36 hCaps

/-- **Policy-Parametric Packaged `hSessFamSlack` Closer (`SessionLeafFamilySlackHolesAt`):**
directly inhabits the exact `hSessFamSlack` argument of
`ModelTightAdviceClosed.sessLeafMPrimBoundB_tight28_of_sessFamSlack` /
`ModelTightAdviceClosed.modelSecureAbstractAt_28_of_sess` at `D_sess = B.D_sess`. -/
theorem hSessFamSlack_of_relocCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    {P : StageRelocPolicy} (B : SessRelocBudget P)
    (hCaps : DynSessionRelocCapsAt Pt ℓ B)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessionLeafFamilySlackHolesAt Pt B.D_sess ℓ :=
  hSessFamSlack_of_phaseSpecs_zero_reloc B
    (fun _ => dynSessionRAMRedsTight_prefixPhaseSpecs_zero)
    (fun hℓ hLaw hPtF C K Dh encPt encT decT _δ _hOK qep q _qInst hqInst hq32
        w n _T_ki hWin hnMin hW =>
      hCaps hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w (sessionIOBound ℓ qep n)
        hWin (sessionWireMin_le_nIO_wire hnMin) (ramWidthOK_sessionRAMTimeMax_io_of_timeH hqInst hW))
    hPrep

/-- **Budget-Parametric Packaged `hSessFamSlack` Closer (`SessionLeafFamilySlackHolesAt`):**
directly inhabits `ModelTightAdviceClosed.sessLeafMPrimBoundB_tight28_of_sessFamSlack` at
`D_sess = B.D_sess`. -/
theorem hSessFamSlack_of_staticCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (B : SessChainBudget)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessionLeafFamilySlackHolesAt Pt B.D_sess ℓ :=
  hSessFamSlack_of_relocCaps (SessRelocBudget.ofSessChainBudget B)
    (DynSessionRelocCapsAt.ofStaticCaps hCaps) hPrep

/-- **Packaged `hSessFamSlack` Closer at `D_sess = 2 ^ 36` (`SessChainBudget.tight36`)**,
ready for 1-line plug-in to `ModelTightAdviceClosed.sessLeafMPrimBoundB_tight28_of_sessFamSlack` →
`ModelTightAdviceClosed.modelSecureAbstractAt_28_of_sess`. -/
theorem hSessFamSlack_tight36_of_staticCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessionLeafFamilySlackHolesAt Pt (2 ^ 36) ℓ :=
  hSessFamSlack_of_staticCaps .tight36 hCaps

/-- **Policy-Parametric `#67 COMP-SESS-1` (`SessLeafMPrimBoundB D_comp B.D_sess S ℓ`) Closer.** -/
theorem sessLeafMPrimBoundB_of_words_and_relocCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_comp : ℕ) {P : StageRelocPolicy} (B : SessRelocBudget P) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (hCaps : DynSessionRelocCapsAt Pt ℓ B)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp B.D_sess S ℓ :=
  sessLeafMPrimBoundB_of_words_and_phaseSpecs_zero_reloc D_comp B S ℓ hComp
    (fun _ => dynSessionRAMRedsTight_prefixPhaseSpecs_zero)
    (fun hℓ hLaw hPtF C K Dh encPt encT decT _δ _hOK qep q _qInst hqInst hq32
        w n _T_ki hWin hnMin hW =>
      hCaps hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w (sessionIOBound ℓ qep n)
        hWin (sessionWireMin_le_nIO_wire hnMin) (ramWidthOK_sessionRAMTimeMax_io_of_timeH hqInst hW))
    hPrep

/-- **Budget-Parametric `#67 COMP-SESS-1` (`SessLeafMPrimBoundB D_comp B.D_sess S ℓ`) Closer.** -/
theorem sessLeafMPrimBoundB_of_words_and_staticCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_comp : ℕ) (B : SessChainBudget) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : B.refuseInstr + 115000 ≤ 2 * B.tierXS_I ∧ 1048576 ≤ B.tierL_B := by decide) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp B.D_sess S ℓ :=
  sessLeafMPrimBoundB_of_words_and_relocCaps D_comp (SessRelocBudget.ofSessChainBudget B) S ℓ hComp
    (DynSessionRelocCapsAt.ofStaticCaps hCaps) hPrep

/-- **`#67 COMP-SESS-1` (`SessLeafMPrimBoundB D_comp (2 ^ 36) S ℓ`) Closer at `tight36`.** -/
theorem sessLeafMPrimBoundB_tight36_of_words_and_staticCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_comp : ℕ) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp (2 ^ 36) S ℓ :=
  sessLeafMPrimBoundB_of_words_and_staticCaps D_comp .tight36 S ℓ hComp hCaps

/-! ## §4. Generalized Affine / Slope & `RelocTight` 1-Line Integration Closers (`2 ^ 35` & `2 ^ 33`) -/

/-- Generalized affine relocation budget parameterized by `(slopeStep, slopeConst)`, matching
`RelocTight`'s exact per-stage upper bounds:
* `relocTransducer1BitsTight R ≤ red1Bits R + 5372 * red1Len R + 1518` (`3 * 506 = 1518 ≤ 4000`)
* `relocTransducer2BitsTight R ≤ red2Bits R + 5372 * red2Len R + 3036` (`6 * 506 = 3036 ≤ 4000`)
(as well as any tighter site-aware affine slope/constant bound). -/
structure SessAffineBudget (slopeStep slopeConst : ℕ) where
  D_sess : ℕ
  codeSlack : ℕ
  refuseInstr : ℕ
  tierXS_B : ℕ
  tierXS_L : ℕ
  tierXS_I : ℕ
  tierS_B : ℕ
  tierS_L : ℕ
  tierS_I : ℕ
  tierM1_B : ℕ
  tierM1_L : ℕ
  tierM1_I : ℕ
  tierM2_B : ℕ
  tierM2_L : ℕ
  tierM2_I : ℕ
  tierL_B : ℕ
  tierL_L : ℕ
  tierL_I : ℕ
  coin1_M1_I : ℕ
  coin1_M2_I : ℕ
  coin2_S_I : ℕ
  hRefuseCode : 5 * 1048576 + 10000 ≤ codeSlack
  hRefuseInstr : 1048576 + slopeStep * 405 + slopeConst + 127000 ≤ refuseInstr
  hXS_step : tierXS_B + slopeStep * tierXS_L + slopeConst + 500 * 60 + 500 * 24 + 200000 ≤ tierXS_I
  hS_step : tierS_B + slopeStep * tierS_L + slopeConst + 500 * 60 + 500 * 24 + 200000 ≤ tierS_I
  hM1_step : tierM1_B + slopeStep * tierM1_L + slopeConst + 500 * 60 + 500 * 24 + 200000 ≤ tierM1_I
  hM2_step : tierM2_B + slopeStep * tierM2_L + slopeConst + 500 * 60 + 500 * 24 + 200000 ≤ tierM2_I
  hL_step : tierL_B + slopeStep * tierL_L + slopeConst + 500 * 60 + 500 * 24 + 200000 ≤ tierL_I
  hCoin1_M1 : tierM1_B + 10000 * tierM1_L ≤ coin1_M1_I
  hCoin1_M2 : tierM2_B + 10000 * tierM2_L ≤ coin1_M2_I
  hCoin2_S : tierS_B + 10000 * tierS_L ≤ coin2_S_I
  hCodeMax : 5 * tierL_B + 120 + 60 + 24 + 10000 ≤ codeSlack
  hCodeImm : 8 * codeSlack + 4 * 2 ^ 192 + 50000 < immCapC
  hCodeImmCoin : 7 * codeSlack + 5 * tierL_B + 4 * 2 ^ 192 + 50000 < immCapC
  hMono_B : tierXS_B ≤ tierS_B ∧ tierS_B ≤ tierM1_B ∧ tierM1_B ≤ tierM2_B ∧ tierM2_B ≤ tierL_B
  hMono_I : tierXS_I ≤ tierS_I ∧ tierS_I ≤ tierM1_I ∧ tierM1_I ≤ tierM2_I ∧ tierM2_I ≤ tierL_I
  hCloseAdv :
    150000 +
      (refuseInstr + tierM1_I + tierXS_I + tierL_I + tierXS_I + tierS_I + tierXS_I + tierXS_I) +
      500 * (515 + 2 * 65) + 800 + 2 ^ 21 ≤ D_sess
  hCloseCoin1_M1 :
    150000 + refuseInstr + coin1_M1_I + 500 * 60 + 500 * (525 + 2 * 65) + 30000 + 2 ^ 21 ≤ D_sess
  hCloseCoin1_M2 :
    150000 + coin1_M2_I + 500 * 60 + 500 * (525 + 2 * 65) + 30000 + 2 ^ 21 ≤ D_sess
  hCloseCoin2_S :
    150000 + (refuseInstr + tierM1_I + tierXS_I + tierL_I + tierXS_I) + coin2_S_I +
      500 * 60 + 500 * (615 + 2 * 65) + 60000 + 2 ^ 21 ≤ D_sess

/-- Convert a `SessAffineBudget slopeStep slopeConst` into a `SessRelocBudget P` for any
`StageRelocPolicy P` with `P.cost1 R ≤ red1Bits R + slopeStep * red1Len R + slopeConst`. -/
@[expose] def SessAffineBudget.toRelocBudget {slopeStep slopeConst : ℕ}
    (S : SessAffineBudget slopeStep slopeConst)
    (P : StageRelocPolicy)
    (hAff1 : ∀ R : OracleRAMTransducer,
      P.cost1 R ≤ red1Bits R + slopeStep * red1Len R + slopeConst) :
    SessRelocBudget P where
  D_sess := S.D_sess
  codeSlack := S.codeSlack
  refuseInstr := S.refuseInstr
  tierXS_B := S.tierXS_B
  tierXS_I := S.tierXS_I
  tierS_B := S.tierS_B
  tierS_I := S.tierS_I
  tierM1_B := S.tierM1_B
  tierM1_I := S.tierM1_I
  tierM2_B := S.tierM2_B
  tierM2_I := S.tierM2_I
  tierL_B := S.tierL_B
  tierL_I := S.tierL_I
  coin1_M1_I := S.coin1_M1_I
  coin1_M2_I := S.coin1_M2_I
  coin2_S_I := S.coin2_S_I
  hRefuseCode := S.hRefuseCode
  hRefuseInstr := fun R hB hL => by
    have h1 := hAff1 R
    have h2 : slopeStep * red1Len R ≤ slopeStep * 405 := Nat.mul_le_mul_left slopeStep hL
    have h3 := S.hRefuseInstr
    omega
  hCodeMax := S.hCodeMax
  hCodeImm := S.hCodeImm
  hCodeImmCoin := S.hCodeImmCoin
  hMono_B := S.hMono_B
  hMono_I := S.hMono_I
  hCloseAdv := S.hCloseAdv
  hCloseCoin1_M1 := S.hCloseCoin1_M1
  hCloseCoin1_M2 := S.hCloseCoin1_M2
  hCloseCoin2_S := S.hCloseCoin2_S

/-- Lift a `SessRedsStaticCapsAt B` bundle to `SessRedsRelocCapsAt P (S.toRelocBudget P hAff1)`
under affine relocation bounds `P.cost{1,2} R ≤ red{1,2}Bits R + slopeStep * red{1,2}Len R + slopeConst`. -/
theorem SessAffineBudget.liftStaticCaps {slopeStep slopeConst : ℕ}
    (S : SessAffineBudget slopeStep slopeConst)
    (P : StageRelocPolicy)
    (hAff1 : ∀ R : OracleRAMTransducer,
      P.cost1 R ≤ red1Bits R + slopeStep * red1Len R + slopeConst)
    (hAff2 : ∀ R : TwoStageRAMTransducer,
      P.cost2 R ≤ red2Bits R + slopeStep * red2Len R + slopeConst)
    {B : SessChainBudget} {qep q : ℕ} {D : SessionRAMReds}
    (hXS : B.tierXS_B ≤ S.tierXS_B ∧ B.tierXS_L ≤ S.tierXS_L)
    (hS : B.tierS_B ≤ S.tierS_B ∧ B.tierS_L ≤ S.tierS_L)
    (hM1 : B.tierM1_B ≤ S.tierM1_B ∧ B.tierM1_L ≤ S.tierM1_L)
    (hM2 : B.tierM2_B ≤ S.tierM2_B ∧ B.tierM2_L ≤ S.tierM2_L)
    (hL : B.tierL_B ≤ S.tierL_B ∧ B.tierL_L ≤ S.tierL_L)
    (hCaps : SessRedsStaticCapsAt B qep q D) :
    SessRedsRelocCapsAt P (S.toRelocBudget P hAff1) qep q D := by
  have mk1 : ∀ {b₀ l₀ b l capI : ℕ} {R : OracleRAMTransducer},
      b₀ ≤ b → l₀ ≤ l →
      b + slopeStep * l + slopeConst + 500 * 60 + 500 * 24 + 200000 ≤ capI →
      Red1StaticCap b₀ l₀ R → Red1RelocCap P b capI R := fun {_ _ b l _} {R} hb hl hStep hR => by
    have hs := hAff1 R
    have hm : slopeStep * red1Len R ≤ slopeStep * l := Nat.mul_le_mul_left slopeStep (hR.2.trans hl)
    have hrb : red1Bits R ≤ b := hR.1.trans hb
    exact ⟨hrb, by omega⟩
  have mk1C : ∀ {b₀ l₀ b l capI : ℕ} {R : OracleRAMTransducer},
      b₀ ≤ b → l₀ ≤ l → b + 10000 * l ≤ capI →
      Red1StaticCap b₀ l₀ R → Red1CoinCap b capI R := fun {_ _ b l _} {R} hb hl hC hR => by
    have hrb : red1Bits R ≤ b := hR.1.trans hb
    have hrl : red1Len R ≤ l := hR.2.trans hl
    exact ⟨hrb, by omega⟩
  have mk2 : ∀ {b₀ l₀ b l capI : ℕ} {R : TwoStageRAMTransducer},
      b₀ ≤ b → l₀ ≤ l →
      b + slopeStep * l + slopeConst + 500 * 60 + 500 * 24 + 200000 ≤ capI →
      Red2StaticCap b₀ l₀ R → Red2RelocCap P b capI R := fun {_ _ b l _} {R} hb hl hStep hR => by
    have hs := hAff2 R
    have hm : slopeStep * red2Len R ≤ slopeStep * l := Nat.mul_le_mul_left slopeStep (hR.2.trans hl)
    have hrb : red2Bits R ≤ b := hR.1.trans hb
    exact ⟨hrb, by omega⟩
  have mk2C : ∀ {b₀ l₀ b l capI : ℕ} {R : TwoStageRAMTransducer},
      b₀ ≤ b → l₀ ≤ l → b + 10000 * l ≤ capI →
      Red2StaticCap b₀ l₀ R → Red2CoinCap b capI R := fun {_ _ b l _} {R} hb hl hC hR => by
    have hrb : red2Bits R ≤ b := hR.1.trans hb
    have hrl : red2Len R ≤ l := hR.2.trans hl
    exact ⟨hrb, by omega⟩
  exact
    { spkLeakRed := mk1 hM1.1 hM1.2 S.hM1_step hCaps.spkLeakRed
      spkLeakRedU := mk1 hXS.1 hXS.2 S.hXS_step hCaps.spkLeakRedU
      hop2PrgRedK := fun j hj => mk1C hM2.1 hM2.2 S.hCoin1_M2 (hCaps.hop2PrgRedK j hj)
      hop2PrfRedK := fun j hj => mk1 hM2.1 hM2.2 S.hM2_step (hCaps.hop2PrfRedK j hj)
      challSim := mk1 hXS.1 hXS.2 S.hXS_step hCaps.challSim
      privRedB := fun i hi => mk1 hXS.1 hXS.2 S.hXS_step (hCaps.privRedB i hi)
      redCKAAuth := fun tL htL => mk1 hM1.1 hM1.2 S.hM1_step (hCaps.redCKAAuth tL htL)
      redPRNGAuth := fun tL t htL ht => mk1 hM1.1 hM1.2 S.hM1_step (hCaps.redPRNGAuth tL t htL ht)
      redFSAuth := fun s la j tL t htL ht hj =>
        mk1 hM1.1 hM1.2 S.hM1_step (hCaps.redFSAuth s la j tL t htL ht hj)
      redCKAPriv := fun tL i hi htL => mk1 hM1.1 hM1.2 S.hM1_step (hCaps.redCKAPriv tL i hi htL)
      redCKAPrivU := fun tL i hi htL => mk1 hM1.1 hM1.2 S.hM1_step (hCaps.redCKAPrivU tL i hi htL)
      redPRNGPriv := fun tL i hi htL => mk1 hM1.1 hM1.2 S.hM1_step (hCaps.redPRNGPriv tL i hi htL)
      redFSPriv := fun i hi => mk1 hM1.1 hM1.2 S.hM1_step (hCaps.redFSPriv i hi)
      redFSPrivCoin := fun i hi => mk1 hM1.1 hM1.2 S.hM1_step (hCaps.redFSPrivCoin i hi)
      pubRed := mk1 hXS.1 hXS.2 S.hXS_step hCaps.pubRed
      prgRedZero := fun m hm => mk2C hS.1 hS.2 S.hCoin2_S (hCaps.prgRedZero m hm)
      multiRed := fun la => mk2 hS.1 hS.2 S.hS_step (hCaps.multiRed la)
      slotSaltRed := fun m hm => mk1 hXS.1 hXS.2 S.hXS_step (hCaps.slotSaltRed m hm)
      lSaltRed := mk1 hXS.1 hXS.2 S.hXS_step hCaps.lSaltRed
      slotWireRed := fun m hm => mk1 hXS.1 hXS.2 S.hXS_step (hCaps.slotWireRed m hm)
      lWireRed := mk1 hXS.1 hXS.2 S.hXS_step hCaps.lWireRed
      prgRedAuth := fun m hm => mk2C hS.1 hS.2 S.hCoin2_S (hCaps.prgRedAuth m hm)
      multiRedAuth := fun la => mk2 hS.1 hS.2 S.hS_step (hCaps.multiRedAuth la)
      simFig8 := mk1 hM1.1 hM1.2 S.hM1_step hCaps.simFig8
      simDeliverForge := mk1 hM1.1 hM1.2 S.hM1_step hCaps.simDeliverForge
      epoch0Red := mk1C hM1.1 hM1.2 S.hCoin1_M1 hCaps.epoch0Red
      uniformStartRed := mk1C hM1.1 hM1.2 S.hCoin1_M1 hCaps.uniformStartRed
      challSimDF := mk1 hXS.1 hXS.2 S.hXS_step hCaps.challSimDF
      B_cka := fun tL t ht hAdm => mk1 hM1.1 hM1.2 S.hM1_step (hCaps.B_cka tL t ht hAdm)
      B_prng := fun tL t ht hAdm => mk1 hM1.1 hM1.2 S.hM1_step (hCaps.B_prng tL t ht hAdm)
      B_fs := fun s la j tL t hj ht hAdm =>
        mk1 hM2.1 hM2.2 S.hM2_step (hCaps.B_fs s la j tL t hj ht hAdm)
      B_cka_u := fun tL par htL => mk1 hM1.1 hM1.2 S.hM1_step (hCaps.B_cka_u tL par htL)
      B_prng_u := fun tL par t htL ht =>
        mk1 hM1.1 hM1.2 S.hM1_step (hCaps.B_prng_u tL par t htL ht)
      B_fs_u := fun s la j tL par t htL ht hj =>
        mk1 hL.1 hL.2 S.hL_step (hCaps.B_fs_u s la j tL par t htL ht hj) }

/-- **Immediate `D_sess = 2 ^ 35` (`4` GiB) affine budget matching `RelocTight`'s exact
`relocTransducer{1,2}BitsTight ≤ red{1,2}Bits + 5372 * red{1,2}Len + 4000` bound**
(`1518 ≤ 4000` for 3-phase `step1`, `3036 ≤ 4000` for 6-phase `step2`) on the **exact same**
`(B, L)` tier caps as `SessChainBudget.tight36` (ZERO new per-reduction proofs required!). -/
@[expose] def SessAffineBudget.tight35_5372_4000 : SessAffineBudget 5372 4000 where
  D_sess := 2 ^ 35
  codeSlack := 2 ^ 58
  refuseInstr := 3500000
  tierXS_B := 100000000
  tierXS_L := 140000
  tierXS_I := 860000000
  tierS_B := 180000000
  tierS_L := 300000
  tierS_I := 1800000000
  tierM1_B := 900000000
  tierM1_L := 1560000
  tierM1_I := 9300000000
  tierM2_B := 1400000000
  tierM2_L := 2600000
  tierM2_I := 15400000000
  tierL_B := 1700000000
  tierL_L := 3250000
  tierL_I := 19200000000
  coin1_M1_I := 16500000000
  coin1_M2_I := 27400000000
  coin2_S_I := 3180000000
  hRefuseCode := by norm_num
  hRefuseInstr := by norm_num
  hXS_step := by norm_num
  hS_step := by norm_num
  hM1_step := by norm_num
  hM2_step := by norm_num
  hL_step := by norm_num
  hCoin1_M1 := by norm_num
  hCoin1_M2 := by norm_num
  hCoin2_S := by norm_num
  hCodeMax := by norm_num
  hCodeImm := by norm_num [immCapC]
  hCodeImmCoin := by norm_num [immCapC]
  hMono_B := by norm_num
  hMono_I := by norm_num
  hCloseAdv := by norm_num
  hCloseCoin1_M1 := by norm_num
  hCloseCoin1_M2 := by norm_num
  hCloseCoin2_S := by norm_num

/-- **Generalized affine-budget Lemma 2 closer** for any `SessAffineBudget slopeStep slopeConst`
and compatible `StageRelocPolicy P`. -/
theorem sessionSecureAbstractAt_of_affineBudget {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ slopeStep slopeConst : ℕ}
    (S : SessAffineBudget slopeStep slopeConst)
    (P : StageRelocPolicy)
    (hAff1 : ∀ R : OracleRAMTransducer,
      P.cost1 R ≤ red1Bits R + slopeStep * red1Len R + slopeConst)
    (hAff2 : ∀ R : TwoStageRAMTransducer,
      P.cost2 R ≤ red2Bits R + slopeStep * red2Len R + slopeConst)
    {B : SessChainBudget}
    (hXS : B.tierXS_B ≤ S.tierXS_B ∧ B.tierXS_L ≤ S.tierXS_L)
    (hS : B.tierS_B ≤ S.tierS_B ∧ B.tierS_L ≤ S.tierS_L)
    (hM1 : B.tierM1_B ≤ S.tierM1_B ∧ B.tierM1_L ≤ S.tierM1_L)
    (hM2 : B.tierM2_B ≤ S.tierM2_B ∧ B.tierM2_L ≤ S.tierM2_L)
    (hL : B.tierL_B ≤ S.tierL_B ∧ B.tierL_L ≤ S.tierL_L)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : S.refuseInstr + 115000 ≤ 2 * S.tierXS_I ∧ 1048576 ≤ S.tierL_B := by decide) :
    SessionSecureAbstractAt (Pt := Pt) S.D_sess ℓ :=
  sessionSecureAbstractAt_of_relocCaps (S.toRelocBudget P hAff1)
    (fun hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM =>
      S.liftStaticCaps P hAff1 hAff2 hXS hS hM1 hM2 hL
        (hCaps hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM))
    hPrep

/-- **Generalized affine-budget multi-session prefix chain closer** for any
`SessAffineBudget slopeStep slopeConst` and compatible `StageRelocPolicy P`. -/
theorem sessionPrefixChainSlack_of_affineBudget {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ slopeStep slopeConst : ℕ}
    (S : SessAffineBudget slopeStep slopeConst)
    (P : StageRelocPolicy)
    (hAff1 : ∀ R : OracleRAMTransducer,
      P.cost1 R ≤ red1Bits R + slopeStep * red1Len R + slopeConst)
    (hAff2 : ∀ R : TwoStageRAMTransducer,
      P.cost2 R ≤ red2Bits R + slopeStep * red2Len R + slopeConst)
    {B : SessChainBudget}
    (hXS : B.tierXS_B ≤ S.tierXS_B ∧ B.tierXS_L ≤ S.tierXS_L)
    (hS : B.tierS_B ≤ S.tierS_B ∧ B.tierS_L ≤ S.tierS_L)
    (hM1 : B.tierM1_B ≤ S.tierM1_B ∧ B.tierM1_L ≤ S.tierM1_L)
    (hM2 : B.tierM2_B ≤ S.tierM2_B ∧ B.tierM2_L ≤ S.tierM2_L)
    (hL : B.tierL_B ≤ S.tierL_B ∧ B.tierL_L ≤ S.tierL_L)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : S.refuseInstr + 115000 ≤ 2 * S.tierXS_I ∧ 1048576 ≤ S.tierL_B := by decide) :
    SessionPrefixChainInLeafClassesSlack S.D_sess ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_relocCaps (S.toRelocBudget P hAff1)
    (fun hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM =>
      S.liftStaticCaps P hAff1 hAff2 hXS hS hM1 hM2 hL
        (hCaps hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM))
    hPrep

/-- **Generalized affine-budget `hSessFamSlack` closer** for any
`SessAffineBudget slopeStep slopeConst` and compatible `StageRelocPolicy P`. -/
theorem hSessFamSlack_of_affineBudget {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ slopeStep slopeConst : ℕ}
    (S : SessAffineBudget slopeStep slopeConst)
    (P : StageRelocPolicy)
    (hAff1 : ∀ R : OracleRAMTransducer,
      P.cost1 R ≤ red1Bits R + slopeStep * red1Len R + slopeConst)
    (hAff2 : ∀ R : TwoStageRAMTransducer,
      P.cost2 R ≤ red2Bits R + slopeStep * red2Len R + slopeConst)
    {B : SessChainBudget}
    (hXS : B.tierXS_B ≤ S.tierXS_B ∧ B.tierXS_L ≤ S.tierXS_L)
    (hS : B.tierS_B ≤ S.tierS_B ∧ B.tierS_L ≤ S.tierS_L)
    (hM1 : B.tierM1_B ≤ S.tierM1_B ∧ B.tierM1_L ≤ S.tierM1_L)
    (hM2 : B.tierM2_B ≤ S.tierM2_B ∧ B.tierM2_L ≤ S.tierM2_L)
    (hL : B.tierL_B ≤ S.tierL_B ∧ B.tierL_L ≤ S.tierL_L)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : S.refuseInstr + 115000 ≤ 2 * S.tierXS_I ∧ 1048576 ≤ S.tierL_B := by decide) :
    SessionLeafFamilySlackHolesAt Pt S.D_sess ℓ :=
  hSessFamSlack_of_relocCaps (S.toRelocBudget P hAff1)
    (fun hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM =>
      S.liftStaticCaps P hAff1 hAff2 hXS hS hM1 hM2 hL
        (hCaps hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM))
    hPrep

/-- **Generalized slope-budget Lemma 2 closer** for any `SessSlopeBudget slopeStep`. -/
theorem sessionSecureAbstractAt_of_slopeBudget {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ slopeStep : ℕ}
    (S : SessSlopeBudget slopeStep)
    (P : StageRelocPolicy)
    (hSlope1 : ∀ R : OracleRAMTransducer, P.cost1 R ≤ red1Bits R + slopeStep * red1Len R)
    (hSlope2 : ∀ R : TwoStageRAMTransducer, P.cost2 R ≤ red2Bits R + slopeStep * red2Len R)
    {B : SessChainBudget}
    (hXS : B.tierXS_B ≤ S.tierXS_B ∧ B.tierXS_L ≤ S.tierXS_L)
    (hS : B.tierS_B ≤ S.tierS_B ∧ B.tierS_L ≤ S.tierS_L)
    (hM1 : B.tierM1_B ≤ S.tierM1_B ∧ B.tierM1_L ≤ S.tierM1_L)
    (hM2 : B.tierM2_B ≤ S.tierM2_B ∧ B.tierM2_L ≤ S.tierM2_L)
    (hL : B.tierL_B ≤ S.tierL_B ∧ B.tierL_L ≤ S.tierL_L)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : S.refuseInstr + 115000 ≤ 2 * S.tierXS_I ∧ 1048576 ≤ S.tierL_B := by decide) :
    SessionSecureAbstractAt (Pt := Pt) S.D_sess ℓ :=
  sessionSecureAbstractAt_of_relocCaps (S.toRelocBudget P hSlope1)
    (fun hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM =>
      S.liftStaticCaps P hSlope1 hSlope2 hXS hS hM1 hM2 hL
        (hCaps hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM))
    hPrep

/-- **Generalized slope-budget multi-session prefix chain closer** for any `SessSlopeBudget slopeStep`. -/
theorem sessionPrefixChainSlack_of_slopeBudget {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ slopeStep : ℕ}
    (S : SessSlopeBudget slopeStep)
    (P : StageRelocPolicy)
    (hSlope1 : ∀ R : OracleRAMTransducer, P.cost1 R ≤ red1Bits R + slopeStep * red1Len R)
    (hSlope2 : ∀ R : TwoStageRAMTransducer, P.cost2 R ≤ red2Bits R + slopeStep * red2Len R)
    {B : SessChainBudget}
    (hXS : B.tierXS_B ≤ S.tierXS_B ∧ B.tierXS_L ≤ S.tierXS_L)
    (hS : B.tierS_B ≤ S.tierS_B ∧ B.tierS_L ≤ S.tierS_L)
    (hM1 : B.tierM1_B ≤ S.tierM1_B ∧ B.tierM1_L ≤ S.tierM1_L)
    (hM2 : B.tierM2_B ≤ S.tierM2_B ∧ B.tierM2_L ≤ S.tierM2_L)
    (hL : B.tierL_B ≤ S.tierL_B ∧ B.tierL_L ≤ S.tierL_L)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : S.refuseInstr + 115000 ≤ 2 * S.tierXS_I ∧ 1048576 ≤ S.tierL_B := by decide) :
    SessionPrefixChainInLeafClassesSlack S.D_sess ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_relocCaps (S.toRelocBudget P hSlope1)
    (fun hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM =>
      S.liftStaticCaps P hSlope1 hSlope2 hXS hS hM1 hM2 hL
        (hCaps hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM))
    hPrep

/-- **Generalized slope-budget `hSessFamSlack` closer** for any `SessSlopeBudget slopeStep`. -/
theorem hSessFamSlack_of_slopeBudget {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ slopeStep : ℕ}
    (S : SessSlopeBudget slopeStep)
    (P : StageRelocPolicy)
    (hSlope1 : ∀ R : OracleRAMTransducer, P.cost1 R ≤ red1Bits R + slopeStep * red1Len R)
    (hSlope2 : ∀ R : TwoStageRAMTransducer, P.cost2 R ≤ red2Bits R + slopeStep * red2Len R)
    {B : SessChainBudget}
    (hXS : B.tierXS_B ≤ S.tierXS_B ∧ B.tierXS_L ≤ S.tierXS_L)
    (hS : B.tierS_B ≤ S.tierS_B ∧ B.tierS_L ≤ S.tierS_L)
    (hM1 : B.tierM1_B ≤ S.tierM1_B ∧ B.tierM1_L ≤ S.tierM1_L)
    (hM2 : B.tierM2_B ≤ S.tierM2_B ∧ B.tierM2_L ≤ S.tierM2_L)
    (hL : B.tierL_B ≤ S.tierL_B ∧ B.tierL_L ≤ S.tierL_L)
    (hCaps : DynSessionStaticCapsAt Pt ℓ B)
    (hPrep : S.refuseInstr + 115000 ≤ 2 * S.tierXS_I ∧ 1048576 ≤ S.tierL_B := by decide) :
    SessionLeafFamilySlackHolesAt Pt S.D_sess ℓ :=
  hSessFamSlack_of_relocCaps (S.toRelocBudget P hSlope1)
    (fun hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM =>
      S.liftStaticCaps P hSlope1 hSlope2 hXS hS hM1 hM2 hL
        (hCaps hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM))
    hPrep

/-- **1-Line `RelocTight` → `D_sess = 2 ^ 35` (`4` GiB) Standalone Lemma 2 Closer**
on the exact same `DynSessionStaticCapsAt Pt ℓ .tight36` caps (ZERO new per-reduction proofs!). -/
theorem sessionSecureAbstractAt_tight35_of_relocPolicy_and_tight36Caps {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (P : StageRelocPolicy)
    (hAff1 : ∀ R : OracleRAMTransducer, P.cost1 R ≤ red1Bits R + 5372 * red1Len R + 4000)
    (hAff2 : ∀ R : TwoStageRAMTransducer, P.cost2 R ≤ red2Bits R + 5372 * red2Len R + 4000)
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 35) ℓ :=
  sessionSecureAbstractAt_of_affineBudget SessAffineBudget.tight35_5372_4000 P hAff1 hAff2
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hCaps

/-- **1-Line `RelocTight` → `D_sess = 2 ^ 35` (`4` GiB) Multi-Session Prefix Chain Closer**
on the exact same `DynSessionStaticCapsAt Pt ℓ .tight36` caps. -/
theorem sessionPrefixChainSlack_tight35_of_relocPolicy_and_tight36Caps {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (P : StageRelocPolicy)
    (hAff1 : ∀ R : OracleRAMTransducer, P.cost1 R ≤ red1Bits R + 5372 * red1Len R + 4000)
    (hAff2 : ∀ R : TwoStageRAMTransducer, P.cost2 R ≤ red2Bits R + 5372 * red2Len R + 4000)
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessionPrefixChainInLeafClassesSlack (2 ^ 35) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_affineBudget SessAffineBudget.tight35_5372_4000 P hAff1 hAff2
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hCaps

/-- **1-Line `RelocTight` → `D_sess = 2 ^ 35` (`4` GiB) Packaged `hSessFamSlack` Closer**
on the exact same `DynSessionStaticCapsAt Pt ℓ .tight36` caps. -/
theorem hSessFamSlack_tight35_of_relocPolicy_and_tight36Caps {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (P : StageRelocPolicy)
    (hAff1 : ∀ R : OracleRAMTransducer, P.cost1 R ≤ red1Bits R + 5372 * red1Len R + 4000)
    (hAff2 : ∀ R : TwoStageRAMTransducer, P.cost2 R ≤ red2Bits R + 5372 * red2Len R + 4000)
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessionLeafFamilySlackHolesAt Pt (2 ^ 35) ℓ :=
  hSessFamSlack_of_affineBudget SessAffineBudget.tight35_5372_4000 P hAff1 hAff2
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hCaps

/-- **1-Line Site-Aware `RelocTight` → `D_sess = 2 ^ 33` (`1` GiB) Standalone Lemma 2 Closer.** -/
theorem sessionSecureAbstractAt_tight33_of_relocPolicy {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (P : StageRelocPolicy)
    (hRefuse : ∀ R : OracleRAMTransducer,
      red1Bits R < 1048576 → red1Len R ≤ 405 → P.cost1 R + 127000 ≤ 3500000)
    (hCaps : DynSessionRelocCapsAt Pt ℓ (SessRelocBudget.mkTight33 P hRefuse)) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 33) ℓ :=
  sessionSecureAbstractAt_of_relocCaps (SessRelocBudget.mkTight33 P hRefuse) hCaps
    ⟨by dsimp only [SessRelocBudget.mkTight33]; decide,
     by dsimp only [SessRelocBudget.mkTight33]; decide⟩

/-- **1-Line Site-Aware `RelocTight` → `D_sess = 2 ^ 33` (`1` GiB) Multi-Session Prefix Chain Closer.** -/
theorem sessionPrefixChainSlack_tight33_of_relocPolicy {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (P : StageRelocPolicy)
    (hRefuse : ∀ R : OracleRAMTransducer,
      red1Bits R < 1048576 → red1Len R ≤ 405 → P.cost1 R + 127000 ≤ 3500000)
    (hCaps : DynSessionRelocCapsAt Pt ℓ (SessRelocBudget.mkTight33 P hRefuse)) :
    SessionPrefixChainInLeafClassesSlack (2 ^ 33) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_relocCaps (SessRelocBudget.mkTight33 P hRefuse) hCaps
    ⟨by dsimp only [SessRelocBudget.mkTight33]; decide,
     by dsimp only [SessRelocBudget.mkTight33]; decide⟩

/-- **1-Line Site-Aware `RelocTight` → `D_sess = 2 ^ 33` (`1` GiB) Packaged `hSessFamSlack` Closer.** -/
theorem hSessFamSlack_tight33_of_relocPolicy {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (P : StageRelocPolicy)
    (hRefuse : ∀ R : OracleRAMTransducer,
      red1Bits R < 1048576 → red1Len R ≤ 405 → P.cost1 R + 127000 ≤ 3500000)
    (hCaps : DynSessionRelocCapsAt Pt ℓ (SessRelocBudget.mkTight33 P hRefuse)) :
    SessionLeafFamilySlackHolesAt Pt (2 ^ 33) ℓ :=
  hSessFamSlack_of_relocCaps (SessRelocBudget.mkTight33 P hRefuse) hCaps
    ⟨by dsimp only [SessRelocBudget.mkTight33]; decide,
     by dsimp only [SessRelocBudget.mkTight33]; decide⟩

/-! ## §5. Zero-Hypothesis End-to-End Smoke Test (`legacy60`) -/

/-- Closed `0`-hypothesis `DynSessionStaticCapsAt Pt ℓ .legacy60` witness derived directly from
`BankedSessionSpecsAll.dynSessionRAMRedsTight_phaseSpecs_closed`. -/
theorem dynSessionStaticCapsAt_legacy60_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    DynSessionStaticCapsAt Pt ℓ .legacy60 :=
  fun hℓ hLaw hPtF C K Dh encPt encT decT _qep _q hq32 _w _n_red hWin hnMin hWRAM =>
    sessRedsStaticCapsAt_legacy60_of_phaseSpecs
      (dynSessionRAMRedsTight_phaseSpecs_closed hWin hLaw hPtF hnMin hℓ hq32 hWRAM
        C K Dh encPt encT decT)

/-- Closed `0`-hypothesis end-to-end smoke test verifying that BOTH `sessionSecureAbstractAt_of_staticCaps`
(Lemma 2) AND `hSessFamSlack_of_staticCaps` (Lemma 3 / CLI) instantiate cleanly at `legacy60` (`2 ^ 60`). -/
theorem tightAdviceChainWire_smoke_legacy60 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 60) ℓ ∧
    SessionLeafFamilySlackHolesAt Pt (2 ^ 60) ℓ :=
  ⟨sessionSecureAbstractAt_of_staticCaps .legacy60 (dynSessionStaticCapsAt_legacy60_closed ℓ),
   hSessFamSlack_of_staticCaps .legacy60 (dynSessionStaticCapsAt_legacy60_closed ℓ)⟩

end Computational.Proofs.WordRAM.Session.TightAdviceChainWire
