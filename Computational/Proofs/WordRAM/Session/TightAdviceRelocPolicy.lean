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
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight, relocTransducer1BitsTight, relocTransducer2BitsTight appear in public policy and site-aware cap helpers
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import advQuerySitesAux and advHaltSitesAux appear in public site-aware relocation cap helpers
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMFamilyTight appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import Red1StaticCap, Red2StaticCap, SessChainBudget, red1Bits, red1Len, red2Bits, red2Len appear in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy -- proof-setup: allow-public-import StageRelocPolicy, SessRelocBudget, Red1RelocCap, Red2RelocCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainWire -- proof-setup: allow-public-import DynSessionRelocCapsAt, DynSessionStaticCapsAt, SessionLeafFamilySlackHolesAt, SessAffineBudget appear in public signatures

/-!
# `RelocTight` → `TightAdviceChainPolicy.StageRelocPolicy` Bridge (`TightAdviceRelocPolicy`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Computational/Specifications/` or `Computational/Theorems/`).

Instantiates `TightAdviceChainPolicy.StageRelocPolicy` with the site-aware `< immCapC` relocation
bit bounds from `RelocTight.{step1MkCode_instrBits_tight, step2MkCodeG_instrBits_tight}`
(`relocTightPolicy`), delivering:

1. **Immediate `D_sess = 2 ^ 35` (`4` GiB) Session closers on existing `tight36` caps (`§2`):**
   * Proves the universal affine upper bounds
     `relocTightPolicy.cost1 R ≤ red1Bits R + 5372 * red1Len R + 1518` and
     `relocTightPolicy.cost2 R ≤ red2Bits R + 5372 * red2Len R + 3036` (`≤ ... + 4000`).
   * Feeds `relocTightPolicy` into `TightAdviceChainWire.{sessionSecureAbstractAt,
     sessionPrefixChainSlack, hSessFamSlack}_tight35_of_relocPolicy_and_tight36Caps` (and
     `sessLeafMPrimBoundB_tight35_of_words_and_tight36Caps`), dropping Session advice from
     `2 ^ 36` (`8` GiB) to **`2 ^ 35` (`4` GiB)** with **zero** new per-reduction proofs.
2. **Site-aware `443`-slope `D_sess = 2 ^ 33` (`1` GiB) ready bridge (`§3`):**
   * Proves `relocTightPolicy_hRefuse_tight33` (`1048575 + 5372 * 405 + 1518 + 127000 ≤ 3500000`)
     to instantiate `sessRelocBudget_tight33 : SessRelocBudget relocTightPolicy`.
   * Exports `red1RelocCap_relocTight_of_sites` / `red2RelocCap_relocTight_of_sites` (slope `443`,
     query-site weight `4929`, halt-site weight `1409`) and the `2 ^ 33` closers
     `{sessionSecureAbstractAt, sessionPrefixChainSlack, hSessFamSlack}_tight33_of_relocCaps` and
     `sessLeafMPrimBoundB_tight33_of_words_and_relocCaps`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy

open _root_.CryptoGames.RFC7748 (X25519Pt)
open _root_.CryptoVerification.E2E.Abstract (SessionSecureAbstractAt)
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMInstr RAMProgram RAMWordWindow
  TwoStageRAMTransducer ramProgramBits)
open _root_.SignalPqxdh (Setup)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
  (SessionPrefixChainInLeafClassesSlack)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessLeafMPrimBoundB)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack
  (CompiledHaltedPrefixWordsForNative)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
  (relocPhaseBitsTight relocTransducer1BitsTight relocTransducer2BitsTight
   step1MkCode_instrBits_tight step2MkCodeG_instrBits_tight)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMFamilyTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget
  (red1Bits red1Len red2Bits red2Len)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy
  (Red1RelocCap Red2RelocCap SessRelocBudget StageRelocPolicy)
open Computational.Proofs.WordRAM.Session.TightAdviceChainWire
  (DynSessionRelocCapsAt DynSessionStaticCapsAt SessAffineBudget SessionLeafFamilySlackHolesAt
   hSessFamSlack_tight33_of_relocPolicy hSessFamSlack_tight35_of_relocPolicy_and_tight36Caps
   sessLeafMPrimBoundB_of_words_and_relocCaps sessionPrefixChainSlack_tight33_of_relocPolicy
   sessionPrefixChainSlack_tight35_of_relocPolicy_and_tight36Caps
   sessionSecureAbstractAt_tight33_of_relocPolicy
   sessionSecureAbstractAt_tight35_of_relocPolicy_and_tight36Caps)

/-! ## §1. Concrete `StageRelocPolicy` Backed by `RelocTight` -/

private theorem advQH_len_le {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)),
      (advQuerySitesAux pc xs).length + (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, x :: rest => by
      have ih := advQH_len_le (pc + 1) rest
      cases x <;> simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons] <;> omega

/-- Universal site-free upper bound on `relocPhaseBitsTight` (`443 + 4929 = 5372` slope). -/
theorem relocPhaseBitsTight_le_5372 {r₀ : ℕ} (p : RAMProgram r₀) :
    relocPhaseBitsTight p ≤ ramProgramBits p + 5372 * p.length + 506 := by
  have hQH := advQH_len_le 0 p
  dsimp only [relocPhaseBitsTight]
  omega

/-- Universal site-free upper bound on `relocTransducer1BitsTight` (`3 * 506 = 1518`). -/
theorem relocTransducer1BitsTight_le_5372 (R : OracleRAMTransducer) :
    relocTransducer1BitsTight R ≤ red1Bits R + 5372 * red1Len R + 1518 := by
  have h1 := relocPhaseBitsTight_le_5372 R.initP
  have h2 := relocPhaseBitsTight_le_5372 R.handleP
  have h3 := relocPhaseBitsTight_le_5372 R.finishP
  dsimp only [relocTransducer1BitsTight, red1Bits, red1Len]
  omega

/-- Universal site-free upper bound on `relocTransducer2BitsTight` (`6 * 506 = 3036`). -/
theorem relocTransducer2BitsTight_le_5372 (R : TwoStageRAMTransducer) :
    relocTransducer2BitsTight R ≤ red2Bits R + 5372 * red2Len R + 3036 := by
  have h1 := relocPhaseBitsTight_le_5372 R.initP
  have h2 := relocPhaseBitsTight_le_5372 R.handlePreP
  have h3 := relocPhaseBitsTight_le_5372 R.resumeP
  have h4 := relocPhaseBitsTight_le_5372 R.handlePostP
  have h5 := relocPhaseBitsTight_le_5372 R.chDoneP
  have h6 := relocPhaseBitsTight_le_5372 R.finishP
  dsimp only [relocTransducer2BitsTight, red2Bits, red2Len]
  omega

/-- Concrete `StageRelocPolicy` backed directly by `RelocTight.step1MkCode_instrBits_tight` and
`RelocTight.step2MkCodeG_instrBits_tight` (`relocTransducer1BitsTight` / `relocTransducer2BitsTight`,
slope `443` per body instruction and `≤ 5372` worst-case site-free). -/
@[expose] def relocTightPolicy : StageRelocPolicy where
  cost1 := relocTransducer1BitsTight
  cost2 := relocTransducer2BitsTight
  cost1_tighten _ _ _ _ := rfl
  cost2_tighten _ _ _ _ _ _ _ := rfl
  hStep1 := fun {_ _ _} j G_geom subCodeLen subEntryOff subQRetOff subNumCallers subBitsBound
      subMkCode hE hQ hC hB R hr₀ inMode paMode qFuel hQF hIn b q h m f hEnd hQUp hHD hMid hFlt =>
    step1MkCode_instrBits_tight j G_geom subCodeLen subEntryOff subQRetOff subNumCallers
      subBitsBound subMkCode hE hQ hC hB R hr₀ inMode paMode qFuel hQF hIn b q h m f
      hEnd hQUp hHD hMid hFlt
  hStep2 := fun sharedFuel {_ _ _} j G_geom subCodeLen subEntryOff subQRetOff subNumCallers
      subBitsBound subMkCode hE hQ hC hB R hr₀ inMode paMode qF1 qF2 hQF1 hQF2 hIn b q h m f
      hEnd hQUp hHD hMid hFlt =>
    step2MkCodeG_instrBits_tight sharedFuel j G_geom subCodeLen subEntryOff subQRetOff
      subNumCallers subBitsBound subMkCode hE hQ hC hB R hr₀ inMode paMode qF1 qF2 hQF1 hQF2 hIn
      b q h m f hEnd hQUp hHD hMid hFlt

/-- Affine `(5372, 4000)` upper bound for `relocTightPolicy.cost1`. -/
theorem relocTightPolicy_cost1_le_5372_4000 (R : OracleRAMTransducer) :
    relocTightPolicy.cost1 R ≤ red1Bits R + 5372 * red1Len R + 4000 :=
  (relocTransducer1BitsTight_le_5372 R).trans (by omega)

/-- Affine `(5372, 4000)` upper bound for `relocTightPolicy.cost2`. -/
theorem relocTightPolicy_cost2_le_5372_4000 (R : TwoStageRAMTransducer) :
    relocTightPolicy.cost2 R ≤ red2Bits R + 5372 * red2Len R + 4000 :=
  (relocTransducer2BitsTight_le_5372 R).trans (by omega)

/-! ## §2. Immediate `D_sess = 2 ^ 35` (`4` GiB) Session Closers on Existing `tight36` Caps -/

/-- Concrete `D_sess = 2 ^ 35` (`4` GiB) relocation budget under `relocTightPolicy`, instantiated
from `SessAffineBudget.tight35_5372_4000`. -/
@[expose] def sessRelocBudget_tight35 : SessRelocBudget relocTightPolicy :=
  SessAffineBudget.tight35_5372_4000.toRelocBudget relocTightPolicy
    relocTightPolicy_cost1_le_5372_4000

/-- **Standalone Session Lemma 2 at `D_sess = 2 ^ 35` (`4` GiB)** directly from `tight36` static
caps (`DynSessionStaticCapsAt Pt ℓ .tight36`) with zero new per-reduction proofs. -/
theorem sessionSecureAbstractAt_tight35_of_tight36Caps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 35) ℓ :=
  sessionSecureAbstractAt_tight35_of_relocPolicy_and_tight36Caps relocTightPolicy
    relocTightPolicy_cost1_le_5372_4000 relocTightPolicy_cost2_le_5372_4000 hCaps

/-- **Concrete `X25519Pt` Standalone Session Lemma 2 at `D_sess = 2 ^ 35` (`4` GiB)** directly
from `tight36` static caps. -/
theorem sessionSecureAbstractAt_tight35_x25519_of_tight36Caps {ℓ : ℕ}
    (hCaps : DynSessionStaticCapsAt X25519Pt ℓ .tight36) :
    SessionSecureAbstractAt (Pt := X25519Pt) (2 ^ 35) ℓ :=
  sessionSecureAbstractAt_tight35_of_tight36Caps hCaps

/-- **Multi-Session Prefix Chain Theorem at `D_sess = 2 ^ 35` (`4` GiB)** directly from `tight36`
static caps. -/
theorem sessionPrefixChainSlack_tight35_of_tight36Caps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessionPrefixChainInLeafClassesSlack (2 ^ 35) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_tight35_of_relocPolicy_and_tight36Caps relocTightPolicy
    relocTightPolicy_cost1_le_5372_4000 relocTightPolicy_cost2_le_5372_4000 hCaps

/-- **Packaged `hSessFamSlack` Closer at `D_sess = 2 ^ 35` (`4` GiB)** directly from `tight36`
static caps, ready for 1-line plug-in to `ModelTightAdviceClosed` / CLI. -/
theorem hSessFamSlack_tight35_of_tight36Caps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessionLeafFamilySlackHolesAt Pt (2 ^ 35) ℓ :=
  hSessFamSlack_tight35_of_relocPolicy_and_tight36Caps relocTightPolicy
    relocTightPolicy_cost1_le_5372_4000 relocTightPolicy_cost2_le_5372_4000 hCaps

/-- **`#67 COMP-SESS-1` (`SessLeafMPrimBoundB D_comp (2 ^ 35) S ℓ`) Closer** directly from
`CompiledHaltedPrefixWordsForNative D_comp` and `tight36` static caps. -/
theorem sessLeafMPrimBoundB_tight35_of_words_and_tight36Caps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_comp : ℕ) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (hCaps : DynSessionStaticCapsAt Pt ℓ .tight36) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp (2 ^ 35) S ℓ :=
  sessLeafMPrimBoundB_of_words_and_relocCaps D_comp sessRelocBudget_tight35 S ℓ hComp
    (fun hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM =>
      SessAffineBudget.tight35_5372_4000.liftStaticCaps relocTightPolicy
        relocTightPolicy_cost1_le_5372_4000 relocTightPolicy_cost2_le_5372_4000
        ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
        (hCaps hℓ hLaw hPtF C K Dh encPt encT decT qep q hq32 w n_red hWin hnMin hWRAM))

/-! ## §3. Site-Aware `443`-Slope `D_sess = 2 ^ 33` (`1` GiB) Ready Bridge -/

/-- `refuseCorrB0Transducer` (`red1Bits < 2^20`, `red1Len ≤ 405`) fits under `3,500,000` bits
under `relocTightPolicy` (`1048575 + 5372 * 405 + 1518 + 127000 = 3352753 ≤ 3500000`). -/
theorem relocTightPolicy_hRefuse_tight33 (R : OracleRAMTransducer)
    (hB : red1Bits R < 1048576) (hL : red1Len R ≤ 405) :
    relocTightPolicy.cost1 R + 127000 ≤ 3500000 := by
  have h1 := relocTransducer1BitsTight_le_5372 R
  change relocTransducer1BitsTight R + 127000 ≤ 3500000
  omega

/-- Concrete `D_sess = 2 ^ 33` (`1` GiB) site-aware relocation budget under `relocTightPolicy`
(body slope `443` bits/instr, query-site weight `4929`, halt-site weight `1409`). -/
@[expose] def sessRelocBudget_tight33 : SessRelocBudget relocTightPolicy :=
  SessRelocBudget.mkTight33 relocTightPolicy relocTightPolicy_hRefuse_tight33

/-- Total query-site count across the 3 phases of a 1-stage `OracleRAMTransducer`. -/
@[expose] def red1QSites (R : OracleRAMTransducer) : ℕ :=
  (advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handleP).length +
    (advQuerySitesAux 0 R.finishP).length

/-- Total halt-site count across the 3 phases of a 1-stage `OracleRAMTransducer`. -/
@[expose] def red1HSites (R : OracleRAMTransducer) : ℕ :=
  (advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handleP).length +
    (advHaltSitesAux 0 R.finishP).length

/-- Total query-site count across the 6 phases of a 2-stage `TwoStageRAMTransducer`. -/
@[expose] def red2QSites (R : TwoStageRAMTransducer) : ℕ :=
  (advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handlePreP).length +
    (advQuerySitesAux 0 R.resumeP).length + (advQuerySitesAux 0 R.handlePostP).length +
    (advQuerySitesAux 0 R.chDoneP).length + (advQuerySitesAux 0 R.finishP).length

/-- Total halt-site count across the 6 phases of a 2-stage `TwoStageRAMTransducer`. -/
@[expose] def red2HSites (R : TwoStageRAMTransducer) : ℕ :=
  (advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handlePreP).length +
    (advHaltSitesAux 0 R.resumeP).length + (advHaltSitesAux 0 R.handlePostP).length +
    (advHaltSitesAux 0 R.chDoneP).length + (advHaltSitesAux 0 R.finishP).length

/-- Exact site-aware decomposition of `relocTightPolicy.cost1 R` at body slope `443`. -/
theorem relocTightPolicy_cost1_eq (R : OracleRAMTransducer) :
    relocTightPolicy.cost1 R =
      red1Bits R + 443 * red1Len R + 4929 * red1QSites R + 1409 * red1HSites R + 1518 := by
  dsimp only [relocTightPolicy, relocTransducer1BitsTight, relocPhaseBitsTight,
    red1Bits, red1Len, red1QSites, red1HSites]
  omega

/-- Exact site-aware decomposition of `relocTightPolicy.cost2 R` at body slope `443`. -/
theorem relocTightPolicy_cost2_eq (R : TwoStageRAMTransducer) :
    relocTightPolicy.cost2 R =
      red2Bits R + 443 * red2Len R + 4929 * red2QSites R + 1409 * red2HSites R + 3036 := by
  dsimp only [relocTightPolicy, relocTransducer2BitsTight, relocPhaseBitsTight,
    red2Bits, red2Len, red2QSites, red2HSites]
  omega

/-- Site-aware `Red1RelocCap` helper for `relocTightPolicy` at body slope `443`:
discharges `Red1RelocCap relocTightPolicy capB capI R` from `(bits, len, qSites, hSites)` bounds. -/
theorem red1RelocCap_relocTight_of_sites {capB capI b l qS hS : ℕ} {R : OracleRAMTransducer}
    (hb : red1Bits R ≤ b) (hl : red1Len R ≤ l)
    (hq : red1QSites R ≤ qS) (hh : red1HSites R ≤ hS)
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * qS + 1409 * hS + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI R := by
  refine ⟨hb.trans hbCap, ?_⟩
  rw [relocTightPolicy_cost1_eq]
  omega

/-- Site-aware `Red2RelocCap` helper for `relocTightPolicy` at body slope `443`:
discharges `Red2RelocCap relocTightPolicy capB capI R` from `(bits, len, qSites, hSites)` bounds. -/
theorem red2RelocCap_relocTight_of_sites {capB capI b l qS hS : ℕ} {R : TwoStageRAMTransducer}
    (hb : red2Bits R ≤ b) (hl : red2Len R ≤ l)
    (hq : red2QSites R ≤ qS) (hh : red2HSites R ≤ hS)
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * qS + 1409 * hS + 245036 ≤ capI) :
    Red2RelocCap relocTightPolicy capB capI R := by
  refine ⟨hb.trans hbCap, ?_⟩
  rw [relocTightPolicy_cost2_eq]
  omega

/-- **Site-Aware Standalone Session Lemma 2 at `D_sess = 2 ^ 33` (`1` GiB)** under
`relocTightPolicy`. -/
theorem sessionSecureAbstractAt_tight33_of_relocCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hCaps : DynSessionRelocCapsAt Pt ℓ sessRelocBudget_tight33) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 33) ℓ :=
  sessionSecureAbstractAt_tight33_of_relocPolicy relocTightPolicy
    relocTightPolicy_hRefuse_tight33 hCaps

/-- **Site-Aware Concrete `X25519Pt` Standalone Session Lemma 2 at `D_sess = 2 ^ 33` (`1` GiB)**. -/
theorem sessionSecureAbstractAt_tight33_x25519_of_relocCaps {ℓ : ℕ}
    (hCaps : DynSessionRelocCapsAt X25519Pt ℓ sessRelocBudget_tight33) :
    SessionSecureAbstractAt (Pt := X25519Pt) (2 ^ 33) ℓ :=
  sessionSecureAbstractAt_tight33_of_relocCaps hCaps

/-- **Site-Aware Multi-Session Prefix Chain Theorem at `D_sess = 2 ^ 33` (`1` GiB)**. -/
theorem sessionPrefixChainSlack_tight33_of_relocCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hCaps : DynSessionRelocCapsAt Pt ℓ sessRelocBudget_tight33) :
    SessionPrefixChainInLeafClassesSlack (2 ^ 33) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_tight33_of_relocPolicy relocTightPolicy
    relocTightPolicy_hRefuse_tight33 hCaps

/-- **Site-Aware Packaged `hSessFamSlack` Closer at `D_sess = 2 ^ 33` (`1` GiB)**. -/
theorem hSessFamSlack_tight33_of_relocCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hCaps : DynSessionRelocCapsAt Pt ℓ sessRelocBudget_tight33) :
    SessionLeafFamilySlackHolesAt Pt (2 ^ 33) ℓ :=
  hSessFamSlack_tight33_of_relocPolicy relocTightPolicy
    relocTightPolicy_hRefuse_tight33 hCaps

/-- **Site-Aware `#67 COMP-SESS-1` (`SessLeafMPrimBoundB D_comp (2 ^ 33) S ℓ`) Closer**. -/
theorem sessLeafMPrimBoundB_tight33_of_words_and_relocCaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_comp : ℕ) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (hCaps : DynSessionRelocCapsAt Pt ℓ sessRelocBudget_tight33) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp (2 ^ 33) S ℓ :=
  sessLeafMPrimBoundB_of_words_and_relocCaps D_comp sessRelocBudget_tight33 S ℓ hComp hCaps

end Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy
