/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Session
public import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink -- proof-setup: allow-public-import SessionPrefixChainInLeafClassesSlack appears in public SessionLeafFamilySlackHoles and sessionPrefixChainSlack_closed signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessLeafMPrimBoundB appears in public sessLeafMPrimBoundB_closed signature
public import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack -- proof-setup: allow-public-import CompiledHaltedPrefixWordsForNative appears in public sessLeafMPrimBoundB_closed signature
public import Computational.Proofs.WordRAM.Session.BankedSessionChainTight -- proof-setup: allow-public-import DynSessionChainTightInLeafClasses appears in public dynSessionChainTight_closed signature
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs and sessAllPrimCap appear in public Regime A/B witness signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSpkCoinAgree -- proof-setup: allow-public-import DynSessionRemaining3HolesTight appears in public Regime A/B witness signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMFamilyTight and dynSessionRAMRedsTight appear in public Regime A/B witness and sessionPrefixChainSlack_closed signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public Regime A/B witness and sessionPrefixChainSlack_closed signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import SessionRAMLinkWAbs appears in public SessionLeafFamilySlackHoles and Regime A/B witness signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr -- proof-setup: allow-public-import Classes and WFits appear in public SessionLeafFamilySlackHoles and Regime A/B witness signatures
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
import Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuard
import Computational.Proofs.WordRAM.Session.TightAdviceAll

/-!
# Unconditional Zero-Hypothesis Session Lemma 2 & `#67` Closer (`SessionHeadlineClosed`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Computational/Specifications/` or `Computational/Theorems/`).

Combines:
1. **`BankedSessionSpecsAll`** (`#22` all 34 dynamic Word-RAM reductions of `dynSessionRAMRedsTight`
   and unconditional `#61` `SessionSecureAbstract ℓ`), and
2. **`PrefixChainEnvGuard`** (`#67` unconditional guarded prefix-chain environment and `35`-leaf
   `SessionPrefixChainInLeafClassesSlack` / `hSessFamSlack` / `SessLeafMPrimBoundB` closers)

to export **zero-hypothesis** closures for both Session Lemma 2 (`#61`) and `#67` (`COMP-SESS-1`):
- `dynSessionChainTight_closed` (`DynSessionChainTightInLeafClasses sessionAdviceBudget ℓ`)
- `sessionSecureAbstract_closed` (`SessionSecureAbstract (Pt := Pt) ℓ`, Check-9 AST-exact match)
- `sessionSecureAbstractAt_60_closed` (`SessionSecureAbstractAt (Pt := Pt) (2 ^ 60) ℓ`)
- `sessionSecureAbstract_x25519_closed` (`SessionSecureAbstract (Pt := X25519Pt) ℓ`)
- `SessionLeafFamilySlackHoles` & `sessionPrefixChainSlack_closed`
- `hSessFamSlack_closed` (`0`-hypothesis `#67` `hSessFamSlack` closer)
- `sessLeafMPrimBoundB_closed` (`0`-hypothesis `#67` `SessLeafMPrimBoundB` closer from
  `CompiledHaltedPrefixWordsForNative`)
- `sessionHeadlineClosed_witness_regimeA_w64_n20` & `sessionHeadlineClosed_witness_regimeB_w192_n130`
  (closed `0`-binder ground `X25519Pt` witnesses at `ℓ = 999999`, including `n = 2 ^ 130 > ramWireMax`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionHeadlineClosed

open _root_.CryptoGames.LibsignalSession (Crypto)
open _root_.CryptoGames.RFC7748 (X25519Pt)
open _root_.CryptoVerification.E2E.Abstract (SessionSecureAbstract SessionSecureAbstractAt
  cliSessPrimsA sessionAdviceBudget sessionGameAnsBound)
open _root_.CryptoVerification.E2E.RAM (SessPrimArgs SessionRAMFamily sessionRAMTimeMax
  sessionWireMin)
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow ramWireMax)
open _root_.SignalPqxdh (Setup)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
  (SessionPrefixChainInLeafClassesSlack)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessLeafMPrimBoundB)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack
  (CompiledHaltedPrefixWordsForNative)
open Computational.Proofs.WordRAM.Session.BankedSessionChainTight
  (DynSessionChainTightInLeafClasses)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessionRedsPhaseSpecs sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
  (dynSessionRAMRedsTight_phaseSpecs_x25519_regimeA dynSessionRAMRedsTight_phaseSpecs_x25519_regimeB
  dynSessionRAMRedsTight_prefixPhaseSpecs_zero)
open Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
  (dynSessionLinkClosed_x25519_witness_regimeA dynSessionLinkClosed_x25519_witness_regimeB)
open Computational.Proofs.WordRAM.Session.DynSessionSpkCoinAgree (DynSessionRemaining3HolesTight)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMFamilyTight
  dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes WFits)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuard (hSessFamSlack_of_phaseSpecs_zero
  sessLeafMPrimBoundB_of_words_and_phaseSpecs_zero sessionPrefixChainSlack_of_phaseSpecs_zero)
open Computational.Proofs.WordRAM.Session.TightAdviceAll (sessionSecureAbstractAt_tight33_closed)

/-! ## §1. Unconditional Session Lemma 2 (`SessionSecureAbstract`, `0` Open Hypotheses) -/

/-- **Unconditional `#61` `DynSessionChainTightInLeafClasses` closer** at legacy `2 ^ 60`
(`0` open hypotheses). -/
theorem dynSessionChainTight_closed
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) :
    DynSessionChainTightInLeafClasses (Pt := Pt) (2 ^ 60) ℓ :=
  Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll.dynSessionChainTight_closed

/-- **Unconditional top-level Session Lemma 2 (`SessionSecureAbstract (Pt := Pt) ℓ`, `34 / 34`
dynamic reductions closed at `sessionAdviceBudget = 2 ^ 33 = 1 GiB`, `0` open hypotheses;
Check-9 AST-exact match against `Computational/Specifications/Session/HeadlineAbstract.lean`).** -/
theorem sessionSecureAbstract_closed
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) :
    SessionSecureAbstract (Pt := Pt) ℓ :=
  sessionSecureAbstractAt_tight33_closed ℓ

/-- Proof alias for `CryptoVerification.E2E.session_secure` in `Computational/Theorems/Lemmas.lean`. -/
theorem session_secure_proof
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) :
    SessionSecureAbstract (Pt := Pt) ℓ :=
  sessionSecureAbstract_closed ℓ

/-- **Unconditional Session Lemma 2 at explicit `D_sess = 2 ^ 60` (`SessionSecureAbstractAt`).** -/
theorem sessionSecureAbstractAt_60_closed
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 60) ℓ :=
  Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll.sessionSecureAbstractAt_60_closed ℓ

/-- **Unconditional concrete `X25519Pt` Session Lemma 2 (`SessionSecureAbstract (Pt := X25519Pt) ℓ`).** -/
theorem sessionSecureAbstract_x25519_closed (ℓ : ℕ) :
    SessionSecureAbstract (Pt := X25519Pt) ℓ :=
  sessionSecureAbstract_closed ℓ

/-! ## §2. Unconditional `#67 COMP-SESS-1` Closers (`0` Open Guard or `#22` Hypotheses) -/

/-- **Slack `#67` Session RAM leaf-family interface (`SessionLeafFamilySlackHoles`):**
legacy `D_sess = 2 ^ 60` signature consumed by
`HaltedPrefixPrologueSub.sessLeafMPrimBoundB_of_words_and_sessFamSlack`. -/
@[expose] def SessionLeafFamilySlackHoles (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) : Prop :=
  ℓ < 10 ^ 6 →
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
    (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
    (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
    (∀ (w n : ℕ) (hWin : RAMWordWindow w),
      sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
    SessionPrefixChainInLeafClassesSlack (2 ^ 60) ℓ D

/-- **Unconditional `0`-hypothesis `SessionPrefixChainInLeafClassesSlack` closer** on
`dynSessionRAMFamilyTight` wiring `BankedSessionSpecsAll` (`#22`) + `PrefixChainEnvGuard` (`#67`). -/
theorem sessionPrefixChainSlack_closed
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) :
    SessionPrefixChainInLeafClassesSlack (2 ^ 60) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainSlack_of_phaseSpecs_zero
    (hPhaseSpecsZero := dynSessionRAMRedsTight_prefixPhaseSpecs_zero)

/-- **Unconditional `0`-hypothesis `#67` Slack `hSessFamSlack` closer** wiring
`BankedSessionSpecsAll` (`#22`) + `PrefixChainEnvGuard` (`#67`). -/
theorem hSessFamSlack_closed
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) :
    SessionLeafFamilySlackHoles Pt ℓ :=
  hSessFamSlack_of_phaseSpecs_zero (fun _ => dynSessionRAMRedsTight_prefixPhaseSpecs_zero)

/-- **Unconditional `0`-hypothesis `#67` `SessLeafMPrimBoundB` closer** from native prefix words
(`CompiledHaltedPrefixWordsForNative`), wiring `HaltedPrefixPrologueSub` + `BankedSessionSpecsAll` +
`PrefixChainEnvGuard`. -/
theorem sessLeafMPrimBoundB_closed
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_comp : ℕ) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp (2 ^ 60) S ℓ :=
  sessLeafMPrimBoundB_of_words_and_phaseSpecs_zero D_comp S ℓ hComp
    (fun _ => dynSessionRAMRedsTight_prefixPhaseSpecs_zero)

/-! ## §3. Closed `0`-Binder Ground `X25519Pt` Regime A (`w = 64, n = 2 ^ 20`) & `ramWireMax`-Free Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

/-- **Closed `0`-binder ground `X25519Pt` (`cliSessPrimsA 999999`) Regime A
(`w = 64, n = 2 ^ 20, qep = 105, q = 100, ℓ = 999999`) witness** combining unconditional Lemma 2
(`SessionSecureAbstract`), unconditional `#67` (`SessionLeafFamilySlackHoles`), `SessionRAMLinkWAbs`,
and the full 34-field `SessionRedsPhaseSpecs` on `dynSessionRAMRedsTight`. -/
theorem sessionHeadlineClosed_witness_regimeA_w64_n20 :
    let hWin : RAMWordWindow 64 := ⟨le_rfl, by decide⟩
    let sP := cliSessPrimsA 999999
    SessionSecureAbstract (Pt := X25519Pt) 999999 ∧
    SessionLeafFamilySlackHoles X25519Pt 999999 ∧
    RAMWordWindow 64 ∧
    sessionWireMin ≤ 2 ^ 20 ∧
    RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20) ∧
    DynSessionRemaining3HolesTight X25519Pt 999999 64 (2 ^ 20) hWin ∧
    (∃ (WF : Crypto → ℕ → ℕ → WFits X25519Pt 999999)
      (Kc : Crypto → ℕ → ℕ → Classes X25519Pt 999999),
      SessionRAMLinkWAbs 999999 64 (2 ^ 20) WF
        (dynSessionRAMFamilyTight 999999 X25519Pt 64 (pos_of_ramWordWindow hWin) (2 ^ 20)) Kc) ∧
    SessionRedsPhaseSpecs 999999 X25519Pt 64 (2 ^ 20) 105 100
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT 0).impl
      (dynSessionRAMRedsTight 999999 X25519Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT 0
        64 (pos_of_ramWordWindow hWin) (2 ^ 20) 105 100)
      (sessionGameAnsBound 999999 105 0)
      (fun pq => sessAllPrimCap 999999 pq.1) := by
  have hL := dynSessionLinkClosed_x25519_witness_regimeA
  have hS := dynSessionRAMRedsTight_phaseSpecs_x25519_regimeA
  obtain ⟨WF, Kc, hLink, _⟩ := hL.2.2.2.2
  exact ⟨sessionSecureAbstract_x25519_closed 999999,
    hSessFamSlack_closed 999999,
    hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, ⟨WF, Kc, hLink⟩, hS.1⟩

/-- **Closed `0`-binder ground `X25519Pt` (`cliSessPrimsA 999999`) wide-word Regime B
(`w = 192, n = 2 ^ 130 > ramWireMax, qep = 2 ^ 30 + 5, q = 2 ^ 30, ℓ = 999999`, NO `n ≤ ramWireMax`)
witness** combining unconditional Lemma 2 (`SessionSecureAbstract`), unconditional `#67`
(`SessionLeafFamilySlackHoles`), `ramWireMax < 2 ^ 130`, `SessionRAMLinkWAbs`, and the full 34-field
`SessionRedsPhaseSpecs` on `dynSessionRAMRedsTight`. -/
theorem sessionHeadlineClosed_witness_regimeB_w192_n130 :
    let hWin : RAMWordWindow 192 := ⟨by decide, le_rfl⟩
    let sP := cliSessPrimsA 999999
    SessionSecureAbstract (Pt := X25519Pt) 999999 ∧
    SessionLeafFamilySlackHoles X25519Pt 999999 ∧
    ramWireMax < 2 ^ 130 ∧
    RAMWordWindow 192 ∧
    sessionWireMin ≤ 2 ^ 130 ∧
    RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) ∧
    DynSessionRemaining3HolesTight X25519Pt 999999 192 (2 ^ 130) hWin ∧
    (∃ (WF : Crypto → ℕ → ℕ → WFits X25519Pt 999999)
      (Kc : Crypto → ℕ → ℕ → Classes X25519Pt 999999),
      SessionRAMLinkWAbs 999999 192 (2 ^ 130) WF
        (dynSessionRAMFamilyTight 999999 X25519Pt 192 (pos_of_ramWordWindow hWin) (2 ^ 130)) Kc) ∧
    SessionRedsPhaseSpecs 999999 X25519Pt 192 (2 ^ 130) (2 ^ 30 + 5) (2 ^ 30)
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT 0).impl
      (dynSessionRAMRedsTight 999999 X25519Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT 0
        192 (pos_of_ramWordWindow hWin) (2 ^ 130) (2 ^ 30 + 5) (2 ^ 30))
      (sessionGameAnsBound 999999 (2 ^ 30 + 5) 0)
      (fun pq => sessAllPrimCap 999999 pq.1) := by
  have hL := dynSessionLinkClosed_x25519_witness_regimeB
  have hS := dynSessionRAMRedsTight_phaseSpecs_x25519_regimeB
  obtain ⟨WF, Kc, hLink, _⟩ := hL.2.2.2.2
  exact ⟨sessionSecureAbstract_x25519_closed 999999,
    hSessFamSlack_closed 999999,
    by unfold ramWireMax; decide,
    hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, ⟨WF, Kc, hLink⟩, hS.1⟩

end Computational.Proofs.WordRAM.Session.SessionHeadlineClosed
