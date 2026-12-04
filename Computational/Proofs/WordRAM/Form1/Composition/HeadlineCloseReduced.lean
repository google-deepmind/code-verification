/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Composition
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.MapsCongr -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExec
import Computational.Proofs.WordRAM.Form1.Composition.ShcrMPrimExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed

/-!
# Reduced Abstract Word-RAM Lemma 3 Closer (`Composition/HeadlineCloseReduced`, D1)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only, `0B` diff on `Composition/HeadlineClose`).
Discharges the four already-proved components in `HeadlineClose.modelSecureAbstract_of_compiled`:
1. `ModelAdvKLink.advKMPrimLinkBSlack_of_compiled` (`AdvKMPrimLinkBSlack` from compiled `kindRed`);
2. `PrefixSessExec.prefixSessMPrimLinker_holds` (`PrefixSessMPrimLinker` in bank `3`);
3. `CanonKiHeadlineClosed.form1KeyIndForAbstract_closed` (`Form1KeyIndForAbstract` at
   `keyIndAdviceBudget = 2 ^ 35`);
4. `ShcrMPrimExec.keyIndMPrimTransducerLinksSlack` (`KeyIndMPrimTransducerLinksSlack` at
   `keyIndAdviceBudget = 2 ^ 35`);

reducing Lemma 3 (`ModelSecureAbstract (Pt := Pt) S ℓ`) strictly to the **3 remaining satisfiable
OPEN obligations**:
* `#66` (`hKindComp : ModelAdvKLink.CompiledHaltedKindForNative (Pt := Pt) S ℓ`, or
  `KindRedCodeHoles Pt S ℓ`);
* `#67` (`hPrefComp : ModelSessLeafLink.CompiledHaltedPrefixForNative (Pt := Pt) modelAdviceBudget S ℓ`,
  closed on guarded `haltedPurePrefixRed2Guarded`);
* `#61/#22` (`hSessFam : SessionLeafFamilyHoles Pt ℓ`).
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup keyIndSpec)
open SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAdviceBudget)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (ModelSecureAbstract SessionGroupAndKemOK modelAdviceBudget
  sessionAdviceBudget sessionIOBound)
open CryptoVerification.E2E.RAM (SessionRAMFamily modelRAMTime modelRAMTimeByKind modelWireMin
  sessionWireMin)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AdvKMPrimLinkBSlack
  NestedModelSecureAbstract)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (HaltedKindRedCodeResidualWide
  compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (compKindQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose
  (compiledHaltedKindForNative_of_holes_modelAdvKLink headlineClose_wide_regimeA_w64_n20_witness
  headlineClose_wide_regimeB_w192_n130_witness modelSecureAbstract_of_compiled
  sessLeafMPrimBoundB_of_compiled)
open Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink (CompiledHaltedKindForNative
  advKMPrimLinkBSlack_of_compiled)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
  (CompiledHaltedPrefixForNative SessLeafMPrimBoundB SessionPrefixChainInLeafClasses)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExec (prefixSessMPrimLinker_holds)
open Computational.Proofs.WordRAM.Form1.Composition.ShcrMPrimExec (keyIndMPrimTransducerLinksSlack_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
  (form1KeyIndForAbstract_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  KeyIndAdvOK KeyIndUnboundedRAMHyps UnboundedSide pqxdhKeyIndForAbstract_of_kindHyps)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes WFits)

namespace Computational.Proofs.WordRAM.Form1.Composition.HeadlineCloseReduced

/-! ## §1. Named Remaining Satisfiable OPEN Obligations (`#66`, `#67`, `#61/#22`) -/

/-- **OPEN obligation `#66` (`KindRedCodeHoles`):** wide-window `HaltedKindRedCodeResidualWide`
certificate for the composition `kindRed` transducer across `w ∈ [64, 192]` (reduces directly to
`CompiledHaltedKindForNative` via `compiledHaltedKindForNative_of_holes_modelAdvKLink`). -/
@[expose] def KindRedCodeHoles (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Type :=
  ∀ (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k),
    SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n : ℕ) (hWin : RAMWordWindow w),
    modelWireMin ≤ n →
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n) →
    HaltedKindRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
      b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpecInst S ℓ qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin
        hLaw hPtW)

/-- **OPEN obligation `#61/#22` (`SessionLeafFamilyHoles`):** Session RAM family agreement
(`SessionRAMLinkWAbs`) and banks-`4..11` leaf-class membership (`SessionPrefixChainInLeafClasses`)
at `sessionAdviceBudget = 2 ^ 60`. -/
@[expose] def SessionLeafFamilyHoles (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) : Prop :=
  ℓ < 10 ^ 6 →
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
    (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
    (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
    (∀ (w n : ℕ) (hWin : RAMWordWindow w),
      sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
    SessionPrefixChainInLeafClasses (2 ^ 60) ℓ D

/-! ## §2. Pre-Wired Hop-2 Native Linkers (`AdvKMPrimLinkBSlack` & `SessLeafMPrimBoundB`) -/

/-- Discharges `AdvKMPrimLinkBSlack` at `2 ^ 58` directly from `KindRedCodeHoles` (`#66`)
via `ModelAdvKLink.advKMPrimLinkBSlack_of_compiled`. -/
theorem advKMPrimLinkBSlack_of_kindHoles {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hKindHoles : KindRedCodeHoles Pt S ℓ) :
    AdvKMPrimLinkBSlack (Pt := Pt) (2 ^ 58) S ℓ :=
  advKMPrimLinkBSlack_of_compiled (compiledHaltedKindForNative_of_holes_modelAdvKLink S ℓ hKindHoles)

/-- Discharges `SessLeafMPrimBoundB` at `(2 ^ 58, 2 ^ 60)` strictly from
`CompiledHaltedPrefixForNative` (`#67`) and `SessionLeafFamilyHoles` (`#61/#22`), wiring
`PrefixSessExec.prefixSessMPrimLinker_holds` unconditionally. -/
theorem sessLeafMPrimBoundB_of_compiled_reduced {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hPrefComp : CompiledHaltedPrefixForNative (Pt := Pt) (2 ^ 58) S ℓ)
    (hSessFam : SessionLeafFamilyHoles Pt ℓ) :
    SessLeafMPrimBoundB (Pt := Pt) (2 ^ 58) (2 ^ 60) S ℓ :=
  sessLeafMPrimBoundB_of_compiled S ℓ hPrefComp
    (prefixSessMPrimLinker_holds (Pt := Pt) (2 ^ 58) S ℓ)
    hSessFam

/-! ## §3. Legacy Nested Reduced Lemma 3 Closers (`NestedModelSecureAbstract`) -/

/-- `Form1KeyIndForAbstract`-parameterized legacy nested Lemma 3 closer from
`(hKindComp [#66], hPrefComp [#67], hSessFam [#61/#22])`. -/
theorem modelSecureAbstract_of_compiled_and_form1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hKindComp : CompiledHaltedKindForNative (Pt := Pt) S ℓ)
    (hPrefComp : CompiledHaltedPrefixForNative (Pt := Pt) (2 ^ 58) S ℓ)
    (hSessFam : SessionLeafFamilyHoles Pt ℓ)
    (hForm1 : Form1KeyIndForAbstract (2 ^ 35) S) :
    NestedModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstract_of_compiled S ℓ
    hKindComp
    (fun hComp => advKMPrimLinkBSlack_of_compiled hComp)
    hPrefComp
    (prefixSessMPrimLinker_holds (Pt := Pt) (2 ^ 58) S ℓ)
    hSessFam
    hForm1
    (keyIndMPrimTransducerLinksSlack_le (Pt := Pt) (D_ki := 2 ^ 35)
      (Nat.pow_le_pow_right (by decide) (by decide)) S ℓ)

/-- Variant accepting `KeyIndUnboundedRAMHyps` directly via `pqxdhKeyIndForAbstract_of_kindHyps`. -/
theorem modelSecureAbstract_of_compiled_and_kindHyps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hKindComp : CompiledHaltedKindForNative (Pt := Pt) S ℓ)
    (hPrefComp : CompiledHaltedPrefixForNative (Pt := Pt) (2 ^ 58) S ℓ)
    (hSessFam : SessionLeafFamilyHoles Pt ℓ)
    {advOK : QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    (hKiKind : KeyIndUnboundedRAMHyps (2 ^ 35) S (pqxdhKeyInd1KeyKindCostedSims S).eval
      advOK)
    (hAdv : ∀ b oa, KeyIndAdvOK S b oa → advOK b oa :=
      by intro _ _ h; first | exact h | trivial) :
    NestedModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstract_of_compiled_and_form1 S ℓ hKindComp hPrefComp hSessFam
    (pqxdhKeyIndForAbstract_of_kindHyps (2 ^ 35) S hKiKind hAdv)

/-- Legacy nested reduced Lemma 3 closer at `(2 ^ 58, 2 ^ 35, 2 ^ 60)`. -/
theorem modelSecureAbstract_of_compiled_reduced {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hKindComp : CompiledHaltedKindForNative (Pt := Pt) S ℓ)
    (hPrefComp : CompiledHaltedPrefixForNative (Pt := Pt) (2 ^ 58) S ℓ)
    (hSessFam : SessionLeafFamilyHoles Pt ℓ) :
    NestedModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstract_of_compiled_and_form1 S ℓ hKindComp hPrefComp hSessFam
    (form1KeyIndForAbstract_closed S)

/-- Alias for `modelSecureAbstract_of_compiled_reduced` (`#66`, `#67`, `#61/#22`). -/
theorem modelSecureAbstract_of_three_holes {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hKindComp : CompiledHaltedKindForNative (Pt := Pt) S ℓ)
    (hPrefComp : CompiledHaltedPrefixForNative (Pt := Pt) (2 ^ 58) S ℓ)
    (hSessFam : SessionLeafFamilyHoles Pt ℓ) :
    NestedModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstract_of_compiled_reduced S ℓ hKindComp hPrefComp hSessFam

/-- Convenience wrapper accepting `KindRedCodeHoles` (`#66`), `CompiledHaltedPrefixForNative`
(`#67`), and `SessionLeafFamilyHoles` (`#61/#22`). -/
theorem modelSecureAbstract_of_kindHoles_and_compiledPref {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hKindHoles : KindRedCodeHoles Pt S ℓ)
    (hPrefComp : CompiledHaltedPrefixForNative (Pt := Pt) (2 ^ 58) S ℓ)
    (hSessFam : SessionLeafFamilyHoles Pt ℓ) :
    NestedModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstract_of_compiled_reduced S ℓ
    (compiledHaltedKindForNative_of_holes_modelAdvKLink S ℓ hKindHoles)
    hPrefComp
    hSessFam

/-! ## §4. Check-9 Non-Vacuity Witnesses (Regime A `w = 64, n = 2 ^ 20` & Regime B `w = 192, n = 2 ^ 130`) -/

/-- Check-9 Regime A (`w = 64, n = 2 ^ 20`) non-vacuity witness for
`modelSecureAbstract_of_compiled_reduced` (including closed `Form1KeyIndForAbstract`). -/
theorem headlineCloseReduced_regimeA_w64_n20_witness :
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    let b0 : QueryBudget := { q_ro := 1, q_roRoot := 0, q_total := 1, q_on := 1 }
    let w := 64
    let n := 2 ^ 20
    let nIO := sessionIOBound 32 10 n
    let B_orig_kind := 16000
    let B_orig_pref := 12000
    let cXF := 16
    Form1KeyIndForAbstract (2 ^ 35) S0 ∧
    UnboundedSide S0 b0 w n ∧
    RAMWordWindow w ∧
    modelWireMin ≤ n ∧
    RAMWidthOK w
      (2 * (modelRAMTime S0 32 10 b0 0 (fun _ => 0) nIO +
        modelRAMTimeByKind S0 32 10 b0 0 (fun _ => 0) nIO)) nIO ∧
    35 * 122 + B_orig_kind + cXF ≤ 65536 ∧
    35 * 244 + 2 * B_orig_pref + cXF ≤ 65536 ∧
    4 * 1600 ≤ B_orig_kind ∧ 4 * 1600 ≤ B_orig_pref :=
  ⟨form1KeyIndForAbstract_closed _, headlineClose_wide_regimeA_w64_n20_witness⟩

/-- Check-9 Regime B (`w = 192, n = 2 ^ 130` for Clause 1 and `w = 192, n = 2 ^ 20 ≤ ramWireMax`
for Clause 2 `UnboundedSide`) non-vacuity witness for `modelSecureAbstract_of_compiled_reduced`. -/
theorem headlineCloseReduced_regimeB_w192_n130_witness :
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    let b0 : QueryBudget := { q_ro := 1, q_roRoot := 0, q_total := 2 ^ 40, q_on := 1 }
    let w := 192
    let n := 2 ^ 130
    let nIO := sessionIOBound 32 10 n
    let B_orig_kind := 16000
    let B_orig_pref := 12000
    let cXF := 16
    Form1KeyIndForAbstract (2 ^ 35) S0 ∧
    UnboundedSide S0 b0 w (2 ^ 20) ∧
    RAMWordWindow w ∧
    modelWireMin ≤ n ∧
    RAMWidthOK w
      (2 * (modelRAMTime S0 32 10 b0 0 (fun _ => 0) nIO +
        modelRAMTimeByKind S0 32 10 b0 0 (fun _ => 0) nIO)) nIO ∧
    35 * 122 + B_orig_kind + cXF ≤ 65536 ∧
    35 * 244 + 2 * B_orig_pref + cXF ≤ 65536 ∧
    4 * 1600 ≤ B_orig_kind ∧ 4 * 1600 ≤ B_orig_pref :=
  ⟨form1KeyIndForAbstract_closed _, headlineClose_wide_regimeB_w192_n130_witness⟩

end Computational.Proofs.WordRAM.Form1.Composition.HeadlineCloseReduced
