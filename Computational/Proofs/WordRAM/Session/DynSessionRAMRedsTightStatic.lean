/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in exported static-cap theorems
public import Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps  -- proof-setup: allow-public-import DFBankIdx appears in exported static-cap index premises
public import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets  -- proof-setup: allow-public-import Fig8TransducerCodeCaps is re-exported

/-!
# Static code-size caps for `dynSessionRAMRedsTight` (#22)

The proof-side `SessAdv1/2Spec` / `SessCoin1/2Spec` (`BankedSessionSpecs`) static fields are

* `hProgBits : Σ_phases ramProgramBits ≤ 2 ^ 55`,
* `hProgLen  : Σ_phases length ≤ 2 ^ 42`.

`SessStaticOK` (1-stage) / `SessStaticOK2` (2-stage) package exactly those two fields; this file
proves them for the transducers of `dynSessionRAMRedsTight` under the headline-dischargeable
premises `RAMWordWindow w`, `ℓ < 10 ^ 6`, `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`,
`ptBitsOf Pt ≤ 512` and the admissible index ranges of the existing code-cap packages.

## Contents (piece 1)

* §1 `SessStaticOK`, `SessStaticOK2` and converters from `OuterDFTransducerCodeCaps` /
  `Fig8TransducerCodeCaps`.
* §2 the 7 Outer-DF fields (`challSimDF`, `B_*`) via H3H `dynOuterDFCodeCapsPkg`.
* §3 the 10 `fig8` fields via `dynFig8CompiledReds_codeCaps`.
-/

public section

set_option autoImplicit false

open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (PtPrfG SessionRAMReds sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec OracleRAMTransducer TwoStageRAMTransducer RAMWidthOK RAMWordWindow
  ramProgramBits)
open ReductionDsl (extractPtPrfBaseIface)

namespace Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic

open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps (OuterDFTransducerCodeCaps
  DFBankIdx dynOuterDFCodeCapsPkg)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets (Fig8TransducerCodeCaps
  dynFig8CompiledReds_codeCaps)

/-! ## §1. Static premise -/

/-- 1-stage static premise (`SessAdv1Spec.hProgBits` / `.hProgLen`). -/
@[expose] def SessStaticOK (T : OracleRAMTransducer) : Prop :=
  ramProgramBits T.initP + ramProgramBits T.handleP + ramProgramBits T.finishP ≤ 2 ^ 55 ∧
    T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42

/-- 2-stage static premise (`SessAdv2Spec.hProgBits` / `.hProgLen`). -/
@[expose] def SessStaticOK2 (T : TwoStageRAMTransducer) : Prop :=
  ramProgramBits T.initP + ramProgramBits T.handlePreP + ramProgramBits T.resumeP +
      ramProgramBits T.handlePostP + ramProgramBits T.chDoneP + ramProgramBits T.finishP ≤ 2 ^ 55 ∧
    T.initP.length + T.handlePreP.length + T.resumeP.length + T.handlePostP.length +
      T.chDoneP.length + T.finishP.length ≤ 2 ^ 42

theorem SessStaticOK.of_outerDF {T : OracleRAMTransducer} (h : OuterDFTransducerCodeCaps T) :
    SessStaticOK T :=
  ⟨h.descBits_le, h.progLen_le⟩

theorem SessStaticOK.of_fig8 {T : OracleRAMTransducer} (h : Fig8TransducerCodeCaps T) :
    SessStaticOK T :=
  ⟨h.descBits_le, h.progLen_le⟩

/-! ## §2–§3. Outer-DF (7) and `fig8` (10) fields of `dynSessionRAMRedsTight` -/

section DFFig8

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- **Outer-DF + `fig8` static caps (17 / 34 fields)** of `dynSessionRAMRedsTight`, at the
admissible index ranges of `DynOuterDFCodeCapsPkg` / `DynFig8CodeCapsPkg`. -/
structure DFFig8Static (qep q : ℕ) (R : SessionRAMReds) : Prop where
  challSimDF : SessStaticOK R.challSimDF
  B_cka : ∀ tL t, DFBankIdx qep tL t → SessStaticOK (R.B_cka tL t)
  B_prng : ∀ tL t, DFBankIdx qep tL t → SessStaticOK (R.B_prng tL t)
  B_fs : ∀ stage la j tL t, j < q → DFBankIdx qep tL t → SessStaticOK (R.B_fs stage la j tL t)
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    SessStaticOK (R.B_cka_u tL par)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), SessStaticOK (R.B_prng_u tL par t)
  B_fs_u : ∀ stage la j, j < q → ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), SessStaticOK (R.B_fs_u stage la j tL par t)
  challSim : SessStaticOK R.fig8.challSim
  privRedB : ∀ i < qep + 2, SessStaticOK (R.fig8.privRedB i)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2),
    SessStaticOK (R.fig8.redCKAAuth tL)
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 3), SessStaticOK (R.fig8.redPRNGAuth tL t)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 3), ∀ j < q + 1, ∀ stage la,
      SessStaticOK (R.fig8.redFSAuth stage la j tL t)
  redCKAPriv : ∀ i < qep + 2, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessStaticOK (R.fig8.redCKAPriv tL i)
  redCKAPrivU : ∀ i < qep + 2, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessStaticOK (R.fig8.redCKAPrivU tL i)
  redPRNGPriv : ∀ i < qep + 2, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessStaticOK (R.fig8.redPRNGPriv tL i)
  redFSPriv : ∀ i < qep + 2, SessStaticOK (R.fig8.redFSPriv i)
  redFSPrivCoin : ∀ i < qep + 2, SessStaticOK (R.fig8.redFSPrivCoin i)

/-- **17 / 34 static caps of `dynSessionRAMRedsTight`** (Outer-DF via H3H
`dynOuterDFCodeCapsPkg`, `fig8` via `dynFig8CompiledReds_codeCaps`), for every `hw0`,
`hop2PrgParams`, `hop2PrfParams` and `xSFig8`. -/
theorem dynSessionRAMRedsTight_dfFig8Static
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
    DFFig8Static qep q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8) := by
  have hD := dynOuterDFCodeCapsPkg hWin hℓ hW hPt C K Dh encPt encT decT lam
  have hF := dynFig8CompiledReds_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam xSFig8
  exact
    { challSimDF := .of_outerDF hD.challSimDF
      B_cka := fun tL t h => .of_outerDF (hD.B_cka tL t h)
      B_prng := fun tL t h => .of_outerDF (hD.B_prng tL t h)
      B_fs := fun stage la j tL t hj h => .of_outerDF (hD.B_fs stage la j tL t hj h)
      B_cka_u := fun tL htL par => .of_outerDF (hD.B_cka_u tL htL par)
      B_prng_u := fun tL htL par t ht => .of_outerDF (hD.B_prng_u tL htL par t ht)
      B_fs_u := fun stage la j hj tL htL par t ht =>
        .of_outerDF (hD.B_fs_u stage la j hj tL htL par t ht)
      challSim := .of_fig8 hF.challSim
      privRedB := fun i hi => .of_fig8 (hF.privRedB i hi)
      redCKAAuth := fun tL htL => .of_fig8 (hF.redCKAAuth tL htL)
      redPRNGAuth := fun tL htL t ht => .of_fig8 (hF.redPRNGAuth tL htL t ht)
      redFSAuth := fun tL htL t ht j hj stage la => .of_fig8 (hF.redFSAuth tL htL t ht j hj stage la)
      redCKAPriv := fun i hi tL htL => .of_fig8 (hF.redCKAPriv i hi tL htL)
      redCKAPrivU := fun i hi tL htL => .of_fig8 (hF.redCKAPrivU i hi tL htL)
      redPRNGPriv := fun i hi tL htL => .of_fig8 (hF.redPRNGPriv i hi tL htL)
      redFSPriv := fun i hi => .of_fig8 (hF.redFSPriv i hi)
      redFSPrivCoin := fun i hi => .of_fig8 (hF.redFSPrivCoin i hi) }

end DFFig8

end Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic
