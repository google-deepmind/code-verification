/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.ComposedNative

/-!
# Session (Lemma 2) bound functions over plain adversary maps (DSL-free)

**Checked by Lean.** See `Computational/docs/TRUSTED_BASE.md`. Used by the retained intermediate
Form-1 `Session/HeadlineRAM.lean` statement and Word-RAM proofs, not by the promoted reduction-free
`HeadlineAbstract.lean` headlines. Its import closure contains nothing from `Reductions/ReductionDsl/`.

The session bound `sessionAdvantageBound` (`StatementSession.lean`) and its components
(`uniformStartMixtureBound`, `fig8MixShortAuthV1`, `fig8MixShortPrivV1`, `hiddenSaltMixtureBound`,
`fsAeadMixtureBound`, `fsAeadAuthMixtureCompBound`, `fsAeadAuthSlotSumBound`;
`StatementComposed.lean`) are functions of a bundle of `ReductionDsl` programs, used only through
`R.X.eval (fun _ => A) x` (or `evalTwoStage1` at a fixed query fuel). This file restates every one
of them over a bundle of plain adversary maps `X : (source adversary) → (input) → (target
adversary)` (`FsMaps`, `Fig8Maps`, `SessionMaps`), so that the word-RAM statement can instantiate
the maps with word-RAM transducer evaluation. The names carry the suffix `G`.

The bundles have one field per reduction of `SessionCostedReductions` (including its `spk`, `fig8`,
and `fs` sub-bundles), with the same index arguments in the same order. A two-stage reduction
(`prgRedZero`, `multiRed`, `prgRedAuth`, `multiRedAuth`) is a single map: both stages run in
sequence, as `evalTwoStage1` does.

Budgets: `ratchetCostBudgetN`, `ratchetFsAdapterBudgetN`, `fsRatchetCostBudgetN`,
`spkLeakRedUBudgetN`, and `spkHopBudgetN` are the DSL-free counterparts of the per-layer session
step-cost budgets, using `Nat.log 2 k + 1` in place of `ReductionDsl.bits k`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim
  CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1

/-! ## 1. Step-cost budgets -/

/-- Ratchet step-cost budget at `(q, qep)`. -/
def ratchetCostBudgetN (q qep : ℕ) : ℕ :=
  2 ^ 12 * (q + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 qep + 1))

/-- Ratchet-to-FS-AEAD adapter step-cost budget at `(qR, qep)`. -/
def ratchetFsAdapterBudgetN (qR qep : ℕ) : ℕ :=
  2 ^ 24 * (qR + 1) + 2 ^ 10 * (qR + 1) ^ 2 + 2 ^ 12 * (qR + 1) * (Nat.log 2 qep + 1)

/-- FS-AEAD step-cost budget at `(q, qep)`. -/
def fsRatchetCostBudgetN (q qep : ℕ) : ℕ :=
  min (ratchetCostBudgetN q qep)
    (2 ^ 14 * (q + 1) ^ 2 + 2 ^ 15 * (q + 1) * (maxForwardJumps + (Nat.log 2 qep + 1)))

/-- `spkLeakRedU` step-cost budget at `q`. -/
def spkLeakRedUBudgetN (q : ℕ) : ℕ :=
  16 * (q + 2)

/-- Signed-pre-key hop step-cost budget at `(q, qep, ℓ)` (`min` of the tier-1 and tier-2 budgets). -/
def spkHopBudgetN (q qep ℓ : ℕ) : ℕ :=
  min
    (2 ^ 10 * (q + 1) ^ 2 + 2 ^ 9 * maxForwardJumps * (q + 1) +
      2 ^ 8 * (q + 1) * (Nat.log 2 qep + 1))
    ((q + 1) * (64 * (ℓ + 512) + 64 * (Nat.log 2 (q + 1) + 1) +
      64 * (Nat.log 2 qep + 1) + 2 ^ 9 * maxForwardJumps))

/-! ## 2. Adversary types -/

/-- Session-game adversary (`SM.spec` over `GhostState Bytes`, send coins `BitVec 512`). -/
abbrev SessAdv (ℓ : ℕ) :=
  SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes

/-- Fig. 8 `DeliverForge` adversary (`SM.specDF`). -/
abbrev Fig8AdvDF (Pt : Type) (ℓ : ℕ) :=
  OracleComp
    (unifSpec + SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (LibsignalSim.Fig8C Pt))
    Bool

/-- CKA adversary against `dhScheme Dh`. -/
abbrev CkaAdv (Pt : Type) :=
  CKA.Adversary (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt

/-- PRF-PRNG adversary against `rootPRNG`. -/
abbrev PrngAdv (Pt : Type) :=
  PRFPRNG.Adversary (BitVec 256) Pt (BitVec 256)

/-- FS-AEAD adversary on the `(header, public part)` associated data (output of `pubRed`). -/
abbrev FsPubAdv (Pt : Type) (ℓ : ℕ) :=
  FSAEAD.RatchetAdversary (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ)
    LCt

/-- Indexed (multi-slot) OT-CCA adversary. -/
abbrev SlotAdv (Pt : Type) (ℓ : ℕ) :=
  OracleComp (FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LCt) Bool

/-- Salt-PRF adversary against `lSaltPRF32`. -/
abbrev SaltPrfAdv :=
  MACScheme.PRFAdversary Salt32 DerivedMessageKeys

/-- Wire OT-CCA adversary against `lWire`. -/
abbrev WireAdv (ℓ : ℕ) :=
  WireAEAD.WireAdversary SerializedIdentityKeys SignalHeader (Plain ℓ) (List (BitVec 8)) (BitVec 64)

/-- PRG adversary on `BitVec 256 × BitVec 256`. -/
abbrev Prg2Adv :=
  PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)

/-- PRF adversary against `extractPRF` (`Pt → BitVec 256`). -/
abbrev PtPrfAdv (Pt : Type) :=
  MACScheme.PRFAdversary Pt (BitVec 256)

/-! ## 3. Adversary-map bundles -/

/-- Plain adversary maps of the FS-AEAD reductions (`FsCostedReds`). -/
structure FsMaps (Pt : Type) (ℓ : ℕ) where
  pubRed : FsAdv Pt ℓ → FsPubAdv Pt ℓ
  prgRedZero : ℕ → FsPubAdv Pt ℓ → Prg2Adv
  multiRed : Bool → FsPubAdv Pt ℓ → SlotAdv Pt ℓ
  slotSaltRed : ℕ → SlotAdv Pt ℓ → SlotAdv Pt ℓ
  lSaltRed : SlotAdv Pt ℓ → SaltPrfAdv
  slotWireRed : ℕ → SlotAdv Pt ℓ → SlotAdv Pt ℓ
  lWireRed : SlotAdv Pt ℓ → WireAdv ℓ
  prgRedAuth : ℕ → FsPubAdv Pt ℓ → Prg2Adv
  multiRedAuth : Bool → FsPubAdv Pt ℓ → SlotAdv Pt ℓ

/-- Plain adversary maps of the Fig. 8 reductions (`Fig8CostedReds`). -/
structure Fig8Maps (Pt : Type) (ℓ : ℕ) where
  challSim : Fig8Adv Pt ℓ → Fig8Adv Pt ℓ
  privRedB : ℕ → Fig8Adv Pt ℓ → Fig8Adv Pt ℓ
  redCKAAuth : Option ℕ → Fig8Adv Pt ℓ → CkaAdv Pt
  redPRNGAuth : Option ℕ → ℕ → Fig8Adv Pt ℓ → PrngAdv Pt
  redFSAuth : Bool → Bool → ℕ → Option ℕ → ℕ → Fig8Adv Pt ℓ → FsAdv Pt ℓ
  redCKAPriv : Option ℕ → ℕ → Fig8Adv Pt ℓ → CkaAdv Pt
  redCKAPrivU : Option ℕ → ℕ → Fig8Adv Pt ℓ → CkaAdv Pt
  redPRNGPriv : Option ℕ → ℕ → Fig8Adv Pt ℓ → PrngAdv Pt
  redFSPriv : ℕ → Fig8Adv Pt ℓ → FsAdv Pt ℓ
  redFSPrivCoin : ℕ → Fig8Adv Pt ℓ → FsAdv Pt ℓ

/-- Plain adversary maps of the leaked-signed-pre-key reductions (`SpkCostedReds`). -/
structure SpkMaps (Pt : Type) (ℓ : ℕ) where
  spkLeakRed : BitVec 256 → SessAdv ℓ → PtPrfAdv Pt
  spkLeakRedU : (BitVec 256 → PtPrfAdv Pt) → PtPrfAdv Pt
  hop2PrgRedK : ℕ → BitVec 256 → SessAdv ℓ → Prg2Adv
  hop2PrfRedK : ℕ → BitVec 256 → SessAdv ℓ → PtPrfAdv Pt

/-- Plain adversary maps of all session reductions (`SessionCostedReductions`). -/
structure SessionMaps (Pt : Type) (ℓ : ℕ) where
  spk : SpkMaps Pt ℓ
  fig8 : Fig8Maps Pt ℓ
  fs : FsMaps Pt ℓ
  simFig8 : SessAdv ℓ → Fig8Adv Pt ℓ
  simDeliverForge : SessAdv ℓ → Fig8AdvDF Pt ℓ
  epoch0Red : SessAdv ℓ → Prg2Adv
  uniformStartRed : SessAdv ℓ → Prg2Adv
  challSimDF : Fig8AdvDF Pt ℓ → Fig8AdvDF Pt ℓ
  B_cka : Option ℕ → ℕ → Fig8AdvDF Pt ℓ → CkaAdv Pt
  B_prng : Option ℕ → ℕ → Fig8AdvDF Pt ℓ → PrngAdv Pt
  B_fs : Bool → Bool → ℕ → Option ℕ → ℕ → Fig8AdvDF Pt ℓ → FsAdv Pt ℓ
  B_cka_u : Option ℕ → Bool → Fig8AdvDF Pt ℓ → CkaAdv Pt
  B_prng_u : Option ℕ → Bool → ℕ → Fig8AdvDF Pt ℓ → PrngAdv Pt
  B_fs_u : Bool → Bool → ℕ → Option ℕ → Bool → ℕ → Fig8AdvDF Pt ℓ → FsAdv Pt ℓ

/-! ## 4. Bound functions over adversary maps -/

section Bounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}

/-- `fsAeadAuthSlotSumBound` over `FsMaps` (the slot terms `chainPRGTermAuthCosted`,
`saltPRFTermAuthCosted`, `wireOtccaTermAuthCosted` inlined). -/
noncomputable def fsAeadAuthSlotSumBoundG (C : Crypto) (codec : SignalMessageProtoCodec) (qR : ℕ)
    (M : FsMaps Pt ℓ) (A : Bool → Bool → FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ∑ k ∈ Finset.range (fsSlotCount qR),
    let m := FSAEAD.Thm5.slotToHybridHopIndex qR k
    let la := FSAEAD.Thm5.isLookaheadHop m
    ((lChainPRG C.F (m / 2)).prgAdvantage (M.prgRedAuth m (M.pubRed (A false la))) +
      2 * (lSaltPRF32 C.F).prfAdvantage
        (M.lSaltRed (M.slotSaltRed m (M.multiRedAuth la (M.pubRed (A false la))))) +
      (lWire C codec ℓ).wireOtccaAdvantage
        (M.lWireRed (M.slotWireRed m (M.multiRedAuth la (M.pubRed (A true la))))))

/-- `fsAeadMixtureBound` over `FsMaps` (`fsChainPrgMixtureTerm`, `fsSaltWireMixtureTerm`
inlined). -/
noncomputable def fsAeadMixtureBoundG {α : Type} (C : Crypto) (codec : SignalMessageProtoCodec)
    (oa : ProbComp α) (q qd : ℕ) (M : α → FsMaps Pt ℓ) (A : α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ∑ j ∈ Finset.range (fsSlotCount q),
      ((lChainPRG C.F (FSAEAD.Thm5.slotToHybridHopIndex q j / 2)).prgAdvantage
          (prefixPrgAvg oa fun o =>
            (M o).prgRedZero (FSAEAD.Thm5.slotToHybridHopIndex q j) ((M o).pubRed (A o))) +
        (let m := FSAEAD.Thm5.slotToHybridHopIndex q j
         let la := FSAEAD.Thm5.isLookaheadHop m
         2 * (lSaltPRF32 C.F).prfAdvantage
             (prefixPrfAvg oa fun o =>
               (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRed la ((M o).pubRed (A o))))) +
           (lWire C codec ℓ).wireOtccaAdvantage
             (prefixWireAvg oa fun o =>
               (M o).lWireRed ((M o).slotWireRed m ((M o).multiRed la ((M o).pubRed (A o))))))) +
    4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

/-- `fsAeadAuthMixtureCompBound` over `FsMaps`. -/
noncomputable def fsAeadAuthMixtureCompBoundG {α : Type} (C : Crypto)
    (codec : SignalMessageProtoCodec) (oa : ProbComp α) (qR : ℕ) (M : α → FsMaps Pt ℓ)
    (A : Bool → Bool → α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ∑ j ∈ Finset.range (fsSlotCount qR),
    let m := FSAEAD.Thm5.slotToHybridHopIndex qR j
    let la := FSAEAD.Thm5.isLookaheadHop m
    ((lChainPRG C.F (m / 2)).prgAdvantage
        (prefixPrgAvg oa fun o => (M o).prgRedAuth m ((M o).pubRed (A false la o))) +
      2 * (lSaltPRF32 C.F).prfAdvantage
        (prefixPrfAvg oa fun o =>
          (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRedAuth la ((M o).pubRed (A false la o))))) +
      (lWire C codec ℓ).wireOtccaAdvantage
        (prefixWireAvg oa fun o =>
          (M o).lWireRed ((M o).slotWireRed m ((M o).multiRedAuth la ((M o).pubRed (A true la o))))))

/-- `hiddenSaltMixtureBound` over `SessionMaps`. -/
noncomputable def hiddenSaltMixtureBoundG {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  let qR := min (2 * q) (q + 2)
  let dfAdv : α → Fig8AdvDF Pt ℓ := fun o => (M o).simDeliverForge (A o)
  let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o => (M o).challSimDF (dfAdv o)
  (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    let tL : Option ℕ := some (t - 2)
    ((∫⁻ o, CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((M o).B_cka tL t (challAdvDF o)) ∂𝒟[oa]) +
      (∫⁻ o, PRFPRNG.advantage (rootPRNG Z.F encPt) ((M o).B_prng tL t (challAdvDF o)) ∂𝒟[oa]) +
      (∑ j ∈ Finset.range q,
        ∫⁻ o, fsAeadAuthSlotSumBoundG Z protoSignalCodec qR (M o).fs
          (fun stage la => (M o).B_fs stage la j tL t (challAdvDF o)) ∂𝒟[oa]) +
      4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 3)
      ((∫⁻ o, CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((M o).B_cka tL t (challAdvDF o))
          ∂𝒟[oa]) +
        (∫⁻ o, PRFPRNG.advantage (rootPRNG Z.F encPt) ((M o).B_prng tL t (challAdvDF o)) ∂𝒟[oa]) +
        (∑ j ∈ Finset.range q,
          ∫⁻ o, fsAeadAuthSlotSumBoundG Z protoSignalCodec qR (M o).fs
            (fun stage la => (M o).B_fs stage la j tL t (challAdvDF o)) ∂𝒟[oa]) +
        4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      ((∫⁻ o, CKA.advantage (dhScheme Dh) 1 (healEpoch tL) ((M o).B_cka_u tL par (challAdvDF o))
          ∂𝒟[oa]) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          ((∫⁻ o, PRFPRNG.advantage (rootPRNG Z.F encPt) ((M o).B_prng_u tL par t (challAdvDF o))
              ∂𝒟[oa]) +
            (∑ j ∈ Finset.range q,
              ∫⁻ o, fsAeadAuthSlotSumBoundG Z protoSignalCodec qR (M o).fs
                (fun stage la => (M o).B_fs_u stage la j tL par t (challAdvDF o)) ∂𝒟[oa]))) +
        4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    spuriousStepTerm Z.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

/-- `fig8MixShortAuthV1` over `SessionMaps`. -/
noncomputable def fig8MixShortAuthV1G {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (qep q : ℕ) (oa : ProbComp α) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (M o).simFig8 (A o)
  let challAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.challSim (simAdv o)
  2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    (CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o => (M o).fig8.redCKAAuth tL (challAdv o))
      + (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => (M o).fig8.redPRNGAuth tL t (challAdv o))
            + ∑ j ∈ Finset.range (q + 1),
                fsAeadAuthMixtureCompBoundG Z protoSignalCodec oa qR (fun o => (M o).fs)
                  (fun stage la o => (M o).fig8.redFSAuth stage la j tL t (challAdv o))))
      + 8 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)

/-- `fig8MixShortPrivV1` over `SessionMaps`. -/
noncomputable def fig8MixShortPrivV1G {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (qep q : ℕ) (oa : ProbComp α) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (M o).simFig8 (A o)
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    let privAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.privRedB i (simAdv o)
    ((∑ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        (2 * CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => (M o).fig8.redCKAPriv tL i (privAdv o))
          + 2 * CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => (M o).fig8.redCKAPrivU tL i (privAdv o))
          + 2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
            (prefixAdvAvg oa fun o => (M o).fig8.redPRNGPriv tL i (privAdv o))))
      + fsAeadMixtureBoundG Z protoSignalCodec oa qR q (fun o => (M o).fs)
          (fun o => (M o).fig8.redFSPriv i (privAdv o))
      + 2 * fsAeadMixtureBoundG Z protoSignalCodec oa qR q (fun o => (M o).fs)
          (fun o => (M o).fig8.redFSPrivCoin i (privAdv o)))

/-- `uniformStartMixtureBound` over `SessionMaps`. -/
noncomputable def uniformStartMixtureBoundG {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α)
    (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  2 * fig8MixShortAuthV1G Z Dh encPt qep q oa M (fun o => RefuseB0.refuseCorrB0 (A o))
    + fig8MixShortPrivV1G Z Dh encPt qep q oa M (fun o => RefuseB0.refuseCorrB0 (A o))
    + 2 * refineConst Z Dh encPt q qep δ
    + 2 * ((rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
          (prefixPrgAvg oa fun o => (M o).epoch0Red (RefuseB0.refuseCorrB0 (A o)))
        + q * eps0IdealUnit Z.F)
    + 2 * hiddenSaltMixtureBoundG Z Dh encPt qep q δ oa M (fun o => RefuseB0.refuseCorrB0 (A o))
    + 2 * (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
        (prefixPrgAvg oa fun o => (M o).uniformStartRed (RefuseB0.refuseCorrB0 (A o)))

/-- `sessionAdvantageBound` over `SessionMaps` (at `lam = 0`). -/
noncomputable def sessionAdvantageBoundG {α : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (s : α → BitVec 256)
    (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  uniformStartMixtureBoundG C Dh encPt 0 qep q δ oa M A
    + 2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => (M o).spk.spkLeakRed (s o) (A o)))
    + 2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          (M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o))))
    + 2 * (epoch0ChainForgeryTerm C.F q
        + (∑ j ∈ Finset.range spkSwapHybridCount,
            ((Ratchet.expandPRG C.F).prgAdvantage
                (prefixPrgAvg oa (fun o => (M o).spk.hop2PrgRedK j (s o) (A o)))
              + (extractPRF C.F encPt).prfAdvantage
                (prefixPrfAvg oa (fun o => (M o).spk.hop2PrfRedK j (s o) (A o)))))
        + hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q + spkSwapCreationPointHitTerm Dh q
        + spkSwapHiddenScalarGuessTerm Dh q)

end Bounds

end CryptoVerification.E2E
