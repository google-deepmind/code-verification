/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs, tighten1, tighten2, BankGeom, immCapC, linkRegs, rChain, PassAInMode, StageInMode, StageInSmall, Step1Spec, Step2Spec, AdvSubWhere, step1CodeLen, step1MkCode, step2CodeLen, step2MkCodeG appear in public policy and budget combinators
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import SessChainBudget, SessRedsStaticCapsAt, Red1StaticCap, Red2StaticCap, red1Bits, red1Len, red2Bits, red2Len appear in public policy and budget combinators
import Computational.Proofs.WordRAM.Session.SessStaticCapNumCheck

/-!
# Pluggable Relocation-Cost Policy & Slope-Parametric Budgets (`TightAdviceChainPolicy`)

**Not trusted** (`Computational/Proofs/` only; `0` edits to `Specifications/` or `Theorems/`).

Decouples the 8-hop banked Session chain engines (`BankedSessionChain` and `PrefixChainEnvGuard`)
from the legacy `11500 * len` relocation slope in `BankedChainStages.step1MkCode_instrBits` /
`step2MkCodeG_instrBits`:

1. **`StageRelocPolicy` (`§1`)**:
   * Packages any 1-stage / 2-stage instruction-bit bound (`cost1`, `cost2`) for
     `BankedChainStages.step1MkCode` and `BankedChainStages.step2MkCodeG` whose signature matches
     **both** `BankedChainStages.step{1,2}MkCode*_instrBits` (`StageRelocPolicy.legacy11500`) and
     `RelocTight.step{1,2}MkCode*_instrBits_tight` (`relocTransducer{1,2}BitsTight`) 1-to-1.
   * Wraps `step1AdvSub` and `step2AdvSubShared` via `advSubWhereWithBits`, replacing only
     `instrBitsBound` / `hInstrBits` and keeping `comp`, `mkCode`, `codeLen`, `numCallers`,
     `mkRetTargets`, `entryOff`, `qRetOff`, `aInLen`, `timeBudget`, and `SubMatchesSkel`
     **definitionally identical**.
2. **`SessRelocBudget P` & `SessRedsRelocCapsAt P B` (`§2`)**:
   * Generalized tiered budget over any `P : StageRelocPolicy`, separating per-stage Adv tiers
     (`XS`, `S`, `M1`, `M2`, `L`) from coin-close caps (`coin1_M1_I`, `coin1_M2_I`, `coin2_S_I`)
     so plugging in a tighter `step1`/`step2` policy drops the 8-hop Adv path without coin-close
     overhead inflating Adv tiers.
   * Losslessly embeds any `B : SessChainBudget` (`SessRelocBudget.ofSessChainBudget B`) and
     `SessRedsStaticCapsAt B` (`SessRedsRelocCapsAt.ofStaticCaps`), as well as the legacy `2 ^ 60`
     uniform cap directly from `SessionRedsPhaseSpecs` (`SessRedsRelocCapsAt.ofPhaseSpecs`).
3. **Slope-Parametric Budget Lifting (`SessSlopeBudget`, `§3`)**:
   * Parameterizes `SessChainBudget`'s `11500` slope by an arbitrary `slopeStep : ℕ`.
   * Proves `SessSlopeBudget.tight35_5372` (`D_sess = 2 ^ 35`, using the exact same `(B, L)` tier
     caps as `SessChainBudget.tight36`) and `SessSlopeBudget.tight33_450_feas` (`D_sess = 2 ^ 33`
     once site-aware `RelocTight` + tight coin-length caps are supplied).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (spkSwapHybridCount)
open CryptoVerification.E2E.RAM (SessionRAMReds fsQ)
open MainSecurity (BitCodec OracleRAMTransducer RAMProgram RAMSnapshot TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec ramInstrBits ramProgramBits)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom immCapC rChain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubMatchesSkel skelOfAdvSub)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv PassAInMode StageInMode)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere PhaseQSpec StageInSmall
  Step1Spec Step2Spec passAInCodeLen stageInCodeLen step1AdvSub step1CodeLen step1MkCode
  step1MkCode_instrBits step2AdvSubShared step2CodeLen step2MkCodeG step2MkCodeG_instrBits)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode linkRegs)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessionRedsPhaseSpecs tighten1
  tighten2)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (RefuseParams finProg_length
  handleProg_length initProg_length refuseCorrB0Transducer)
open Computational.Proofs.WordRAM.Session.SessStaticCapNumCheck (sessProgBitsCap sessProgLenCap)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap Red2StaticCap
  SessChainBudget SessRedsStaticCapsAt red1Bits red1Len red2Bits red2Len)

namespace Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy

/-! ## §1. Pluggable `StageRelocPolicy` & Definitional `AdvSubWhere` Bit-Bound Wrapper -/

/-- Pluggable per-stage relocation bit-cost policy for `BankedChainStages.step1MkCode` and
`BankedChainStages.step2MkCodeG`. Matches the exact signatures of both
`BankedChainStages.step{1,2}MkCode*_instrBits` (`StageRelocPolicy.legacy11500`) and
`RelocTight.step{1,2}MkCode*_instrBits_tight`. -/
structure StageRelocPolicy where
  /-- Per-transducer relocation bit cost for a 1-stage `OracleRAMTransducer`. -/
  cost1 : OracleRAMTransducer → ℕ
  /-- Per-transducer relocation bit cost for a 2-stage `TwoStageRAMTransducer`. -/
  cost2 : TwoStageRAMTransducer → ℕ
  /-- `tighten1` preserves `cost1` (since it preserves `initP`, `handleP`, `finishP`, `r`). -/
  cost1_tighten : ∀ (R : OracleRAMTransducer) (tI tS tF : ℕ),
    cost1 (tighten1 R tI tS tF) = cost1 R
  /-- `tighten2` preserves `cost2` (since it preserves all 6 phase programs and `r`). -/
  cost2_tighten : ∀ (R : TwoStageRAMTransducer) (tI tPr tR tPo tC tF : ℕ),
    cost2 (tighten2 R tI tPr tR tPo tC tF) = cost2 R
  /-- 1-stage `step1MkCode` instruction-bit bound. -/
  hStep1 : ∀ {r_A w slotWords : ℕ} (j : Fin 8),
    BankGeom w slotWords →
    ∀ (subCodeLen subEntryOff subQRetOff subNumCallers subBitsBound : ℕ)
      (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A)),
    subEntryOff ≤ subCodeLen →
    subQRetOff ≤ subCodeLen →
    subNumCallers + 3 < immCapC →
    (∀ b q h m f,
      b + subCodeLen + 10 < immCapC →
      q < immCapC → h < immCapC → m < immCapC → f < immCapC →
      ((subMkCode b q h m f).map ramInstrBits).sum ≤ subBitsBound) →
    ∀ (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
      (inMode : StageInMode) (paMode : PassAInMode) (qFuel : ℕ),
      qFuel < immCapC →
      StageInSmall w slotWords inMode →
      ∀ basePC qUpPC hDonePC midPrimPC faultPC,
        basePC + step1CodeLen r_A j R hr₀ subCodeLen w inMode paMode + 10 < immCapC →
        qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
        ((step1MkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
            R hr₀ inMode paMode qFuel basePC qUpPC hDonePC midPrimPC faultPC).map
            ramInstrBits).sum ≤
          subBitsBound + cost1 R +
            500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000
  /-- 2-stage `step2MkCodeG` instruction-bit bound. -/
  hStep2 : ∀ (sharedFuel : Bool) {r_A w slotWords : ℕ} (j : Fin 8),
    BankGeom w slotWords →
    ∀ (subCodeLen subEntryOff subQRetOff subNumCallers subBitsBound : ℕ)
      (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A)),
    subEntryOff ≤ subCodeLen →
    subQRetOff ≤ subCodeLen →
    subNumCallers + 6 < immCapC →
    (∀ b q h m f,
      b + subCodeLen + 10 < immCapC →
      q < immCapC → h < immCapC → m < immCapC → f < immCapC →
      ((subMkCode b q h m f).map ramInstrBits).sum ≤ subBitsBound) →
    ∀ (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
      (inMode : StageInMode) (paMode : PassAInMode) (qFuel₁ qFuel₂ : ℕ),
      qFuel₁ < immCapC → qFuel₂ < immCapC →
      StageInSmall w slotWords inMode →
      ∀ basePC qUpPC hDonePC midPrimPC faultPC,
        basePC + step2CodeLen r_A j R hr₀ subCodeLen w inMode paMode + 10 < immCapC →
        qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
        ((step2MkCodeG sharedFuel w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers
            subMkCode R hr₀ inMode paMode qFuel₁ qFuel₂ basePC qUpPC hDonePC midPrimPC
            faultPC).map ramInstrBits).sum ≤
          subBitsBound + cost2 R +
            500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 200000

/-- Legacy `11500 * len` policy backed directly by `BankedChainStages.step1MkCode_instrBits` and
`BankedChainStages.step2MkCodeG_instrBits`. -/
@[expose] def StageRelocPolicy.legacy11500 : StageRelocPolicy where
  cost1 R := red1Bits R + 11500 * red1Len R
  cost2 R := red2Bits R + 11500 * red2Len R
  cost1_tighten _ _ _ _ := rfl
  cost2_tighten _ _ _ _ _ _ _ := rfl
  hStep1 := fun {_ _ _} j G_geom subCodeLen subEntryOff subQRetOff subNumCallers subBitsBound
      subMkCode hE hQ hC hB R hr₀ inMode paMode qFuel hQF hIn b q h m f hEnd hQUp hHD hMid hFlt => by
    have h0 := step1MkCode_instrBits j G_geom subCodeLen subEntryOff subQRetOff subNumCallers
      subBitsBound subMkCode hE hQ hC hB R hr₀ inMode paMode qFuel hQF hIn b q h m f
      hEnd hQUp hHD hMid hFlt
    dsimp only [red1Bits, red1Len]
    omega
  hStep2 := fun sharedFuel {_ _ _} j G_geom subCodeLen subEntryOff subQRetOff subNumCallers
      subBitsBound subMkCode hE hQ hC hB R hr₀ inMode paMode qF1 qF2 hQF1 hQF2 hIn b q h m f
      hEnd hQUp hHD hMid hFlt => by
    have h0 := step2MkCodeG_instrBits sharedFuel j G_geom subCodeLen subEntryOff subQRetOff
      subNumCallers subBitsBound subMkCode hE hQ hC hB R hr₀ inMode paMode qF1 qF2 hQF1 hQF2 hIn
      b q h m f hEnd hQUp hHD hMid hFlt
    dsimp only [red2Bits, red2Len]
    omega

/-- Replace only `instrBitsBound` / `hInstrBits` on an `AdvSubWhere`, leaving `comp`, `mkCode`,
`codeLen`, `numCallers`, `mkRetTargets`, `entryOff`, `qRetOff`, `aInLen`, and `timeBudget`
definitionally unchanged. -/
@[expose] def advSubWhereWithBits {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth)
    (newBound : ℕ)
    (hNew : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      basePC + sub.codeLen + 10 < immCapC →
      qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
      ((sub.mkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ newBound) :
    AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth :=
  { sub with instrBitsBound := newBound, hInstrBits := hNew }

theorem advSubWhereWithBits_comp {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth)
    (newBound : ℕ) (hNew) :
    (advSubWhereWithBits sub newBound hNew).comp = sub.comp := rfl

theorem advSubWhereWithBits_timeBudget {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth)
    (newBound : ℕ) (hNew) :
    (advSubWhereWithBits sub newBound hNew).timeBudget = sub.timeBudget := rfl

theorem advSubWhereWithBits_codeLen {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth)
    (newBound : ℕ) (hNew) :
    (advSubWhereWithBits sub newBound hNew).codeLen = sub.codeLen := rfl

theorem advSubWhereWithBits_numCallers {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth)
    (newBound : ℕ) (hNew) :
    (advSubWhereWithBits sub newBound hNew).numCallers = sub.numCallers := rfl

theorem advSubWhereWithBits_aInLen {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth)
    (newBound : ℕ) (hNew) :
    (advSubWhereWithBits sub newBound hNew).aInLen = sub.aInLen := rfl

theorem advSubWhereWithBits_instrBitsBound {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth)
    (newBound : ℕ) (hNew) :
    (advSubWhereWithBits sub newBound hNew).instrBitsBound = newBound := rfl

theorem subMatchesSkel_advSubWhereWithBits_congr
    {ιP₀ ιP₁ ιP₂ ιG ιOut₁ ιOut₂ : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb₁ : OracleSpec ιP₁} {bAmb₁ : Prim_amb₁.Domain → ℕ}
    {spec_out₁ : OracleSpec ιOut₁} {ansOut₁ : spec_out₁.Domain → ℕ}
    {mode₁ : CapMode} {clsP₁ : Fin 4 → spec_out₁.Domain → Bool}
    {Prim_amb₂ : OracleSpec ιP₂} {bAmb₂ : Prim_amb₂.Domain → ℕ}
    {spec_out₂ : OracleSpec ιOut₂} {ansOut₂ : spec_out₂.Domain → ℕ}
    {mode₂ : CapMode} {clsP₂ : Fin 4 → spec_out₂.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb₁.Domain] [BitCodec (Σ q : Prim_amb₁.Domain, Prim_amb₁.Range q)]
    [BitCodec spec_out₁.Domain] [BitCodec (Σ q : spec_out₁.Domain, spec_out₁.Range q)]
    [BitCodec Prim_amb₂.Domain] [BitCodec (Σ q : Prim_amb₂.Domain, Prim_amb₂.Range q)]
    [BitCodec spec_out₂.Domain] [BitCodec (Σ q : spec_out₂.Domain, spec_out₂.Range q)]
    {AE₁ : AmbEnv Prim bPrim Prim_amb₁ bAmb₁ spec_out₁ ansOut₁ mode₁ clsP₁}
    {AE₂ : AmbEnv Prim bPrim Prim_amb₂ bAmb₂ spec_out₂ ansOut₂ mode₂ clsP₂}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ}
    {initP0₁ initP0₂ : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    {sub₁ : AdvSubWhere (G := G) AE₁ ansG n_G qPred aIn r_A w slotWords initP0₁ depth}
    {sub₂ : AdvSubWhere (G := G) AE₂ ansG n_G qPred aIn r_A w slotWords initP0₂ depth}
    {b₁ b₂ : ℕ} {h₁ h₂}
    (h : SubMatchesSkel (skelOfAdvSub sub₁) sub₂) :
    SubMatchesSkel (skelOfAdvSub (advSubWhereWithBits sub₁ b₁ h₁))
      (advSubWhereWithBits sub₂ b₂ h₂) := h

/-- Policy-equipped 1-stage `AdvSubWhere` combinator: identical to `BankedChainStages.step1AdvSub`
on every field except `instrBitsBound`, which uses `P.cost1 R`. -/
@[expose] def StageRelocPolicy.step1AdvSub (P : StageRelocPolicy) {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In)
    (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec)
    {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv) :
    AdvSubWhere AE ansG_out n_out qPredOut outIn r_A w slotWords initP0 (j.val + 1) :=
  advSubWhereWithBits
    (Computational.Proofs.WordRAM.Link.BankedChainStages.step1AdvSub j G_geom sub hSubCallers R
      hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin S)
    (sub.instrBitsBound + P.cost1 R +
      500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000)
    (fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
      P.hStep1 j G_geom sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.instrBitsBound sub.mkCode sub.hEntryOff sub.hQRetOff hSubCallers sub.hInstrBits
        R hr₀ inMode paMode qFuel S.hQFuelSmall S.hInSmall basePC qUpPC hDonePC midPrimPC faultPC
        hEnd hQUp hHD hMid hFlt)

theorem StageRelocPolicy.step1AdvSub_comp (P : StageRelocPolicy) {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec) {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv) :
    (P.step1AdvSub j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_step Q_fin S).comp =
    (Computational.Proofs.WordRAM.Link.BankedChainStages.step1AdvSub j G_geom sub hSubCallers R
      hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin S).comp := rfl

theorem StageRelocPolicy.step1AdvSub_timeBudget (P : StageRelocPolicy) {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec) {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv) :
    (P.step1AdvSub j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_step Q_fin S).timeBudget =
    (Computational.Proofs.WordRAM.Link.BankedChainStages.step1AdvSub j G_geom sub hSubCallers R
      hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin S).timeBudget := rfl

theorem StageRelocPolicy.step1AdvSub_codeLen (P : StageRelocPolicy) {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec) {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv) :
    (P.step1AdvSub j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_step Q_fin S).codeLen =
    (Computational.Proofs.WordRAM.Link.BankedChainStages.step1AdvSub j G_geom sub hSubCallers R
      hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin S).codeLen := rfl

theorem StageRelocPolicy.step1AdvSub_numCallers (P : StageRelocPolicy) {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec) {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv) :
    (P.step1AdvSub j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_step Q_fin S).numCallers =
    (Computational.Proofs.WordRAM.Link.BankedChainStages.step1AdvSub j G_geom sub hSubCallers R
      hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin S).numCallers := rfl

theorem StageRelocPolicy.step1AdvSub_aInLen (P : StageRelocPolicy) {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec) {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv) :
    (P.step1AdvSub j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_step Q_fin S).aInLen = outInLen := rfl

theorem StageRelocPolicy.step1AdvSub_instrBitsBound (P : StageRelocPolicy)
    {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : PhaseQSpec) {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv) :
    (P.step1AdvSub j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_step Q_fin S).instrBitsBound =
    sub.instrBitsBound + P.cost1 R +
      500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000 := rfl

theorem StageRelocPolicy.subMatchesSkel_step1_congr (P : StageRelocPolicy)
    {ιP ιA₁ ιA₂ ιG ιW ιOut₁ ιOut₂ ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb₁ : OracleSpec ιA₁} {Prim_amb₂ : OracleSpec ιA₂}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out₁ : OracleSpec ιOut₁} {spec_out₂ : OracleSpec ιOut₂} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb₁.Domain] [BitCodec (Σ q : Prim_amb₁.Domain, Prim_amb₁.Range q)]
    [BitCodec Prim_amb₂.Domain] [BitCodec (Σ q : Prim_amb₂.Domain, Prim_amb₂.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out₁.Domain] [BitCodec (Σ q : spec_out₁.Domain, spec_out₁.Range q)]
    [BitCodec spec_out₂.Domain] [BitCodec (Σ q : spec_out₂.Domain, spec_out₂.Range q)]
    {bPrim : Prim.Domain → ℕ}
    {bAmb₁ : Prim_amb₁.Domain → ℕ} {ansOut₁ : spec_out₁.Domain → ℕ}
    {mode₁ : CapMode} {clsP₁ : Fin 4 → spec_out₁.Domain → Bool}
    {bAmb₂ : Prim_amb₂.Domain → ℕ} {ansOut₂ : spec_out₂.Domain → ℕ}
    {mode₂ : CapMode} {clsP₂ : Fin 4 → spec_out₂.Domain → Bool}
    {AE₁ : AmbEnv Prim bPrim Prim_amb₁ bAmb₁ spec_out₁ ansOut₁ mode₁ clsP₁}
    {AE₂ : AmbEnv Prim bPrim Prim_amb₂ bAmb₂ spec_out₂ ansOut₂ mode₂ clsP₂}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ}
    {initP0₁ initP0₂ : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub₁ : AdvSubWhere AE₁ ansG_in n_in qPredIn aIn r_A w slotWords initP0₁ j.val}
    {sub₂ : AdvSubWhere AE₂ ansG_in n_in qPredIn aIn r_A w slotWords initP0₂ j.val}
    {hSubCallers₁ : sub₁.numCallers + 3 < immCapC}
    {hSubCallers₂ : sub₂.numCallers + 3 < immCapC}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool}
    {outInLen : ℕ} {toIn₁ toIn₂ : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : PhaseQSpec} {Inv : ℕ → RAMSnapshot R.r → Prop}
    {S₁ : Step1Spec AE₁ ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub₁ R hr₀ ws
      outInLen toIn₁ inMode paMode qFuel Q_init Q_step Q_fin Inv}
    {S₂ : Step1Spec AE₂ ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub₂ R hr₀ ws
      outInLen toIn₂ inMode paMode qFuel Q_init Q_step Q_fin Inv}
    (h : SubMatchesSkel
      (skelOfAdvSub (Computational.Proofs.WordRAM.Link.BankedChainStages.step1AdvSub j G_geom sub₁
        hSubCallers₁ R hr₀ ws outInLen toIn₁ inMode paMode qFuel Q_init Q_step Q_fin S₁))
      (Computational.Proofs.WordRAM.Link.BankedChainStages.step1AdvSub j G_geom sub₂
        hSubCallers₂ R hr₀ ws outInLen toIn₂ inMode paMode qFuel Q_init Q_step Q_fin S₂)) :
    SubMatchesSkel
      (skelOfAdvSub (P.step1AdvSub j G_geom sub₁ hSubCallers₁ R hr₀ ws outInLen toIn₁ inMode paMode
        qFuel Q_init Q_step Q_fin S₁))
      (P.step1AdvSub j G_geom sub₂ hSubCallers₂ R hr₀ ws outInLen toIn₂ inMode paMode
        qFuel Q_init Q_step Q_fin S₂) := subMatchesSkel_advSubWhereWithBits_congr h

/-- Policy-equipped shared-fuel 2-stage `AdvSubWhere` combinator: identical to
`BankedChainStages.step2AdvSubShared` on every field except `instrBitsBound`, which uses
`P.cost2 R`. -/
@[expose] def StageRelocPolicy.step2AdvSubShared (P : StageRelocPolicy)
    {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In)
    (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin) :
    AdvSubWhere AE ansG_out n_out qPredOut outIn r_A w slotWords initP0 (j.val + 1) :=
  advSubWhereWithBits
    (Computational.Proofs.WordRAM.Link.BankedChainStages.step2AdvSubShared j G_geom sub hSubCallers
      R hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin S)
    (sub.instrBitsBound + P.cost2 R +
      500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 200000)
    (fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
      P.hStep2 true j G_geom sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.instrBitsBound sub.mkCode sub.hEntryOff sub.hQRetOff hSubCallers sub.hInstrBits
        R hr₀ inMode paMode qFuel qFuel S.hQFuel1Small S.hQFuel2Small S.hInSmall basePC qUpPC
        hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt)

theorem StageRelocPolicy.step2AdvSubShared_comp (P : StageRelocPolicy)
    {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin) :
    (P.step2AdvSubShared j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S).comp =
    (Computational.Proofs.WordRAM.Link.BankedChainStages.step2AdvSubShared j G_geom sub hSubCallers
      R hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin S).comp := rfl

theorem StageRelocPolicy.step2AdvSubShared_timeBudget (P : StageRelocPolicy)
    {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin) :
    (P.step2AdvSubShared j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S).timeBudget =
    (Computational.Proofs.WordRAM.Link.BankedChainStages.step2AdvSubShared j G_geom sub hSubCallers
      R hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      S).timeBudget := rfl

theorem StageRelocPolicy.step2AdvSubShared_codeLen (P : StageRelocPolicy)
    {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin) :
    (P.step2AdvSubShared j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S).codeLen =
    (Computational.Proofs.WordRAM.Link.BankedChainStages.step2AdvSubShared j G_geom sub hSubCallers
      R hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      S).codeLen := rfl

theorem StageRelocPolicy.step2AdvSubShared_numCallers (P : StageRelocPolicy)
    {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin) :
    (P.step2AdvSubShared j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S).numCallers =
    (Computational.Proofs.WordRAM.Link.BankedChainStages.step2AdvSubShared j G_geom sub hSubCallers
      R hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      S).numCallers := rfl

theorem StageRelocPolicy.step2AdvSubShared_aInLen (P : StageRelocPolicy)
    {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin) :
    (P.step2AdvSubShared j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S).aInLen = outInLen := rfl

theorem StageRelocPolicy.step2AdvSubShared_instrBitsBound (P : StageRelocPolicy)
    {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin) :
    (P.step2AdvSubShared j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S).instrBitsBound =
    sub.instrBitsBound + P.cost2 R +
      500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 200000 := rfl

theorem StageRelocPolicy.subMatchesSkel_step2Shared_congr (P : StageRelocPolicy)
    {ιP ιA₁ ιA₂ ιG ιW ιOut₁ ιOut₂ ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb₁ : OracleSpec ιA₁} {Prim_amb₂ : OracleSpec ιA₂}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out₁ : OracleSpec ιOut₁} {spec_out₂ : OracleSpec ιOut₂} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb₁.Domain] [BitCodec (Σ q : Prim_amb₁.Domain, Prim_amb₁.Range q)]
    [BitCodec Prim_amb₂.Domain] [BitCodec (Σ q : Prim_amb₂.Domain, Prim_amb₂.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out₁.Domain] [BitCodec (Σ q : spec_out₁.Domain, spec_out₁.Range q)]
    [BitCodec spec_out₂.Domain] [BitCodec (Σ q : spec_out₂.Domain, spec_out₂.Range q)]
    {bPrim : Prim.Domain → ℕ}
    {bAmb₁ : Prim_amb₁.Domain → ℕ} {ansOut₁ : spec_out₁.Domain → ℕ}
    {mode₁ : CapMode} {clsP₁ : Fin 4 → spec_out₁.Domain → Bool}
    {bAmb₂ : Prim_amb₂.Domain → ℕ} {ansOut₂ : spec_out₂.Domain → ℕ}
    {mode₂ : CapMode} {clsP₂ : Fin 4 → spec_out₂.Domain → Bool}
    {AE₁ : AmbEnv Prim bPrim Prim_amb₁ bAmb₁ spec_out₁ ansOut₁ mode₁ clsP₁}
    {AE₂ : AmbEnv Prim bPrim Prim_amb₂ bAmb₂ spec_out₂ ansOut₂ mode₂ clsP₂}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ}
    {initP0₁ initP0₂ : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub₁ : AdvSubWhere AE₁ ansG_in n_in qPredIn aIn r_A w slotWords initP0₁ j.val}
    {sub₂ : AdvSubWhere AE₂ ansG_in n_in qPredIn aIn r_A w slotWords initP0₂ j.val}
    {hSubCallers₁ : sub₁.numCallers + 6 < immCapC}
    {hSubCallers₂ : sub₂.numCallers + 6 < immCapC}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool}
    {outInLen : ℕ} {toIn₁ toIn₂ : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre : ℕ → RAMSnapshot R.r → Prop} {InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    {S₁ : Step2Spec AE₁ ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub₁ R hr₀ ws
      outInLen toIn₁ inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin}
    {S₂ : Step2Spec AE₂ ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub₂ R hr₀ ws
      outInLen toIn₂ inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin}
    (h : SubMatchesSkel
      (skelOfAdvSub (Computational.Proofs.WordRAM.Link.BankedChainStages.step2AdvSubShared j G_geom
        sub₁ hSubCallers₁ R hr₀ ws outInLen toIn₁ inMode paMode qFuel Q_init Q_pre Q_res Q_post
        Q_cd Q_fin S₁))
      (Computational.Proofs.WordRAM.Link.BankedChainStages.step2AdvSubShared j G_geom sub₂
        hSubCallers₂ R hr₀ ws outInLen toIn₂ inMode paMode qFuel Q_init Q_pre Q_res Q_post
        Q_cd Q_fin S₂)) :
    SubMatchesSkel
      (skelOfAdvSub (P.step2AdvSubShared j G_geom sub₁ hSubCallers₁ R hr₀ ws outInLen toIn₁ inMode
        paMode qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin S₁))
      (P.step2AdvSubShared j G_geom sub₂ hSubCallers₂ R hr₀ ws outInLen toIn₂ inMode
        paMode qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin S₂) :=
  subMatchesSkel_advSubWhereWithBits_congr h

/-- Exact total instruction length of `refuseCorrB0Transducer` (`10 + 389 + 6 = 405`). -/
theorem refuseCorrB0Transducer_len_eq (M : RefuseParams) :
    red1Len (refuseCorrB0Transducer M) = 405 := by
  dsimp only [red1Len, refuseCorrB0Transducer]
  rw [initProg_length, handleProg_length, finProg_length]

/-! ## §2. Generalized Policy-Parametric Budget `SessRelocBudget P` & `SessRedsRelocCapsAt` -/

/-- Policy-parametric 1-stage Adv-stage cap: `red1Bits R ≤ capB` and
`P.cost1 R + 500 * 60 + 500 * 24 + 200000 ≤ capI`. -/
@[expose] def Red1RelocCap (P : StageRelocPolicy) (capB capI : ℕ)
    (R : OracleRAMTransducer) : Prop :=
  red1Bits R ≤ capB ∧ P.cost1 R + 500 * 60 + 500 * 24 + 200000 ≤ capI

/-- 1-stage Coin-closer cap: `red1Bits R ≤ capB` and `red1Bits R + 10000 * red1Len R ≤ capCoinI`. -/
@[expose] def Red1CoinCap (capB capCoinI : ℕ) (R : OracleRAMTransducer) : Prop :=
  red1Bits R ≤ capB ∧ red1Bits R + 10000 * red1Len R ≤ capCoinI

/-- Policy-parametric 2-stage Adv-stage cap: `red2Bits R ≤ capB` and
`P.cost2 R + 500 * 60 + 500 * 24 + 200000 ≤ capI`. -/
@[expose] def Red2RelocCap (P : StageRelocPolicy) (capB capI : ℕ)
    (R : TwoStageRAMTransducer) : Prop :=
  red2Bits R ≤ capB ∧ P.cost2 R + 500 * 60 + 500 * 24 + 200000 ≤ capI

/-- 2-stage Coin-closer cap: `red2Bits R ≤ capB` and `red2Bits R + 10000 * red2Len R ≤ capCoinI`. -/
@[expose] def Red2CoinCap (capB capCoinI : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  red2Bits R ≤ capB ∧ red2Bits R + 10000 * red2Len R ≤ capCoinI

/-- Policy-parametric tiered budget for the 8-hop banked Session chain (`BankedSessionChain` and
`PrefixChainEnvGuard`), decoupling Adv-stage costs (`P.cost1`/`P.cost2`) from coin-close costs
(`coin1_M1_I`, `coin1_M2_I`, `coin2_S_I`). -/
structure SessRelocBudget (P : StageRelocPolicy) where
  D_sess : ℕ
  codeSlack : ℕ
  refuseInstr : ℕ
  tierXS_B : ℕ
  tierXS_I : ℕ
  tierS_B : ℕ
  tierS_I : ℕ
  tierM1_B : ℕ
  tierM1_I : ℕ
  tierM2_B : ℕ
  tierM2_I : ℕ
  tierL_B : ℕ
  tierL_I : ℕ
  coin1_M1_I : ℕ
  coin1_M2_I : ℕ
  coin2_S_I : ℕ
  hRefuseCode : 5 * 1048576 + 10000 ≤ codeSlack
  hRefuseInstr : ∀ R : OracleRAMTransducer,
    red1Bits R < 1048576 → red1Len R ≤ 405 →
    P.cost1 R + 127000 ≤ refuseInstr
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

/-- Worst-case 8-hop Adv path accumulator. -/
@[expose] def SessRelocBudget.maxInstr {P : StageRelocPolicy} (B : SessRelocBudget P) : ℕ :=
  B.refuseInstr + B.tierM1_I + B.tierXS_I + B.tierL_I +
    B.tierXS_I + B.tierS_I + B.tierXS_I + B.tierXS_I

/-- Worst-case depth-4 `FsG` accumulator (`refuse + M1 + XS + L`). -/
@[expose] def SessRelocBudget.fsDepth4Max {P : StageRelocPolicy} (B : SessRelocBudget P) : ℕ :=
  B.refuseInstr + B.tierM1_I + B.tierXS_I + B.tierL_I

theorem SessRelocBudget.codeLen_le {P : StageRelocPolicy} (B : SessRelocBudget P) {bits : ℕ}
    (hb : bits ≤ B.tierL_B) :
    5 * bits + 120 + 60 + 24 + 10000 ≤ B.codeSlack := by
  have h := B.hCodeMax
  omega

theorem SessRelocBudget.closeAdv_l2_le {P : StageRelocPolicy} (B : SessRelocBudget P) {acc : ℕ}
    (h : acc ≤ B.maxInstr) :
    150000 + acc + 500 * (515 + 2 * 65) + 800 + 2 ^ 21 ≤ B.D_sess := by
  have hm := B.hCloseAdv
  unfold SessRelocBudget.maxInstr at h
  omega

theorem SessRelocBudget.closeAdv_l3_le {P : StageRelocPolicy} (B : SessRelocBudget P) {acc : ℕ}
    (h : acc ≤ B.maxInstr) :
    160000 + acc + 500 * (515 + 2 * 59) + 800 + 1090000 ≤ B.D_sess := by
  have hm := B.hCloseAdv
  unfold SessRelocBudget.maxInstr at h
  omega

theorem SessRelocBudget.closeCoin1_l2_le_M1 {P : StageRelocPolicy} (B : SessRelocBudget P)
    {acc cI : ℕ} (hAcc : acc ≤ B.refuseInstr) (hC : cI ≤ B.coin1_M1_I) :
    150000 + acc + cI + 500 * 60 + 500 * (525 + 2 * 65) + 30000 + 2 ^ 21 ≤ B.D_sess := by
  have hm := B.hCloseCoin1_M1
  omega

theorem SessRelocBudget.closeCoin1_l2_le_M2 {P : StageRelocPolicy} (B : SessRelocBudget P)
    {acc cI : ℕ} (hAcc : acc = 0) (hC : cI ≤ B.coin1_M2_I) :
    150000 + acc + cI + 500 * 60 + 500 * (525 + 2 * 65) + 30000 + 2 ^ 21 ≤ B.D_sess := by
  have hm := B.hCloseCoin1_M2
  omega

theorem SessRelocBudget.closeCoin1_l3_le_M1 {P : StageRelocPolicy} (B : SessRelocBudget P)
    {acc cI : ℕ} (hAcc : acc ≤ B.refuseInstr) (hC : cI ≤ B.coin1_M1_I) :
    160000 + acc + cI + 500 * 60 + 500 * (525 + 2 * 59) + 30000 + 1090000 ≤ B.D_sess := by
  have hm := B.hCloseCoin1_M1
  omega

theorem SessRelocBudget.closeCoin1_l3_le_M2 {P : StageRelocPolicy} (B : SessRelocBudget P)
    {acc cI : ℕ} (hAcc : acc = 0) (hC : cI ≤ B.coin1_M2_I) :
    160000 + acc + cI + 500 * 60 + 500 * (525 + 2 * 59) + 30000 + 1090000 ≤ B.D_sess := by
  have hm := B.hCloseCoin1_M2
  omega

theorem SessRelocBudget.closeCoin2_l2_le {P : StageRelocPolicy} (B : SessRelocBudget P)
    {acc cI : ℕ} (hAcc : acc ≤ B.fsDepth4Max + B.tierXS_I) (hC : cI ≤ B.coin2_S_I) :
    150000 + acc + cI + 500 * 60 + 500 * (615 + 2 * 65) + 60000 + 2 ^ 21 ≤ B.D_sess := by
  have hm := B.hCloseCoin2_S
  unfold SessRelocBudget.fsDepth4Max at hAcc
  omega

theorem SessRelocBudget.closeCoin2_l3_le {P : StageRelocPolicy} (B : SessRelocBudget P)
    {acc cI : ℕ} (hAcc : acc ≤ B.fsDepth4Max + B.tierXS_I) (hC : cI ≤ B.coin2_S_I) :
    160000 + acc + cI + 500 * 60 + 500 * (615 + 2 * 59) + 60000 + 1090000 ≤ B.D_sess := by
  have hm := B.hCloseCoin2_S
  unfold SessRelocBudget.fsDepth4Max at hAcc
  omega

/-- Lossless embedding of any `SessChainBudget` into `SessRelocBudget .legacy11500`. -/
@[expose] def SessRelocBudget.ofSessChainBudget (B : SessChainBudget) :
    SessRelocBudget .legacy11500 where
  D_sess := B.D_sess
  codeSlack := B.codeSlack
  refuseInstr := B.refuseInstr
  tierXS_B := B.tierXS_B
  tierXS_I := B.tierXS_I
  tierS_B := B.tierS_B
  tierS_I := B.tierS_I
  tierM1_B := B.tierM1_B
  tierM1_I := B.tierM1_I
  tierM2_B := B.tierM2_B
  tierM2_I := B.tierM2_I
  tierL_B := B.tierL_B
  tierL_I := B.tierL_I
  coin1_M1_I := B.tierM1_I
  coin1_M2_I := B.tierM2_I
  coin2_S_I := B.tierS_I
  hRefuseCode := B.hRefuseCode
  hRefuseInstr := fun R hB hL => by
    have h0 := B.hRefuseInstr
    dsimp only [StageRelocPolicy.legacy11500]
    omega
  hCodeMax := B.hCodeMax
  hCodeImm := B.hCodeImm
  hCodeImmCoin := B.hCodeImmCoin
  hMono_B := B.hMono_B
  hMono_I := B.hMono_I
  hCloseAdv := B.closeAdv_l2_le le_rfl
  hCloseCoin1_M1 := B.closeCoin1_l2_le (by unfold SessChainBudget.maxInstr; omega)
  hCloseCoin1_M2 := by
    have h := B.closeCoin1_l2_le (acc := 0) (cI := B.tierM2_I)
      (by have := B.hMono_I; unfold SessChainBudget.maxInstr; omega)
    omega
  hCloseCoin2_S := B.closeCoin2_l2_le (by
    unfold SessChainBudget.maxInstr; omega)

/-- **Policy-parametric 34-reduction static cap bundle (`SessRedsRelocCapsAt`)** matching the exact
index guards of `SessionRedsPhaseSpecs` and `SessRedsStaticCapsAt`. -/
structure SessRedsRelocCapsAt (P : StageRelocPolicy) (B : SessRelocBudget P) (qep q : ℕ)
    (D : SessionRAMReds) : Prop where
  spkLeakRed : Red1RelocCap P B.tierM1_B B.tierM1_I D.spk.spkLeakRed
  spkLeakRedU : Red1RelocCap P B.tierXS_B B.tierXS_I D.spk.spkLeakRedU
  hop2PrgRedK : ∀ j < spkSwapHybridCount, Red1CoinCap B.tierM2_B B.coin1_M2_I (D.spk.hop2PrgRedK j)
  hop2PrfRedK : ∀ j < spkSwapHybridCount, Red1RelocCap P B.tierM2_B B.tierM2_I (D.spk.hop2PrfRedK j)
  challSim : Red1RelocCap P B.tierXS_B B.tierXS_I D.fig8.challSim
  privRedB : ∀ i < qep + 2, Red1RelocCap P B.tierXS_B B.tierXS_I (D.fig8.privRedB i)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.fig8.redCKAAuth tL)
  redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.fig8.redPRNGAuth tL t)
  redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j ≤ q → Red1RelocCap P B.tierM1_B B.tierM1_I (D.fig8.redFSAuth stage la j tL t)
  redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.fig8.redCKAPriv tL i)
  redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.fig8.redCKAPrivU tL i)
  redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.fig8.redPRNGPriv tL i)
  redFSPriv : ∀ i < qep + 2, Red1RelocCap P B.tierM1_B B.tierM1_I (D.fig8.redFSPriv i)
  redFSPrivCoin : ∀ i < qep + 2, Red1RelocCap P B.tierM1_B B.tierM1_I (D.fig8.redFSPrivCoin i)
  pubRed : Red1RelocCap P B.tierXS_B B.tierXS_I D.fs.pubRed
  prgRedZero : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    Red2CoinCap B.tierS_B B.coin2_S_I (D.fs.prgRedZero m)
  multiRed : ∀ la : Bool, Red2RelocCap P B.tierS_B B.tierS_I (D.fs.multiRed la)
  slotSaltRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    Red1RelocCap P B.tierXS_B B.tierXS_I (D.fs.slotSaltRed m)
  lSaltRed : Red1RelocCap P B.tierXS_B B.tierXS_I D.fs.lSaltRed
  slotWireRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    Red1RelocCap P B.tierXS_B B.tierXS_I (D.fs.slotWireRed m)
  lWireRed : Red1RelocCap P B.tierXS_B B.tierXS_I D.fs.lWireRed
  prgRedAuth : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    Red2CoinCap B.tierS_B B.coin2_S_I (D.fs.prgRedAuth m)
  multiRedAuth : ∀ la : Bool, Red2RelocCap P B.tierS_B B.tierS_I (D.fs.multiRedAuth la)
  simFig8 : Red1RelocCap P B.tierM1_B B.tierM1_I D.simFig8
  simDeliverForge : Red1RelocCap P B.tierM1_B B.tierM1_I D.simDeliverForge
  epoch0Red : Red1CoinCap B.tierM1_B B.coin1_M1_I D.epoch0Red
  uniformStartRed : Red1CoinCap B.tierM1_B B.coin1_M1_I D.uniformStartRed
  challSimDF : Red1RelocCap P B.tierXS_B B.tierXS_I D.challSimDF
  B_cka : ∀ (tL : Option ℕ) (t : ℕ),
    t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_cka tL t)
  B_prng : ∀ (tL : Option ℕ) (t : ℕ),
    t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_prng tL t)
  B_fs : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    j < q → t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1RelocCap P B.tierM2_B B.tierM2_I (D.B_fs stage la j tL t)
  B_cka_u : ∀ (tL : Option ℕ) (par : Bool), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_cka_u tL par)
  B_prng_u : ∀ (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_prng_u tL par t)
  B_fs_u : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j < q → Red1RelocCap P B.tierL_B B.tierL_I (D.B_fs_u stage la j tL par t)

private theorem red1RelocCap_legacy_of_static {capB capL capI : ℕ} {R : OracleRAMTransducer}
    (hStep : capB + 11500 * capL + 500 * 60 + 500 * 24 + 200000 ≤ capI)
    (h : Red1StaticCap capB capL R) :
    Red1RelocCap .legacy11500 capB capI R := by
  refine ⟨h.1, ?_⟩
  dsimp only [StageRelocPolicy.legacy11500]
  have h1 := h.1; have h2 := h.2; omega

private theorem red1CoinCap_of_static {capB capL capI : ℕ} {R : OracleRAMTransducer}
    (hStep : capB + 11500 * capL + 500 * 60 + 500 * 24 + 200000 ≤ capI)
    (h : Red1StaticCap capB capL R) :
    Red1CoinCap capB capI R :=
  ⟨h.1, SessChainBudget.coinInstr_le hStep h.1 h.2⟩

private theorem red2RelocCap_legacy_of_static {capB capL capI : ℕ} {R : TwoStageRAMTransducer}
    (hStep : capB + 11500 * capL + 500 * 60 + 500 * 24 + 200000 ≤ capI)
    (h : Red2StaticCap capB capL R) :
    Red2RelocCap .legacy11500 capB capI R := by
  refine ⟨h.1, ?_⟩
  dsimp only [StageRelocPolicy.legacy11500]
  have h1 := h.1; have h2 := h.2; omega

private theorem red2CoinCap_of_static {capB capL capI : ℕ} {R : TwoStageRAMTransducer}
    (hStep : capB + 11500 * capL + 500 * 60 + 500 * 24 + 200000 ≤ capI)
    (h : Red2StaticCap capB capL R) :
    Red2CoinCap capB capI R :=
  ⟨h.1, SessChainBudget.coinInstr_le hStep h.1 h.2⟩

/-- Lift any `SessRedsStaticCapsAt B qep q D` directly to
`SessRedsRelocCapsAt .legacy11500 (SessRelocBudget.ofSessChainBudget B) qep q D`. -/
theorem SessRedsRelocCapsAt.ofStaticCaps {B : SessChainBudget} {qep q : ℕ} {D : SessionRAMReds}
    (hCaps : SessRedsStaticCapsAt B qep q D) :
    SessRedsRelocCapsAt .legacy11500 (SessRelocBudget.ofSessChainBudget B) qep q D where
  spkLeakRed := red1RelocCap_legacy_of_static B.hM1_step hCaps.spkLeakRed
  spkLeakRedU := red1RelocCap_legacy_of_static B.hXS_step hCaps.spkLeakRedU
  hop2PrgRedK j hj := red1CoinCap_of_static B.hM2_step (hCaps.hop2PrgRedK j hj)
  hop2PrfRedK j hj := red1RelocCap_legacy_of_static B.hM2_step (hCaps.hop2PrfRedK j hj)
  challSim := red1RelocCap_legacy_of_static B.hXS_step hCaps.challSim
  privRedB i hi := red1RelocCap_legacy_of_static B.hXS_step (hCaps.privRedB i hi)
  redCKAAuth tL htL := red1RelocCap_legacy_of_static B.hM1_step (hCaps.redCKAAuth tL htL)
  redPRNGAuth tL t htL ht := red1RelocCap_legacy_of_static B.hM1_step (hCaps.redPRNGAuth tL t htL ht)
  redFSAuth s la j tL t htL ht hj :=
    red1RelocCap_legacy_of_static B.hM1_step (hCaps.redFSAuth s la j tL t htL ht hj)
  redCKAPriv tL i hi htL := red1RelocCap_legacy_of_static B.hM1_step (hCaps.redCKAPriv tL i hi htL)
  redCKAPrivU tL i hi htL := red1RelocCap_legacy_of_static B.hM1_step (hCaps.redCKAPrivU tL i hi htL)
  redPRNGPriv tL i hi htL := red1RelocCap_legacy_of_static B.hM1_step (hCaps.redPRNGPriv tL i hi htL)
  redFSPriv i hi := red1RelocCap_legacy_of_static B.hM1_step (hCaps.redFSPriv i hi)
  redFSPrivCoin i hi := red1RelocCap_legacy_of_static B.hM1_step (hCaps.redFSPrivCoin i hi)
  pubRed := red1RelocCap_legacy_of_static B.hXS_step hCaps.pubRed
  prgRedZero m hm := red2CoinCap_of_static B.hS_step (hCaps.prgRedZero m hm)
  multiRed la := red2RelocCap_legacy_of_static B.hS_step (hCaps.multiRed la)
  slotSaltRed m hm := red1RelocCap_legacy_of_static B.hXS_step (hCaps.slotSaltRed m hm)
  lSaltRed := red1RelocCap_legacy_of_static B.hXS_step hCaps.lSaltRed
  slotWireRed m hm := red1RelocCap_legacy_of_static B.hXS_step (hCaps.slotWireRed m hm)
  lWireRed := red1RelocCap_legacy_of_static B.hXS_step hCaps.lWireRed
  prgRedAuth m hm := red2CoinCap_of_static B.hS_step (hCaps.prgRedAuth m hm)
  multiRedAuth la := red2RelocCap_legacy_of_static B.hS_step (hCaps.multiRedAuth la)
  simFig8 := red1RelocCap_legacy_of_static B.hM1_step hCaps.simFig8
  simDeliverForge := red1RelocCap_legacy_of_static B.hM1_step hCaps.simDeliverForge
  epoch0Red := red1CoinCap_of_static B.hM1_step hCaps.epoch0Red
  uniformStartRed := red1CoinCap_of_static B.hM1_step hCaps.uniformStartRed
  challSimDF := red1RelocCap_legacy_of_static B.hXS_step hCaps.challSimDF
  B_cka tL t ht hAdm := red1RelocCap_legacy_of_static B.hM1_step (hCaps.B_cka tL t ht hAdm)
  B_prng tL t ht hAdm := red1RelocCap_legacy_of_static B.hM1_step (hCaps.B_prng tL t ht hAdm)
  B_fs s la j tL t hj ht hAdm :=
    red1RelocCap_legacy_of_static B.hM2_step (hCaps.B_fs s la j tL t hj ht hAdm)
  B_cka_u tL par htL := red1RelocCap_legacy_of_static B.hM1_step (hCaps.B_cka_u tL par htL)
  B_prng_u tL par t htL ht :=
    red1RelocCap_legacy_of_static B.hM1_step (hCaps.B_prng_u tL par t htL ht)
  B_fs_u s la j tL par t htL ht hj :=
    red1RelocCap_legacy_of_static B.hL_step (hCaps.B_fs_u s la j tL par t htL ht hj)

/-- Extract the uniform `SessChainBudget.legacy60` static caps directly from any
`SessionRedsPhaseSpecs` bundle (zero extra hypotheses for backwards compatibility). -/
theorem sessRedsStaticCapsAt_legacy60_of_phaseSpecs {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {w n_red qep q nAns_sess : ℕ}
    {primImpl : QueryImpl (SessionPrim.sessPrimSpec ℓ Pt) ProbComp}
    {D : SessionRAMReds} {bPrim : (SessionPrim.sessPrimSpec ℓ Pt).Domain → ℕ}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns_sess bPrim) :
    SessRedsStaticCapsAt .legacy60 qep q D := by
  have mk1 : ∀ {R : OracleRAMTransducer},
      ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP ≤ sessProgBitsCap →
      R.initP.length + R.handleP.length + R.finishP.length ≤ sessProgLenCap →
      Red1StaticCap (2 ^ 55) (2 ^ 42) R := fun hb hl =>
    ⟨le_trans hb (by unfold sessProgBitsCap; decide),
     le_trans hl (by unfold sessProgLenCap; decide)⟩
  have mk2 : ∀ {R : TwoStageRAMTransducer},
      ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP ≤
        sessProgBitsCap →
      R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length ≤ sessProgLenCap →
      Red2StaticCap (2 ^ 55) (2 ^ 42) R := fun hb hl =>
    ⟨le_trans hb (by unfold sessProgBitsCap; decide),
     le_trans hl (by unfold sessProgLenCap; decide)⟩
  exact
    { spkLeakRed := mk1 hSpecs.spkLeakRed.hProgBits hSpecs.spkLeakRed.hProgLen
      spkLeakRedU := mk1 hSpecs.spkLeakRedU.hProgBits hSpecs.spkLeakRedU.hProgLen
      hop2PrgRedK := fun j hj =>
        mk1 (hSpecs.hop2PrgRedK j hj).hProgBits (hSpecs.hop2PrgRedK j hj).hProgLen
      hop2PrfRedK := fun j hj =>
        mk1 (hSpecs.hop2PrfRedK j hj).hProgBits (hSpecs.hop2PrfRedK j hj).hProgLen
      challSim := mk1 hSpecs.challSim.hProgBits hSpecs.challSim.hProgLen
      privRedB := fun i hi => mk1 (hSpecs.privRedB i hi).hProgBits (hSpecs.privRedB i hi).hProgLen
      redCKAAuth := fun tL htL =>
        mk1 (hSpecs.redCKAAuth tL htL).hProgBits (hSpecs.redCKAAuth tL htL).hProgLen
      redPRNGAuth := fun tL t htL ht =>
        mk1 (hSpecs.redPRNGAuth tL t htL ht).hProgBits (hSpecs.redPRNGAuth tL t htL ht).hProgLen
      redFSAuth := fun s la j tL t htL ht hj =>
        mk1 (hSpecs.redFSAuth s la j tL t htL ht hj).hProgBits
          (hSpecs.redFSAuth s la j tL t htL ht hj).hProgLen
      redCKAPriv := fun tL i hi htL =>
        mk1 (hSpecs.redCKAPriv tL i hi htL).hProgBits (hSpecs.redCKAPriv tL i hi htL).hProgLen
      redCKAPrivU := fun tL i hi htL =>
        mk1 (hSpecs.redCKAPrivU tL i hi htL).hProgBits (hSpecs.redCKAPrivU tL i hi htL).hProgLen
      redPRNGPriv := fun tL i hi htL =>
        mk1 (hSpecs.redPRNGPriv tL i hi htL).hProgBits (hSpecs.redPRNGPriv tL i hi htL).hProgLen
      redFSPriv := fun i hi =>
        mk1 (hSpecs.redFSPriv i hi).hProgBits (hSpecs.redFSPriv i hi).hProgLen
      redFSPrivCoin := fun i hi =>
        mk1 (hSpecs.redFSPrivCoin i hi).hProgBits (hSpecs.redFSPrivCoin i hi).hProgLen
      pubRed := mk1 hSpecs.pubRed.hProgBits hSpecs.pubRed.hProgLen
      prgRedZero := fun m hm =>
        mk2 (hSpecs.prgRedZero m hm).hProgBits (hSpecs.prgRedZero m hm).hProgLen
      multiRed := fun la => mk2 (hSpecs.multiRed la).hProgBits (hSpecs.multiRed la).hProgLen
      slotSaltRed := fun m hm =>
        mk1 (hSpecs.slotSaltRed m hm).hProgBits (hSpecs.slotSaltRed m hm).hProgLen
      lSaltRed := mk1 hSpecs.lSaltRed.hProgBits hSpecs.lSaltRed.hProgLen
      slotWireRed := fun m hm =>
        mk1 (hSpecs.slotWireRed m hm).hProgBits (hSpecs.slotWireRed m hm).hProgLen
      lWireRed := mk1 hSpecs.lWireRed.hProgBits hSpecs.lWireRed.hProgLen
      prgRedAuth := fun m hm =>
        mk2 (hSpecs.prgRedAuth m hm).hProgBits (hSpecs.prgRedAuth m hm).hProgLen
      multiRedAuth := fun la =>
        mk2 (hSpecs.multiRedAuth la).hProgBits (hSpecs.multiRedAuth la).hProgLen
      simFig8 := mk1 hSpecs.simFig8.hProgBits hSpecs.simFig8.hProgLen
      simDeliverForge := mk1 hSpecs.simDeliverForge.hProgBits hSpecs.simDeliverForge.hProgLen
      epoch0Red := mk1 hSpecs.epoch0Red.hProgBits hSpecs.epoch0Red.hProgLen
      uniformStartRed := mk1 hSpecs.uniformStartRed.hProgBits hSpecs.uniformStartRed.hProgLen
      challSimDF := mk1 hSpecs.challSimDF.hProgBits hSpecs.challSimDF.hProgLen
      B_cka := fun tL t ht hAdm =>
        mk1 (hSpecs.B_cka tL t ht hAdm).hProgBits (hSpecs.B_cka tL t ht hAdm).hProgLen
      B_prng := fun tL t ht hAdm =>
        mk1 (hSpecs.B_prng tL t ht hAdm).hProgBits (hSpecs.B_prng tL t ht hAdm).hProgLen
      B_fs := fun s la j tL t hj ht hAdm =>
        mk1 (hSpecs.B_fs s la j tL t hj ht hAdm).hProgBits
          (hSpecs.B_fs s la j tL t hj ht hAdm).hProgLen
      B_cka_u := fun tL par htL =>
        mk1 (hSpecs.B_cka_u tL par htL).hProgBits (hSpecs.B_cka_u tL par htL).hProgLen
      B_prng_u := fun tL par t htL ht =>
        mk1 (hSpecs.B_prng_u tL par t htL ht).hProgBits
          (hSpecs.B_prng_u tL par t htL ht).hProgLen
      B_fs_u := fun s la j tL par t htL ht hj =>
        mk1 (hSpecs.B_fs_u s la j tL par t htL ht hj).hProgBits
          (hSpecs.B_fs_u s la j tL par t htL ht hj).hProgLen }

/-- Lift `SessionRedsPhaseSpecs` directly to `SessRedsRelocCapsAt` at `.legacy60`. -/
theorem SessRedsRelocCapsAt.ofPhaseSpecs {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {w n_red qep q nAns_sess : ℕ}
    {primImpl : QueryImpl (SessionPrim.sessPrimSpec ℓ Pt) ProbComp}
    {D : SessionRAMReds} {bPrim : (SessionPrim.sessPrimSpec ℓ Pt).Domain → ℕ}
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns_sess bPrim) :
    SessRedsRelocCapsAt .legacy11500 (SessRelocBudget.ofSessChainBudget .legacy60) qep q D :=
  SessRedsRelocCapsAt.ofStaticCaps (sessRedsStaticCapsAt_legacy60_of_phaseSpecs hSpecs)

/-! ## §3. Slope-Parametric Budgets (`SessSlopeBudget`) & `RelocTight`-Ready Instantiations -/

/-- Slope-parametric generalization of `SessChainBudget`: replaces the hardcoded `11500` slope in
`hRefuseInstr` / `h*_step` with an arbitrary `slopeStep : ℕ` (e.g., `5372` for site-free
`RelocTight` or `~450` for site-aware `RelocTight`), while keeping separate `10000 * len` coin-close
bounds `coin1_M1_I`, `coin1_M2_I`, `coin2_S_I` for `BankedChainLinkers.closeCoin{1,2}`. -/
structure SessSlopeBudget (slopeStep : ℕ) where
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
  hRefuseInstr : 1048576 + slopeStep * 405 + 127000 ≤ refuseInstr
  hXS_step : tierXS_B + slopeStep * tierXS_L + 500 * 60 + 500 * 24 + 200000 ≤ tierXS_I
  hS_step : tierS_B + slopeStep * tierS_L + 500 * 60 + 500 * 24 + 200000 ≤ tierS_I
  hM1_step : tierM1_B + slopeStep * tierM1_L + 500 * 60 + 500 * 24 + 200000 ≤ tierM1_I
  hM2_step : tierM2_B + slopeStep * tierM2_L + 500 * 60 + 500 * 24 + 200000 ≤ tierM2_I
  hL_step : tierL_B + slopeStep * tierL_L + 500 * 60 + 500 * 24 + 200000 ≤ tierL_I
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

/-- Convert a `SessSlopeBudget slopeStep` into a `SessRelocBudget P` for any `StageRelocPolicy P`
satisfying linear slope bounds `P.cost1 R ≤ red1Bits R + slopeStep * red1Len R` and
`P.cost2 R ≤ red2Bits R + slopeStep * red2Len R`. -/
@[expose] def SessSlopeBudget.toRelocBudget {slopeStep : ℕ} (S : SessSlopeBudget slopeStep)
    (P : StageRelocPolicy)
    (hSlope1 : ∀ R : OracleRAMTransducer, P.cost1 R ≤ red1Bits R + slopeStep * red1Len R) :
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
    have h1 := hSlope1 R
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

/-- Lift a `SessRedsStaticCapsAt B` bundle to `SessRedsRelocCapsAt P (S.toRelocBudget P hSlope1)`
whenever each `(tier*_B, tier*_L)` of `B` is dominated by `S` (e.g., identical `(B, L)` caps at a
tighter relocation slope `slopeStep < 11500`!). -/
theorem SessSlopeBudget.liftStaticCaps {slopeStep : ℕ} (S : SessSlopeBudget slopeStep)
    (P : StageRelocPolicy)
    (hSlope1 : ∀ R : OracleRAMTransducer, P.cost1 R ≤ red1Bits R + slopeStep * red1Len R)
    (hSlope2 : ∀ R : TwoStageRAMTransducer, P.cost2 R ≤ red2Bits R + slopeStep * red2Len R)
    {B : SessChainBudget} {qep q : ℕ} {D : SessionRAMReds}
    (hXS : B.tierXS_B ≤ S.tierXS_B ∧ B.tierXS_L ≤ S.tierXS_L)
    (hS : B.tierS_B ≤ S.tierS_B ∧ B.tierS_L ≤ S.tierS_L)
    (hM1 : B.tierM1_B ≤ S.tierM1_B ∧ B.tierM1_L ≤ S.tierM1_L)
    (hM2 : B.tierM2_B ≤ S.tierM2_B ∧ B.tierM2_L ≤ S.tierM2_L)
    (hL : B.tierL_B ≤ S.tierL_B ∧ B.tierL_L ≤ S.tierL_L)
    (hCaps : SessRedsStaticCapsAt B qep q D) :
    SessRedsRelocCapsAt P (S.toRelocBudget P hSlope1) qep q D := by
  have mk1 : ∀ {b₀ l₀ b l capI : ℕ} {R : OracleRAMTransducer},
      b₀ ≤ b → l₀ ≤ l →
      b + slopeStep * l + 500 * 60 + 500 * 24 + 200000 ≤ capI →
      Red1StaticCap b₀ l₀ R → Red1RelocCap P b capI R := fun {_ _ b l _} {R} hb hl hStep hR => by
    have hs := hSlope1 R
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
      b + slopeStep * l + 500 * 60 + 500 * 24 + 200000 ≤ capI →
      Red2StaticCap b₀ l₀ R → Red2RelocCap P b capI R := fun {_ _ b l _} {R} hb hl hStep hR => by
    have hs := hSlope2 R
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

/-- **Immediate `D_sess = 2 ^ 35` (`34.36` GiB → `4` GiB) budget on the EXACT same `(B, L)` tier
caps as `SessChainBudget.tight36`** once `RelocTight`'s site-free slope `5372 * len` is plugged in
(ZERO new per-reduction proofs required!). -/
@[expose] def SessSlopeBudget.tight35_5372 : SessSlopeBudget 5372 where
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

/-- **1-line `tight36 → 2 ^ 35` lift** for any `StageRelocPolicy` with slope `≤ 5372`
(e.g. `RelocTight.step{1,2}MkCode*_instrBits_tight`): reuses `SessRedsStaticCapsAt .tight36`
verbatim with zero additional per-reduction proofs! -/
theorem SessSlopeBudget.liftTight36_to_tight35 (P : StageRelocPolicy)
    (hSlope1 : ∀ R : OracleRAMTransducer, P.cost1 R ≤ red1Bits R + 5372 * red1Len R)
    (hSlope2 : ∀ R : TwoStageRAMTransducer, P.cost2 R ≤ red2Bits R + 5372 * red2Len R)
    {qep q : ℕ} {D : SessionRAMReds}
    (hCaps : SessRedsStaticCapsAt .tight36 qep q D) :
    SessRedsRelocCapsAt P (SessSlopeBudget.tight35_5372.toRelocBudget P hSlope1) qep q D :=
  SessSlopeBudget.tight35_5372.liftStaticCaps P hSlope1 hSlope2
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hCaps

/-- **Target `D_sess = 2 ^ 33` (`1` GiB) feasibility budget** under site-aware `RelocTight`
(`cost ≤ bits + 450 * len` on `step1`/`step2`), assuming coin-close caps (`coin1_M1_I`, `coin1_M2_I`,
`coin2_S_I`) fit under `8.5` Gbits (e.g., `hop2PrgRedK` / `epoch0Red` / `uniformStartRed` at
`≤ 800k` instrs or with a tight coin closer): the entire 8-hop Adv path fits in `< 2 ^ 32.2`
(`~5.2` Gbits < `2 ^ 33 = 8.59` Gbits)! -/
@[expose] def SessRelocBudget.mkTight33 (P : StageRelocPolicy)
    (hRefuse : ∀ R : OracleRAMTransducer,
      red1Bits R < 1048576 → red1Len R ≤ 405 → P.cost1 R + 127000 ≤ 3500000) :
    SessRelocBudget P where
  D_sess := 2 ^ 33
  codeSlack := 2 ^ 58
  refuseInstr := 3500000
  tierXS_B := 100000000
  tierXS_I := 170000000
  tierS_B := 180000000
  tierS_I := 320000000
  tierM1_B := 900000000
  tierM1_I := 1620000000
  tierM2_B := 1400000000
  tierM2_I := 2600000000
  tierL_B := 1700000000
  tierL_I := 3200000000
  coin1_M1_I := 8500000000
  coin1_M2_I := 8500000000
  coin2_S_I := 3200000000
  hRefuseCode := by norm_num
  hRefuseInstr := hRefuse
  hCodeMax := by norm_num
  hCodeImm := by norm_num [immCapC]
  hCodeImmCoin := by norm_num [immCapC]
  hMono_B := by norm_num
  hMono_I := by norm_num
  hCloseAdv := by norm_num
  hCloseCoin1_M1 := by norm_num
  hCloseCoin1_M2 := by norm_num
  hCloseCoin2_S := by norm_num

end Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy
