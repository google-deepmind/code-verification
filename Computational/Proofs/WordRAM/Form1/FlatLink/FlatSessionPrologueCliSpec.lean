/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import flatRShift, flatSlot, fc*, embFlatR1, embFlatR2, fAAdv, ramRunHaltsFlat, RAMPhaseHaltsFlat appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import RAMKindBudgetAt, FlatModelWireOK, FlatModelPausedAdvOK, zeroPrefixCtx, advContOfCfg, advQueryCont, flatModelDispR, flatR2QBufOK appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import ctxExtendedInitP0 appear in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` CLI 2-Stage Prologue Specification, Context, & Cost Model (`FlatSessionPrologueCliSpec`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Shared specification layer for the flat Bank-`0..3` 2-stage CLI prologue
(`A → R_adapt → R_pref → Session`):

* Adversary `p_A : RAMProgram r_A` (querying `G₀`) runs in Bank `0` (`[0, B)`) and registers
  `fAAdv k := fAShift (shift := 544) k`.
* 1-stage adapter `R₁ : OracleRAMTransducer` (`R₁.r ≤ 256`, querying `MPrimGA ℓ Pt + G₁`) runs in
  Bank `1` (`[B, 2B)`) and low registers `embFlatR1 hr₁ i := fA i`.
* 2-stage prefix transducer `R₂ : TwoStageRAMTransducer` (`R₂.r ≤ 256`, querying
  `MPrimGA ℓ Pt + SessGA ℓ`) runs in Bank `2` (`[2B, 3B)`) and low registers
  `embFlatR2 hr₂ i := fA (256 + i)`.
* Bank-`0..3` control registers (`fc*`) sit in `fA 512..543`, and Bank-`3` scratch slots `0..4`
  sit in `[3B, 4B)`. Banks `4..11` remain completely untouched and zeroed for the existing `Fin 8`
  Session chain!
* Supports concrete Catch-C `outBits = []` early-abort in `R₂.{handlePreP,resumeP,handlePostP}`,
  independent per-kind query budgets `(K₀, kindOf0, counts0)` and `(K₁, kindOf1, counts1)` threaded
  across both stages via `RemDecN`, and split-aware `min(uniform, split)` amortized time budgets
  for both `R₁` and `R₂`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMData
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  RAMTransducerMid ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  ansBudgetSum decodeOrDefault evalRAMPhase natFieldBits packBits ramCanonQueriesWhere
  ramLoad ramRunHaltsAt ramRunWithin ramStepWithin runRAMHandleLoop stepFuel unpackWords
  wordsFor writeWords)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits ShortAnsNonemptyAt
  linkRegs packBits_length unpackWords_congr wordsFor_mono)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advQuerySitesAux)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz immCapC rChain)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedMemBelow)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (ctxExtendedInitP0
  ctxExtendedInitP0_pres)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  flatRShift flatSlot flatSlot_end_le_four_bank ramRunHaltsFlat)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatModelPausedAdvOK
  FlatModelWireOK RAMKindBudgetAt advContOfCfg advQueryCont flatModelDispR flatR2QBufOK
  zeroPrefixCtx)

/-! ## §1. Multi-Step Per-Kind Decrement Relation (`RemDecN`) & Wire Codecs -/

section RemDecAndWire

/-- `RemDecN P n r r'` holds when `r'` is obtained from `r : Fin K → ℕ` by `n` decrements on
indices satisfying `P`, each starting from a strictly positive entry. -/
inductive RemDecN {K : ℕ} (P : Fin K → Prop) :
    ℕ → (Fin K → ℕ) → (Fin K → ℕ) → Prop where
  | zero (r : Fin K → ℕ) : RemDecN P 0 r r
  | succ {n : ℕ} {r rMid : Fin K → ℕ} (k : Fin K) :
      P k → 0 < rMid k → RemDecN P n r rMid →
      RemDecN P (n + 1) r (Function.update rMid k (rMid k - 1))

theorem remDecN_le {K : ℕ} {P : Fin K → Prop} {n : ℕ} {r r' : Fin K → ℕ}
    (h : RemDecN P n r r') : ∀ k : Fin K, r' k ≤ r k := by
  induction h with
  | zero _ => intro _; exact le_rfl
  | succ k₀ _ _ _ ih =>
      intro k
      by_cases hk : k = k₀
      · subst hk; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (ih k)
      · rw [Function.update_of_ne hk]; exact ih k

theorem remDecN_ge_sub {K : ℕ} {P : Fin K → Prop} {n : ℕ} {r r' : Fin K → ℕ}
    (h : RemDecN P n r r') : ∀ k : Fin K, r k - n ≤ r' k := by
  induction h with
  | zero _ => intro _; simp
  | @succ n r rMid k₀ _ _ _ ih =>
      intro k
      have hk := ih k
      by_cases heq : k = k₀
      · subst heq; rw [Function.update_self]; omega
      · rw [Function.update_of_ne heq]; omega

theorem remDecN_pos {K : ℕ} {P : Fin K → Prop} {m n : ℕ} {r r' : Fin K → ℕ}
    (hBound : ∀ k : Fin K, P k → m ≤ r k)
    (hDec : RemDecN P n r r') (hn : n < m) {k : Fin K} (hPk : P k) :
    0 < r' k := by
  have h1 := hBound k hPk
  have h2 := remDecN_ge_sub hDec k
  omega

theorem remDecN_step {K : ℕ} {P : Fin K → Prop} {m n : ℕ} {r r' : Fin K → ℕ}
    (hBound : ∀ k : Fin K, P k → m ≤ r k)
    (hDec : RemDecN P n r r') (hn : n < m) {k : Fin K} (hPk : P k) :
    RemDecN P (n + 1) r (Function.update r' k (r' k - 1)) :=
  RemDecN.succ k hPk (remDecN_pos hBound hDec hn hPk) hDec

/-- Pure wire-codec properties for `R₁`'s `TransducerWireSpec`, satisfied definitionally (`rfl`)
by `adapterWire S ℓ`. -/
structure FlatCliR1WireOK {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    {ℓ : ℕ} {Pt : Type} [BitCodec G₀.Domain]
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool) : Prop where
  hInEnc : ws₁.cIn.encode () = []
  hAInDec : ∀ bs, ws₁.cAIn.decodeOut bs = ()
  hAOutEnc : ∀ b : Bool, ws₁.cAOut.encode b = [b]
  hAOutDef : ws₁.cAOut.defaultVal = false
  hOutDec : ∀ bs, ws₁.cOut.decodeOut bs = decodeOrDefault false bs
  hGameEnc : ∀ gq : G₀.Domain, ws₁.game.encQ gq = BitCodec.encode gq

/-- Canonical query-buffer predicate for `R₁` phases over `MPrimGA ℓ Pt + G₁`, enforcing exact
`.inl` (`MPrimGA`) or `.inr` (`G₁` with `g1KindOK (kindOf1 g1q)` and length `≤ n_1`) wire
encodings. -/
@[expose] def flatR1QBufOK {ιG1 : Type} (G₁ : OracleSpec ιG1) [BitCodec G₁.Domain]
    (Pt : Type) [BitCodec Pt] {K₁ : ℕ} (ℓ n_1 : ℕ)
    (kindOf1 : G₁.Domain → Fin K₁) (g1KindOK : Fin K₁ → Prop)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  (∃ pq : (MPrimGA ℓ Pt).Domain,
    bs = BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)) ∨
  (∃ g1q : G₁.Domain,
    g1KindOK (kindOf1 g1q) ∧
    (BitCodec.encode g1q).length ≤ n_1 ∧
    rawLen = (BitCodec.encode g1q).length + 1 ∧
    bs = BitCodec.encode (.inr g1q : (MPrimGA ℓ Pt + G₁).Domain))

end RemDecAndWire

/-! ## §2. `FlatCliMid`, `FlatCliCtx`, & Honest `toRAMMid` Projection -/

section CliMidAndCtx

/-- Phase-level continuation of `evalRAMPhase` for `R₁` over `MPrimGA ℓ Pt + G₁` starting from an
arbitrary `RAMCfg r₁`. -/
@[expose] def r1PhaseContOfCfg {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ : ℕ}
    (w T₁ : ℕ) (p₁ : RAMProgram r₁) (fuelR1 : ℕ) (c_R1 : RAMCfg r₁) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) (List Bool × RAMSnapshot r₁) :=
  ramRunWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none p₁ T₁ fuelR1 c_R1 >>= fun res =>
    match res with
    | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩)
    | none => pure ([], RAMSnapshot.empty r₁)

/-- Single `G₁`-query continuation of `R₁` phase `p₁` from `.query ptr1 len1 outR1 outLen1` site
`c_R1` on `g1q : G₁.Domain`. -/
@[expose] def r1PhaseQueryCont {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ : ℕ}
    (w T₁ : ℕ) (p₁ : RAMProgram r₁) (fuelR1 : ℕ) (c_R1 : RAMCfg r₁)
    (ptr1 len1 outR1 outLen1 : Fin r₁) (g1q : G₁.Domain) (ans₁ : G₁.Range g1q) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) (List Bool × RAMSnapshot r₁) :=
  let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
    Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
  let ws := packBits w bits
  let c_R1' : RAMCfg r₁ :=
    { pc := c_R1.pc + 1
      data := ⟨Function.update c_R1.data.regs outLen1 bits.length,
               writeWords c_R1.data.mem (c_R1.data.regs outR1) ws⟩
      time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws.length
      queries := c_R1.queries + 1
      touched := c_R1.touched ∪
        Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∪
        Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length) }
  if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + ws.length) then
    if c_R1'.time ≤ T₁ then r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c_R1'
    else pure ([], RAMSnapshot.empty r₁)
  else pure ([], RAMSnapshot.empty r₁)

/-- Tail continuation of `R₁.evalKernel` after `R₁.handleP` completes: runs `runRAMHandleLoop` on
`oa` with fuel `qFuelA` from `snap₁`, then `R₁.finishP` on `[b₁]`. -/
@[expose] def r1TailFromLoop {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (w : ℕ) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (oa : OracleComp (unifSpec + G₀) Bool) (qFuelA : ℕ) (snap₁ : RAMSnapshot R₁.r) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) Bool := do
  let (b₁, snap₁') ←
    runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + G₁) w RAMMacros.none R₁.handleP
      (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut oa qFuelA snap₁
  let (outBits, _) ←
    evalRAMPhase (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none R₁.finishP R₁.tFin snap₁'
      (ws₁.cAOut.encode b₁)
  pure (ws₁.cOut.decodeOut outBits)

/-- Concrete Stage-1 → Stage-2 handoff state for CLI 2-stage `A → R₁ → R₂`, covering normal
completion (`.done`), pause during any of `R₁.{initP,handleP,finishP}` (`.pausedInit`,
`.pausedHandle`, `.pausedFin`), and Catch-C `outBits = []` early abort (`.aborted`). -/
inductive FlatCliMid {ιG0 ιG1 : Type} (G₀ : OracleSpec ιG0) (G₁ : OracleSpec ιG1)
    (r_A r₁ r₂ : ℕ) : Type where
  | done (b₂ : Bool) (snap₂ : RAMSnapshot r₂)
  | pausedInit (g1q : G₁.Domain) (snap₂ : RAMSnapshot r₂)
      (c_R1 : RAMCfg r₁) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin r₁) (k1 : ℕ)
  | pausedHandle (g1q : G₁.Domain) (snap₂ : RAMSnapshot r₂)
      (c_R1 : RAMCfg r₁) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin r₁) (k1 : ℕ)
      (g0q : G₀.Domain) (c_A : RAMCfg r_A) (fuelA qFuelA_rem : ℕ)
      (ptr0 len0 outR0 outLen0 : Fin r_A) (k0 : ℕ)
  | pausedFin (g1q : G₁.Domain) (snap₂ : RAMSnapshot r₂)
      (c_R1 : RAMCfg r₁) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin r₁) (k1 : ℕ)
      (b₁ : Bool)
  | aborted

/-- Raw `MPrimGA ℓ Pt + G₁` continuation for a paused `FlatCliMid` given a `G₁` answer `ans₁`. -/
@[expose] def FlatCliMid.rawCont {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A r₂ : ℕ}
    (w T_A qFuelA : ℕ) (p_A : RAMProgram r_A) (dOut : Bool)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool) :
    (m : FlatCliMid G₀ G₁ r_A R₁.r r₂) →
      Option (Σ g1q : G₁.Domain, G₁.Range g1q → OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) Bool)
  | .done _ _ => none
  | .pausedInit g1q _ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ =>
      some ⟨g1q, fun ans₁ => do
        let (_, snap₁) ← r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w R₁.tInit R₁.initP fuelR1 c_R1
          ptr1 len1 outR1 outLen1 g1q ans₁
        let oa := MainSecurity.evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()
        r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁ oa qFuelA snap₁⟩
  | .pausedHandle g1q _ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ g0q c_A fuelA qFuelA_rem
      ptr0 len0 outR0 outLen0 _ =>
      some ⟨g1q, fun ans₁ => do
        let tStep₁ := stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q
        let (outR1, snap₁) ← r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w tStep₁ R₁.handleP fuelR1 c_R1
          ptr1 len1 outR1 outLen1 g1q ans₁
        let oa := advQueryCont w T_A p_A dOut fuelA c_A ptr0 len0 outR0 outLen0 g0q
          (ws₁.game.decR g0q outR1)
        r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁ oa qFuelA_rem snap₁⟩
  | .pausedFin g1q _ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      some ⟨g1q, fun ans₁ => do
        let (outFin, _) ← r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w R₁.tFin R₁.finishP fuelR1 c_R1
          ptr1 len1 outR1 outLen1 g1q ans₁
        pure (ws₁.cOut.decodeOut outFin)⟩
  | .aborted => none

/-- Project `FlatCliMid` to `MainSecurity.RAMTransducerMid G₁ Bool R₂.r` using an `MPrimGA`
implementation `mprimImpl` (specifically `simMPrimAdv ℓ Pt MP G₁` in the honest world). -/
@[expose] def FlatCliMid.toRAMMid {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A r₂ : ℕ}
    (mprimImpl : QueryImpl (unifSpec + (MPrimGA ℓ Pt + G₁)) (OracleComp (unifSpec + G₁)))
    (w T_A qFuelA : ℕ) (p_A : RAMProgram r_A) (dOut : Bool)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool) :
    FlatCliMid G₀ G₁ r_A R₁.r r₂ → RAMTransducerMid G₁ Bool r₂
  | .done b₂ snap₂ => .done b₂ snap₂
  | .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ =>
      .paused g1q snap₂ fun ans₁ =>
        simulateQ mprimImpl do
          let (_, snap₁) ← r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w R₁.tInit R₁.initP fuelR1 c_R1
            ptr1 len1 outR1 outLen1 g1q ans₁
          let oa := MainSecurity.evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()
          r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁ oa qFuelA snap₁
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ g0q c_A fuelA qFuelA_rem
      ptr0 len0 outR0 outLen0 _ =>
      .paused g1q snap₂ fun ans₁ =>
        simulateQ mprimImpl do
          let tStep₁ := stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q
          let (outR1, snap₁) ← r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w tStep₁ R₁.handleP fuelR1 c_R1
            ptr1 len1 outR1 outLen1 g1q ans₁
          let oa := advQueryCont w T_A p_A dOut fuelA c_A ptr0 len0 outR0 outLen0 g0q
            (ws₁.game.decR g0q outR1)
          r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁ oa qFuelA_rem snap₁
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      .paused g1q snap₂ fun ans₁ =>
        simulateQ mprimImpl do
          let (outFin, _) ← r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w R₁.tFin R₁.finishP fuelR1 c_R1
            ptr1 len1 outR1 outLen1 g1q ans₁
          pure (ws₁.cOut.decodeOut outFin)
  | .aborted => .done false (RAMSnapshot.empty r₂)

/-- Context passed from Stage 1 (`TopPrologue`) to Stage 2 (`AdvSubWhere ... 0`) for CLI 2-stage. -/
abbrev FlatCliCtx {ιG0 ιG1 : Type} (G₀ : OracleSpec ιG0) (G₁ : OracleSpec ιG1)
    (r_A r₁ r₂ : ℕ) : Type :=
  PrefixCtx × FlatCliMid G₀ G₁ r_A r₁ r₂

/-- Default context value (for unreachable fallback branches). -/
@[expose] def flatCliDfltCtx {ιG0 ιG1 : Type} (G₀ : OracleSpec ιG0) (G₁ : OracleSpec ιG1)
    (r_A r₁ r₂ : ℕ) (dfltCtx : PrefixCtx) : FlatCliCtx G₀ G₁ r_A r₁ r₂ :=
  (dfltCtx, .done false (RAMSnapshot.empty r₂))

end CliMidAndCtx

/-! ## §3. Paused `R₁` Continuation Obligations, Amortized Time Model, & `FlatCliSpec` -/

section CliSpecAndCost

/-- Continuation obligations for an `R₁` phase `p₁` paused at a `G₁` `.query ptr1 len1 outR1 outLen1`
site `c_R1` for query `g1q : G₁.Domain`, parameterized by remaining per-phase counters
`(qP1_used, qG1_used, wP1_used)`, kind-decrement tracking `(qG_max, g1KindOK, rem₁_start, rem₁_after)`,
and phase halting postcondition `post₁`. -/
@[expose] def FlatCliPausedR1OK {ιG1 : Type} (G₁ : OracleSpec ιG1)
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ K₁ : ℕ}
    (w T₁ : ℕ) (p₁ : RAMProgram r₁)
    (ansG1 : G₁.Domain → ℕ) (n_1 : ℕ) (kindOf1 : G₁.Domain → Fin K₁)
    (g1KindOK : Fin K₁ → Prop) (qG_max : ℕ)
    (g1q : G₁.Domain) (c_R1 : RAMCfg r₁) (fuelR1 : ℕ)
    (ptr1 len1 outR1 outLen1 : Fin r₁)
    (qP_u qG_u wP_u : ℕ) (rem₁_start rem₁_after : Fin K₁ → ℕ)
    (post₁ : List Bool → RAMSnapshot r₁ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_start k₁) ∧
  RemDecN g1KindOK (qG_u + 1) rem₁_start rem₁_after ∧
  ∀ ans₁ : G₁.Range g1q, ShortAnsAt G₁ ansG1 g1q ans₁ →
    let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
      Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
    let ws := packBits w bits
    let c_R1' : RAMCfg r₁ :=
      { pc := c_R1.pc + 1
        data := ⟨Function.update c_R1.data.regs outLen1 bits.length,
                 writeWords c_R1.data.mem (c_R1.data.regs outR1) ws⟩
        time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws.length
        queries := c_R1.queries + 1
        touched := c_R1.touched ∪
          Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∪
          Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length) }
    Fits w bits.length ∧
    Fits w (c_R1.data.regs outR1 + ws.length) ∧
    c_R1'.time ≤ T₁ ∧
    (∀ x ∈ Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length), x < bankSz w) ∧
    ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
      post₁ fuelR1 qP_u (qG_u + 1) wP_u c_R1' ∧
    ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK)
      p₁ T₁ (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c_R1'

/-- Maximum dispatch tree depth across all 3 phases of `R₁ : OracleRAMTransducer`. -/
@[expose] def flatCliDispR1 (R₁ : OracleRAMTransducer) : ℕ :=
  max (advDispFuel (advQuerySitesAux 0 R₁.initP).length)
    (max (advDispFuel (advQuerySitesAux 0 R₁.handleP).length)
      (advDispFuel (advQuerySitesAux 0 R₁.finishP).length))

/-- Maximum dispatch tree depth across all 6 phases of `R₂ : TwoStageRAMTransducer`. -/
abbrev flatCliDispR2 (R₂ : TwoStageRAMTransducer) : ℕ :=
  flatModelDispR R₂

/-- Per-`MPrimGA`-query glue cost for `R₁` (in addition to `12 * dw` I/O words). -/
@[expose] def flatCliPrimStepCost1 (callerBase : ℕ) (R₁ : OracleRAMTransducer) : ℕ :=
  110 + 2 * callerBase + 2 * flatCliDispR1 R₁

/-- Per-`MPrimGA`-query glue cost for `R₂` (in addition to `12 * dw` I/O words). -/
@[expose] def flatCliPrimStepCost2 (callerBase : ℕ) (R₂ : TwoStageRAMTransducer) : ℕ :=
  115 + 2 * callerBase + 2 * flatCliDispR2 R₂

/-- Per-`G₁`-query glue cost between `R₁` and `R₂` (covers Stage-1 `flatR1GameQCode` +
`flatPreExitCode` + `flatR1GameRetCode` + `relocCallDisp2A`, and Stage-2 `flatR1GameQCode` +
`flatR1GameRetCode` + `relocCallDisp2A`). -/
@[expose] def flatCliR1G1StepCost (w n_1 nAns_1 : ℕ) (R₁ : OracleRAMTransducer) : ℕ :=
  160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁

/-- Per-`SessGA`-query glue cost in Stage 2 (includes 5-instr `fcSessCap` router). -/
@[expose] def flatCliSessStepCost (n_sess nAns_sess : ℕ) (R₂ : TwoStageRAMTransducer) : ℕ :=
  120 + 54 * n_sess + 21 * nAns_sess + 2 * flatCliDispR2 R₂

/-- Per-adversary-`G₀`-query glue cost between `p_A` and `R₁`. -/
@[expose] def flatCliAdvQCost {r_A : ℕ} (n_A nAns_A : ℕ) (p_A : RAMProgram r_A) : ℕ :=
  100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length

/-- One-time Stage-2 resume overhead (`flatLoadFlipCode` + `flatR1GameRetCode` + `relocCallDisp2A`
+ done/abort exit) paid at most once on a paused Stage-1 → Stage-2 transition. -/
@[expose] def flatCliResumeOverhead (n_1 nAns_1 : ℕ) (R₁ : OracleRAMTransducer) : ℕ :=
  300 + 21 * (n_1 + nAns_1) + 2 * flatCliDispR1 R₁

/-- Amortized remaining execution time across all 3 layers `(p_A, R₁, R₂)` with zero double-counting:
`(tR1Rem, qP1Rem, qG1Rem, wP1Rem)` for `R₁`, `(tR2Rem, qP2Rem, qG2Rem, wP2Rem)` for `R₂`, and
`(tARem, qARem)` for `p_A`. -/
@[expose] def flatCliRemTime {r_A : ℕ}
    (w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess : ℕ)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (tR1Rem qP1Rem qG1Rem wP1Rem tR2Rem qP2Rem qG2Rem wP2Rem tARem qARem : ℕ) : ℕ :=
  2 * tR1Rem + flatCliPrimStepCost1 callerBase R₁ * qP1Rem +
    flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1Rem + 12 * wP1Rem +
  2 * tR2Rem + flatCliPrimStepCost2 callerBase R₂ * qP2Rem +
    flatCliSessStepCost n_sess nAns_sess R₂ * qG2Rem + 12 * wP2Rem +
  tARem + flatCliAdvQCost n_A nAns_A p_A * qARem

/-- Stage-1 fixed one-time overhead (`flatProlPreCode` + setup + pause/ctx extract/abort + jumps). -/
@[expose] def flatCliStage1Fixed (w inBitLen n_A n_1 nChMax : ℕ) (saveTopSlot28 : Bool) : ℕ :=
  (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
    17000 + 42 * n_A + 42 * n_1 + 11 * (n_1 / w) + 11 * (nChMax / w)

/-- Combined Stage-1 + Stage-2 total execution time budget (zero double-counting!). -/
@[expose] def flatCliTotalTime {r_A : ℕ}
    (w callerBase inBitLen T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess : ℕ)
    (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) : ℕ :=
  flatCliStage1Fixed w inBitLen n_A n_1 nChMax saveTopSlot28 +
    flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot T_A Q_A +
    flatCliResumeOverhead n_1 nAns_1 R₁ + 200

/-- Complete amortized 4-counter phase specification for flat Bank-`0..3` CLI 2-stage
`A → R₁ → R₂ → Session`, with independent per-kind query budgets `(K₀, kindOf0, counts0)` and
`(K₁, kindOf1, counts1)`, split-aware amortized totals `(T_R1_tot, Q_P1_tot, Q_G1_tot, W_P1_tot)`
and `(T_R2_tot, Q_P2_tot, W_P2_tot)`, hardware Stage-2 `SessGA` cap `Q_G2_tot`, and Catch-C
`outBits = []` early-abort support across `R₂.{handlePreP,resumeP,handlePostP}`. -/
structure FlatCliSpec {ιG0 ιG1 ιT1 ιT2 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    {ℓ r_A w slotWords K₀ K₁ : ℕ} {Pt : Type}
    [BitCodec Pt]
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    (G_geom : BankGeom w slotWords)
    (p_A : RAMProgram r_A) (dOut : Bool) (T_A Q_A Sp_A n_A nAns_A : ℕ) (ans_A : G₀.Domain → ℕ)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ)
    (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    (qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess : ℕ)
    (ansSess : (SessGA ℓ).Domain → ℕ) (qPredSess : (SessGA ℓ).Domain → Prop)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop) : Prop where
  hWire1 : FlatCliR1WireOK ws₁
  hWire2 : FlatModelWireOK ws₂ dfltCtx
  hLawG0 : LawfulBitCodec G₀.Domain
  hLawG1 : LawfulBitCodec G₁.Domain
  hGameQ0Pos : ∀ g0q : G₀.Domain, 0 < (BitCodec.encode g0q).length
  hGameQ1Pos : ∀ g1q : G₁.Domain, 0 < (BitCodec.encode g1q).length
  hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hLawSess : LawfulBitCodec (SessGA ℓ).Domain
  hShortNEMPrim : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
  hShortNEG1 : ShortAnsNonemptyAt G₁ ansG1
  hShortNESess : ShortAnsNonemptyAt (SessGA ℓ) ansSess
  hAnsALe : ∀ g0q : G₀.Domain, ans_A g0q ≤ nAns_A
  hAdvHalts : RAMPhaseHaltsStepAt G₀ w p_A T_A Q_A Sp_A ans_A
    (fun s => ∀ a ∈ s, a < bankSz w)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
    (RAMSnapshot.empty r_A) []
  hAdvCanon : RAMPhaseCanonQueriesWhere G₀ w
    (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
    p_A T_A ans_A (RAMSnapshot.empty r_A) []
  hAdvKind : ∀ c_A0, ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0 →
    RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 T_A counts0 c_A0
  hSlot768 : wordsFor w 768 ≤ slotWords
  hSlotQA : wordsFor w (n_A + nAns_A + 1) ≤ slotWords
  hFitQA : Fits w (n_A + nAns_A + 1)
  hBankQA : 1 + wordsFor w n_A ≤ bankSz w
  hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords
  hFitG1 : Fits w (n_1 + nAns_1 + 2)
  hBankG1 : 1 + wordsFor w n_1 ≤ bankSz w
  hAnsG1Le : ∀ g1q : G₁.Domain, (BitCodec.encode g1q).length ≤ n_1 → ansG1 g1q ≤ nAns_1
  hSlotCh : wordsFor w nChMax ≤ slotWords
  hFitCh : Fits w (nChMax + 1)
  hSlotSess : wordsFor w (n_sess + 1) ≤ slotWords
  hFitSess : Fits w (n_sess + nAns_sess + 1)
  hAnsSessLe : ∀ sq : (SessGA ℓ).Domain, qPredSess sq →
    (BitCodec.encode sq).length ≤ n_sess → ansSess sq ≤ nAns_sess
  hFitFuelA : Fits w qFuelA
  hFitFuel1 : Fits w qFuel₁
  hFitFuel2 : Fits w qFuel₂
  hFitQGSess : Fits w Q_G2_tot
  hFuelASmall : qFuelA < immCapC
  hFuel1Small : qFuel₁ < immCapC
  hFuel2Small : qFuel₂ < immCapC
  hQGSessSmall : Q_G2_tot < immCapC
  hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w
  hR1InitSitesFit : (advQuerySitesAux 0 R₁.initP).length < 2 ^ w
  hR1HandleSitesFit : (advQuerySitesAux 0 R₁.handleP).length < 2 ^ w
  hR1FinSitesFit : (advQuerySitesAux 0 R₁.finishP).length < 2 ^ w
  hR2InitSitesFit : (advQuerySitesAux 0 R₂.initP).length < 2 ^ w
  hR2PreSitesFit : (advQuerySitesAux 0 R₂.handlePreP).length < 2 ^ w
  hR2CDSitesFit : (advQuerySitesAux 0 R₂.chDoneP).length < 2 ^ w
  hR2ResSitesFit : (advQuerySitesAux 0 R₂.resumeP).length < 2 ^ w
  hR2PostSitesFit : (advQuerySitesAux 0 R₂.handlePostP).length < 2 ^ w
  hR2FinSitesFit : (advQuerySitesAux 0 R₂.finishP).length < 2 ^ w
  hMPrimFit : ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    (wordsFor w qLen ≤ W_P2_tot ∨ 0 < Q_P1_tot) →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
  hInvW :
    (∀ fuelA rem0 tR1 qP1 qG1 wP1 rem1 snap1, InvR1 fuelA rem0 tR1 qP1 qG1 wP1 rem1 snap1 → qP1 ≤ Q_P1_tot) ∧
    (∀ fuel rem tRem qPRem wPRem snap, InvPre fuel rem tRem qPRem wPRem snap → wPRem ≤ W_P2_tot) ∧
    (∀ gq rem tRem qPRem wPRem snap, InvPaused gq rem tRem qPRem wPRem snap → wPRem ≤ W_P2_tot) ∧
    (∀ tRem qPRem wPRem snap, InvDone tRem qPRem wPRem snap → wPRem ≤ W_P2_tot) ∧
    (∀ fuel rem tRem qPRem wPRem snap, InvPost fuel rem tRem qPRem wPRem snap → wPRem ≤ W_P2_tot) ∧
    (∀ tRem qPRem wPRem snap, InvFin tRem qPRem wPRem snap → wPRem ≤ W_P2_tot)
  -- R₁ phases:
  hR1InitKindBound : ∀ k₁ : Fin K₁, g1KindInit k₁ → qG_init ≤ counts1 k₁
  hR1Init :
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + G₁) w R₁.initP R₁.tInit R₁.tInit (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun _ snap₁ tU qP qG wP =>
        tU ≤ T_R1_tot ∧ qP ≤ Q_P1_tot ∧ qG ≤ Q_G1_tot ∧ qG ≤ qG_init ∧ wP ≤ W_P1_tot ∧
        ∀ rem₁', RemDecN g1KindInit qG counts1 rem₁' →
          InvR1 qFuelA counts0 (T_R1_tot - tU) (Q_P1_tot - qP) (Q_G1_tot - qG) (W_P1_tot - wP)
            rem₁' snap₁)
      (RAMSnapshot.empty R₁.r) [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindInit)
      R₁.initP R₁.tInit (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (RAMSnapshot.empty R₁.r) []
  hR1HandleKindBound : ∀ (fuelA : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ)
      (rem₁ : Fin K₁ → ℕ) (snap₁ : RAMSnapshot R₁.r) (g0q : G₀.Domain),
    InvR1 (fuelA + 1) rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
    0 < rem₀ (kindOf0 g0q) →
    (BitCodec.encode g0q).length ≤ n_A →
    ∀ k₁ : Fin K₁, g1KindStep g0q k₁ → qG_step g0q ≤ rem₁ k₁
  hR1Handle : ∀ (fuelA : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ)
      (rem₁ : Fin K₁ → ℕ) (snap₁ : RAMSnapshot R₁.r) (g0q : G₀.Domain),
    InvR1 (fuelA + 1) rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
    0 < rem₀ (kindOf0 g0q) →
    (BitCodec.encode g0q).length ≤ n_A →
    let rem₀' := Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)
    let tStep₁ := stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + G₁) w R₁.handleP tStep₁ tStep₁ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun outBits snap₁' tU qP qG wP =>
        tU ≤ tR1 ∧ qP ≤ qP1 ∧ qG ≤ qG1 ∧ qG ≤ qG_step g0q ∧ wP ≤ wP1 ∧
        outBits.length ≤ ans_A g0q ∧
        BitCodec.encode (⟨g0q, ws₁.game.decR g0q outBits⟩ : Σ q', G₀.Range q') =
          BitCodec.encode g0q ++ outBits ∧
        ∀ rem₁', RemDecN (g1KindStep g0q) qG rem₁ rem₁' →
          InvR1 fuelA rem₀' (tR1 - tU) (qP1 - qP) (qG1 - qG) (wP1 - wP) rem₁' snap₁')
      snap₁ (BitCodec.encode g0q) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 (g1KindStep g0q))
      R₁.handleP tStep₁ (ansBudgetSum (mprimAnsBudget ℓ) ansG1) snap₁ (BitCodec.encode g0q)
  hR1FinKindBound : ∀ (fuelA : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ)
      (rem₁ : Fin K₁ → ℕ) (snap₁ : RAMSnapshot R₁.r),
    InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
    ∀ k₁ : Fin K₁, g1KindFin k₁ → qG_fin ≤ rem₁ k₁
  hR1Fin : ∀ (fuelA : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ)
      (rem₁ : Fin K₁ → ℕ) (snap₁ : RAMSnapshot R₁.r) (b₁ : Bool),
    InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + G₁) w R₁.finishP R₁.tFin R₁.tFin (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun outBits _ tU qP qG wP =>
        tU ≤ tR1 ∧ qP ≤ qP1 ∧ qG ≤ qG1 ∧ qG ≤ qG_fin ∧ wP ≤ wP1 ∧
        ∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem))
      snap₁ [b₁] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindFin)
      R₁.finishP R₁.tFin (ansBudgetSum (mprimAnsBudget ℓ) ansG1) snap₁ [b₁]
  -- R₂ phases (identical in shape to FlatModelSpec!):
  hR2Init :
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R₂.initP R₂.tInit R₂.tInit (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun _ snap₂ tU qP qG wP =>
        qG = 0 ∧ tU ≤ T_R2_tot ∧ qP ≤ Q_P2_tot ∧ wP ≤ W_P2_tot ∧
        InvPre qFuel₁ counts1 (T_R2_tot - tU) (Q_P2_tot - qP) (W_P2_tot - wP) snap₂)
      (RAMSnapshot.empty R₂.r) [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false)
      R₂.initP R₂.tInit (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (RAMSnapshot.empty R₂.r) []
  hR2Pre : ∀ (fuel : ℕ) (rem₁ : Fin K₁ → ℕ) (tRem qPRem wPRem : ℕ)
      (snap₂ : RAMSnapshot R₂.r) (g1q : G₁.Domain),
    InvPre (fuel + 1) rem₁ tRem qPRem wPRem snap₂ →
    0 < rem₁ (kindOf1 g1q) →
    (BitCodec.encode g1q).length ≤ n_1 →
    let rem₁' := Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)
    let tStep₂ := stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R₂.handlePreP tStep₂ tStep₂ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun outBits snap₂' tU qP qG wP =>
        qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        match outBits with
        | true :: chBits =>
            chBits.length ≤ nChMax ∧
            (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
            InvPaused g1q rem₁' (tRem - tU) (qPRem - qP) (wPRem - wP) snap₂'
        | false :: respBits =>
            respBits.length ≤ ansG1 g1q ∧
            BitCodec.encode (⟨g1q, ws₂.game.decR g1q respBits⟩ : Σ q', G₁.Range q') =
              BitCodec.encode g1q ++ respBits ∧
            InvPre fuel rem₁' (tRem - tU) (qPRem - qP) (wPRem - wP) snap₂'
        | [] => True)
      snap₂ (BitCodec.encode g1q) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false)
      R₂.handlePreP tStep₂ (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap₂ (BitCodec.encode g1q)
  hR2CD : ∀ (fuel : ℕ) (rem₁ : Fin K₁ → ℕ) (tRem qPRem wPRem : ℕ)
      (snap₂ : RAMSnapshot R₂.r) (b₂ : Bool),
    InvPre fuel rem₁ tRem qPRem wPRem snap₂ →
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R₂.chDoneP R₂.tCD R₂.tCD (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun chBits snap₂' tU qP qG wP =>
        qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
        InvDone (tRem - tU) (qPRem - qP) (wPRem - wP) snap₂')
      snap₂ [b₂] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false)
      R₂.chDoneP R₂.tCD (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap₂ [b₂]
  hR2Res : ∀ (g1q : G₁.Domain) (rem₁ : Fin K₁ → ℕ) (tRem qPRem wPRem : ℕ)
      (snap₂ : RAMSnapshot R₂.r),
    InvPaused g1q rem₁ tRem qPRem wPRem snap₂ →
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R₂.resumeP R₂.tRes R₂.tRes (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun respBits snap₂' tU qP _ wP =>
        tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        (respBits = [] ∨
          (respBits.length ≤ ansG1 g1q ∧
           BitCodec.encode (⟨g1q, ws₂.game.decR g1q respBits⟩ : Σ q', G₁.Range q') =
             BitCodec.encode g1q ++ respBits ∧
           InvPost qFuel₂ rem₁ (tRem - tU) (qPRem - qP) (wPRem - wP) snap₂')))
      snap₂ [flip] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess true)
      R₂.resumeP R₂.tRes (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap₂ [flip]
  hR2Post : ∀ (fuel : ℕ) (rem₁ : Fin K₁ → ℕ) (tRem qPRem wPRem : ℕ)
      (snap₂ : RAMSnapshot R₂.r) (g1q : G₁.Domain),
    InvPost (fuel + 1) rem₁ tRem qPRem wPRem snap₂ →
    0 < rem₁ (kindOf1 g1q) →
    (BitCodec.encode g1q).length ≤ n_1 →
    let rem₁' := Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)
    let tStep₂ := stepFuel w R₂.tPost R₂.tPostK ws₂.game g1q
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R₂.handlePostP tStep₂ tStep₂ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun respBits snap₂' tU qP _ wP =>
        tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        (respBits = [] ∨
          (respBits.length ≤ ansG1 g1q ∧
           BitCodec.encode (⟨g1q, ws₂.game.decR g1q respBits⟩ : Σ q', G₁.Range q') =
             BitCodec.encode g1q ++ respBits ∧
           InvPost fuel rem₁' (tRem - tU) (qPRem - qP) (wPRem - wP) snap₂')))
      snap₂ (BitCodec.encode g1q) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess true)
      R₂.handlePostP tStep₂ (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap₂ (BitCodec.encode g1q)
  hR2DoneToFin : ∀ tRem qPRem wPRem snap₂, InvDone tRem qPRem wPRem snap₂ →
    InvFin tRem qPRem wPRem snap₂
  hR2PostToFin : ∀ fuel rem₁ tRem qPRem wPRem snap₂, InvPost fuel rem₁ tRem qPRem wPRem snap₂ →
    InvFin tRem qPRem wPRem snap₂
  hR2Fin : ∀ (tRem qPRem wPRem : ℕ) (snap₂ : RAMSnapshot R₂.r) (b₂ : Bool),
    InvFin tRem qPRem wPRem snap₂ →
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R₂.finishP R₂.tFin R₂.tFin (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun _ _ tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem)
      snap₂ [b₂, flip] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess true)
      R₂.finishP R₂.tFin (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap₂ [b₂, flip]

/-- Helper: `BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)` has the same length as
`BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)` (both are `false :: encode pq`). -/
theorem mprim_inl_len_eq {ιG1 : Type} {G₁ : OracleSpec ιG1} [BitCodec G₁.Domain]
    {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (pq : (MPrimGA ℓ Pt).Domain) :
    (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)).length =
      (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length := rfl

/-- Helper: `BitCodec.encode ⟨.inl pq, a⟩` over `MPrimGA ℓ Pt + G₁` has the same length as over
`MPrimGA ℓ Pt + SessGA ℓ`. -/
theorem mprim_sigma_inl_eq {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (pq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range pq) :
    BitCodec.encode (⟨.inl pq, a⟩ :
        Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q') =
      BitCodec.encode (⟨.inl pq, a⟩ :
        Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q') := rfl

/-- Helper: `BitCodec.encode ⟨.inr g1q, ans₁⟩` over `MPrimGA ℓ Pt + G₁` equals
`true :: BitCodec.encode ⟨g1q, ans₁⟩`. -/
theorem r1_sigma_inr_eq {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (g1q : G₁.Domain) (ans₁ : G₁.Range g1q) :
    BitCodec.encode (⟨.inr g1q, ans₁⟩ :
        Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q') =
      true :: BitCodec.encode (⟨g1q, ans₁⟩ : Σ q' : G₁.Domain, G₁.Range q') := rfl

/-- Phase-validity witness predicates for the 3 paused variants of `FlatCliMid`, factored out so
`flatCliMinCost`, `flatCliBaseInitP0`, `flatCliStage2Raw`, and `FlatSessionPrologueCliSem` share
the exact same witness propositions. -/
@[expose] def FlatCliDoneValid {r₂ : ℕ} (Q_P2_tot : ℕ)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot r₂ → Prop) (snap₂ : RAMSnapshot r₂)
    (tR2 qP2 wP2 : ℕ) : Prop :=
  qP2 ≤ Q_P2_tot ∧ InvDone tR2 qP2 wP2 snap₂

@[expose] def FlatCliPausedInitValid {ιG1 : Type}
    {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ K₀ K₁ : ℕ}
    (w : ℕ) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (Q_P2_tot : ℕ)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r)
    (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin R₁.r)
    (rem₁ : Fin K₁ → ℕ) (tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ) : Prop :=
  c_R1.time ≤ T_R1_tot ∧ qP1 ≤ Q_P1_tot ∧ qG1 ≤ Q_G1_tot ∧ wP1 ≤ W_P1_tot ∧
  qP2 ≤ Q_P2_tot ∧
  tR1 = T_R1_tot - c_R1.time ∧
  InvPaused g1q rem₁ tR2 qP2 wP2 snap₂ ∧
  ∃ qP_u qG_u wP_u,
    qP_u + qP1 = Q_P1_tot ∧ qG_u + 1 + qG1 = Q_G1_tot ∧ wP_u + wP1 = W_P1_tot ∧
    FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w R₁.tInit R₁.initP ansG1 n_1 kindOf1
      g1KindInit qG_init g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1
      qP_u qG_u wP_u counts1 rem₁
      (fun _ snap₁ tU qP qG wP =>
        tU ≤ T_R1_tot ∧ qP ≤ Q_P1_tot ∧ qG ≤ Q_G1_tot ∧ qG ≤ qG_init ∧ wP ≤ W_P1_tot ∧
        ∀ rem₁', RemDecN g1KindInit qG counts1 rem₁' →
          InvR1 qFuelA counts0 (T_R1_tot - tU) (Q_P1_tot - qP) (Q_G1_tot - qG) (W_P1_tot - wP)
            rem₁' snap₁)

@[expose] def FlatCliPausedHandleValid {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K₀ K₁ : ℕ}
    (w T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ) (p_A : RAMProgram r_A)
    (kindOf0 : G₀.Domain → Fin K₀)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (Q_P1_tot n_1 : ℕ) (ansG1 : G₁.Domain → ℕ)
    (kindOf1 : G₁.Domain → Fin K₁)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (Q_P2_tot : ℕ)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r)
    (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin R₁.r)
    (g0q : G₀.Domain) (c_A : RAMCfg r_A) (fuelA qFuelA_rem : ℕ)
    (ptr0 len0 outR0 outLen0 : Fin r_A)
    (rem₀ : Fin K₀ → ℕ) (rem₁ : Fin K₁ → ℕ) (tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ) : Prop :=
  qP1 ≤ Q_P1_tot ∧ qP2 ≤ Q_P2_tot ∧
  InvPaused g1q rem₁ tR2 qP2 wP2 snap₂ ∧
  FlatModelPausedAdvOK G₀ w T_A Q_A Sp_A n_A ans_A p_A kindOf0 g0q c_A fuelA ptr0 len0 outR0 outLen0 rem₀ ∧
  ∃ tR1_0 qP1_0 qG1_0 wP1_0 qP_u qG_u wP_u, ∃ rem₁_0 : Fin K₁ → ℕ,
    c_R1.time ≤ tR1_0 ∧ tR1 = tR1_0 - c_R1.time ∧
    qP_u + qP1 = qP1_0 ∧ qP1_0 ≤ Q_P1_tot ∧
    qG_u + 1 + qG1 = qG1_0 ∧ wP_u + wP1 = wP1_0 ∧
    FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q)
      R₁.handleP ansG1 n_1 kindOf1 (g1KindStep g0q) (qG_step g0q)
      g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁
      (fun outBits snap₁' tU qP qG wP =>
        tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_step g0q ∧ wP ≤ wP1_0 ∧
        outBits.length ≤ ans_A g0q ∧
        BitCodec.encode (⟨g0q, ws₁.game.decR g0q outBits⟩ : Σ q', G₀.Range q') =
          BitCodec.encode g0q ++ outBits ∧
        ∀ rem₁', RemDecN (g1KindStep g0q) qG rem₁_0 rem₁' →
          InvR1 qFuelA_rem rem₀ (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - qG) (wP1_0 - wP) rem₁' snap₁')

@[expose] def FlatCliPausedFinValid {ιG1 : Type}
    {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ K₁ : ℕ}
    (w : ℕ) (R₁ : OracleRAMTransducer) (Q_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (Q_P2_tot : ℕ)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r)
    (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin R₁.r)
    (rem₁ : Fin K₁ → ℕ) (tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ) : Prop :=
  qP1 ≤ Q_P1_tot ∧ qP2 ≤ Q_P2_tot ∧
  InvPaused g1q rem₁ tR2 qP2 wP2 snap₂ ∧
  ∃ tR1_0 qP1_0 qG1_0 wP1_0 qP_u qG_u wP_u, ∃ rem₁_0 : Fin K₁ → ℕ,
    c_R1.time ≤ tR1_0 ∧ tR1 = tR1_0 - c_R1.time ∧
    qP_u + qP1 = qP1_0 ∧ qP1_0 ≤ Q_P1_tot ∧
    qG_u + 1 + qG1 = qG1_0 ∧ wP_u + wP1 = wP1_0 ∧
    FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w R₁.tFin R₁.finishP ansG1 n_1 kindOf1
      g1KindFin qG_fin g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁
      (fun outBits _ tU qP qG wP =>
        tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_fin ∧ wP ≤ wP1_0 ∧
        ∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem))

/-- Minimal amortized Stage-2 time budget for `o : FlatCliCtx`. -/
@[expose] noncomputable def flatCliMinCost {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K₀ K₁ : ℕ}
    (w callerBase T_A Q_A Sp_A n_A nAns_A : ℕ) (ans_A : G₀.Domain → ℕ) (p_A : RAMProgram r_A)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (Q_P2_tot Q_G2_tot n_sess nAns_sess : ℕ)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) : ℕ :=
  open Classical in
  let ovh := flatCliResumeOverhead n_1 nAns_1 R₁
  match o.2 with
  | .done _ snap₂ =>
      if h : ∃ cost, ∃ tR2 qP2 wP2,
          FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2 ∧
          flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
            0 0 0 0 tR2 qP2 Q_G2_tot wP2 0 0 ≤ cost then
        Nat.find h + 100
      else 100
  | .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ =>
      if h : ∃ cost, ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
            Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
            InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
            rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧
          flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
            tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 T_A Q_A ≤ cost then
        Nat.find h + ovh + 200
      else ovh + 200
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ g0q c_A fuelA qFuelA_rem
      ptr0 len0 outR0 outLen0 _ =>
      if h : ∃ cost, ∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
            R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
            g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
            ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧
          flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
            tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 (T_A - c_A.time) (Q_A - c_A.queries) ≤ cost then
        Nat.find h + ovh + 200
      else ovh + 200
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      if h : ∃ cost, ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
            qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
            rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧
          flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
            tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 0 0 ≤ cost then
        Nat.find h + ovh + 200
      else ovh + 200
  | .aborted => 20

section FlatCliMinCostLemmas

variable {ιG0 ιG1 ιT1 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt] {ℓ r_A K₀ K₁ : ℕ}
  {w callerBase T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1
    qG_init Q_P2_tot Q_G2_tot n_sess nAns_sess qG_fin : ℕ}
  {ans_A : G₀.Domain → ℕ}
  {p_A : RAMProgram r_A} {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
  {R₁ : OracleRAMTransducer} {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
  {ansG1 : G₁.Domain → ℕ} {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
  {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
  {g1KindFin : Fin K₁ → Prop} {R₂ : TwoStageRAMTransducer}
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {ctx : PrefixCtx}

private theorem natFind_dite_le {P : ℕ → Prop} [DecidablePred P] [Decidable (∃ c, P c)] {m ovh : ℕ} (hP : P m) :
    (if h : ∃ c, P c then Nat.find h + ovh else ovh) ≤ m + ovh := by
  have hEx : ∃ c, P c := ⟨m, hP⟩
  simp only [hEx, ↓reduceDIte]
  exact Nat.add_le_add_right (Nat.find_min' hEx hP) ovh

theorem flatCliMinCost_done_le {tR2 qP2 wP2 : ℕ} {b₂ : Bool} {snap₂ : RAMSnapshot R₂.r}
    (hV : FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2) :
    flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0
      R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
      InvR1 InvPaused InvDone (ctx, .done b₂ snap₂) ≤
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        0 0 0 0 tR2 qP2 Q_G2_tot wP2 0 0 + 100 := by
  classical
  unfold flatCliMinCost; dsimp only
  exact natFind_dite_le ⟨tR2, qP2, wP2, hV, le_rfl⟩

theorem flatCliMinCost_pausedInit_le {tR1 qP1 qG1 wP1 tR2 qP2 wP2 fuelR1 k1 : ℕ}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r} {rem₁ : Fin K₁ → ℕ}
    (hV : FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
      Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
      InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
      rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2) :
    flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0
      R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
      InvR1 InvPaused InvDone (ctx, .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1) ≤
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 T_A Q_A +
      flatCliResumeOverhead n_1 nAns_1 R₁ + 200 := by
  classical
  unfold flatCliMinCost; dsimp only
  have hEx : ∃ cost, ∃ rm1 tr1 qp1 qg1 wp1 tr2 qp2 wp2,
      FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
        Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
        InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rm1 tr1 qp1 qg1 wp1 tr2 qp2 wp2 ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tr1 qp1 qg1 wp1 tr2 qp2 Q_G2_tot wp2 T_A Q_A ≤ cost :=
    ⟨_, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  have hMin := Nat.find_min' hEx ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_rfl⟩; omega

theorem flatCliMinCost_pausedHandle_le {tR1 qP1 qG1 wP1 tR2 qP2 wP2 fuelR1 k1 fuelA qFuelA_rem k0 : ℕ}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r} {g0q : G₀.Domain} {c_A : RAMCfg r_A}
    {ptr0 len0 outR0 outLen0 : Fin r_A} {rem₀ : Fin K₀ → ℕ} {rem₁ : Fin K₁ → ℕ}
    (hV : FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
      R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
      g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
      ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2) :
    flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0
      R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
      InvR1 InvPaused InvDone
      (ctx, .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A fuelA
        qFuelA_rem ptr0 len0 outR0 outLen0 k0) ≤
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
      flatCliResumeOverhead n_1 nAns_1 R₁ + 200 := by
  classical
  unfold flatCliMinCost; dsimp only
  have hEx : ∃ cost, ∃ rm0 rm1 tr1 qp1 qg1 wp1 tr2 qp2 wp2,
      FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
        R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
        g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
        ptr0 len0 outR0 outLen0 rm0 rm1 tr1 qp1 qg1 wp1 tr2 qp2 wp2 ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tr1 qp1 qg1 wp1 tr2 qp2 Q_G2_tot wp2 (T_A - c_A.time) (Q_A - c_A.queries) ≤ cost :=
    ⟨_, rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  have hMin := Nat.find_min' hEx ⟨rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_rfl⟩; omega

theorem flatCliMinCost_pausedFin_le {tR1 qP1 qG1 wP1 tR2 qP2 wP2 fuelR1 k1 : ℕ}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r} {b₁ : Bool} {rem₁ : Fin K₁ → ℕ}
    (hV : FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
      qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
      rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2) :
    flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0
      R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
      InvR1 InvPaused InvDone
      (ctx, .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁) ≤
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 0 0 +
      flatCliResumeOverhead n_1 nAns_1 R₁ + 200 := by
  classical
  unfold flatCliMinCost; dsimp only
  have hEx : ∃ cost, ∃ rm1 tr1 qp1 qg1 wp1 tr2 qp2 wp2,
      FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
        qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rm1 tr1 qp1 qg1 wp1 tr2 qp2 wp2 ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tr1 qp1 qg1 wp1 tr2 qp2 Q_G2_tot wp2 0 0 ≤ cost :=
    ⟨_, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  have hMin := Nat.find_min' hEx ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hV, le_rfl⟩; omega

theorem flatCliMinCost_done_spec {b₂ : Bool} {snap₂ : RAMSnapshot R₂.r}
    (hEx0 : ∃ tR2 qP2 wP2, FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2) :
    ∃ tR2 qP2 wP2, FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2 ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        0 0 0 0 tR2 qP2 Q_G2_tot wP2 0 0 + 100 ≤
      flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0
        R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
        InvR1 InvPaused InvDone (ctx, .done b₂ snap₂) := by
  classical
  obtain ⟨t0, q0, w0, h0⟩ := hEx0; unfold flatCliMinCost; dsimp only
  have hEx : ∃ cost, ∃ t q wp, FlatCliDoneValid Q_P2_tot InvDone snap₂ t q wp ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        0 0 0 0 t q Q_G2_tot wp 0 0 ≤ cost := ⟨_, t0, q0, w0, h0, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  obtain ⟨t, q, wp, hI, hLe⟩ := Nat.find_spec hEx
  exact ⟨t, q, wp, hI, Nat.add_le_add_right hLe 100⟩

theorem flatCliMinCost_pausedInit_spec {fuelR1 k1 : ℕ}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r}
    (hEx0 : ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
      FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
        Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
        InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2) :
    ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
      FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
        Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
        InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 T_A Q_A +
      flatCliResumeOverhead n_1 nAns_1 R₁ + 200 ≤
      flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0
        R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
        InvR1 InvPaused InvDone
        (ctx, .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1) := by
  classical
  obtain ⟨rm1, tr1, qp1, qg1, wp1, tr2, qp2, wp2, h0⟩ := hEx0; unfold flatCliMinCost; dsimp only
  have hEx : ∃ cost, ∃ rm1' tr1' qp1' qg1' wp1' tr2' qp2' wp2',
      FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
        Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
        InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rm1' tr1' qp1' qg1' wp1' tr2' qp2' wp2' ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tr1' qp1' qg1' wp1' tr2' qp2' Q_G2_tot wp2' T_A Q_A ≤ cost :=
    ⟨_, rm1, tr1, qp1, qg1, wp1, tr2, qp2, wp2, h0, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  obtain ⟨rm1', tr1', qp1', qg1', wp1', tr2', qp2', wp2', hI, hLe⟩ := Nat.find_spec hEx
  exact ⟨rm1', tr1', qp1', qg1', wp1', tr2', qp2', wp2', hI, by omega⟩

theorem flatCliMinCost_pausedHandle_spec {fuelR1 k1 fuelA qFuelA_rem k0 : ℕ}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r} {g0q : G₀.Domain} {c_A : RAMCfg r_A}
    {ptr0 len0 outR0 outLen0 : Fin r_A}
    (hEx0 : ∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
      FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
        R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
        g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
        ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2) :
    ∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
      FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
        R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
        g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
        ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
      flatCliResumeOverhead n_1 nAns_1 R₁ + 200 ≤
      flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0
        R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
        InvR1 InvPaused InvDone
        (ctx, .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A fuelA
          qFuelA_rem ptr0 len0 outR0 outLen0 k0) := by
  classical
  obtain ⟨rm0, rm1, tr1, qp1, qg1, wp1, tr2, qp2, wp2, h0⟩ := hEx0; unfold flatCliMinCost; dsimp only
  have hEx : ∃ cost, ∃ rm0' rm1' tr1' qp1' qg1' wp1' tr2' qp2' wp2',
      FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
        R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
        g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
        ptr0 len0 outR0 outLen0 rm0' rm1' tr1' qp1' qg1' wp1' tr2' qp2' wp2' ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tr1' qp1' qg1' wp1' tr2' qp2' Q_G2_tot wp2' (T_A - c_A.time) (Q_A - c_A.queries) ≤ cost :=
    ⟨_, rm0, rm1, tr1, qp1, qg1, wp1, tr2, qp2, wp2, h0, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  obtain ⟨rm0', rm1', tr1', qp1', qg1', wp1', tr2', qp2', wp2', hI, hLe⟩ := Nat.find_spec hEx
  exact ⟨rm0', rm1', tr1', qp1', qg1', wp1', tr2', qp2', wp2', hI, by omega⟩

theorem flatCliMinCost_pausedFin_spec {fuelR1 k1 : ℕ}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r} {b₁ : Bool}
    (hEx0 : ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
      FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
        qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2) :
    ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
      FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
        qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 0 0 +
      flatCliResumeOverhead n_1 nAns_1 R₁ + 200 ≤
      flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0
        R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
        InvR1 InvPaused InvDone
        (ctx, .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁) := by
  classical
  obtain ⟨rm1, tr1, qp1, qg1, wp1, tr2, qp2, wp2, h0⟩ := hEx0; unfold flatCliMinCost; dsimp only
  have hEx : ∃ cost, ∃ rm1' tr1' qp1' qg1' wp1' tr2' qp2' wp2',
      FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
        qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rm1' tr1' qp1' qg1' wp1' tr2' qp2' wp2' ∧
      flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tr1' qp1' qg1' wp1' tr2' qp2' Q_G2_tot wp2' 0 0 ≤ cost :=
    ⟨_, rm1, tr1, qp1, qg1, wp1, tr2, qp2, wp2, h0, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  obtain ⟨rm1', tr1', qp1', qg1', wp1', tr2', qp2', wp2', hI, hLe⟩ := Nat.find_spec hEx
  exact ⟨rm1', tr1', qp1', qg1', wp1', tr2', qp2', wp2', hI, by omega⟩

end FlatCliMinCostLemmas

end CliSpecAndCost

/-! ## §4. Bank-`0..3` Stage-1 → Stage-2 Handoff Invariant (`flatCliInitP0`) -/

section CliInitP0

/-- Shared Bank-`1`/`2`/`3` snapshot conditions for a paused `R₁` phase (`ph ∈ {0, 1, 2}`). -/
@[expose] def flatCliPausedR1Base {ιG1 : Type} {G₁ : OracleSpec ιG1} [BitCodec G₁.Domain]
    {r_A r₁ r₂ : ℕ} (w slotWords n_1 : ℕ) (p₁ : RAMProgram r₁) (T₁ : ℕ)
    (hr₁ : r₁ ≤ 256) (hr₂ : r₂ ≤ 256)
    (phVal : ℕ) (g1q : G₁.Domain) (snap₂ : RAMSnapshot r₂)
    (c_R1 : RAMCfg r₁) (ptr1 len1 outR1 outLen1 : Fin r₁) (k1 : ℕ)
    (mem : ℕ → ℕ) (regsA : Fin (flatRShift + r_A) → ℕ) : Prop :=
  let getCtrl := fun (c : ℕ) (hc : c < 32) => regsA ⟨512 + c, by unfold flatRShift; omega⟩
  let getR1 := fun (i : Fin r₁) => regsA ⟨i.val, by unfold flatRShift; omega⟩
  let getR2 := fun (i : Fin r₂) => regsA ⟨256 + i.val, by unfold flatRShift; omega⟩
  getCtrl 2 (by decide) = 1 ∧
  getCtrl 16 (by decide) = phVal ∧
  (∀ i : Fin r₂, getR2 i = snap₂.data.regs i) ∧
  (∀ u < bankSz w, mem (2 * bankSz w + u) = snap₂.data.mem u) ∧
  (∀ i : Fin r₁, getR1 i = c_R1.data.regs i) ∧
  (∀ u < bankSz w, mem (bankSz w + u) = c_R1.data.mem u) ∧
  c_R1.data.regs outR1 < bankSz w ∧
  getCtrl 13 (by decide) = bankSz w + c_R1.data.regs outR1 ∧
  getCtrl 14 (by decide) = k1 ∧
  getCtrl 15 (by decide) = c_R1.data.regs len1 ∧
  unpackWords w mem (flatSlot w slotWords 2) (c_R1.data.regs len1) =
    true :: BitCodec.encode g1q ∧
  RAMDataFits w snap₂.data ∧
  RAMDataFits w c_R1.data ∧
  (∃ hk1 : k1 < (advQuerySitesAux 0 p₁).length,
    (advQuerySitesAux 0 p₁)[k1] = (c_R1.pc, ptr1, len1, outR1, outLen1)) ∧
  p₁[c_R1.pc]? = some (.query ptr1 len1 outR1 outLen1) ∧
  c_R1.data.regs len1 = (BitCodec.encode g1q).length + 1 ∧
  (BitCodec.encode g1q).length ≤ n_1 ∧
  c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) ≤ T₁ ∧
  c_R1.queries + 1 ≤ T₁ ∧
  Fits w (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∧
  (∀ x ∈ Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)),
    x < bankSz w)

/-- Validity of the Bank-`0..3` snapshot & low-`fA` registers at Stage-1 → Stage-2 handoff for
CLI 2-stage. Depends ONLY on `mem` at `[0, 4 * bankSz w)` and `regsA : Fin (flatRShift + r_A) → ℕ`. -/
@[expose] def flatCliBaseInitP0 {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K₀ K₁ : ℕ}
    (w slotWords T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ) (p_A : RAMProgram r_A)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (Q_P2_tot qFuel₂ : ℕ)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
    (mem : ℕ → ℕ) (regsA : Fin (flatRShift + r_A) → ℕ) : Prop :=
  let getCtrl := fun (c : ℕ) (hc : c < 32) => regsA ⟨512 + c, by unfold flatRShift; omega⟩
  let getR2 := fun (i : Fin R₂.r) => regsA ⟨256 + i.val, by unfold flatRShift; omega⟩
  let getAdv := fun (j : Fin r_A) => regsA ⟨flatRShift + j.val, by omega⟩
  getCtrl 5 (by decide) = bankSz w ∧
  getCtrl 6 (by decide) = 2 * bankSz w ∧
  getCtrl 9 (by decide) = qFuel₂ ∧
  match o.2 with
  | .done b₂ snap₂ =>
      getCtrl 2 (by decide) = 0 ∧
      getCtrl 3 (by decide) = (if b₂ then 1 else 0) ∧
      (∀ i : Fin R₂.r, getR2 i = snap₂.data.regs i) ∧
      (∀ u < bankSz w, mem (2 * bankSz w + u) = snap₂.data.mem u) ∧
      RAMDataFits w snap₂.data ∧
      (∃ tR2 qP2 wP2, FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2)
  | .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 =>
      getCtrl 7 (by decide) = qFuelA ∧
      (∀ j : Fin r_A, getAdv j = 0) ∧
      (∀ u < bankSz w, mem u = 0) ∧
      flatCliPausedR1Base w slotWords n_1 R₁.initP R₁.tInit hr₁ hr₂ 0 g1q snap₂ c_R1
        ptr1 len1 outR1 outLen1 k1 mem regsA ∧
      (∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
          Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
          InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2)
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 k0 =>
      getCtrl 7 (by decide) = qFuelA_rem ∧
      Fits w qFuelA_rem ∧
      flatCliPausedR1Base w slotWords n_1 R₁.handleP
        (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) hr₁ hr₂ 1 g1q snap₂ c_R1
        ptr1 len1 outR1 outLen1 k1 mem regsA ∧
      (∀ j : Fin r_A, getAdv j = c_A.data.regs j) ∧
      (∀ u < bankSz w, mem u = c_A.data.mem u) ∧
      getCtrl 10 (by decide) = c_A.data.regs outR0 ∧
      getCtrl 11 (by decide) = k0 ∧
      getCtrl 12 (by decide) = c_A.data.regs len0 ∧
      unpackWords w mem (flatSlot w slotWords 0) (c_A.data.regs len0) = BitCodec.encode g0q ∧
      RAMDataFits w c_A.data ∧
      (∃ hk0 : k0 < (advQuerySitesAux 0 p_A).length,
        (advQuerySitesAux 0 p_A)[k0] = (c_A.pc, ptr0, len0, outR0, outLen0)) ∧
      p_A[c_A.pc]? = some (.query ptr0 len0 outR0 outLen0) ∧
      c_A.data.regs len0 = (BitCodec.encode g0q).length ∧
      (BitCodec.encode g0q).length ≤ n_A ∧
      c_A.time + 1 + wordsFor w (c_A.data.regs len0) ≤ T_A ∧
      c_A.queries + 1 ≤ Q_A ∧
      Fits w (c_A.data.regs ptr0 + wordsFor w (c_A.data.regs len0)) ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs ptr0) (c_A.data.regs ptr0 + wordsFor w (c_A.data.regs len0)),
        x < bankSz w) ∧
      (∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
          R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
          g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
          ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2)
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 _ =>
      flatCliPausedR1Base w slotWords n_1 R₁.finishP R₁.tFin hr₁ hr₂ 2 g1q snap₂ c_R1
        ptr1 len1 outR1 outLen1 k1 mem regsA ∧
      (∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
          qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
          rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2)
  | .aborted =>
      getCtrl 2 (by decide) = 2

/-- Full `initP0` extending `flatCliBaseInitP0` with `ctxSlotAddr` holding `BitCodec.encode o.1`. -/
@[expose] def flatCliInitP0 {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K₀ K₁ : ℕ}
    (w slotWords T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ) (p_A : RAMProgram r_A)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (Q_P2_tot qFuel₂ : ℕ)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
    (mem : ℕ → ℕ) (regsA : Fin (flatRShift + r_A) → ℕ) : Prop :=
  ctxExtendedInitP0 w slotWords (fun o' => BitCodec.encode o'.1)
    (flatCliBaseInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0
      R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
      InvR1 InvPaused InvDone)
    o mem regsA

private theorem flatCliPausedR1Base_pres {ιG1 : Type} {G₁ : OracleSpec ιG1} [BitCodec G₁.Domain]
    {r_A r₁ r₂ w slotWords n_1 nAns_1 T₁ phVal k1 : ℕ}
    (G_geom : BankGeom w slotWords) (hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords)
    {p₁ : RAMProgram r₁} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {g1q : G₁.Domain} {snap₂ : RAMSnapshot r₂} {c_R1 : RAMCfg r₁}
    {ptr1 len1 outR1 outLen1 : Fin r₁} {m₁ m₂ : ℕ → ℕ} {regsA : Fin (flatRShift + r_A) → ℕ}
    (hB4 : ∀ a < 4 * bankSz w, m₂ a = m₁ a)
    (h : flatCliPausedR1Base w slotWords n_1 p₁ T₁ hr₁ hr₂ phVal g1q snap₂ c_R1
      ptr1 len1 outR1 outLen1 k1 m₁ regsA) :
    flatCliPausedR1Base w slotWords n_1 p₁ T₁ hr₁ hr₂ phVal g1q snap₂ c_R1
      ptr1 len1 outR1 outLen1 k1 m₂ regsA := by
  rcases h with ⟨hP, hPh, hR2, hM2, hR1, hM1, hOutLt, hSO, hSR, hSL, hUnp, hF2, hF1,
    hSite, hpQ, hLenEq, hLenLe, hPreT, hQLe, hFitQ, hIcoQ⟩
  have hUnp' : unpackWords w m₂ (flatSlot w slotWords 2) (c_R1.data.regs len1) =
      true :: BitCodec.encode g1q := by
    rw [← hUnp]
    refine unpackWords_congr w (flatSlot w slotWords 2) (c_R1.data.regs len1) fun j hj => ?_
    have hS2End := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
    have hWL : wordsFor w (c_R1.data.regs len1) ≤ slotWords :=
      le_trans (wordsFor_mono w (by omega : c_R1.data.regs len1 ≤ n_1 + nAns_1 + 2)) hSlotG1
    exact hB4 _ (by omega)
  exact ⟨hP, hPh, hR2, fun u hu => (hB4 _ (by omega)).trans (hM2 u hu),
    hR1, fun u hu => (hB4 _ (by omega)).trans (hM1 u hu), hOutLt, hSO, hSR, hSL, hUnp',
    hF2, hF1, hSite, hpQ, hLenEq, hLenLe, hPreT, hQLe, hFitQ, hIcoQ⟩

theorem flatCliInitP0_pres {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K₀ K₁ : ℕ}
    {w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1
      qG_init Q_P2_tot qFuel₂ qG_fin : ℕ}
    {ans_A : G₀.Domain → ℕ}
    (G_geom : BankGeom w slotWords)
    (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hSlotQA : wordsFor w (n_A + nAns_A + 1) ≤ slotWords)
    (hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords)
    (p_A : RAMProgram r_A) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
    {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin (flatRShift + r_A) → ℕ}
    (hInit : flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0
      R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
      InvR1 InvPaused InvDone o m₁ r₁)
    (hMem : ∀ addr, IsSavedMemBelow w slotWords 0 addr → m₂ addr = m₁ addr)
    (hRegs : r₂ = r₁) :
    flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0
      R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
      InvR1 InvPaused InvDone o m₂ r₂ := by
  rcases hRegs with rfl
  refine ctxExtendedInitP0_pres (fun m₁' m₂' regsA hB4 hBase => ?_)
    (by rw [encode_prefixCtx_length]; exact hSlot768) m₁ m₂ r₂ hMem hInit
  rcases hBase with ⟨hBk1, hBk2, hF2, hBody⟩
  refine ⟨hBk1, hBk2, hF2, ?_⟩
  rcases o with ⟨ctx, mid⟩
  cases mid with
  | done b₂ snap₂ =>
      rcases hBody with ⟨hP, hB, hR2, hM2, hFits, hInv⟩
      exact ⟨hP, hB, hR2, fun u hu => (hB4 _ (by omega)).trans (hM2 u hu), hFits, hInv⟩
  | pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 =>
      rcases hBody with ⟨hFA, hAdv0, hM0, hBase1, hVal⟩
      exact ⟨hFA, hAdv0, fun u hu => (hB4 _ (by omega)).trans (hM0 u hu),
        flatCliPausedR1Base_pres G_geom hSlotG1 hB4 hBase1, hVal⟩
  | pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 k0 =>
      rcases hBody with ⟨hFA, hFitFA, hBase1, hAdv, hM0, hSO, hSR, hSL, hUnp, hFAd,
        hSite, hpQ, hLenEq, hLenLe, hPreT, hQLe, hFitQ, hIcoQ, hVal⟩
      have hUnp' : unpackWords w m₂' (flatSlot w slotWords 0) (c_A.data.regs len0) =
          BitCodec.encode g0q := by
        rw [← hUnp]
        refine unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len0) fun j hj => ?_
        have hS0End := flatSlot_end_le_four_bank G_geom (s := 0) (by decide)
        have hWL : wordsFor w (c_A.data.regs len0) ≤ slotWords :=
          le_trans (wordsFor_mono w (by omega : c_A.data.regs len0 ≤ n_A + nAns_A + 1)) hSlotQA
        exact hB4 _ (by omega)
      exact ⟨hFA, hFitFA, flatCliPausedR1Base_pres G_geom hSlotG1 hB4 hBase1, hAdv,
        fun u hu => (hB4 _ (by omega)).trans (hM0 u hu),
        hSO, hSR, hSL, hUnp', hFAd, hSite, hpQ, hLenEq, hLenLe, hPreT, hQLe, hFitQ, hIcoQ, hVal⟩
  | pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁ =>
      rcases hBody with ⟨hBase1, hVal⟩
      exact ⟨flatCliPausedR1Base_pres G_geom hSlotG1 hB4 hBase1, hVal⟩
  | aborted => exact hBody

end CliInitP0

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec
