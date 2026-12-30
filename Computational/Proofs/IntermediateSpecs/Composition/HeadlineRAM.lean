/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.ModelIface
public import Computational.Specifications.Composition.ModelBoundsNative
public import Computational.Specifications.Assumptions.KeyInd1KeyReal
public import Computational.Specifications.Pqxdh.Security.NativeCodecs
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM

/-!
# Word-RAM ("form 1") multi-session model composition (Lemma 3)

**Checked by Lean.** Retained intermediate Form-1 word-RAM specification (superseded as a promoted
headline by `Computational/Specifications/Composition/HeadlineAbstract.lean`). Its import closure
contains nothing from `Reductions/ReductionDsl/` (checked by `scripts/check_dsl_free_closure.py`).

`ModelSecureRAM S ℓ` is the word-RAM counterpart of `ModelSecure S ℓ` (`StatementModel.lean`). It
has the same quantifier structure, hypotheses, and bound, with the `ReductionDsl` family
`CompositionCostedReductionFamily` replaced by a family of word-RAM transducer bundles
(`ModelRAMReds`): a one-stage `kindRed` from the multi-session game `bhTargetGameSpec` to one-key
`KeyInd` at the standard-model real HKDF oracle `ki := pqxdhKeyIndImpl1KeyReal S P`
(`Assumptions/KeyInd1KeyReal.lean`, before any `KeyIndRoGap` idealization), and two-stage
`prefixRed k` to single-session `SM.spec`, whose stage-1 challenge output is the context
`(idA, idB, spkCoins)` and whose stage-2 input is the challenge bit `flip`.

Primitives as oracles: the transducers have no macro table (`RAMMacros.none`). They reach the
handshake primitives `P` through `primSpec` (`primImpl P`) and the session primitives through
`sessPrimSpec ℓ Pt` (`sessPrimImpl` at `C K Dh encPt encT decT lam`). The resulting `KeyInd`
adversary `advK` and stage-2 `SM` adversaries simulate those queries (`ModelPrimArgs.sim`) so they
keep their plain types.

Caps (`capQ`, inside the adversaries): `kindRed`'s `KeyInd` queries at `2 · qTot`; `prefixRed k`'s
`SM` queries at `0` in stage 1 and `qTot` in stage 2; primitive queries of every run (each stage
separately) at `bhE2ECostBudget …`. Coins are never capped.

Wires: source game is the native game codec of `bhTargetGameSpec` (`bhGame`), with query kinds by
`bhQueryKind` (kind `1` = offline `.roQuery`, kind `0` = everything else). Targets are
`unifSpec + ((primSpec + sessPrimSpec ℓ Pt) + keyIndSpec S)` (`kindWire`) and
`unifSpec + ((primSpec + sessPrimSpec ℓ Pt) + SM.spec …)` in both stages (`prefixWire`), routed
unchanged (`unifBridge`). `kindWireN` additionally answers `KeyInd` queries of more than `n` bits
with `noneResp` (`fitBridgeR`).

Budgets (`ramTime c q n = 2 ^ 16 · c + 1024 · (q + 1)(n + 1) + 1024`), matching `(qF, c)` of
`CompositionCostedReductionsBounded`:
* `kindRed`: query fuel `qTot`, uniform time `ramTime (bhE2ECostBudget …) qTot n`, per-kind time
  `ramTime (bhE2ECostBudgetByKindN …) qTot n` over `bhKindCounts`.
* `prefixRed k`: query fuel `qTot` in each stage; both stages together within the uniform time
  above (`ramBudget2 w n T T` plus `RAMTwoStageTotalTime`), and per-kind over both stages together.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E.RAM

open MainSecurity
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
  CryptoVerification.E2E
  SessionPrim
open SignalPqxdh (primSpec primImpl PrimQuery)

/-! ## 1. Native game specification and codecs -/

/-- The multi-session game spec (non-coin oracles: `KeyInd`, `startDR`, indexed `SM`). -/
abbrev BhG (S : SignalPqxdh.Setup) (ℓ : ℕ) := bhTargetGameSpec S ℓ (BitVec 512)

/-- `startDR sid`: its session id. -/
instance instBitCodecBHDRCtlQuery (S : SignalPqxdh.Setup) : BitCodec (BHDRCtlQuery S) :=
  BitCodec.via bhCtlUnStart BHDRCtlQuery.startDR

/-- `KeyInd` answers: `BitCodec KeyIndResponse`, fallback `.noneResp` (as `keyIndGame`). -/
instance instOracleRangeCodecKeyInd (S : SignalPqxdh.Setup) :
    OracleRangeCodec (SignalPqxdh.keyIndSpec S) where
  codec _ := inferInstanceAs (BitCodec SignalPqxdh.KeyIndResponse)
  dflt _ := SignalPqxdh.KeyIndResponse.noneResp

/-- `startDR` answers (`Option ℕ`), fallback `none`. -/
instance instOracleRangeCodecDrCtl (S : SignalPqxdh.Setup) : OracleRangeCodec (bhDrCtlSpec S) where
  codec _ := inferInstanceAs (BitCodec (Option ℕ))
  dflt _ := none

/-- Indexed `SM` answers: the `SM.spec` answer codec of the inner query. -/
instance instOracleRangeCodecModelDr (ℓ : ℕ) :
    OracleRangeCodec (bhModelDrSpecWithSpqr ℓ (BitVec 512)) where
  codec x := OracleRangeCodec.codec (G := SessG ℓ) x.2
  dflt x := OracleRangeCodec.dflt (G := SessG ℓ) x.2

/-- `KeyInd` challenger transcript entries `(query, answer)`. -/
instance instBitCodecKeyIndSigma (S : SignalPqxdh.Setup) :
    BitCodec (Σ q : (SignalPqxdh.keyIndSpec S).Domain, (SignalPqxdh.keyIndSpec S).Range q) :=
  instBitCodecSingleOracleSigma (Q := SignalPqxdh.KeyIndQuery S) (R := SignalPqxdh.KeyIndResponse)

/-- Native game codec of `bhTargetGameSpec`: structural answer codecs, kinds by `bhQueryKind`. -/
def bhGame (S : SignalPqxdh.Setup) (ℓ : ℕ) : GameWireCodec (BhG S ℓ) :=
  nativeGameCodecR (BhG S ℓ) (fun t => (bhQueryKind t).val)

/-! ## 2. Primitive oracles, wires -/

/-- The primitive oracles of the composition transducers: handshake primitives (`primSpec`) and
session primitives (`sessPrimSpec ℓ Pt`). -/
abbrev MPrimG (ℓ : ℕ) (Pt : Type) := primSpec + sessPrimSpec ℓ Pt

/-- Fallback answer to a handshake-primitive query (used only by `capQ` on over-cap queries). -/
def primDflt : (q : PrimQuery) → primSpec q := fun q => by cases q <;> exact default

/-- As `unifBridge` for target `unifSpec + (W₁ + W₂)`, but a `W₂` query whose encoding exceeds `n`
bits is not forwarded: it is answered by the statement-fixed default `dflt q`. -/
def fitBridgeR {ι₁ ι₂ : Type} (W₁ : OracleSpec ι₁) (W₂ : OracleSpec ι₂) [BitCodec W₂.Domain]
    (n : ℕ) (dflt : (q : W₂.Domain) → W₂.Range q) :
    TargetWireBridge (W₁ + W₂) (unifSpec + (W₁ + W₂)) where
  fwdUnif := QueryImpl.mk fun u => (query (spec := unifSpec + (W₁ + W₂)) (.inl u) :
    OracleComp (unifSpec + (W₁ + W₂)) (unifSpec.Range u))
  fwdChal := QueryImpl.mk fun
    | .inl q => (query (spec := unifSpec + (W₁ + W₂)) (.inr (.inl q)) :
        OracleComp (unifSpec + (W₁ + W₂)) (W₁.Range q))
    | .inr q =>
        if (BitCodec.encode q).length ≤ n then
          (query (spec := unifSpec + (W₁ + W₂)) (.inr (.inr q)) :
            OracleComp (unifSpec + (W₁ + W₂)) (W₂.Range q))
        else pure (dflt q)

section Wires

variable (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]

/-- Wire of `kindRed`: source `bhTargetGameSpec`, target
`unifSpec + (MPrimG ℓ Pt + keyIndSpec S)`, no input, Boolean output. -/
def kindWire :
    TransducerWireSpec (BhG S ℓ) (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)) Unit Unit Bool Bool where
  cIn := nativeWire ()
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := bhGame S ℓ
  bridge := unifBridge (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)

/-- `kindWire` with `KeyInd` queries of more than `n` encoded bits answered `noneResp` instead of
being forwarded (`fitBridgeR`), so the composed `KeyInd` adversary's queries fit in `n` bits. -/
def kindWireN (n : ℕ) :
    TransducerWireSpec (BhG S ℓ) (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)) Unit Unit Bool Bool :=
  { kindWire S ℓ Pt with
    bridge := fitBridgeR (MPrimG ℓ Pt) (SignalPqxdh.keyIndSpec S) n
      (fun _ => SignalPqxdh.KeyIndResponse.noneResp) }

/-- Stage-1 challenge output of `prefixRed k`: the session context `(idA, (idB, spkCoins))`. -/
abbrev PrefixCtx := IdentityKey × IdentityKey × BitVec 256

/-- Wire of `prefixRed k`: source `bhTargetGameSpec`, target
`unifSpec + (MPrimG ℓ Pt + SM.spec …)` in both stages; stage 1 has no input and outputs the context,
stage 2 takes the challenge bit `flip` and outputs a bit. -/
def prefixWire :
    TwoStageWireSpec (BhG S ℓ) (MPrimG ℓ Pt + SessG ℓ) (MPrimG ℓ Pt + SessG ℓ)
      (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) Unit PrefixCtx Bool Unit Bool Bool where
  cIn₁ := nativeWire ()
  cCh := nativeWire (bhIdKeyOf [], bhIdKeyOf [], 0)
  cIn₂ := nativeWire false
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := bhGame S ℓ
  bridge₁ := unifBridge (MPrimG ℓ Pt + SessG ℓ)
  bridge₂ := unifBridge (MPrimG ℓ Pt + SessG ℓ)

end Wires

/-! ## 3. Simulation of the primitive oracles, caps -/

/-- The primitives of the composition: handshake primitives `P` and session primitives `sp`. -/
structure ModelPrimArgs (ℓ : ℕ) (Pt : Type) where
  P : SignalPqxdh.Primitives
  sp : SessPrimArgs ℓ Pt

section Sim

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
variable {ιW : Type}

/-- Answer handshake-primitive queries by `primImpl P` and session-primitive queries by
`sp.impl`; forward coins and `W` queries unchanged. -/
def ModelPrimArgs.sim (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW) :
    QueryImpl (unifSpec + (MPrimG ℓ Pt + W)) (OracleComp (unifSpec + W)) where
  toFun
  | .inl u => (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (unifSpec u))
  | .inr (.inl (.inl p)) => liftM (primImpl MP.P p)
  | .inr (.inl (.inr p)) => liftM (MP.sp.impl p)
  | .inr (.inr t) => (query (spec := unifSpec + W) (.inr t) : OracleComp (unifSpec + W) (W t))

variable (ℓ Pt) in
/-- Query classes of a composition run: class `0` = `W` queries, class `1` = primitive queries.
Coins are never capped. -/
def modelCls (ιW : Type) : Fin 2 → ℕ ⊕ ((PrimQuery ⊕ SessPrimQuery ℓ Pt) ⊕ ιW) → Bool
  | j, .inr (.inr _) => j == 0
  | j, .inr (.inl _) => j == 1
  | _, .inl _ => false

variable (ℓ Pt) in
/-- Answers given by `capQ` to over-cap queries (`dW` for `W` queries). -/
def modelDflt (W : OracleSpec ιW) (dW : (t : ιW) → W t) :
    (i : ℕ ⊕ ((PrimQuery ⊕ SessPrimQuery ℓ Pt) ⊕ ιW)) → (unifSpec + (MPrimG ℓ Pt + W)) i
  | .inl _ => (0 : Fin _)
  | .inr (.inl (.inl p)) => primDflt p
  | .inr (.inl (.inr q)) => (default : sessPrimSpec ℓ Pt q)
  | .inr (.inr t) => dW t

/-- Run `X` with its `W` queries capped at `qW` and its primitive queries at `c`, then answer the
primitive queries with `MP`. -/
def ModelPrimArgs.run {α : Type} (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW)
    (dW : (t : ιW) → W t) (qW c : ℕ) (X : OracleComp (unifSpec + (MPrimG ℓ Pt + W)) α) :
    OracleComp (unifSpec + W) α :=
  simulateQ (MP.sim W) (capQ (modelCls ℓ Pt ιW) ![qW, c] (modelDflt ℓ Pt W dW) X)

end Sim

/-! ## 4. Transducer bundles and the composed adversaries -/

/-- Word-RAM transducers of the composition reductions (`CompositionCostedReductions`). -/
structure ModelRAMReds where
  kindRed : OracleRAMTransducer
  prefixRed : ℕ → TwoStageRAMTransducer

/-- Families of `ModelRAMReds`, indexed as `CompositionCostedReductionFamily` by the handshake
budget `b` and the static loop bounds `qStart`, `qDR`, `qInst`. -/
abbrev ModelRAMFamily := (b : SignalPqxdh.QueryBudget) → (qStart qDR qInst : ℕ) → ModelRAMReds

section Adv

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

/-- The `KeyInd` adversary `kindRed ∘ B` at wire `wire` (`kindWire` or `kindWireN`): `KeyInd`
queries capped at `2 · qTot`, primitive queries at `c`. -/
def kindAdv (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ)
    (wire : TransducerWireSpec (BhG S ℓ) (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)
      (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)) Unit Unit Bool Bool)
    (R : OracleRAMTransducer) (B : OracleComp (unifSpec + BhG S ℓ) Bool) :
    SignalPqxdh.KeyIndAdversary S :=
  ⟨MP.run (SignalPqxdh.keyIndSpec S) (fun _ => SignalPqxdh.KeyIndResponse.noneResp) (2 * qTot) c
    (R.eval w RAMMacros.none wire (fun _ => B) () qTot)⟩

/-- Stage 1 of `prefixRed`: no `SM` queries (cap `0`), primitive queries capped at `c`. -/
def prefixStage1 (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ) (R : TwoStageRAMTransducer)
    (B : OracleComp (unifSpec + BhG S ℓ) Bool) :
    OracleComp (unifSpec + SessG ℓ) (PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r) :=
  MP.run (SessG ℓ) bhModelSmDefault 0 c
    (R.eval1 w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B) () qTot)

/-- Stage 2 of `prefixRed` at suspension `mid` and challenge bit `flip`: `SM` queries capped at
`qTot`, primitive queries at `c`. -/
def prefixStage2 (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ) (R : TwoStageRAMTransducer)
    (mid : RAMTransducerMid (BhG S ℓ) Bool R.r) (flip : Bool) :
    SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes :=
  MP.run (SessG ℓ) bhModelSmDefault qTot c
    (R.eval2 w RAMMacros.none (prefixWire S ℓ Pt) mid flip qTot)

end Adv

/-! ## 5. Resource bounds -/

/-- Split-aware uniform word-RAM time of every composition transducer at `(b, qStart, qs)`. -/
def modelRAMTime (S : SignalPqxdh.Setup) (ℓ qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (n : ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  ramTime (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) (b.q_total + qStart + qDR) n

/-- Per-kind word-RAM time of every composition transducer at `(b, qStart, qs)`. -/
def modelRAMTimeByKind (S : SignalPqxdh.Setup) (ℓ qep : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (n : ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  ramTime (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) (b.q_total + qStart + qDR) n

/-- Resource bounds of `R` at `(b, qStart, qs)` (the `(qF, c)` of
`CompositionCostedReductionsBounded`): `kindRed` at fuel `qTot`; `prefixRed k` (`k < qStart`) at
fuel `qTot` per stage; uniform time `modelRAMTime` (1x total over both stages,
`RAMTwoStageTotalTime`), per-kind time `modelRAMTimeByKind` over `bhKindCounts`. -/
def ModelRAMRedsOK (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (qep : ℕ) (w n : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (R : ModelRAMReds) : Prop :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let T := modelRAMTime S ℓ qep b qStart qs n
  let Tk := modelRAMTimeByKind S ℓ qep b qStart qs n
  let cnt := bhKindCounts b qStart qDR
  (RAMTransducerBounded (kindWire S ℓ Pt) R.kindRed RAMMacros.none qTot (ramBudget w n T) ∧
    RAMKindBudget R.kindRed w n 2 cnt Tk) ∧
  ∀ k < qStart,
    RAMTwoStageBounded (prefixWire S ℓ Pt) (R.prefixRed k) RAMMacros.none qTot qTot
        (ramBudget2 w n T T) ∧
      RAMTwoStageTotalTime (R.prefixRed k) qTot T ∧
      RAMKindBudget2 (R.prefixRed k) w n 2 cnt Tk

/-- Smallest permitted wire-bit bound `n` for the composition statement (`2 ^ 16`). -/
def modelWireMin : ℕ := 2 ^ 16

/-! ## 6. The statement -/

/-- Word-RAM multi-session model composition (Lemma 3, form 1): for a lawful point codec, all
primitives, word size `w` in the window, wire-bit bound `modelWireMin ≤ n ≤ ramWireMax` and a setup
within `SignalPqxdh.SetupFits32 S`, there is a family `D` of word-RAM transducer bundles, every
member resource-bounded (`ModelRAMRedsOK`, under the addressability side condition at twice the
larger time budget), such that, under the hypotheses of `ModelSecure`, for every
per-instance-bounded model adversary `A` whose game queries fit in `n` bits, the `KeyInd` adversary
`advK = kindRed ∘ A` is within `keyIndReductionBudget`, each stage-2 adversary makes at most `qs k`
queries, and `ComposedAdvantage` is at most twice the `KeyInd` advantage plus the sum over sessions
of the worst-`flip` single-session bias. -/
def ModelSecureRAM {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  ∀ (P : SignalPqxdh.Primitives)
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (lam : Pt)
    (w n : ℕ), RAMWordWindow w → modelWireMin ≤ n → n ≤ ramWireMax →
    SignalPqxdh.SetupFits32 S →
  let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
  let MP : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, lam⟩⟩
  ∃ D : ModelRAMFamily,
    (∀ (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
      RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n →
        ModelRAMRedsOK S ℓ Pt qep w n b qStart qs
          (D b qStart (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs))) ∧
    ∀ (_hP : SignalPqxdh.WellFormedPrimitivesδ P)
      (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
      (_hW : RAMWidthOK w
        (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n)
      (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
      (_hA : ModelAdversaryPerInstanceBounded A b qStart qs)
      (_hfit : AllGameQueriesFit n (modelAdvRun A)),
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
      let R := D b qStart qDR qInst
      let B_A := modelAdvRun A
      let advK : SignalPqxdh.KeyIndAdversary S :=
        kindAdv MP w qTot c (kindWire S ℓ Pt) R.kindRed B_A
      SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
      (∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B_A)),
        ∀ flip,
        SM.MakesAtMostQueries (prefixStage2 MP w qTot c (R.prefixRed k) o.2 flip) (qs k)) ∧
      ComposedAdvantage (modelIface (ℓ := ℓ) P ki C K qep decT encT) A ≤
        2 * KeyIndAdvantageForHandshake S P ki advK +
          ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
            𝒟[stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B_A) >>=
              fun o =>
                SM.gameR
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr C (LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K)
                      o.1.1 o.1.2.1)
                    ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr decT encT)
                  (prefixStage2 MP w qTot c (R.prefixRed k) o.2 flip)].boolBias

end CryptoVerification.E2E.RAM
