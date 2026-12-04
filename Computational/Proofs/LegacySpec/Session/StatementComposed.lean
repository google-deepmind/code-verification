/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.StatementIdsModel
public import Computational.Proofs.LegacySpec.Session.StatementSpkModel
public import Computational.Specifications.Session.ComposedNative
public import LibsignalBinary.Specifications.LibsignalSpqrV1.KemFailFind
public import Computational.Specifications.Pqxdh.Game
public import Computational.Specifications.Session.ACD19.SM.Theorem8And12Statements
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs

/-!
# Session-level bound terms, adversary wrapper and reduction bundles shared by the statements

**Not trusted (moved out of `Specifications/`, D-14b).** No headline theorem depends on
this module; it was moved verbatim during the `ReductionDsl` retirement and is kept for the
existing proofs that use it.

**Checked by Lean.** The DSL-free session-statement components moved to
`Computational/Specifications/Session/ComposedNative.lean`. See `Computational/docs/TRUSTED_BASE.md`.

Assembles the single-session security bound (`uniformStartMixtureBound`) for the Double Ratchet with
SPQR V1 (`paramsV1`) from the bucket-partitioned ACD19 (Alwen, Coretti, Dodis, EUROCRYPT 2019)
Fig. 8 authenticity and switch-back privacy bounds (`fig8MixShortAuthV1`, `fig8MixShortPrivV1`,
`fsAeadMixtureBound`, `fsAeadAuthMixtureCompBound`; formally incomparable with the earlier per-cell
bound, see DEV-LS31 and DEV-C14), the session-to-Fig. 8 refinement slack (`refineConst`,
`hiddenSaltMixtureBound`, `fsAeadAuthSlotSumBound`; DEV-LS36), and the epoch-0 and uniform-start
root-KDF PRG switches (`eps0IdealUnit`). Also defines the early-corruption refusal wrapper
`RefuseB0.refuseCorrB0` (DEV-LS33, DEV-LS34), ML-KEM encapsulation totality (`Encaps1Total`), and
scalar-independent DH equality fibers (`DhKerUniform`).

Bounds are stated over a context mixture `oa : ProbComp α` via `prefixPrgAvg`, `prefixPrfAvg`,
`prefixWireAvg`, and `prefixAdvAvg`, and evaluated on first-order `ReductionDsl.CostedReduction`
bundles (`SessionCostedReductions`, `sessionCostedReductionsBounded`,
`SessionCostedReductionFamily`, `SessionCostedReductionFamilyBounded`; see
`Computational/docs/REDUCTION_DSL_TUTORIAL.md`).
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim
  CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1

/-! ## Costed reduction bundle and SPQR V1 session bound -/

/-- Bundle of first-order `ReductionDsl.CostedReduction` programs for a single Double Ratchet +
SPQR V1 session at send coins `BitVec 512`. Combines the SPK (`spk`), ACD19 Fig. 8 (`fig8`), and
FS-AEAD (`fs`) reduction bundles with the session-to-Fig. 8 simulators, root-KDF PRG
distinguishers, and `DeliverForge` authenticity reductions (`challSimDF`, shifted boundary cells
`B_cka`, `B_prng`, `B_fs`, and unshifted `(tL, par)` buckets `B_cka_u`, `B_prng_u`, `B_fs_u`).
ML-KEM encapsulation and decapsulation failures are excluded here and charged via
`MlKem.KemFailBad` on the universally quantified adversary, since an existentially quantified
reduction could hard-code a failing seed pair (DEV-KFF1). -/
structure SessionCostedReductions (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) where
  spk : SpkCostedReds Pt ℓ C K Dh encPt encT decT lam
  fig8 : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
  fs : FsCostedReds C protoSignalCodec ℓ encT (idsOf idA idB)
  /-- Outer session-to-Fig. 8 refinement simulator. -/
  simFig8 :
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (ReductionDsl.fig8SmIface ℓ Pt)
      (SM.spec (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes)
      (ReductionDsl.e2eSessionCodec ℓ Pt)
      .unit .unit .bool .bool
  /-- Outer session-to-`SM.specDF` simulator for the hidden-salt `DeliverForge` game. -/
  simDeliverForge :
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (ReductionDsl.fig8SmIfaceDF ℓ Pt)
      (SM.spec (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes)
      (ReductionDsl.e2eSessionCodec ℓ Pt)
      .unit .unit .bool .bool
  /-- Epoch-0 `rootKdfAsPrg` distinguisher. -/
  epoch0Red :
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (ReductionDsl.coinOnlyIface ℓ Pt)
      (SM.spec (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes)
      (ReductionDsl.e2eSessionCodec ℓ Pt)
      (.prod ReductionDsl.BV256 ReductionDsl.BV256) .unit .bool .bool
  /-- Uniform-start `rootKdfAsPrg` distinguisher. -/
  uniformStartRed :
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (ReductionDsl.coinOnlyIface ℓ Pt)
      (SM.spec (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes)
      (ReductionDsl.e2eSessionCodec ℓ Pt)
      (.prod ReductionDsl.BV256 ReductionDsl.BV256) .unit .bool .bool
  /-- Authenticity challenge simulator over the 6-oracle `SM.specDF` interface. -/
  challSimDF :
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (ReductionDsl.fig8SmIfaceDF ℓ Pt)
      (SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
      (ReductionDsl.fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool
  /-- `DeliverForge` CKA authenticity reduction at shifted boundary cell `(tL, t)`
  (`tL = some (t - 2)` for `2 ≤ t`, or `tL = some (t - 3)` for `3 ≤ t`). -/
  B_cka : (tL : Option ℕ) → (t : ℕ) →
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (ReductionDsl.ckaTargetIface ℓ Pt)
      (SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
      (ReductionDsl.fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool
  /-- `DeliverForge` PRF-PRNG authenticity reduction at shifted boundary cell `(tL, t)`. -/
  B_prng : (tL : Option ℕ) → (t : ℕ) →
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (ReductionDsl.prngTargetIface ℓ Pt)
      (SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
      (ReductionDsl.fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool
  /-- `DeliverForge` computational FS-AEAD authenticity reduction at `(stage, la, j, tL, t)` for
  shifted boundary cells (`tL = some (t - 2)` or `tL = some (t - 3)`): `stage = false` is the
  chain-PRG and salt-PRF hop; `stage = true` is the wire OT-CCA hop. -/
  B_fs : (stage : Bool) → (la : Bool) → (j : ℕ) → (tL : Option ℕ) → (t : ℕ) →
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      (SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
      (ReductionDsl.fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool
  /-- Unshifted `DeliverForge` CKA authenticity reduction for `(tL, par)` bucket. -/
  B_cka_u : (tL : Option ℕ) → (par : Bool) →
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (ReductionDsl.ckaTargetIface ℓ Pt)
      (SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
      (ReductionDsl.fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool
  /-- Unshifted `DeliverForge` PRF-PRNG authenticity reduction at `(tL, par, t)`. -/
  B_prng_u : (tL : Option ℕ) → (par : Bool) → (t : ℕ) →
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (ReductionDsl.prngTargetIface ℓ Pt)
      (SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
      (ReductionDsl.fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool
  /-- Unshifted `DeliverForge` computational FS-AEAD authenticity reduction at
  `(stage, la, j, tL, par, t)`: `stage = false` is the chain-PRG and salt-PRF hop;
  `stage = true` is the wire OT-CCA hop. -/
  B_fs_u : (stage : Bool) → (la : Bool) → (j : ℕ) → (tL : Option ℕ) → (par : Bool) → (t : ℕ) →
    ReductionDsl.CostedReduction
      (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      (SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (LibsignalSim.Fig8C Pt))
      (ReductionDsl.fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool

/-- Step-cost, program-size, and oracle-query bounds for all reductions in `R` at query budget `q`,
epoch bound `qep`, FS-AEAD query bound `min (2 * q) (q + 2)`, and cost budget
`ratchetCostBudget q (qep + 1)`. Also imposes semantic query bounds `min (2 + 2 * q) (q + 3)` on
`R.B_prng` / `R.B_prng_u` and `min (2 * q) (q + 2)` on `R.B_fs` / `R.B_fs_u`. -/
def sessionCostedReductionsBounded {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam) : Prop :=
  let B := ratchetCostBudget q (qep + 1)
  spkCostedBounds q qep R.spk ∧
  fig8CostedBounds q (qep + 1) R.fig8 ∧
  fsCostedBounds (min (2 * q) (q + 2)) (qep + 1) R.fs ∧
  GRedBounded R.simFig8 (fun _ => 1) (fun _ => 0) q q B ∧
  GRedBounded R.simDeliverForge (fun _ => 1) (fun _ => 0) q q B ∧
  GRedBounded R.epoch0Red Empty.elim (fun _ => 0) q 0 B ∧
  GRedBounded R.uniformStartRed Empty.elim (fun _ => 0) q 0 B ∧
  GRedBounded R.challSimDF (fun _ => 1) (fun _ => 0) q q B ∧
  (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    GRedBounded (R.B_cka (some (t - 2)) t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q) B ∧
    GRedBounded (R.B_prng (some (t - 2)) t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q) B ∧
    (∀ j < q, ∀ stage la : Bool,
      GRedBounded (R.B_fs stage la j (some (t - 2)) t) (fun _ => 1) (fun _ => 0) q (2 * q) B)) ∧
  (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    GRedBounded (R.B_cka (some (t - 3)) t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q) B ∧
    GRedBounded (R.B_prng (some (t - 3)) t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q) B ∧
    (∀ j < q, ∀ stage la : Bool,
      GRedBounded (R.B_fs stage la j (some (t - 3)) t) (fun _ => 1) (fun _ => 0) q (2 * q) B)) ∧
  (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    GRedBounded (R.B_cka_u tL par) (fun _ => 1) (fun _ => 0) q (2 + 2 * q) B ∧
    (∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      GRedBounded (R.B_prng_u tL par t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q) B ∧
      (∀ j < q, ∀ stage la : Bool,
        GRedBounded (R.B_fs_u stage la j tL par t) (fun _ => 1) (fun _ => 0) q (2 * q) B))) ∧
  (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    ∀ A : OracleComp
        (unifSpec +
          SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
            (LibsignalSim.Fig8C Pt))
        Bool,
      A.IsQueryBoundP (· matches .inr _) q →
        PRFPRNG.MakesAtMostQueries ((R.B_prng (some (t - 2)) t).eval (fun _ => A) ())
          (min (2 + 2 * q) (q + 3)) ∧
        (∀ j < q, ∀ stage la : Bool,
          FSAEAD.MakesAtMostQueries ((R.B_fs stage la j (some (t - 2)) t).eval (fun _ => A) ())
            (min (2 * q) (q + 2)))) ∧
  (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    ∀ A : OracleComp
        (unifSpec +
          SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
            (LibsignalSim.Fig8C Pt))
        Bool,
      A.IsQueryBoundP (· matches .inr _) q →
        PRFPRNG.MakesAtMostQueries ((R.B_prng (some (t - 3)) t).eval (fun _ => A) ())
          (min (2 + 2 * q) (q + 3)) ∧
        (∀ j < q, ∀ stage la : Bool,
          FSAEAD.MakesAtMostQueries ((R.B_fs stage la j (some (t - 3)) t).eval (fun _ => A) ())
            (min (2 * q) (q + 2)))) ∧
  (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ A : OracleComp
          (unifSpec +
            SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
              (LibsignalSim.Fig8C Pt))
          Bool,
        A.IsQueryBoundP (· matches .inr _) q →
          PRFPRNG.MakesAtMostQueries ((R.B_prng_u tL par t).eval (fun _ => A) ())
            (min (2 + 2 * q) (q + 3)) ∧
          (∀ j < q, ∀ stage la : Bool,
            FSAEAD.MakesAtMostQueries ((R.B_fs_u stage la j tL par t).eval (fun _ => A) ())
              (min (2 * q) (q + 2))))

/-- Per-session computational FS-AEAD deliver-forgery bound on `R` across the `fsSlotCount qR`
active slots (chain-PRG, twice salt-PRF, and wire OT-CCA). -/
noncomputable def fsAeadSlotSumBound {Pt : Type} [DecidableEq Pt]
    (C : Crypto) {codec : SignalMessageProtoCodec} {ℓ : ℕ} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} (qR : ℕ)
    (R : FsCostedReds C codec ℓ encT idOf) (A : FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ∑ k ∈ Finset.range (fsSlotCount qR),
    (chainPRGTermCosted C qR R A (FSAEAD.Thm5.slotToHybridHopIndex qR k) +
      2 * saltPRFTermCosted C qR R A (FSAEAD.Thm5.slotToHybridHopIndex qR k) +
      wireOtccaTermCosted C codec ℓ qR R A (FSAEAD.Thm5.slotToHybridHopIndex qR k))

/-- Computational multi-session FS-AEAD step bound at one session: chain-PRG and salt-PRF hops
on `A false la`, plus wire OT-CCA hops on `A true la`, evaluated via the two-stage direct-output
reductions `R.prgRedAuth` and `R.multiRedAuth` at query fuel `qR`. -/
noncomputable def fsAeadAuthSlotSumBound {Pt : Type} [DecidableEq Pt]
    (C : Crypto) {codec : SignalMessageProtoCodec} {ℓ : ℕ} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} (qR : ℕ)
    (R : FsCostedReds C codec ℓ encT idOf) (A : Bool → Bool → FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ∑ k ∈ Finset.range (fsSlotCount qR),
    let m := FSAEAD.Thm5.slotToHybridHopIndex qR k
    let la := FSAEAD.Thm5.isLookaheadHop m
    (chainPRGTermAuthCosted C qR R (A false la) m +
      2 * saltPRFTermAuthCosted C qR R (A false la) m +
      wireOtccaTermAuthCosted C codec ℓ qR R (A true la) m)

/-- Mixture-averaged chain-PRG advantage at hybrid hop `m` and query fuel `qR`. -/
noncomputable def fsChainPrgMixtureTerm {Pt : Type} [DecidableEq Pt] {α : Type} (C : Crypto)
    {codec : SignalMessageProtoCodec} {ℓ : ℕ} {encT : Pt → PublicKey} (oa : ProbComp α)
    {idOf : α → Party → IdentityKey} (qR : ℕ)
    (R : ∀ o, FsCostedReds C codec ℓ encT (idOf o))
    (A : α → FsAdv Pt ℓ) (m : ℕ) : ℝ≥0∞ :=
  (lChainPRG C.F (m / 2)).prgAdvantage
    (prefixPrgAvg oa fun o =>
      fun mt => evalTwoStage1 ((R o).prgRedZero m) qR false (fun _ => pubToADCosted (R o) (A o)) mt)

/-- Mixture-averaged salt-PRF and wire OT-CCA advantage terms at hybrid hop `m` and query fuel
`qR`. -/
noncomputable def fsSaltWireMixtureTerm {Pt : Type} [DecidableEq Pt] {α : Type} (C : Crypto)
    (codec : SignalMessageProtoCodec) (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α)
    {idOf : α → Party → IdentityKey} (qR : ℕ)
    (R : ∀ o, FsCostedReds C codec ℓ encT (idOf o))
    (A : α → FsAdv Pt ℓ) (m : ℕ) : ℝ≥0∞ :=
  let la := FSAEAD.Thm5.isLookaheadHop m
  2 * (lSaltPRF32 C.F).prfAdvantage
      (prefixPrfAvg oa fun o =>
        (R o).lSaltRed.eval
          (fun _ => ((R o).slotSaltRed m).eval
            (fun _ => multiSlotAdvCosted qR (R o) la (A o)) ()) ()) +
    (lWire C codec ℓ).wireOtccaAdvantage
      (prefixWireAvg oa fun o =>
        (R o).lWireRed.eval
          (fun _ => ((R o).slotWireRed m).eval
            (fun _ => multiSlotAdvCosted qR (R o) la (A o)) ()) ())

/-- Mixture-averaged FS-AEAD short bound across `fsSlotCount q` active slots plus the hoisted
MAC-forgery term `4 * qd * macForgeryProb C.F`. -/
noncomputable def fsAeadMixtureBound {Pt : Type} [DecidableEq Pt] {α : Type} (C : Crypto)
    (codec : SignalMessageProtoCodec) (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α)
    {idOf : α → Party → IdentityKey} (q qd : ℕ)
    (R : ∀ o, FsCostedReds C codec ℓ encT (idOf o))
    (A : α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ∑ j ∈ Finset.range (fsSlotCount q),
      (fsChainPrgMixtureTerm C oa q R A (FSAEAD.Thm5.slotToHybridHopIndex q j) +
        fsSaltWireMixtureTerm C codec ℓ oa q R A (FSAEAD.Thm5.slotToHybridHopIndex q j)) +
    4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

/-- Mixture-averaged direct-output chain-PRG and salt-PRF (`A false la`) and wire OT-CCA
(`A true la`) bound at one session of a multi-session authenticity telescope at query fuel `qR`
(zero MAC term; `4 * macForgeryTerm` is charged once per last-leak `tL` bucket outside the
`(t, j)` sum). -/
noncomputable def fsAeadAuthMixtureCompBound {Pt : Type} [DecidableEq Pt] {α : Type} (C : Crypto)
    (codec : SignalMessageProtoCodec) (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α)
    {idOf : α → Party → IdentityKey} (qR : ℕ)
    (R : ∀ o, FsCostedReds C codec ℓ encT (idOf o))
    (A : Bool → Bool → α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ∑ j ∈ Finset.range (fsSlotCount qR),
    let m := FSAEAD.Thm5.slotToHybridHopIndex qR j
    let la := FSAEAD.Thm5.isLookaheadHop m
    ((lChainPRG C.F (m / 2)).prgAdvantage
        (prefixPrgAvg oa fun o =>
          fun mt =>
            evalTwoStage1 ((R o).prgRedAuth m) qR false
              (fun _ => pubToADCosted (R o) (A false la o)) mt) +
      2 * (lSaltPRF32 C.F).prfAdvantage
        (prefixPrfAvg oa fun o =>
          (R o).lSaltRed.eval
            (fun _ => ((R o).slotSaltRed m).eval
              (fun _ => multiSlotAdvAuthCosted qR (R o) la (A false la o)) ()) ()) +
      (lWire C codec ℓ).wireOtccaAdvantage
        (prefixWireAvg oa fun o =>
          (R o).lWireRed.eval
            (fun _ => ((R o).slotWireRed m).eval
              (fun _ => multiSlotAdvAuthCosted qR (R o) la (A true la o)) ()) ()))

/-- Mixture upper bound on the hidden-salt refinement probe game when SPQR lacks salt binding
(DEV-LS36). Integrates the `DeliverForge` CKA, PRF-PRNG, computational FS-AEAD
(`fsAeadAuthSlotSumBound` at `qR := min (2 * q) (q + 2)`), and hoisted MAC-forgery bounds over
`o ← oa` across shifted boundary cells (`tL = some (t - 2)` and `tL = some (t - 3)`) and
unshifted `(tL, par)` parity buckets (`B_cka_u`, `B_prng_u`, `B_fs_u`), charging
`4 * macForgeryTerm Z q` once per boundary cell and once per `(tL, par)` bucket
(`O(qep · q · macForgeryProb)` total), plus `spuriousStepTerm` (for forward-evicted honest wires
probed after sender corruption) and `(qep + 1) * (qep + 2) * δ`. Excludes ML-KEM failure
probabilities, which are charged at top level via the real-game bad event `MlKem.KemFailBad` on
the universally quantified adversary (DEV-KFF1). -/
noncomputable def hiddenSaltMixtureBound {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} (Z : Crypto) (K : LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  let qR := min (2 * q) (q + 2)
  let dfAdv : α →
      OracleComp
        (unifSpec +
          SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
            (LibsignalSim.Fig8C Pt))
        Bool :=
    fun o => (R o).simDeliverForge.eval (fun _ => A o) ()
  let challAdvDF : α →
      OracleComp
        (unifSpec +
          SM.specDF (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
            (LibsignalSim.Fig8C Pt))
        Bool :=
    fun o => (R o).challSimDF.eval (fun _ => dfAdv o) ()
  (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    let tL : Option ℕ := some (t - 2)
    ((∫⁻ o, CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) ∂𝒟[oa]) +
      (∫⁻ o, PRFPRNG.advantage (rootPRNG Z.F encPt)
        (((R o).B_prng tL t).eval (fun _ => challAdvDF o) ()) ∂𝒟[oa]) +
      (∑ j ∈ Finset.range q,
        ∫⁻ o, fsAeadAuthSlotSumBound Z qR (R o).fs
          (fun stage la => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ()) ∂𝒟[oa]) +
      4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 3)
      ((∫⁻ o, CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) ∂𝒟[oa]) +
        (∫⁻ o, PRFPRNG.advantage (rootPRNG Z.F encPt)
          (((R o).B_prng tL t).eval (fun _ => challAdvDF o) ()) ∂𝒟[oa]) +
        (∑ j ∈ Finset.range q,
          ∫⁻ o, fsAeadAuthSlotSumBound Z qR (R o).fs
            (fun stage la => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ()) ∂𝒟[oa]) +
        4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      ((∫⁻ o, CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (((R o).B_cka_u tL par).eval (fun _ => challAdvDF o) ()) ∂𝒟[oa]) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          ((∫⁻ o, PRFPRNG.advantage (rootPRNG Z.F encPt)
              (((R o).B_prng_u tL par t).eval (fun _ => challAdvDF o) ()) ∂𝒟[oa]) +
            (∑ j ∈ Finset.range q,
              ∫⁻ o, fsAeadAuthSlotSumBound Z qR (R o).fs
                (fun stage la => ((R o).B_fs_u stage la j tL par t).eval (fun _ => challAdvDF o) ())
                ∂𝒟[oa]))) +
        4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    spuriousStepTerm Z.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

/-- Mixture-averaged bucket-partitioned ACD19 Fig. 8 authenticity bound for `(R o).simFig8` on
SPQR V1, with computational FS-AEAD terms expanded via `fsAeadAuthMixtureCompBound` at
`qR := min (2 * q) (q + 2)` and `8 * macForgeryTerm Z q` charged once per last-leak `tL` bucket
(`4 * macForgeryTerm Z q` each for honest-header and forged-header modes; DEV-LS31, DEV-C14). -/
noncomputable def fig8MixShortAuthV1 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} (Z : Crypto) (K : LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (oa : ProbComp α)
    (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv : α → Fig8Adv Pt ℓ :=
    fun o => (R o).simFig8.eval (fun _ => A o) ()
  let challAdv : α → Fig8Adv Pt ℓ :=
    fun o => (R o).fig8.challSim.eval (fun _ => simAdv o) ()
  2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    (CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o => ((R o).fig8.redCKAAuth tL).eval (fun _ => challAdv o) ())
      + (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGAuth tL t).eval (fun _ => challAdv o) ())
            + ∑ j ∈ Finset.range (q + 1),
                fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
                  (fun stage la o =>
                    ((R o).fig8.redFSAuth stage la j tL t).eval (fun _ => challAdv o) ())))
      + 8 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)

/-- Mixture-averaged switch-back ACD19 Fig. 8 privacy bound for `(R o).simFig8` on SPQR
V1, summing `redCKAPriv`, `redCKAPrivU`, and `redPRNGPriv` over `tL` and charging the `tL`-free
`fsAeadMixtureBound` terms (`redFSPriv` and `2 * redFSPrivCoin`, at `qR := min (2 * q) (q + 2)`)
once per challenge epoch `i`. -/
noncomputable def fig8MixShortPrivV1 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} (Z : Crypto) (K : LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (oa : ProbComp α)
    (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv : α → Fig8Adv Pt ℓ :=
    fun o => (R o).simFig8.eval (fun _ => A o) ()
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    let privAdv : α → Fig8Adv Pt ℓ :=
      fun o => ((R o).fig8.privRedB i).eval (fun _ => simAdv o) ()
    ((∑ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        (2 * CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => ((R o).fig8.redCKAPriv tL i).eval (fun _ => privAdv o) ())
          + 2 * CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => ((R o).fig8.redCKAPrivU tL i).eval (fun _ => privAdv o) ())
          + 2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
            (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGPriv tL i).eval (fun _ => privAdv o) ())))
      + fsAeadMixtureBound Z protoSignalCodec ℓ oa qR q (fun o => (R o).fs)
          (fun o => ((R o).fig8.redFSPriv i).eval (fun _ => privAdv o) ())
      + 2 * fsAeadMixtureBound Z protoSignalCodec ℓ oa qR q (fun o => (R o).fs)
          (fun o => ((R o).fig8.redFSPrivCoin i).eval (fun _ => privAdv o) ()))

/-- Upper bound on the mixture-averaged `sessionSchemeU` game bias with SPQR V1 on
`RefuseB0.refuseCorrB0`-wrapped adversaries: sums the ACD19 Fig. 8 authenticity and privacy
bounds, `refineConst`, the epoch-0 and uniform-start `rootKdfAsPrg` advantages, and
`2 * hiddenSaltMixtureBound`. -/
noncomputable def uniformStartMixtureBound {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} (Z : Crypto) (K : LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  2 * fig8MixShortAuthV1 Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
        (fun o => RefuseB0.refuseCorrB0 (A o))
    + fig8MixShortPrivV1 Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
        (fun o => RefuseB0.refuseCorrB0 (A o))
    + 2 * refineConst Z Dh encPt q qep δ
    + 2 * ((rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
          (prefixPrgAvg oa fun o => fun rc =>
            (R o).epoch0Red.eval (fun _ => RefuseB0.refuseCorrB0 (A o)) rc)
        + q * eps0IdealUnit Z.F)
    + 2 * hiddenSaltMixtureBound Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R
        (fun o => RefuseB0.refuseCorrB0 (A o))
    + 2 * (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
        (prefixPrgAvg oa fun o => fun rc =>
          (R o).uniformStartRed.eval (fun _ => RefuseB0.refuseCorrB0 (A o)) rc)

/-! ## Parameterized reduction families and DH kernel hypothesis -/

/-- Family of `SessionCostedReductions` bundles indexed by cryptographic primitives, identity
keys, group encoding, and query budgets `(qep, q)`. -/
abbrev SessionCostedReductionFamily (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ : ℕ) :
    Type :=
  (C : Crypto) → (K : LibsignalSpqrV1.MlKem) → (idA idB : IdentityKey) →
  (Dh : DHFun (BitVec 256) Pt) → (encPt : Pt → Bytes) →
  (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
  (lam : Pt) → (qep q : ℕ) →
  SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam

/-- Uniform resource boundedness (`sessionCostedReductionsBounded`) across all parameter
instantiations of `D`. -/
def SessionCostedReductionFamilyBounded {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ) : Prop :=
  ∀ (C : Crypto) (K : LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ),
    sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q
      (D C K idA idB Dh encPt encT decT lam qep q)

end CryptoVerification.E2E
