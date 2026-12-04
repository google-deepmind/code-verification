/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.BinaryHarnessNative
public import Computational.Proofs.LegacySpec.Session.StatementComposed
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs

/-!
# Core definitions of the composed CLI game: wire parsers, driver, `KeyInd` handler, cost budgets

**Not trusted (moved out of `Specifications/`, D-14b).** No headline theorem depends on
this module; it was moved verbatim during the `ReductionDsl` retirement and is kept for the
existing proofs that use it.

**Checked by Lean.** Legacy `ReductionDsl` definitions formerly in the closure
of `Computational/Theorems/Main.lean` (via `Computational/Specifications/Game/StatementPq.lean`,
`Computational/Proofs/LegacySpec/LibsignalCli/StatementPqElf.lean`, and
`Computational/Proofs/LegacySpec/Reductions/Pqxdh/StatementPqReds.lean`). See
`Computational/docs/DEVIATIONS.md`.

Non-ELF building blocks of the composed PQXDH + Double Ratchet security game played against the
libsignal CLI binary (`StatementPq.lean`). The `bh` / `BH` ("binary harness") prefix denotes the
game in which sessions carry wire-byte state (`BinState`) rather than abstract model state
(`GhostState Bytes`). The adversary interacts with four oracle families: uniform coins, the PQXDH
key-indistinguishability game `KeyInd`, the session-promotion control oracle `startDR sid`, and
per-instance ACD19 secure-messaging (SM) oracles; the driver mirrors the public `KeyInd`
transcript, guards promotion, and runs each promoted instance as an SM game.

This file also connects the composed game specifications (`bhGameSpec`, `bhTargetGameSpec`) to the
`ReductionDsl` operation tables and codecs of `AtomicOps.lean` and `TargetCodecs.lean`, and defines
the closed-form step-cost budgets `bhAdapterCostBudget` (for the wire-to-model adapter) and
`bhE2ECostBudget` (for the multi-session composition reductions in `StatementPqReds.lean`), along
with their online/offline per-kind counterparts `bhAdapterCostBudgetByKind` and
`bhE2ECostBudgetByKind`.
-/

@[expose] public section

set_option autoImplicit false
open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SignalSession (stdinCapBytes)


@[reducible] def e2eTargetGameCodec (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type := Empty) :
    ReductionDsl.GameCodec (ReductionDsl.atomicSig ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512)) :=
  ReductionDsl.e2eGameCodec S ℓ Pt bhCtlUnStart

@[reducible] def e2eBhAdapterIface (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type := Empty) :
    ReductionDsl.Iface (ReductionDsl.atomicSig ℓ Pt) (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) :=
  ReductionDsl.e2eAdapterIface S ℓ Pt BHDRCtlQuery.startDR

@[reducible] def e2eBhAdapterCodec (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type := Empty) :
    ReductionDsl.GameCodec (ReductionDsl.atomicSig ℓ Pt) (bhGameSpec S ℓ (BitVec 512)) :=
  ReductionDsl.e2eAdapterCodec S ℓ Pt bhCtlUnStart

/-- `ReductionDsl.CostedReduction` program type for the wire-to-model (`BinState` to
`GhostState Bytes`) game adapter. -/
abbrev CliToModelAdapterProg (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :=
  ReductionDsl.CostedReduction (ReductionDsl.atomicAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ Pt)
    (bhGameSpec S ℓ (BitVec 512)) (e2eBhAdapterCodec S ℓ Pt) .unit .unit .bool .bool

/-- Kind-preservation predicate on a wire-to-model adapter `L`: if the source adversary makes at
most `qKind i` queries of kind `i` under `bhQueryKind` for every `i`, so does `L.eval A ()`. -/
def CliAdapterForwardsKinds {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (L : CliToModelAdapterProg S ℓ decT encT) (qKind : Fin 2 → ℕ) : Prop :=
  ∀ (A : Unit → OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) Bool),
    (∀ a i, (A a).IsQueryBoundP
      (fun t => SignalPqxdh.isGameQueryOfKind bhQueryKind i t = true) (qKind i)) →
    ∀ i, (L.eval A ()).IsQueryBoundP
      (fun t => SignalPqxdh.isGameQueryOfKind bhQueryKind i t = true) (qKind i)

/-- Total and per-kind step-cost, query-count, size-honesty, and kind-preservation bounds on a
wire-to-model adapter `L`, combining `GRedBounded` at `bhAdapterCostBudget`, `GRedCostByKind` at
`bhAdapterCostBudgetByKind`, and `CliAdapterForwardsKinds` under `bhKindCounts b qStart qDR`. -/
def CliAdapterCostBounded {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ)
    (L : CliToModelAdapterProg S ℓ decT encT) : Prop :=
  let qTot := b.q_total + qStart + qDR
  let qKind := bhKindCounts b qStart qDR
  GRedBounded L (fun _ => 1) (fun _ => 0) qTot qTot (bhAdapterCostBudget S b qStart qDR ℓ) ∧
  GRedCostByKind L (fun _ => 1) (fun _ => 0) bhQueryKind qKind (List.ofFn qKind).sum
    (bhAdapterCostBudgetByKind S b qStart qDR ℓ) ∧
  CliAdapterForwardsKinds L qKind

/-- Per-kind step-cost budget for the model-state composition reductions under `bhQueryKind`:
clamps session and key table scans at the online count `M_on = min b.q_on b.q_total`
(`Q_on = M_on + qStart + qDR`), adds logarithmic random-oracle table lookup/insert cost across at
most `M_ro + 2 * Q_on + 1` entries (`M_ro = min b.q_ro b.q_total`), and retains the post-game
`allTestedSessionsFresh` pass. The table term can pay for a balanced lookup-tree walk of
`O(bits K)` steps per offline query, `K = M_ro + 2 * Q_on + 1`; the current E2E proofs forward
each `.roQuery` to the target game in `O(bits M_on)` steps, which `roStep_mul_le_roTableTerm`
(`Proofs/E2E/Dsl/PrefixRedHaltedByKind.lean`) bounds by the table term.
Deduplicated alias of `bhE2ECostBudgetByKindN` (`BinaryHarnessNative.lean`, where
`ReductionDsl.bits x` is definitionally `Nat.log 2 x + 1`). -/
abbrev bhE2ECostBudgetByKind (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) : ℕ :=
  bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ

/-- Step-cost, program-size, query-count, size-honesty, I/O-cap soundness, honest-time, and
run-local block-width bound on a `ReductionDsl.TwoStageCostedReduction`: whenever every adversary
game query and every target oracle answer on a run fits width `B`, every run value
(`TwoStageCostedReduction.RunFits`: `init` outputs, stage-1 checkpoint, `Mid` state, `resume` and
`handlePost` results, and stage-2 output) fits `widthB = 2 * (costBudget + q + 1) * (B + 1)`, and
for every `B`,
`totalCost q + ioTotal q widthB ≤ timeBudget costBudget widthB`. -/
def GRed2Bounded {S : ReductionDsl.Sig}
    {O : ReductionDsl.Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : ReductionDsl.Iface S T} {G : OracleSpec κ}
    {C : ReductionDsl.GameCodec S G} {rIn aIn aOut ch rIn2 out : ReductionDsl.Ty S}
    (R : ReductionDsl.TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ)
    (q qOut costBudget : ℕ) (dflt : aOut.denote) : Prop :=
  R.totalCost q ≤ costBudget ∧
  R.size ≤ ReductionDsl.reductionSizeBudget + 2 ^ 12 * ReductionDsl.bits costBudget ∧
  R.init.queries wTag wSamp + R.handlePre.queries wTag wSamp + R.chDone.queries wTag wSamp = 0 ∧
  R.totalQueries wTag wSamp q ≤ qOut ∧
  CostedOpsSizeHonest O ∧
  CostedSampSizeHonest I.smp ∧
  _root_.ReductionDsl.SigIoCapSound S ∧
  _root_.ReductionDsl.OpsNoTbl O ∧
  (∀ (B : ℕ),
    let widthB := 2 * (costBudget + q + 1) * (B + 1)
    R.totalCost q + R.ioTotal q widthB ≤ _root_.ReductionDsl.timeBudget costBudget widthB) ∧
  ∀ (B : ℕ),
    (∀ v : aOut.denote, CostedFits B aOut v) →
    ∀ (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
      (∀ a, ReductionDsl.AllGameQueriesFit B C (A a)) →
      ∀ (x : rIn.denote), CostedFits B rIn x →
      R.RunFits B (2 * (costBudget + q + 1) * (B + 1)) q dflt A x

end CryptoVerification.E2E
