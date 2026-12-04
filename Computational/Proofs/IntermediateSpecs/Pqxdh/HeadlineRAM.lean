/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative
public import Computational.Specifications.Pqxdh.Security.NativeCodecs
public import Computational.Specifications.Pqxdh.Security.BoundsNative
public import Computational.Specifications.Assumptions.KemCorrect
public import Computational.Specifications.Assumptions.KeyInd1KeyRo

/-!
# Word-RAM ("form 1") one-key PQXDH security

**Checked by Lean.** Retained intermediate Form-1 word-RAM specification (superseded as a promoted
headline by `Computational/Specifications/Pqxdh/Security/HeadlineAbstract.lean`). Its import closure
contains nothing from `Reductions/ReductionDsl/` (checked by `scripts/check_dsl_free_closure.py`).

Scope: classical `-D DH` regime only (`Pqxdh/Bound.lean`), with no `KemIndCca` or post-quantum /
HNDL (`-D KEM`) confidentiality claim (the KEM enters only via `KemDeltaCorrect` and `KemShCr`);
`PqxdhKeyIndRAMδ` bounds the one-key random-oracle HKDF game `KeyInd1KeyRoAdvantage`
(`Assumptions/KeyInd1KeyRo.lean`), and `PqxdhAuth1KeyRAMδ` bounds one-key `Auth1KeyAdvantage`
(`Security/Auth/Game.lean`, with random-oracle `evalRootKdfOrRo`).

The statements have the shape:

> for every query budget `b`, word size `w`, and wire-bit bound `n`, there are word-RAM transducers
> `R_X` (one per assumption `X`) whose running time is at most a fixed linear word-RAM budget, such
> that for every `b`-bounded game adversary `A` whose game queries fit in `n` bits, the advantage of
> `A` is at most `pqxdhKeyIndAdvantageBoundActiveδ` / `pqxdhAuthAdvantageBoundδ` applied to the
> advantages `ε_X(R_X ∘ A)` of the assumption adversaries obtained by running `R_X` with black-box
> access to `A`.

The transducers are records of plain word-RAM programs (`OracleRAMTransducer`,
`TwoStageRAMTransducer`, `MainSecurity/OracleWordRAM.lean`). They are chosen before the primitives
`P` and the adversary `A`, so they are uniform in both. `R_X ∘ A` is `R_X.eval`: `R_X` sees `A`
only through `A`'s encoded game queries (`nativeGameCodec`) and the answers `R_X` writes back. It
talks to its own challenger only through the native assumption oracles (`unifAssocBridge` /
`unifBridge` are identity routings). The macro table is empty (`RAMMacros.none`): every
operation, including sampling, is paid for in plain RAM steps.

Budgets, with `T = ramTime (stepCostBudgetRAM S b) b.q_total n` and
`T_K = ramTime (stepCostBudgetSplitRAM S b q_off) b.q_total n`:
* uniform: `RAMTransducerBounded … (ramBudget w n T)` (two-stage: `ramBudget2 w n T T` plus
  the 1x total cap `RAMTwoStageTotalTime R q_total T` over both stages), i.e.
  `tInit + q_total · tStep + tFin ≤ T`, clean halting within space `T + n + 2`, and description
  size at most `adviceBudget`;
* per kind: `RAMKindBudget … (keyIndKindCounts b) T_K` (online vs. random-oracle queries), so the
  time is linear in the number of random-oracle queries.

`ramTime c q n = 2 ^ 16 · c + 1024 · (q + 1)(n + 1) + 1024` (`RAMNative.lean`).

`RAMTransducerBounded` carries no query cap. Instead, each assumption adversary `R ∘ A` is wrapped
in the budget cap `capQ₀` (`MainSecurity/BitCodec.lean`) with the query classes and budgets of its
`.Bounded` predicate: the same caps as `KeyIndCostedReductionFamily.eval` /
`Auth1KeyCostedReductionFamily.eval`, per stage for the two-stage adversaries. `capQ₀` forwards a
query while every class containing it has budget left, and charges it to those classes. Otherwise
it answers `default` without issuing the query. So `R ∘ A` meets its `.Bounded` caps by
construction. That the cap never fires for a `b`-bounded `A` is part of the proof, not of the
statement.

Side conditions on the parameters: `RAMWordWindow w` (`64 ≤ w ≤ 192`),
`ramWireMin ≤ n ≤ ramWireMax` (`2 ^ 16 ≤ n ≤ 2 ^ 20`; for `Auth`, `authWireMin ≤ n`, i.e.
`2 ^ 19 ≤ n`), `SetupFits32 S` (every replication bound of `S` is at most `2 ^ 32`), and
addressability `RAMWidthOK`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

/-- Setup size bound for the word-RAM ("form 1") statements: every replication bound of `S` is at
most `2 ^ 32`, so every `Fin` index of the game (principal, bundle, pre-key, and session slots) fits
in a 32-bit counter and one word of every width in `RAMWordWindow`. -/
def SetupFits32 (S : Setup) : Prop :=
  S.N_id ≤ 2 ^ 32 ∧ S.N_recv ≤ 2 ^ 32 ∧ S.N_opk ≤ 2 ^ 32 ∧ S.N_no_opk ≤ 2 ^ 32 ∧
    S.N_send_opk ≤ 2 ^ 32 ∧ S.N_send_no_opk ≤ 2 ^ 32

end SignalPqxdh

namespace SignalPqxdh.Security.RAM

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.NativeCodecs

/-! ## 1. Native wire specifications -/

/-- Smallest permitted wire-bit bound `n` (`2 ^ 16`): every challenger input of every assumption
below (at most the KEM-SH-CR input of `1568 + 3168` bytes, `9 · 4736 + 2` native bits) fits. -/
def ramWireMin : Nat := 2 ^ 16

/-- Smallest permitted wire-bit bound `n` for the `Auth` statement (`2 ^ 19`): every `Auth` answer
fits, including the `sendUnfreshResp` / `sendFreshResp` answers that carry a `PreKeyMsg` with two
`authMaxWireLen = 8192`-byte blobs (at most `503202` word-encoding bits at two nominal blocks per
blob). `ramWireMin ≤ authWireMin ≤ ramWireMax`. -/
def authWireMin : Nat := 2 ^ 19

/-- Native game codec for `KeyInd`: queries by `BitCodec (KeyIndQuery S)`, undecodable answers
default to `.noneResp`, kinds by `keyIndQueryKind`. -/
def keyIndGame (S : Setup) : GameWireCodec (keyIndSpec S) :=
  nativeGameCodec (G := keyIndSpec S) (fun _ => nativeWire KeyIndResponse.noneResp)
    (fun t => (keyIndQueryKind t).val)

/-- Native game codec for `Auth`: as `keyIndGame`, with `authQueryKind`. -/
def authGame (S : Setup) : GameWireCodec (authSpec S) :=
  nativeGameCodec (G := authSpec S) (fun _ => nativeWire AuthResponse.noneResp)
    (fun t => (authQueryKind t).val)

section Wires

variable {ι : Type} {G : OracleSpec ι}

/-- `GapSigEufCma` wire: input `pk`, output `(m*, σ*)`, oracles `primSpec + sigAndDdhSpec`. -/
def sigWire (g : GameWireCodec G) :
    TransducerWireSpec G (primSpec + sigAndDdhSpec) (PrimBaseSpec + sigAndDdhSpec)
      Bytes Unit Bool (Bytes × Bytes) where
  cIn := nativeWire []
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire ([], [])
  game := g
  bridge := unifAssocBridge primSpec sigAndDdhSpec

/-- `GapDhWithSign` wire: input `(U, V)`, output `Z`, oracles `primSpec + sigAndDdhSpec`. -/
def gdhWire (g : GameWireCodec G) :
    TransducerWireSpec G (primSpec + sigAndDdhSpec) (PrimBaseSpec + sigAndDdhSpec)
      (Bytes × Bytes) Unit Bool Bytes where
  cIn := nativeWire ([], [])
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire []
  game := g
  bridge := unifAssocBridge primSpec sigAndDdhSpec

/-- `KemShCr` wire: stage 1 input `(pk, sk)`, challenge output `pk'`; stage 2 input `(ss, ct)`,
output `ct'`; oracles `primSpec` in both stages. -/
def shcrWire (g : GameWireCodec G) :
    TwoStageWireSpec G primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes where
  cIn₁ := nativeWire ([], [])
  cCh := nativeWire []
  cIn₂ := nativeWire ([], [])
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire []
  game := g
  bridge₁ := unifBridge primSpec
  bridge₂ := unifBridge primSpec

/-- `PrfChainKey` wire: input `(mkSeed, ck1_1)` challenges, output a bit, oracles `primSpec`. -/
def ckWire (g : GameWireCodec G) :
    TransducerWireSpec G primSpec PrimBaseSpec (Bytes × Bytes) Unit Bool Bool where
  cIn := nativeWire ([], [])
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := g
  bridge := unifBridge primSpec

/-- `PrfMsgKeys` wire: no input, output a bit, oracles `primSpec + prfMsgKeysSpec`. -/
def mkWire (g : GameWireCodec G) :
    TransducerWireSpec G (primSpec + prfMsgKeysSpec) (PrimBaseSpec + prfMsgKeysSpec)
      Unit Unit Bool Bool where
  cIn := nativeWire ()
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := g
  bridge := unifAssocBridge primSpec prfMsgKeysSpec

/-- `PrfHmac` wire: no input, output a bit, oracles `primSpec + prfHmacSpec`. -/
def intWire (g : GameWireCodec G) :
    TransducerWireSpec G (primSpec + prfHmacSpec) (PrimBaseSpec + prfHmacSpec)
      Unit Unit Bool Bool where
  cIn := nativeWire ()
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := g
  bridge := unifAssocBridge primSpec prfHmacSpec

/-- `AeadIndCpa` wire: stage 1 no input, challenge output `(k, m₀, m₁)`; stage 2 input the
challenge ciphertext `c?`, output a bit; oracles `primSpec` in both stages. -/
def cpaWire (g : GameWireCodec G) :
    TwoStageWireSpec G primSpec primSpec PrimBaseSpec
      Unit (Bytes × Bytes × Bytes) (Option Bytes) Unit Bool Bool where
  cIn₁ := nativeWire ()
  cCh := nativeWire ([], [], [])
  cIn₂ := nativeWire none
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := g
  bridge₁ := unifBridge primSpec
  bridge₂ := unifBridge primSpec

end Wires

/-! ## 2. Assumption adversaries `R ∘ A` -/

section Adversaries

variable {ι : Type} {G : OracleSpec ι}

/-! Default answers used by the budget caps (`capQ₀`) once a query class is exhausted. -/

instance instInhabitedPrimSpecRange : ∀ q, Inhabited (primSpec.Range q) := fun q => by
  cases q <;> exact ⟨default⟩

instance instInhabitedSigOracleSpecRange : ∀ q, Inhabited (sigOracleSpec.Range q) :=
  fun _ => ⟨default⟩

instance instInhabitedGapDhOracleSpecRange : ∀ q, Inhabited (gapDhOracleSpec.Range q) :=
  fun _ => ⟨default⟩

instance instInhabitedPrfMsgKeysSpecRange : ∀ q, Inhabited (prfMsgKeysSpec.Range q) :=
  fun _ => ⟨default⟩

instance instInhabitedPrfHmacSpecRange : ∀ q, Inhabited (prfHmacSpec.Range q) :=
  fun _ => ⟨default⟩

/-- `GapSigEufCma` adversary `R ∘ A` at word size `w`, handling at most `q` game queries, with the
declared query caps `q_sig`, `q_ddh`, `q_prim`, enforced by `capQ₀`. -/
def sigAdvOf (w : Nat) (R : OracleRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_sig q_ddh q_prim : Nat) : GapSigEufCmaAdv where
  run pk := capQ₀ ![isSigChalQuery, isDdhChalQuery, isPrimQuery] ![q_sig, q_ddh, q_prim]
    (R.eval w RAMMacros.none (sigWire g) (fun _ => A) pk q)
  q_sig := q_sig
  q_ddh := q_ddh
  q_prim := q_prim

/-- `GapDhWithSign` adversary `R ∘ A`. -/
def gdhAdvOf (w : Nat) (R : OracleRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_ddh q_sig q_prim : Nat) : GapDhWithSignAdv where
  run U V := capQ₀ ![isDdhChalQuery, isSigChalQuery, isPrimQuery] ![q_ddh, q_sig, q_prim]
    (R.eval w RAMMacros.none (gdhWire g) (fun _ => A) (U, V) q)
  q_ddh := q_ddh
  q_sig := q_sig
  q_prim := q_prim

/-- `KemShCr` adversary `R ∘ A`. Its state is the transducer's suspension record (`R`'s RAM
snapshot plus `A`'s paused continuation). -/
def shcrAdvOf (w : Nat) (R : TwoStageRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_prim : Nat) : KemShCrAdv where
  State := RAMTransducerMid G Bool R.r
  choosePk pk sk := capQ₀ ![isPrimQuery₀] ![q_prim]
    (R.eval1 w RAMMacros.none (shcrWire g) (fun _ => A) (pk, sk) q)
  findCollision st ss ct := capQ₀ ![isPrimQuery₀] ![q_prim]
    (R.eval2 w RAMMacros.none (shcrWire g) st (ss, ct) q)
  q_prim := q_prim

/-- `PrfChainKey` adversary `R ∘ A`. -/
def ckAdvOf (w : Nat) (R : OracleRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_prim : Nat) : PrfCkAdv where
  dist mkSeed ck := capQ₀ ![isPrimQuery₀] ![q_prim]
    (R.eval w RAMMacros.none (ckWire g) (fun _ => A) (mkSeed, ck) q)
  q_prf := 1
  q_prim := q_prim

/-- `PrfMsgKeys` adversary `R ∘ A`. -/
def mkAdvOf (w : Nat) (R : OracleRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_prf q_prim : Nat) : PrfMsgKeysAdv where
  run := capQ₀ ![fun q => q.isRight, isPrimQuery] ![q_prf, q_prim]
    (R.eval w RAMMacros.none (mkWire g) (fun _ => A) () q)
  q_prf := q_prf
  q_prim := q_prim

/-- `PrfHmac` adversary `R ∘ A`. -/
def intAdvOf (w : Nat) (R : OracleRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_prf q_prim : Nat) : PrfHmacAdv where
  run := capQ₀ ![fun q => q.isRight, isPrimQuery] ![q_prf, q_prim]
    (R.eval w RAMMacros.none (intWire g) (fun _ => A) () q)
  q_prf := q_prf
  q_prim := q_prim

/-- `AeadIndCpa` adversary `R ∘ A`. -/
def cpaAdvOf (w : Nat) (R : TwoStageRAMTransducer) (g : GameWireCodec G)
    (A : OracleComp (unifSpec + G) Bool) (q q_prim : Nat) : AeadIndCpaAdv where
  State := RAMTransducerMid G Bool R.r
  choose := do
    let r ← capQ₀ ![isPrimQuery₀] ![q_prim]
      (R.eval1 w RAMMacros.none (cpaWire g) (fun _ => A) () q)
    pure (r.1.1, r.1.2.1, r.1.2.2, r.2)
  dist st c? := capQ₀ ![isPrimQuery₀] ![q_prim] (R.eval2 w RAMMacros.none (cpaWire g) st c? q)
  q_prim := q_prim

end Adversaries

/-! ## 3. Time budgets -/

/-- Uniform word-RAM time budget of every PQXDH transducer at budget `b` and wire bound `n`. -/
def pqxdhRAMTime (S : Setup) (b : QueryBudget) (n : Nat) : Nat :=
  ramTime (stepCostBudgetRAM S b) b.q_total n

/-- Per-kind word-RAM time budget, with `q_off` offline random-oracle queries. -/
def pqxdhRAMTimeSplit (S : Setup) (b : QueryBudget) (q_off n : Nat) : Nat :=
  ramTime (stepCostBudgetSplitRAM S b q_off) b.q_total n

/-- Resource bounds of a one-stage transducer at game codec `g`: uniform budget
`pqxdhRAMTime S b n`, and per-kind budget `pqxdhRAMTimeSplit S b q_off n` over the `K = 2`
statement-fixed query kinds with caps `counts`. -/
def RAMRedOK {ι ιW ιT : Type} {G : OracleSpec ι} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {In Out : Type} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (S : Setup) (b : QueryBudget) (w n q_off : Nat) (counts : Fin 2 → Nat)
    (wire : TransducerWireSpec G W T In Unit Bool Out) (R : OracleRAMTransducer) : Prop :=
  RAMTransducerBounded wire R RAMMacros.none b.q_total
      (ramBudget w n (pqxdhRAMTime S b n)) ∧
    RAMKindBudget R w n 2 counts (pqxdhRAMTimeSplit S b q_off n)

/-- Resource bounds of a two-stage transducer: as `RAMRedOK`, with `ramBudget2 w n T T`, the 1x
total uniform time cap `RAMTwoStageTotalTime R q_total T` over both stages together (matching the
DSL's single `totalCost` cap), and the per-kind budget over both stages together. -/
def RAMRed2OK {ι ιT : Type} {G : OracleSpec ι} {T : OracleSpec ιT}
    {In₁ Ch In₂ Out : Type}
    (S : Setup) (b : QueryBudget) (w n q_off : Nat) (counts : Fin 2 → Nat)
    (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) : Prop :=
  RAMTwoStageBounded wire R RAMMacros.none
      b.q_total b.q_total (ramBudget2 w n (pqxdhRAMTime S b n) (pqxdhRAMTime S b n)) ∧
    RAMTwoStageTotalTime R b.q_total (pqxdhRAMTime S b n) ∧
    RAMKindBudget2 R w n 2 counts (pqxdhRAMTimeSplit S b q_off n)

/-! ## 4. The form-1 statements -/

/-- Word-RAM one-key KeyInd security: for every budget `b`, word size `w` in the window, and wire
bound `ramWireMin ≤ n ≤ ramWireMax`, on a setup within `SetupFits32 S` (with addressability at
twice the uniform budget), there are transducers `Rsig`, `Rgdh` (one-stage), and `Rshcr`
(two-stage) within the budgets of §3 such that, for every `b`-bounded KeyInd adversary `A` whose
game queries fit in `n` bits, the three assumption adversaries `R ∘ A` respect the caps of
`KeyIndCostedReductionFamily.eval`, and for every δ-correct well-formed `P`,
`KeyInd1KeyRoAdvantage S P A` is at most `pqxdhKeyIndAdvantageBoundActiveδ` at their advantages. -/
def PqxdhKeyIndRAMδ (S : Setup) : Prop :=
  ∀ (b : QueryBudget) (w n : ℕ), RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
    SetupFits32 S → RAMWidthOK w (2 * pqxdhRAMTime S b n) n →
  ∃ (Rsig Rgdh : OracleRAMTransducer) (Rshcr : TwoStageRAMTransducer),
    RAMRedOK S b w n b.q_ro (keyIndKindCounts b) (sigWire (keyIndGame S)) Rsig ∧
    RAMRedOK S b w n b.q_ro (keyIndKindCounts b) (gdhWire (keyIndGame S)) Rgdh ∧
    RAMRed2OK S b w n b.q_ro (keyIndKindCounts b) (shcrWire (keyIndGame S)) Rshcr ∧
    ∀ (A : BoundedAdv (KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
      let sig := sigAdvOf w Rsig (keyIndGame S) A.1.run b.q_total
        (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b)
      let shcr := shcrAdvOf w Rshcr (keyIndGame S) A.1.run b.q_total (primQueryBudget S b)
      let gdh := gdhAdvOf w Rgdh (keyIndGame S) A.1.run b.q_total
        (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
      sig.Bounded ∧ shcr.Bounded ∧ gdh.Bounded ∧
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (δ : ℝ≥0∞), KemDeltaCorrect P δ →
        KeyInd1KeyRoAdvantage S P A.1 ≤
          pqxdhKeyIndAdvantageBoundActiveδ S b.q_on δ
            (GapSigEufCma P P.isValidDhTriple sig)
            (KemShCr P shcr)
            (GapDhWithSign P P.isValidDhTriple P.pow8 gdh)

/-- Word-RAM one-key Auth security: same shape as `PqxdhKeyIndRAMδ`, with seven transducers
(`Rshcr`, `Rcpa` two-stage), the `Auth` per-kind caps `authKindCounts b` at
`q_off = b.q_ro + b.q_roRoot`, the caps of `Auth1KeyCostedReductionFamily.eval`, the bound
`pqxdhAuthAdvantageBoundδ`, and the larger wire lower bound `authWireMin`. -/
def PqxdhAuth1KeyRAMδ (S : Setup) : Prop :=
  ∀ (b : QueryBudget) (w n : ℕ), RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
    SetupFits32 S → RAMWidthOK w (2 * pqxdhRAMTime S b n) n →
  ∃ (Rsig Rgdh Rck Rmk Rint : OracleRAMTransducer) (Rshcr Rcpa : TwoStageRAMTransducer),
    RAMRedOK S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (sigWire (authGame S)) Rsig ∧
    RAMRedOK S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (gdhWire (authGame S)) Rgdh ∧
    RAMRed2OK S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (shcrWire (authGame S)) Rshcr ∧
    RAMRedOK S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (ckWire (authGame S)) Rck ∧
    RAMRedOK S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (mkWire (authGame S)) Rmk ∧
    RAMRed2OK S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (cpaWire (authGame S)) Rcpa ∧
    RAMRedOK S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (intWire (authGame S)) Rint ∧
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
      let sig := sigAdvOf w Rsig (authGame S) A.1.run b.q_total
        (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b)
      let shcr := shcrAdvOf w Rshcr (authGame S) A.1.run b.q_total (primQueryBudget S b)
      let gdh := gdhAdvOf w Rgdh (authGame S) A.1.run b.q_total
        (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
      let ck := ckAdvOf w Rck (authGame S) A.1.run b.q_total (primQueryBudget S b)
      let mk := mkAdvOf w Rmk (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
        (primQueryBudget S b)
      let cpa := cpaAdvOf w Rcpa (authGame S) A.1.run b.q_total (primQueryBudget S b)
      let int := intAdvOf w Rint (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
        (primQueryBudget S b)
      sig.Bounded ∧ shcr.Bounded ∧ gdh.Bounded ∧ ck.Bounded ∧ mk.Bounded ∧ cpa.Bounded ∧
      int.Bounded ∧
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (δ : ℝ≥0∞), KemDeltaCorrect P δ →
        Auth1KeyAdvantage S P A.1 ≤
          pqxdhAuthAdvantageBoundδ S b.q_roRoot δ
            (GapSigEufCma P P.isValidDhTriple sig)
            (KemShCr P shcr)
            (GapDhWithSign P P.isValidDhTriple P.pow8 gdh)
            (PrfChainKey P ck)
            (PrfMsgKeys P mk)
            (AeadIndCpa P cpa)
            (PrfHmac P int)

/-- Word-RAM one-key PQXDH security at setup `S`: both form-1 statements. -/
def PqxdhRAMδ (S : Setup) : Prop :=
  PqxdhKeyIndRAMδ S ∧ PqxdhAuth1KeyRAMδ S

/-- Top-level PQXDH correctness and word-RAM security (the form-1 counterpart of
`PqxdhCorrectAndSecureδ`). -/
def PqxdhCorrectAndSecureRAMδ : Prop :=
  ∀ (P : Primitives) (S : Setup),
    (WellFormedPrimitivesδ P → PqxdhCorrect P) ∧
    PqxdhRAMδ S

end SignalPqxdh.Security.RAM
