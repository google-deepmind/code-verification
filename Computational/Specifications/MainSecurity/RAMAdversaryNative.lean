/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMCore

/-!
# Native Word-RAM Adversary Classes and Per-Query Answer-Bounded Equivalence (`RAMAdversaryNative`)

**Trusted in part.** Read this file in full; see `Computational/docs/TRUSTED_BASE.md`. Its import
closure contains nothing from `Proofs/ReductionDsl/` (checked by
`scripts/check_dsl_free_closure.py`).

Defines the reduction-free native word-RAM adversary classes used by the promoted abstract headline
statements (`Pqxdh/Security/HeadlineClean.lean`, `Session/HeadlineClean.lean`,
`Composition/HeadlineClean.lean`, `LibsignalCli/HeadlineKeygenClean.lean`,
`LibsignalCli/HeadlineClean.lean`):

* **Per-query answer-bounded equivalence (`ShortAnsAt`, `specAnsAt`, `restrictAnsAt`,
  `supportAnsAt`, `eqOnAnsAt`, `ansBudgetSum`):** compares two `OracleComp (unifSpec + spec)`
  computations along all oracle answers `a` to query `q` whose `(q, a)` pair encoding exceeds `q`'s
  encoding by at most `ansBudget q` bits (specializing to uniform `ShortAns` / `eqOnAnsLe` at
  `fun _ => nAns` on the game side).
* **Query-length fit (`AllQueriesFit`):** enforced on external game adversaries so every emitted
  game query encodes in at most `n` bits; omitted on target assumption adversaries so multi-query
  reductions can chain oracle outputs into subsequent queries without an artificial query cap.
* **Step-inductive halting (`ramQueryPreOK`, `ramRunHaltsAt`, `RAMPhaseHaltsStepAt`):** enforces
  `time ≤ T`, `queries ≤ Q`, `touched.card ≤ S`, and `memOK` at **every** visited machine
  configuration (including pre-query bounds before `.query` executes), recursing along
  `supportAnsAt ansBudget` branches with empty macro table (`RAMMacros.none`).
* **Cost-bounded adversary classes (`RAMComputesWithinAt`, `RAMComputesWithinCanonWhere`,
  `GameAdvRAMWithinAt`, `GameAdvRAMWithinAns`, `GameAdvRAMWithin`, `TargetRAMWithin`,
  `TargetRAMWithin2`):** external game adversaries take input `()` (`n_in = 0`), canonical query
  buffer bound `n` (`ramCanonQueriesAt`), decoupled answer allowance `nAns` (`n` in L1,
  `n + sessionAnsSlack ℓ qep` in L2/L3/Main), and bank-0 address bound `a < 2 ^ (w - 4)` (leaving
  15 disjoint `2 ^ (w - 4)`-word banks for multi-hop reductions); 1-stage and 2-stage target
  assumption adversaries use per-query `ansBudget : W.Domain → ℕ` and tight stage input bounds
  (`n_in` / `n_in₁`, `n_in₂`).
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity

open OracleComp OracleSpec

/-- Oracle answer `a` to query `q` fits within per-query answer-bit allowance `ansBudget q`. -/
@[reducible] def ShortAnsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (q : spec.Domain) (a : spec.Range q) : Prop :=
  (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ≤
    (BitCodec.encode q).length + ansBudget q

/-- Uniform answer-bit allowance `ShortAns spec nAns := ShortAnsAt spec (fun _ => nAns)`. -/
abbrev ShortAns {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) (q : spec.Domain) (a : spec.Range q) : Prop :=
  ShortAnsAt spec (fun _ => nAns) q a

/-- Sum of two per-query answer-bit budgets across `W₁ + W₂`. -/
def ansBudgetSum {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    (b₁ : W₁.Domain → ℕ) (b₂ : W₂.Domain → ℕ) : (W₁ + W₂).Domain → ℕ
  | .inl q => b₁ q
  | .inr q => b₂ q

/-- Answer-restricted `OracleSpec` admitting only `ShortAnsAt spec ansBudget q` responses. -/
@[reducible] def specAnsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) : OracleSpec ι :=
  fun q => { a : spec.Range q // ShortAnsAt spec ansBudget q a }

/-- Uniform answer-restricted `OracleSpec` (`ansBudget = fun _ => nAns`). -/
abbrev specAnsLe {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) : OracleSpec ι :=
  specAnsAt spec (fun _ => nAns)

/-- Reroute `unifSpec + spec` into `unifSpec + specAnsAt spec ansBudget`, forgetting subtype proofs. -/
def restrictAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specAnsAt spec ansBudget)) where
  toFun
  | .inl u => (query (spec := unifSpec + specAnsAt spec ansBudget) (.inl u) :
      OracleComp (unifSpec + specAnsAt spec ansBudget) (unifSpec.Range u))
  | .inr q => Subtype.val <$> (query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
      OracleComp (unifSpec + specAnsAt spec ansBudget)
        { a : spec.Range q // ShortAnsAt spec ansBudget q a })

/-- Uniform `restrictAnsLe nAns := restrictAnsAt (fun _ => nAns)`. -/
abbrev restrictAnsLe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specAnsLe spec nAns)) :=
  restrictAnsAt (spec := spec) (fun _ => nAns)

/-- Support of `oa` restricted to execution paths whose oracle answers satisfy `ShortAnsAt spec ansBudget`. -/
def supportAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) : Set α :=
  support (simulateQ (restrictAnsAt (spec := spec) ansBudget) oa)

/-- **Per-query answer-bounded equivalence** of two `OracleComp (unifSpec + spec)` computations:
identical trees along all execution paths whose oracle answers satisfy `ShortAnsAt spec ansBudget`. -/
def eqOnAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type}
    (oa₁ oa₂ : OracleComp (unifSpec + spec) α) : Prop :=
  simulateQ (restrictAnsAt (spec := spec) ansBudget) oa₁ =
    simulateQ (restrictAnsAt (spec := spec) ansBudget) oa₂

/-- **Uniform answer-bounded equivalence** (`eqOnAnsLe nAns := eqOnAnsAt (fun _ => nAns)`). -/
abbrev eqOnAnsLe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) {α : Type} (oa₁ oa₂ : OracleComp (unifSpec + spec) α) : Prop :=
  eqOnAnsAt (spec := spec) (fun _ => nAns) oa₁ oa₂

/-- Every non-coin query emitted by `oa` along every branch encodes in at most `n` bits. -/
def AllQueriesFit {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain] (n : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t => (BitCodec.encode t).length ≤ n ∧ ∀ u, r u)
    oa

/-- Pre-query resource guard when `p[c.pc]?` is `.query ptr len _ _`: checks `c.queries + 1 ≤ Q`,
space `≤ S`, and `memOK` on the query buffer before `.query` executes. -/
def ramQueryPreOK {r : ℕ} (w : ℕ) (p : RAMProgram r) (Q S : ℕ)
    (memOK : Finset ℕ → Prop) (c : RAMCfg r) : Prop :=
  match p[c.pc]? with
  | some (.query ptr len _ _) =>
      let a := c.data.regs ptr
      let nw := wordsFor w (c.data.regs len)
      c.queries + 1 ≤ Q ∧
      (c.touched ∪ Finset.Ico a (a + nw)).card ≤ S ∧
      memOK (c.touched ∪ Finset.Ico a (a + nw))
  | _ => True

/-- Step-inductive halting, query, space, and memory-region certificate along
`supportAnsAt ansBudget` branches at `RAMMacros.none`, checking bounds before and after every step. -/
def ramRunHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop) (post : List Bool → RAMSnapshot r → Prop) :
    ℕ → RAMCfg r → Prop
  | 0, _ => False
  | fuel + 1, c =>
      c.time ≤ maxTime ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧ memOK c.touched ∧
      ramQueryPreOK w p Q S memOK c ∧
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .fault => False
        | .next c' => ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c'
        | .halt out c' =>
            c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
            memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩

/-- Uniform `ramRunHalts` (`ansBudget = fun _ => nAns`). -/
abbrev ramRunHalts {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S nAns : ℕ)
    (memOK : Finset ℕ → Prop) (post : List Bool → RAMSnapshot r → Prop) :
    ℕ → RAMCfg r → Prop :=
  ramRunHaltsAt spec w p maxTime Q S (fun _ => nAns) memOK post

/-- Phase-level step-inductive halting obligation from `snap` on input bits `bs` under per-query
`ansBudget`. -/
def RAMPhaseHaltsStepAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop) (post : List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∃ c₀, ramLoad w snap bs = some c₀ ∧
    ramRunHaltsAt spec w p T Q S ansBudget memOK post T c₀

/-- Uniform `RAMPhaseHaltsStep` (`ansBudget = fun _ => nAns`). -/
abbrev RAMPhaseHaltsStep {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S nAns : ℕ)
    (memOK : Finset ℕ → Prop) (post : List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  RAMPhaseHaltsStepAt spec w p T Q S (fun _ => nAns) memOK post snap bs

/-- Single-program native word-RAM computation (`RAMMacros.none`) under input bound `n_in` and
per-query answer budget `ansBudget`. -/
def RAMComputesWithinAt {ι : Type} (spec : OracleSpec ι) {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : ℕ) (memOK : Finset ℕ → Prop) (f : In → OracleComp (unifSpec + spec) Out)
    (n_in : ℕ) (ansBudget : spec.Domain → ℕ) (T Q Sp D : ℕ) : Prop :=
  ∃ (r : ℕ) (p : RAMProgram r) (dOut : Out),
    ramProgramBits p + (BitCodec.encode dOut).length ≤ D ∧
    ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      RAMPhaseHaltsStepAt spec w p T Q Sp ansBudget memOK
        (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem))
        (RAMSnapshot.empty r) (BitCodec.encode x) ∧
      eqOnAnsAt (spec := spec) ansBudget (evalOracleRAM w RAMMacros.none p dOut T x) (f x)

/-- Uniform `RAMComputesWithin` (`ansBudget = fun _ => nAns`). -/
abbrev RAMComputesWithin {ι : Type} (spec : OracleSpec ι) {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : ℕ) (memOK : Finset ℕ → Prop) (f : In → OracleComp (unifSpec + spec) Out)
    (n_in nAns T Q Sp D : ℕ) : Prop :=
  RAMComputesWithinAt spec w memOK f n_in (fun _ => nAns) T Q Sp D

/-- Along all `supportAnsAt ansBudget` paths within `maxTime`, every `.query ptr len _ _` reached
with `c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime` satisfies `qBufOK (c.data.regs len)
(unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len))`. -/
def ramCanonQueriesWhere {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r) (maxTime : ℕ)
    (ansBudget : spec.Domain → ℕ) : ℕ → RAMCfg r → Prop
  | 0, _ => True
  | fuel + 1, c =>
      (match p[c.pc]? with
       | some (.query ptr len _ _) =>
           c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime →
           qBufOK (c.data.regs len)
             (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len))
       | _ => True) ∧
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .next c' => ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget fuel c'
        | _ => True

/-- Canonical game-query wire predicate (`rawLen ≤ n_q` and `bs = BitCodec.encode q`). -/
abbrev ramCanonQueriesAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w n_q : ℕ) (p : RAMProgram r) (maxTime : ℕ)
    (ansBudget : spec.Domain → ℕ) : ℕ → RAMCfg r → Prop :=
  ramCanonQueriesWhere spec w
    (fun rawLen bs => rawLen ≤ n_q ∧ ∃ q : spec.Domain, bs = BitCodec.encode q)
    p maxTime ansBudget

/-- Uniform `ramCanonQueries` (`ansBudget = fun _ => nAns`). -/
abbrev ramCanonQueries {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w n_q : ℕ) (p : RAMProgram r) (maxTime nAns : ℕ) : ℕ → RAMCfg r → Prop :=
  ramCanonQueriesAt spec w n_q p maxTime (fun _ => nAns)

/-- Phase-level raw query-buffer invariant `qBufOK` from `snap` on input `bs`. -/
def RAMPhaseCanonQueriesWhere {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r) (T : ℕ)
    (ansBudget : spec.Domain → ℕ) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∀ c₀, ramLoad w snap bs = some c₀ → ramCanonQueriesWhere spec w qBufOK p T ansBudget T c₀

/-- Phase-level canonical game-query wire predicate (`rawLen ≤ n_q` and `bs = BitCodec.encode q`). -/
abbrev RAMPhaseCanonQueriesAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w n_q : ℕ) (p : RAMProgram r) (T : ℕ)
    (ansBudget : spec.Domain → ℕ) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  RAMPhaseCanonQueriesWhere spec w
    (fun rawLen bs => rawLen ≤ n_q ∧ ∃ q : spec.Domain, bs = BitCodec.encode q)
    p T ansBudget snap bs

/-- Uniform `RAMPhaseCanonQueries` (`ansBudget = fun _ => nAns`). -/
abbrev RAMPhaseCanonQueries {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w n_q : ℕ) (p : RAMProgram r) (T nAns : ℕ)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  RAMPhaseCanonQueriesAt spec w n_q p T (fun _ => nAns) snap bs

/-- Single-program native word-RAM computation (`RAMMacros.none`) sharing one `(r, p)` witness
across `RAMPhaseHaltsStepAt`, `RAMPhaseCanonQueriesWhere`, and `eqOnAnsAt`. -/
def RAMComputesWithinCanonWhere {ι : Type} (spec : OracleSpec ι) {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : ℕ) (memOK : Finset ℕ → Prop) (qBufOK : ℕ → List Bool → Prop)
    (f : In → OracleComp (unifSpec + spec) Out)
    (n_in : ℕ) (ansBudget : spec.Domain → ℕ) (T Q Sp D : ℕ) : Prop :=
  ∃ (r : ℕ) (p : RAMProgram r) (dOut : Out),
    ramProgramBits p + (BitCodec.encode dOut).length ≤ D ∧
    ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      RAMPhaseHaltsStepAt spec w p T Q Sp ansBudget memOK
        (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem))
        (RAMSnapshot.empty r) (BitCodec.encode x) ∧
      RAMPhaseCanonQueriesWhere spec w qBufOK p T ansBudget
        (RAMSnapshot.empty r) (BitCodec.encode x) ∧
      eqOnAnsAt (spec := spec) ansBudget (evalOracleRAM w RAMMacros.none p dOut T x) (f x)

/-- **Native game-adversary word-RAM class with explicit address ceiling `addrBound` and per-query
answer budget `ansBudget`:** `oa` runs in `T` steps, `Q` game queries, and `D` description bits on
addresses `< addrBound` with per-query answer-bit allowance `ansBudget : G.Domain → ℕ`
(`n_in = 0`), canonical raw `.query` buffers of length `≤ n`, and every game query emitted by `oa`
encoding in at most `n` bits. -/
def GameAdvRAMWithinAt {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (addrBound w n : ℕ) (ansBudget : G.Domain → ℕ) (T Q D : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) : Prop :=
  (∃ Sp, RAMComputesWithinCanonWhere G w (fun touched => ∀ a ∈ touched, a < addrBound)
    (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
    (fun () => oa) 0 ansBudget T Q Sp D) ∧
  AllQueriesFit n oa

/-- **Native external game-adversary word-RAM class (`addrBound = 2 ^ (w - 4)`) with per-query
answer budget `ansBudget`:** restricts the external game adversary to the lowest 1/16th of the
`w`-bit address space (`< 2 ^ (w - 4)`), leaving 15 disjoint `2 ^ (w - 4)`-word banks for
multi-hop composed reductions. -/
abbrev GameAdvRAMWithinBudget {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n : ℕ) (ansBudget : G.Domain → ℕ) (T Q D : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) : Prop :=
  GameAdvRAMWithinAt G (2 ^ (w - 4)) w n ansBudget T Q D oa

/-- **Native external game-adversary word-RAM class (`addrBound = 2 ^ (w - 4)`) with uniform
decoupled answer allowance `nAns` (`ansBudget = fun _ => nAns`).** -/
abbrev GameAdvRAMWithinAns {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n nAns T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) : Prop :=
  GameAdvRAMWithinBudget G w n (fun _ => nAns) T Q D oa

/-- **Native external game-adversary word-RAM class with `nAns = n`** (used by Lemma 1). -/
abbrev GameAdvRAMWithin {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) : Prop :=
  GameAdvRAMWithinAns G w n n T Q D oa

/-- **Native 1-stage assumption-adversary word-RAM class** with challenge input bound `n_in` and
per-query answer budget `ansBudget : W.Domain → ℕ` (no query-length cap on emitted target queries). -/
def TargetRAMWithin {ι : Type} (W : OracleSpec ι) {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w n_in : ℕ) (ansBudget : W.Domain → ℕ) (T Q D : ℕ)
    (f : In → OracleComp (unifSpec + W) Out) : Prop :=
  ∃ Sp, RAMComputesWithinAt W w (fun _ => True) f n_in ansBudget T Q Sp D

/-- Decode `bs` with `BitCodec Out`, falling back to `d` on `none`. -/
def decodeOrDefault {Out : Type} [BitCodec Out] (d : Out) (bs : List Bool) : Out :=
  match BitCodec.decode (α := Out) bs with
  | some (y, _) => y
  | none => d

/-- **Native 2-stage assumption-adversary word-RAM class** (`KemShCr`, `AeadIndCpa`) with stage
input bounds `(n_in₁, n_in₂)` and per-query answer budget `ansBudget : W.Domain → ℕ`, sharing one
live `RAMSnapshot` across stages 1 and 2 with combined time `T₁ + T₂ ≤ T`. -/
def TargetRAMWithin2 {ι : Type} (W : OracleSpec ι) {In₁ Ch In₂ Out St : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w n_in₁ n_in₂ : ℕ) (ansBudget : W.Domain → ℕ) (T Q D : ℕ)
    (choose : In₁ → OracleComp (unifSpec + W) (Ch × St))
    (find : St → In₂ → OracleComp (unifSpec + W) Out) : Prop :=
  ∃ (r : ℕ) (p₁ p₂ : RAMProgram r) (dCh : Ch) (dOut : Out)
    (enc : St → RAMSnapshot r) (T₁ T₂ Sp : ℕ),
    T₁ + T₂ ≤ T ∧
    ramProgramBits p₁ + ramProgramBits p₂ +
      (BitCodec.encode dCh).length + (BitCodec.encode dOut).length ≤ D ∧
    (∀ x₁ : In₁, (BitCodec.encode x₁).length ≤ n_in₁ →
      RAMPhaseHaltsStepAt W w p₁ T₁ Q Sp ansBudget (fun _ => True)
        (fun out σ =>
          (∃ c rem, BitCodec.decode (α := Ch) out = some (c, rem)) ∧
          ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
            RAMPhaseHaltsStepAt W w p₂ T₂ Q Sp ansBudget (fun _ => True)
              (fun out' _ => ∃ y rem, BitCodec.decode (α := Out) out' = some (y, rem))
              σ (BitCodec.encode x₂))
        (RAMSnapshot.empty r) (BitCodec.encode x₁) ∧
      eqOnAnsAt (spec := W) ansBudget
        ((fun o => (decodeOrDefault dCh o.1, o.2)) <$>
          evalRAMPhase (spec := W) w RAMMacros.none p₁ T₁ (RAMSnapshot.empty r)
            (BitCodec.encode x₁))
        ((fun cs => (cs.1, enc cs.2)) <$> choose x₁)) ∧
    ∀ (st : St) (x₂ : In₂), (BitCodec.encode x₂).length ≤ n_in₂ →
      eqOnAnsAt (spec := W) ansBudget
        ((fun o => decodeOrDefault dOut o.1) <$>
          evalRAMPhase (spec := W) w RAMMacros.none p₂ T₂ (enc st) (BitCodec.encode x₂))
        (find st x₂)

/-- Multiplicative description-bit allowance (`2 ^ 10`) on the inner adversary code for static
`.query`-site call/return stubbing in the call-free `OracleWordRAM` instruction set. -/
def ramLinkFactor : ℕ := 2 ^ 10

/-- Fixed description-bit allowance (`2 ^ 20` bits) for the linking driver and in-RAM query capper
when composing an adversary program with a reduction program. -/
def ramComposeD : ℕ := 2 ^ 20

/-- Per-link RAM buffer copy and in-RAM query-capper step allowance across `q` queries at wire `n`. -/
def linkOverhead (q n : ℕ) : ℕ := 1024 * ((q + 1) * (n + 1))

/-- Identity reassociation routing `unifSpec + (W₁ + W₂)` into `(unifSpec + W₁) + W₂`. -/
def routeUnifAssoc {ι₁ ι₂ : Type} (W₁ : OracleSpec ι₁) (W₂ : OracleSpec ι₂) :
    QueryImpl (unifSpec + (W₁ + W₂)) (OracleComp ((unifSpec + W₁) + W₂)) where
  toFun
  | .inl u => (query (spec := (unifSpec + W₁) + W₂) (.inl (.inl u)) :
      OracleComp ((unifSpec + W₁) + W₂) (unifSpec.Range u))
  | .inr (.inl q) => (query (spec := (unifSpec + W₁) + W₂) (.inl (.inr q)) :
      OracleComp ((unifSpec + W₁) + W₂) (W₁.Range q))
  | .inr (.inr q) => (query (spec := (unifSpec + W₁) + W₂) (.inr q) :
      OracleComp ((unifSpec + W₁) + W₂) (W₂.Range q))

end MainSecurity
