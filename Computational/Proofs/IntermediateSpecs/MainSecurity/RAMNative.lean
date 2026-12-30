/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMCore
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# DSL-free word-RAM vocabulary for the word-RAM headline statements

**Checked by Lean.** See `Computational/docs/TRUSTED_BASE.md`. Used by the retained intermediate
Form-1 `HeadlineRAM.lean` statements and Word-RAM proofs, not by the promoted reduction-free
`HeadlineAbstract.lean` headlines. It imports only the
word-RAM model (`OracleWordRAM.lean`, which imports `BitCodec.lean`) and nothing from
`Reductions/ReductionDsl/`. The word-RAM headline statements (form 1: "there is a bounded RAM
transducer `R` such that for every adversary `A`, `Adv(A) ≤ f(ε(R ∘ A))`") use it as follows.

* §1 `ramTimeK`, `ramTime0`, `ramQueryIOK`, `ramTime c q n = 2 ^ 16 · c + 1024 · (q + 1)(n + 1) +
  1024`: linear word-RAM step budget for a reduction with abstract per-run cost `c`, handling `q`
  adversary queries at wire-bit bound `n`. `adviceBudget = 2 ^ 64` bounds the description size.
  `RAMWordWindow` (`64 ≤ w ≤ 192`) and `RAMWidthOK` are side conditions on the word size `w`
  (defined in `RAMCore.lean`).
* §2 `nativeWire`, `nativeGameCodec`: wire codecs built from a `BitCodec` instance on the native
  type and a statement-fixed fallback value. They are structural (the codec sees only the value it
  encodes), so they cannot smuggle secrets or computation into the reduction.
* §3 `unifBridge`, `unifAssocBridge`: routing of the reduction's wire oracle calls into the native
  assumption-adversary oracle spec. Both are identity routings (re-association of `+` only): coins
  go to `unifSpec`, every other query is forwarded unchanged. `fitBridge W n dflt` is `unifBridge`
  except that a wire query of more than `n` encoded bits is answered by the statement-fixed default
  `dflt q` instead of being forwarded.
* §4 `ramBudget`, `ramBudget2`, `RAMTwoStageTotalTime` (1x total two-stage time cap): `RAMBudget` /
  `TwoStageRAMBudget` records at word size `w`, wire-bit bound `n`, and time `T`, with description
  cap `adviceBudget` and space `T + n + 2` (every touched cell other than the input block is paid
  for by at least one time unit).
* §5 `RAMKindBudget`, `RAMKindBudget2`: per-kind time budgets. Given a statement-fixed query
  classifier with `K` kinds and per-kind query caps `counts`, the transducer's per-kind handler
  fuel (`tStepK`, see `stepFuel`) plus its per-query I/O allowance, summed over the caps, plus the
  fixed phases, is at most `steps`.
* §6 `AllGameQueriesFit n oa`: every game query of the adversary `oa` encodes in at most `n` bits.
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.RAMBound

open OracleComp OracleSpec

/-! ## 2. Native wire codecs -/

/-- The wire codec of a native type: its `BitCodec`, with statement-fixed fallback `d` for
undecodable outputs. -/
def nativeWire {α : Type} [BitCodec α] (d : α) : WireCodec α where
  encode := BitCodec.encode
  decode := BitCodec.decode
  defaultVal := d

/-- The game wire codec of a native game spec `G`: queries are encoded by `BitCodec G.Domain`,
answers to query `t` are decoded by the native wire codec `cR t`, and `kind` is the
statement-fixed query classifier (selects per-kind handler fuel, see `stepFuel`). -/
def nativeGameCodec {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (cR : (t : G.Domain) → WireCodec (G.Range t)) (kind : G.Domain → Nat) : GameWireCodec G where
  encQ := BitCodec.encode
  decR t bs := (cR t).decodeOut bs
  kind := kind

/-! ## 3. Identity routings into the native assumption spec -/

/-- Route the reduction's coins to `unifSpec` and its wire queries unchanged to `W`. -/
def unifBridge {ι : Type} (W : OracleSpec ι) : TargetWireBridge W (unifSpec + W) where
  fwdUnif := QueryImpl.mk fun u => (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (unifSpec.Range u))
  fwdChal := QueryImpl.mk fun q => (query (spec := unifSpec + W) (.inr q) : OracleComp (unifSpec + W) (W.Range q))

/-- As `unifBridge`, but a wire query whose encoding exceeds `n` bits is not forwarded: it is
answered by the statement-fixed default `dflt q`. Used to make the composed adversary's queries fit
the wire bound `n` without changing the reduction's view of short queries. -/
def fitBridge {ι : Type} (W : OracleSpec ι) [BitCodec W.Domain] (n : Nat)
    (dflt : (q : W.Domain) → W.Range q) : TargetWireBridge W (unifSpec + W) where
  fwdUnif := QueryImpl.mk fun u => (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (unifSpec.Range u))
  fwdChal := QueryImpl.mk fun q =>
    if (BitCodec.encode q).length ≤ n then
      (query (spec := unifSpec + W) (.inr q) : OracleComp (unifSpec + W) (W.Range q))
    else pure (dflt q)

/-- Route the reduction's coins to `unifSpec` and its wire queries unchanged to `W₁` / `W₂`, for
native specs of the shape `(unifSpec + W₁) + W₂` (for example `PrimBaseSpec + challenger`). -/
def unifAssocBridge {ι₁ ι₂ : Type} (W₁ : OracleSpec ι₁) (W₂ : OracleSpec ι₂) :
    TargetWireBridge (W₁ + W₂) ((unifSpec + W₁) + W₂) where
  fwdUnif := QueryImpl.mk fun u => (query (spec := (unifSpec + W₁) + W₂) (.inl (.inl u)) :
    OracleComp ((unifSpec + W₁) + W₂) (unifSpec.Range u))
  fwdChal := QueryImpl.mk fun
    | .inl q => (query (spec := (unifSpec + W₁) + W₂) (.inl (.inr q)) :
        OracleComp ((unifSpec + W₁) + W₂) (W₁.Range q))
    | .inr q => (query (spec := (unifSpec + W₁) + W₂) (.inr q) :
        OracleComp ((unifSpec + W₁) + W₂) (W₂.Range q))

/-! ## 4. Budget records -/

/-- One-stage budget at word size `w`, wire-bit bound `n`, and time `T`. -/
def ramBudget (w n T : Nat) : RAMBudget where
  w := w
  n_in := n
  steps := T
  space := T + n + 2
  desc := adviceBudget

/-- Two-stage budget at word size `w`, wire-bit bound `n`, and per-stage times `T₁`, `T₂`. -/
def ramBudget2 (w n T₁ T₂ : Nat) : TwoStageRAMBudget where
  w := w
  n_in := n
  steps₁ := T₁
  steps₂ := T₂
  space := T₁ + T₂ + n + 2
  desc := adviceBudget

/-- 1x total uniform time cap of a two-stage transducer for an adversary making at most `q` game
queries in total over both stages: the four fixed phases plus `q` handled queries at the larger of
the two stage handler fuels take at most `T` time units together. This is the RAM counterpart of
the DSL's single cap `TwoStageCostedReduction.totalCost q ≤ costBudget` (whose fixed part
`max chDone resume` is here `tCD + tRes`). Conjoined with
`RAMTwoStageBounded … (ramBudget2 w n T T)`, whose per-stage `steps₁ = steps₂ = T` it implies for
the uniform part; `ramBudget2`'s space `2T + n + 2` bounds memory, not time. -/
def RAMTwoStageTotalTime (R : TwoStageRAMTransducer) (q T : Nat) : Prop :=
  R.tInit + R.tCD + R.tRes + R.tFin + q * max R.tPre R.tPost ≤ T

/-! ## 5. Per-kind time budgets -/

/-- Per-query I/O allowance of `stepFuel` for a query of at most `n` wire bits at word size `w`. -/
def ramKindIO (w n : Nat) : Nat := runnerIOK * (n / w + 1)

/-- Per-kind time budget of a one-stage transducer: `R` declares `K` per-kind handler fuels, and
its initial and final phases plus, for each kind `k`, `counts k` handled queries at fuel
`tStepK[k] + ramKindIO w n`, take at most `steps` time units. -/
def RAMKindBudget (R : OracleRAMTransducer) (w n K : Nat) (counts : Fin K → Nat) (steps : Nat) :
    Prop :=
  R.tStepK.length = K ∧
  R.tInit + (∑ k : Fin K, counts k * (R.tStepK.getD k.val 0 + ramKindIO w n)) + R.tFin ≤ steps

/-- Per-kind time budget of a two-stage transducer: both stages declare `K` per-kind handler fuels,
and the fixed phases plus, for each kind `k`, `counts k` handled queries at the larger of the two
stage fuels plus `ramKindIO w n`, take at most `steps` time units in total. -/
def RAMKindBudget2 (R : TwoStageRAMTransducer) (w n K : Nat) (counts : Fin K → Nat)
    (steps : Nat) : Prop :=
  R.tPreK.length = K ∧ R.tPostK.length = K ∧
  R.tInit + R.tCD + R.tRes + R.tFin +
      (∑ k : Fin K,
        counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n)) ≤
    steps

/-! ## 6. Query-length fit of game adversaries -/

/-- Every game query of `oa` fits in `n` bits: along every coin/answer branch of
`oa : OracleComp (unifSpec + G) α`, each game query `.inr t` has a native encoding
(`BitCodec G.Domain`) of at most `n` bits. Constrains only the adversary's own queries, on all
branches, independently of any reduction or oracle answers. -/
def AllGameQueriesFit {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain] (n : Nat) {α : Type}
    (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t => (BitCodec.encode t).length ≤ n ∧ ∀ u, r u)
    oa

/-! ## 7. Answer-length fit of oracle implementations -/

/-- Every answer of `impl` fits the `supportAnsLe nAns` allowance: on every coin, the answer `a` of
`impl` to every query `q` has a query/answer pair encoding exceeding `q`'s own encoding by at most
`nAns` bits. For an oracle implementation, this ensures the answer-bounded halting obligations of
`RAMPhaseHalts` cover every run against that implementation. -/
def AnswersFitLe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : Nat) (impl : QueryImpl spec ProbComp) : Prop :=
  ∀ (q : spec.Domain) (a : spec.Range q), a ∈ support (impl q) →
    (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ≤
      (BitCodec.encode q).length + nAns

end MainSecurity.RAMBound

namespace MainSecurity
export RAMBound (
  nativeWire nativeGameCodec unifBridge fitBridge unifAssocBridge ramBudget ramBudget2 ramKindIO RAMKindBudget
  RAMKindBudget2 RAMTwoStageTotalTime AllGameQueriesFit)
end MainSecurity
