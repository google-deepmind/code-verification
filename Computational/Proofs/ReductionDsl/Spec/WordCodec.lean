/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Spec.SortCodec
public import Computational.Proofs.MainSecurity.RAMMacroTable

/-!
# Word-aligned codecs for `ReductionDsl` values (`Ty.wordCodec`) and word-RAM macro tables

**Not trusted (moved out of `Specifications/`, D-14b).** No headline theorem depends on
this module; it was moved verbatim during the `ReductionDsl` retirement and is kept for the
existing proofs that use it.

**Checked by Lean.** See `Computational/docs/TRUSTED_BASE.md`.
Ported verbatim from `Computational/Specifications/Wire/WordCodec.lean` at `bf4b7760759`, with
namespace `Wire` replaced by `ReductionDsl` (honest core `Sig` / `Ty`, same constructors) and the
sort codecs taken from `SortCodec.lean`.

A word-aligned `BitCodec` on wire values, so that a word-RAM program can (de)serialize operands,
sampler values, oracle queries, and answers word by word. With `W := max w 1`, a value is a list of
words (`Ty.wordEnc W`), and its bit encoding is the concatenation of the `W`-bit little-endian
expansions of those words (`wordBits W`, as used by the RAM's `packBits` / `unpackWords`):

* `unit ↦ []`; `bool ↦ [0] / [1]`;
* `nat n ↦ [k] ++ packBits W (natToBits n)` (`k` = number of limbs, base `2^W`, little endian);
* `base b v ↦ [|bs|] ++ packBits W bs` with `bs` the sort's `BitCodec` encoding;
* `opt`: `none ↦ [0]`, `some x ↦ [1] ++ x`; `sum`: `inl a ↦ [0] ++ a`, `inr b ↦ [1] ++ b`;
* `prod ↦` concatenation; `list l ↦ [l.length] ++` the concatenated elements; `tbl ↦ []` (tables
  have no finite encoding; lawfulness holds for `Ty.NoTbl` types).

The decoders read words of exactly `W` bits, requiring length words `< 2^W`.

Also defines the tagged-pair codecs for a wire interface (`wordSigmaCodec` for `Σ g, (dom g).denote`,
with `wordAnsCodec` for the query/answer pair), and the word-RAM macro tables of an operation table
(`opMacros`), a sampler table (`sampMacros`), and both together (`opSampMacros`), via
`RAMMacros.ofTable`.
-/

@[expose] public section

set_option autoImplicit false

namespace ReductionDsl

open MainSecurity (BitCodec RAMMacros natToBits bitsToNat packBits wordBits wordsFor)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Words -/

/-- Read one `W`-bit little-endian word. -/
def readWord (W : Nat) (bs : List Bool) : Option (Nat × List Bool) :=
  if bs.length < W then Option.none else Option.some (bitsToNat (bs.take W), bs.drop W)

/-- Read `n * W` bits as a list of raw bits (the payload of `n` words). -/
def readWordsBits (W n : Nat) (bs : List Bool) : Option (List Bool × List Bool) :=
  if bs.length < n * W then Option.none else Option.some (bs.take (n * W), bs.drop (n * W))

/-- Decode `n` consecutive elements with `dec`. -/
def decodeN {α : Type} (dec : List Bool → Option (α × List Bool)) :
    Nat → List Bool → Option (List α × List Bool)
  | 0, bs => Option.some ([], bs)
  | n + 1, bs => do
      let (x, r) ← dec bs
      let (xs, r') ← decodeN dec n r
      Option.some (x :: xs, r')

/-! ## 2. The word encoder and decoder on `Ty` -/

/-- **Word encoding** of a wire value (see the module docstring). -/
def Ty.wordEnc (W : Nat) [SigCodec S] : (t : Ty S) → t.denote → List Nat
  | .base b, v =>
      let bs := (SigCodec.codec b).encode v
      bs.length :: packBits W bs
  | .unit, _ => []
  | .bool, v => [if v then 1 else 0]
  | .nat, n => (packBits W (natToBits n)).length :: packBits W (natToBits n)
  | .opt _, Option.none => [0]
  | .opt t, Option.some a => 1 :: t.wordEnc W a
  | .prod t u, v => t.wordEnc W v.1 ++ u.wordEnc W v.2
  | .sum t _, Sum.inl a => 0 :: t.wordEnc W a
  | .sum _ u, Sum.inr b => 1 :: u.wordEnc W b
  | .list t, l => l.length :: l.flatMap (t.wordEnc W)
  | .tbl _, _ => []

/-- **Word decoder**: inverse of `Ty.wordEnc W` composed with `flatMap (wordBits W)`. -/
def Ty.wordDec (W : Nat) [SigCodec S] : (t : Ty S) → List Bool → Option (t.denote × List Bool)
  | .base b, bs => do
      let (n, r) ← readWord W bs
      let (payload, r') ← readWordsBits W (wordsFor W n) r
      let (v, _) ← (SigCodec.codec b).decode (payload.take n)
      Option.some (v, r')
  | .unit, bs => Option.some ((), bs)
  | .bool, bs => do
      let (k, r) ← readWord W bs
      if k = 0 then Option.some (false, r) else if k = 1 then Option.some (true, r) else Option.none
  | .nat, bs => do
      let (k, r) ← readWord W bs
      let (payload, r') ← readWordsBits W k r
      Option.some (bitsToNat payload, r')
  | .opt t, bs => do
      let (k, r) ← readWord W bs
      if k = 0 then Option.some (Option.none, r)
      else if k = 1 then do
        let (a, r') ← t.wordDec W r
        Option.some (Option.some a, r')
      else Option.none
  | .prod t u, bs => do
      let (a, r) ← t.wordDec W bs
      let (b, r') ← u.wordDec W r
      Option.some ((a, b), r')
  | .sum t u, bs => do
      let (k, r) ← readWord W bs
      if k = 0 then do
        let (a, r') ← t.wordDec W r
        Option.some (Sum.inl a, r')
      else if k = 1 then do
        let (b, r') ← u.wordDec W r
        Option.some (Sum.inr b, r')
      else Option.none
  | .list t, bs => do
      let (n, r) ← readWord W bs
      decodeN (t.wordDec W) n r
  | .tbl _, _ => Option.none

/-- **The word-aligned codec** at word size `w`: every chunk is one `max w 1`-bit word. -/
@[instance_reducible]
def Ty.wordCodec (w : Nat) [SigCodec S] (t : Ty S) : BitCodec t.denote where
  encode v := (t.wordEnc (max w 1) v).flatMap (wordBits (max w 1))
  decode := t.wordDec (max w 1)

/-! ## 3. Wire interface: tagged queries and answers -/

/-- Codec of a tagged query `⟨g, x⟩ : Σ g, (dom g).denote`: the tag word `tagEnc g`, then `x`. -/
@[instance_reducible]
def wordSigmaCodec (w : Nat) [SigCodec S] {Tag : Type} (dom : Tag → Ty S)
    (tagEnc : Tag → Nat) (tagDec : Nat → Option Tag) : BitCodec (Σ g : Tag, (dom g).denote) where
  encode q :=
    wordBits (max w 1) (tagEnc q.1) ++ @BitCodec.encode _ (Ty.wordCodec w (dom q.1)) q.2
  decode bs := do
    let (k, r) ← readWord (max w 1) bs
    let g ← tagDec k
    let (x, r') ← (dom g).wordDec (max w 1) r
    Option.some (⟨g, x⟩, r')

/-- Codec of a query/answer pair (what the RAM `query` instruction writes back): the query, then
the answer under the codomain's word codec. -/
@[instance_reducible]
def wordAnsCodec (w : Nat) [SigCodec S] {Tag : Type} (dom cod : Tag → Ty S)
    (tagEnc : Tag → Nat) (tagDec : Nat → Option Tag) :
    BitCodec (Σ q : (Σ g : Tag, (dom g).denote), (cod q.1).denote) where
  encode qa :=
    @BitCodec.encode _ (wordSigmaCodec w dom tagEnc tagDec) qa.1 ++
      @BitCodec.encode _ (Ty.wordCodec w (cod qa.1.1)) qa.2
  decode bs := do
    let (q, r) ← @BitCodec.decode _ (wordSigmaCodec w dom tagEnc tagDec) bs
    let (a, r') ← (cod q.1).wordDec (max w 1) r
    Option.some (⟨q, a⟩, r')

/-! ## 4. Macro tables of operation and sampler tables -/

/-- Macro table of an operation table: macro `enc o` decodes `(O.dom o).denote` with the word codec,
returns the word encoding of `O.eval o x`, and costs `O.cost o`. -/
def opMacros (w : Nat) [SigCodec S] (O : Ops S) (enc : O.Op → Nat) (dec : Nat → Option O.Op) :
    RAMMacros :=
  @RAMMacros.ofTable O.Op enc dec (fun o => (O.dom o).denote) (fun o => (O.cod o).denote)
    (fun o => Ty.wordCodec w (O.dom o)) (fun o => Ty.wordCodec w (O.cod o))
    (fun o x => pure (O.eval o x)) O.cost

/-- Macro table of a sampler table: macro `enc s` decodes `(X.sDom s).denote`, samples
`X.samp s x`, returns the word encoding of the sample, and costs `X.sCost s`. -/
def sampMacros (w : Nat) [SigCodec S] (X : Samplers S) (enc : X.Samp → Nat)
    (dec : Nat → Option X.Samp) : RAMMacros :=
  @RAMMacros.ofTable X.Samp enc dec (fun s => (X.sDom s).denote) (fun s => (X.sTy s).denote)
    (fun s => Ty.wordCodec w (X.sDom s)) (fun s => Ty.wordCodec w (X.sTy s)) X.samp X.sCost

/-- Combined macro table of an operation table `O` and a sampler table `X`: operations `Sum.inl o`,
samplers `Sum.inr s`, ids given by `enc` / `dec`. -/
def opSampMacros (w : Nat) [SigCodec S] (O : Ops S) (X : Samplers S)
    (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp)) : RAMMacros :=
  @RAMMacros.ofTable (O.Op ⊕ X.Samp) enc dec
    (fun i => (Sum.elim O.dom X.sDom i).denote) (fun i => (Sum.elim O.cod X.sTy i).denote)
    (fun i => Ty.wordCodec w (Sum.elim O.dom X.sDom i))
    (fun i => Ty.wordCodec w (Sum.elim O.cod X.sTy i))
    (fun i => match i with
      | Sum.inl o => fun x => pure (O.eval o x)
      | Sum.inr s => X.samp s)
    (Sum.elim O.cost X.sCost)

end ReductionDsl
