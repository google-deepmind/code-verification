/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core

/-!
# DSL → word-RAM compiler: shared interface (Phase R, Phase 2)

Untrusted. This file fixes the vocabulary shared by every Phase 2 helper (H4–H9): the run-time
value layout (`Repr`), the static frame (`FrameRepr`), relocatable code blocks (`Block`,
`Placed`), the frame discipline of a block (`FrameDiscipline`), the wire-level semantics of a `Comp` (`wireSpec`,
`wireEval`, `wireBridge`), the word-size side conditions (`ValFitsW`, `exprFitsW`,
`Comp.FitsW`) and the DSL size measure (`exprSize`, `compSize`).

## Layout (see `~/cv-worktrees/WORDRAM_TEAM.md`)

* Registers: `r = numRegs = 16`; `regHp` (heap pointer), `regFp` (frame base), the rest scratch.
* Memory: phase input at `mem[0 ..]` (written by `ramLoad`), the static frame at `fp ..`
  (one word per DSL variable / temporary), the bump heap at `hp ..` (never freed).
* Values (`Repr w enc hb hp mem t v x`: word `x` represents `v : t.denote`, every reachable cell
  lies in the heap window `[hb, hp)`; `hb` is a ghost heap base above the frame window):
  - `unit` ↦ `0`; `bool` ↦ `0/1`; `nat n` ↦ `n` (needs `Fits w n`);
  - `base b` ↦ pointer to a blob `[nbits, packBits w (enc b v)]`;
  - `prod` ↦ pointer to `[p₁, p₂]`; `opt` ↦ `0` for `none`, else pointer to `[payload]`;
    `sum` ↦ pointer to `[tag, payload]`;
  - `list` ↦ pointer to header `[len, cellPtr]`, cons cells `[head, next]` (so `take`/`len` are
    `O(1)` and prefixes share structure);
  - `tbl` ↦ pointer to a header `[default, root]` over a sparse persistent binary trie of depth
    `w` (index bits MSB first, absent subtrees `0`, leaves are one-cell boxes): `tconst` is `O(1)`,
    `tget` walks at most `w` levels, `tset` path-copies `O(w)` nodes.
* Because every reachable cell of a representation lies in `[hb, hp)`, writes at addresses `≥ hp`
  (fresh allocation) and to frame slots (`< hb`) never disturb existing representations
  (`Repr_mono` / `Repr_stable`, to be proved by H5).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Interface

open _root_.MainSecurity (RAMProgram RAMCfg Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec bits)
open OracleComp OracleSpec

/-! ## 1. Registers and layout constants -/

/-- Number of registers of every compiled program. -/
@[expose] def numRegs : Nat := 16

/-- Heap pointer register. -/
@[expose] def regHp : Fin numRegs := ⟨0, by decide⟩
/-- Frame base register. -/
@[expose] def regFp : Fin numRegs := ⟨1, by decide⟩

/-! ## 2. Value representation -/

/-- Follow `k` `next` links from cons cell `p` (`next` is the second word of a cell). -/
@[expose] def cellPtr (mem : Nat → Nat) : Nat → Nat → Nat
  | p, 0 => p
  | p, k + 1 => cellPtr mem (mem (p + 1)) k

/-- Sparse binary trie lookup: from node `p` with `d` index bits left (`i.testBit (d-1), …,
i.testBit 0`; a node is `[left, right]`, bit `0` goes left), the leaf box reached for index `i`,
or `none` if the path hits the absent pointer `0`. A leaf box is a single cell holding the value
word. -/
@[expose] def trieFind (mem : Nat → Nat) : Nat → Nat → Nat → Option Nat
  | 0, p, _ => if p = 0 then none else some p
  | d + 1, p, i => if p = 0 then none else trieFind mem d (mem (p + if i.testBit d then 1 else 0)) i

/-- Every present trie node on the path to index `i` (two cells; a leaf box one cell) lies in the
heap window `[hb, hp)`. -/
@[expose] def triePathBelow (mem : Nat → Nat) (hb hp : Nat) : Nat → Nat → Nat → Prop
  | 0, p, _ => p ≠ 0 → hb ≤ p ∧ p + 1 ≤ hp
  | d + 1, p, i => p ≠ 0 →
      hb ≤ p ∧ p + 2 ≤ hp ∧ triePathBelow mem hb hp d (mem (p + if i.testBit d then 1 else 0)) i

/-- The value word of table entry `i` for a table header `x = [default, root]`. -/
@[expose] def tblWord (w : Nat) (mem : Nat → Nat) (x i : Nat) : Nat :=
  match trieFind mem w (mem (x + 1)) i with
  | none => mem x
  | some b => mem b

/-- A blob at `p`: `mem[p] = |bs|` and `mem[p+1 ..]` packs `bs`, all inside `[hb, hp)`. -/
@[expose] def BlobAt (w : Nat) (mem : Nat → Nat) (hb hp p : Nat) (bs : List Bool) : Prop :=
  mem p = bs.length ∧ hb ≤ p ∧ p + 1 + wordsFor w bs.length ≤ hp ∧
    unpackWords w mem (p + 1) bs.length = bs

/-- **Value representation.** `Repr w enc hb hp mem t v x`: the word `x` represents `v : t.denote`
in `mem`, every cell reachable from `x` lies in the heap window `[hb, hp)` (so it is disjoint from
the static frame and the input region, which lie below `hb`, and from fresh allocations at `≥ hp`),
and every number fits a `w`-bit word. `0` is the null pointer (`hb > 0` in every use).
`enc` is the (statement-side, injective) bit encoding of abstract sorts. -/
@[expose] def Repr {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb hp : Nat)
    (mem : Nat → Nat) : (t : Ty S) → t.denote → Nat → Prop
  | .base b, v, x => 0 < x ∧ Fits w (enc b v).length ∧ BlobAt w mem hb hp x (enc b v)
  | .unit, _, x => x = 0
  | .bool, v, x => x = if v then 1 else 0
  | .nat, n, x => x = n ∧ Fits w n
  | .opt _, none, x => x = 0
  | .opt t, some a, x => 0 < x ∧ hb ≤ x ∧ x + 1 ≤ hp ∧ Repr w enc hb hp mem t a (mem x)
  | .prod t u, v, x =>
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ Repr w enc hb hp mem t v.1 (mem x) ∧
        Repr w enc hb hp mem u v.2 (mem (x + 1))
  | .sum t _, .inl a, x =>
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = 0 ∧ Repr w enc hb hp mem t a (mem (x + 1))
  | .sum _ u, .inr b, x =>
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = 1 ∧ Repr w enc hb hp mem u b (mem (x + 1))
  | .list t, l, x =>
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = l.length ∧ Fits w l.length ∧
        ∀ k (hk : k < l.length),
          hb ≤ cellPtr mem (mem (x + 1)) k ∧ cellPtr mem (mem (x + 1)) k + 2 ≤ hp ∧
          Repr w enc hb hp mem t (l.get ⟨k, hk⟩) (mem (cellPtr mem (mem (x + 1)) k))
  | .tbl t, m, x =>
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧
        ∀ i, Fits w i → triePathBelow mem hb hp w (mem (x + 1)) i ∧
          Repr w enc hb hp mem t (m i) (tblWord w mem x i)

/-! ## 3. Static frame -/

/-- Frame offsets of a context: `offs[k]` is the slot (relative to `fp`) of de Bruijn variable
`k`. -/
abbrev Slots := List Nat

/-- de Bruijn index of a variable. -/
@[expose] def varIdx {S : Sig} : {Γ : List (Ty S)} → {t : Ty S} → Var Γ t → Nat
  | _, _, .zero => 0
  | _, _, .succ v => varIdx v + 1

/-- **Frame representation**: each variable `k` of `ρ` is represented by the word in slot
`fp + offs[k]`. -/
@[expose] def FrameRepr {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb hp : Nat)
    (mem : Nat → Nat) (fp : Nat) : {Γ : List (Ty S)} → Env Γ → Slots → Prop
  | [], .nil, _ => True
  | t :: _, .cons v ρ, o :: offs =>
      Repr w enc hb hp mem t v (mem (fp + o)) ∧ FrameRepr w enc hb hp mem fp ρ offs
  | _ :: _, .cons _ _, [] => False

/-! ## 4. Relocatable blocks -/

/-- A relocatable code block: placed at instruction offset `o` it is `code o`, of length `len`
independent of `o` (jump targets inside are absolute, computed from `o`). -/
structure Block where
  len : Nat
  code : Nat → RAMProgram numRegs
  len_eq : ∀ o, (code o).length = len

/-- `p` contains block `b` at offset `o`. -/
@[expose] def Placed (p : RAMProgram numRegs) (o : Nat) (b : Block) : Prop :=
  ∀ k (hk : k < b.len), p[o + k]? = some ((b.code o)[k]'(by rw [b.len_eq]; exact hk))

/-! In-range execution (`runIn`, deadline form) and the block specifications (`CodeSpec`,
`BlockSpec`) live in `Computational.Proofs.WordRAM.RamLib.Run` / `.Spec` (H4); the DSL-level
`ExprSpec` / `CompSpec` are stated on top of them in `Compile/Spec.lean`. -/

/-! ## 5. Frame discipline -/

/-- The standard frame/heap discipline of an expression or computation block writing slot
`fp + dst` from frame `offs`, with (ghost) heap base `hb`: the result is represented in slot `dst`
(cells in `[hb, hp')`), the heap pointer grows by at most `T`, frame slots below `dst` and every
cell below the old `hp` outside the frame window `[fp + dst, fp + dst + room)` are unchanged (in
particular the whole old heap `[hb, hp)`), and the frame registers persist. -/
@[expose] def FrameDiscipline {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (hb dst room T : Nat) (c : RAMCfg numRegs) (v : t.denote) (c' : RAMCfg numRegs) : Prop :=
  let fp := c.data.regs regFp
  let hp := c.data.regs regHp
  let hp' := c'.data.regs regHp
  c'.data.regs regFp = fp ∧ hp ≤ hp' ∧ hp' ≤ hp + T ∧
  Repr w enc hb hp' c'.data.mem t v (c'.data.mem (fp + dst)) ∧
  (∀ a, a < hp → (a < fp + dst ∨ fp + dst + room ≤ a) → c'.data.mem a = c.data.mem a)

/-! ## 6. Wire-level semantics of `Comp` -/

section Wire

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- The wire challenger spec of an interface: one query per `(tag, argument)`, answered by a
value of the tag's codomain. A compiled reduction's `query` instruction asks this spec. -/
@[expose] def wireSpec (I : Iface S T) : OracleSpec (Σ g : I.Tag, (I.dom g).denote) :=
  fun gx => (I.cod gx.1).denote

/-- Coin queries forwarded as `.inl` queries of `unifSpec + wireSpec I`. -/
@[expose] def wireCoins (I : Iface S T) : QueryImpl unifSpec (OracleComp (unifSpec + wireSpec I)) :=
  fun u => (query (spec := unifSpec + wireSpec I) (.inl u) :
    OracleComp (unifSpec + wireSpec I) (unifSpec.Range u))

/-- **Wire-level semantics** of a `Comp`: samplers draw `.inl` coins, target queries are `.inr`
queries of `wireSpec I`. `wireBridge` maps it back onto `Comp.eval` (`wireEval_bridge`). -/
@[expose] def wireEval : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ →
    OracleComp (unifSpec + wireSpec I) t.denote
  | _, _, .ret e, ρ => pure (e.eval ρ)
  | _, _, .bind c k, ρ => wireEval c ρ >>= fun x => wireEval k (.cons x ρ)
  | _, _, .ite b c d, ρ => if b.eval ρ then wireEval c ρ else wireEval d ρ
  | _, _, .caseOpt e n s, ρ => match e.eval ρ with
    | Option.none => wireEval n ρ
    | Option.some x => wireEval s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval ρ with
    | Sum.inl x => wireEval l (.cons x ρ)
    | Sum.inr y => wireEval r (.cons y ρ)
  | _, _, .sample s e, ρ => simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ))
  | _, _, .query g e, ρ =>
    (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩) :
      OracleComp (unifSpec + wireSpec I) (I.cod g).denote)
  | _, _, .iter n e body, ρ => ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) n (e.eval ρ)
  | _, _, .findM K l p, ρ =>
    ReductionDsl.findML (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K)
  | _, _, .anyM K l p, ρ =>
    ReductionDsl.anyML (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K)
  | _, _, .mapM K l f, ρ =>
    ReductionDsl.mapML (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K)
  | _, _, .consumeFirstM K l p mk, ρ =>
    ReductionDsl.consumeFirstML (fun x => wireEval p (.cons x ρ)) (fun x => mk.eval (.cons x ρ))
      ((l.eval ρ).take K)
  | _, _, .foldM K l z f, ρ =>
    ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
      ((l.eval ρ).take K)

/-- **Answer predicate** of an interface: the target answers a compiled reduction is required to
handle (e.g. byte strings within the codec / `ℓ` length budget). Answers outside it make the RAM
fault (they need not fit a word); the real challenger only produces answers inside it (a
per-game lemma), so the guard is invisible at the top level. -/
abbrev AnsPred (I : Iface S T) : Type :=
  ∀ g : I.Tag, (I.dom g).denote → (I.cod g).denote → Prop

open Classical in
/-- Answer guard: forwards coins and wire queries unchanged, and fails (`OptionT` failure = fault)
on a wire answer outside `A`. -/
@[expose] noncomputable def ansGuard (I : Iface S T) (A : AnsPred I) :
    QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp (unifSpec + wireSpec I)))
  | .inl u => OptionT.lift (query (spec := unifSpec + wireSpec I) (.inl u) :
      OracleComp (unifSpec + wireSpec I) (unifSpec.Range u))
  | .inr ⟨g, x⟩ => do
      let y ← OptionT.lift (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
        OracleComp (unifSpec + wireSpec I) (I.cod g).denote)
      if A g x y then pure y else failure

/-- Guarded run of a (possibly faulting) wire-level computation: answers outside `A` fault. -/
@[expose] noncomputable def guardRun (I : Iface S T) (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    OracleComp (unifSpec + wireSpec I) (Option α) :=
  (simulateQ (ansGuard I A) oa).run >>= fun o => pure o.join

/-- Guarded wire-level semantics: `wireEval` with answers outside `A` faulting (`none`). -/
@[expose] noncomputable def wireEvalA (I : Iface S T) (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ) : OracleComp (unifSpec + wireSpec I) (Option t.denote) :=
  (simulateQ (ansGuard I A) (wireEval cm ρ)).run

/-- Guarded support: the results of `oa` reachable with every target answer inside `A`. -/
@[expose] def gsupp (I : Iface S T) (A : AnsPred I) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    Set α :=
  {x | some x ∈ support (simulateQ (ansGuard I A) oa).run}

/-- The bridge from the wire level back to the target: coins via `I.fwdU`, a wire query
`⟨g, x⟩` via `I.dec g x <$> query (I.enc g x)`. -/
@[expose] def wireBridge (I : Iface S T) : QueryImpl (unifSpec + wireSpec I) (OracleComp T)
  | .inl n => I.fwdU n
  | .inr ⟨g, x⟩ => I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _)

/-- **Bridge statement** (proved by H8 in `Compile/WireBridge.lean`): simulating the wire-level
semantics through `wireBridge` is `Comp.eval`. -/
@[expose] def WireBridgeSound (I : Iface S T) (O : Ops S) : Prop :=
  ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
    simulateQ (wireBridge I) (wireEval c ρ) = c.eval ρ

end Wire

/-! ## 7. Word-size side conditions (`NatsFit`) -/

section Fits

variable {S : Sig} {O : Ops S}

/-- Every number inside a value (nat leaves, list lengths, table entries at fitting indices)
fits a `w`-bit word. Abstract sorts are measured by their blob length. -/
@[expose] def ValFitsW (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) : (t : Ty S) → t.denote → Prop
  | .base b, v => Fits w (enc b v).length
  | .unit, _ => True
  | .bool, _ => True
  | .nat, n => Fits w n
  | .opt _, none => True
  | .opt t, some a => ValFitsW w enc t a
  | .prod t u, v => ValFitsW w enc t v.1 ∧ ValFitsW w enc u v.2
  | .sum t _, .inl a => ValFitsW w enc t a
  | .sum _ u, .inr b => ValFitsW w enc u b
  | .list t, l => Fits w l.length ∧ ∀ x ∈ l, ValFitsW w enc t x
  | .tbl t, m => ∀ i, Fits w i → ValFitsW w enc t (m i)

/-- Every value of an environment fits. -/
@[expose] def EnvFitsW (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) :
    {Γ : List (Ty S)} → Env Γ → Prop
  | [], .nil => True
  | t :: _, .cons v ρ => ValFitsW w enc t v ∧ EnvFitsW w enc ρ

/-- Width headroom factor of an `.op` node: `exprFitsW` requires
`Fits w (opFitsK * w * (O.ioW o x + 1))`, so that a macro call whose operand and result
occupy at most `opFitsK * (O.ioW o x + 1)` words has its bit lengths (`words * w`) fit a word
(the trusted `macro` instruction takes bit lengths in registers). -/
@[expose] def opFitsK : Nat := 16

/-- **`NatsFit` for an expression at environment `ρ`**: every static constant (literal, `mulK`
factor, loop bound) fits, every intermediate value that can grow (`add`, `mulK`, `cons`, `op`
results; values bound under binders) fits, recursively along the evaluation; an `.op o a` node
also needs the word-width headroom `Fits w (opFitsK * w * (O.ioW o x + 1))`. Shrinking
constructors (`sub`, `divK`, `modK`, `take`, `len`, projections) need nothing. -/
@[expose] def exprFitsW (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Env Γ → Prop
  | _, _, .var _, _ => True
  | _, _, .unit, _ => True
  | _, _, .bool _, _ => True
  | _, _, .nat n, _ => Fits w n
  | _, _, .add a b, ρ => exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ ∧ Fits w (a.eval ρ + b.eval ρ)
  | _, _, .sub a b, ρ => exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ
  | _, _, .mulK k a, ρ => Fits w k ∧ exprFitsW w enc a ρ ∧ Fits w (k * a.eval ρ)
  | _, _, .divK k a, ρ => Fits w k ∧ exprFitsW w enc a ρ
  | _, _, .modK k a, ρ => Fits w k ∧ exprFitsW w enc a ρ
  | _, _, .lt a b, ρ => exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ
  | _, _, .eqN a b, ρ => exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ
  | _, _, .not a, ρ => exprFitsW w enc a ρ
  | _, _, .and a b, ρ => exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ
  | _, _, .ite c a b, ρ =>
      exprFitsW w enc c ρ ∧ (if c.eval ρ then exprFitsW w enc a ρ else exprFitsW w enc b ρ)
  | _, _, .pair a b, ρ => exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ
  | _, _, .fst a, ρ => exprFitsW w enc a ρ
  | _, _, .snd a, ρ => exprFitsW w enc a ρ
  | _, _, .inl a, ρ => exprFitsW w enc a ρ
  | _, _, .inr a, ρ => exprFitsW w enc a ρ
  | _, _, .none, _ => True
  | _, _, .some a, ρ => exprFitsW w enc a ρ
  | _, _, .caseOpt e n s, ρ => exprFitsW w enc e ρ ∧ match e.eval ρ with
    | Option.none => exprFitsW w enc n ρ
    | Option.some x => exprFitsW w enc s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => exprFitsW w enc e ρ ∧ match e.eval ρ with
    | Sum.inl x => exprFitsW w enc l (.cons x ρ)
    | Sum.inr y => exprFitsW w enc r (.cons y ρ)
  | _, _, .letE e b, ρ => exprFitsW w enc e ρ ∧ exprFitsW w enc b (.cons (e.eval ρ) ρ)
  | _, _, .op o a, ρ => exprFitsW w enc a ρ ∧ ValFitsW w enc (O.cod o) (O.eval o (a.eval ρ)) ∧
      Fits w (opFitsK * w * (O.ioW o (a.eval ρ) + 1))
  | _, _, .nil, _ => True
  | _, _, .cons x l, ρ =>
      exprFitsW w enc x ρ ∧ exprFitsW w enc l ρ ∧ Fits w ((l.eval ρ).length + 1)
  | _, _, .len l, ρ => exprFitsW w enc l ρ
  | _, _, .take n l, ρ => exprFitsW w enc n ρ ∧ exprFitsW w enc l ρ
  | _, _, .appendL K a b, ρ => Fits w K ∧ exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ
  | _, _, .findB K l p, ρ => Fits w K ∧ exprFitsW w enc l ρ ∧
      ∀ x ∈ (l.eval ρ).take K, exprFitsW w enc p (.cons x ρ)
  | _, _, .anyB K l p, ρ => Fits w K ∧ exprFitsW w enc l ρ ∧
      ∀ x ∈ (l.eval ρ).take K, exprFitsW w enc p (.cons x ρ)
  | _, _, .mapB K l f, ρ => Fits w K ∧ exprFitsW w enc l ρ ∧
      ∀ x ∈ (l.eval ρ).take K, exprFitsW w enc f (.cons x ρ)
  | _, _, .foldrB K l z f, ρ => Fits w K ∧ exprFitsW w enc l ρ ∧ exprFitsW w enc z ρ ∧
      ∀ (j : Nat) (x : _), ((l.eval ρ).take K)[j]? = some x →
        exprFitsW w enc f (.cons x (.cons
          ((((l.eval ρ).take K).drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ)))
            (z.eval ρ)) ρ))
  | _, _, .tconst a, ρ => exprFitsW w enc a ρ
  | _, _, .tget m i, ρ => exprFitsW w enc m ρ ∧ exprFitsW w enc i ρ
  | _, _, .tset m i a, ρ => exprFitsW w enc m ρ ∧ exprFitsW w enc i ρ ∧ exprFitsW w enc a ρ

end Fits

/-! ## 8. DSL program size -/

section Size

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Syntactic size of an expression: one per node plus the bit length of every static constant
(literals, `mulK/divK/modK` factors, loop bounds). `ramProgramBits (compile e)` is bounded by
`c₂ · size · log(size)` (absolute jump targets cost `log` of the program length). -/
@[expose] def exprSize : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ => 1
  | _, _, .unit => 1
  | _, _, .bool _ => 1
  | _, _, .nat n => 1 + bits n
  | _, _, .add a b => 1 + (exprSize a) + (exprSize b)
  | _, _, .sub a b => 1 + (exprSize a) + (exprSize b)
  | _, _, .mulK k a => 1 + bits k + (exprSize a)
  | _, _, .divK k a => 1 + bits k + (exprSize a)
  | _, _, .modK k a => 1 + bits k + (exprSize a)
  | _, _, .lt a b => 1 + (exprSize a) + (exprSize b)
  | _, _, .eqN a b => 1 + (exprSize a) + (exprSize b)
  | _, _, .not a => 1 + (exprSize a)
  | _, _, .and a b => 1 + (exprSize a) + (exprSize b)
  | _, _, .ite c a b => 1 + (exprSize c) + (exprSize a) + (exprSize b)
  | _, _, .pair a b => 1 + (exprSize a) + (exprSize b)
  | _, _, .fst a => 1 + (exprSize a)
  | _, _, .snd a => 1 + (exprSize a)
  | _, _, .inl a => 1 + (exprSize a)
  | _, _, .inr a => 1 + (exprSize a)
  | _, _, .none => 1
  | _, _, .some a => 1 + (exprSize a)
  | _, _, .caseOpt e n s => 1 + (exprSize e) + (exprSize n) + (exprSize s)
  | _, _, .caseSum e l r => 1 + (exprSize e) + (exprSize l) + (exprSize r)
  | _, _, .letE e b => 1 + (exprSize e) + (exprSize b)
  | _, _, .op _ a => 1 + (exprSize a)
  | _, _, .nil => 1
  | _, _, .cons x l => 1 + (exprSize x) + (exprSize l)
  | _, _, .len l => 1 + (exprSize l)
  | _, _, .take n l => 1 + (exprSize n) + (exprSize l)
  | _, _, .appendL K a b => 1 + bits K + (exprSize a) + (exprSize b)
  | _, _, .findB K l p => 1 + bits K + (exprSize l) + (exprSize p)
  | _, _, .anyB K l p => 1 + bits K + (exprSize l) + (exprSize p)
  | _, _, .mapB K l f => 1 + bits K + (exprSize l) + (exprSize f)
  | _, _, .foldrB K l z f => 1 + bits K + (exprSize l) + (exprSize z) + (exprSize f)
  | _, _, .tconst a => 1 + (exprSize a)
  | _, _, .tget m i => 1 + (exprSize m) + (exprSize i)
  | _, _, .tset m i a => 1 + (exprSize m) + (exprSize i) + (exprSize a)

/-- Syntactic size of a computation (as `Expr.size`). -/
@[expose] def compSize : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e => 1 + (exprSize e)
  | _, _, .bind c k => 1 + (compSize c) + (compSize k)
  | _, _, .ite b c d => 1 + (exprSize b) + (compSize c) + (compSize d)
  | _, _, .caseOpt e n s => 1 + (exprSize e) + (compSize n) + (compSize s)
  | _, _, .caseSum e l r => 1 + (exprSize e) + (compSize l) + (compSize r)
  | _, _, .sample _ e => 1 + (exprSize e)
  | _, _, .query _ e => 1 + (exprSize e)
  | _, _, .iter n e body => 1 + bits n + (exprSize e) + (compSize body)
  | _, _, .findM K l p => 1 + bits K + (exprSize l) + (compSize p)
  | _, _, .anyM K l p => 1 + bits K + (exprSize l) + (compSize p)
  | _, _, .mapM K l f => 1 + bits K + (exprSize l) + (compSize f)
  | _, _, .consumeFirstM K l p mk => 1 + bits K + (exprSize l) + (compSize p) + (exprSize mk)
  | _, _, .foldM K l z f => 1 + bits K + (exprSize l) + (exprSize z) + (compSize f)

end Size

end Computational.Proofs.WordRAM.Compile.Interface
