/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Compose  -- proof-setup: allow-public-import

/-!
# Operand serializer / result deserializer interface for macro-call op code

**Not trusted.**

The macro-call `.op` template (`MacroExt.lean`) is generic over a serializer of the operand type
and a deserializer of the result type, each with an abstract word image:

* `SerI w enc t ImgD`: query-free code of constant length that copies the heap value `v : t`
  (represented with leaf encoding `enc`) rooted at `rR` to the word buffer at `rC`
  (`SerIPre → SerIPost`), writing `words v` words `ws` with `ImgD v ws`, within `time v` steps.
* `DesI w enc t ImgC`: query-free code of constant length that reads words `ws` with `ImgC v ws`
  at `rSB` and builds `v` in the fresh heap window `[hp, hp + alloc v)`, storing its root at `rR`
  (`DesIPre → DesIPost`), within `time v` steps. The result representation is stated for every
  heap base `hb' ≤ hp`.

Both may clobber the scratch registers `Scratch = {rR rX rC rT rI rN rSB rD}` (2–6, 10–12); the
constants `rONE rZ rWR`, `regFp` and every register `≥ 13` are kept (the deserializer also moves
`regHp`). No concrete instance is given here: the word images `ImgD` / `ImgC` are fixed by the
(still open) choice of macro table and its codecs.

Also: generic deterministic-block helpers (`det_param`, `DetB.len_eq`, `det_point`, `det_seq'`,
`blockAt_app`), word-buffer lemmas (`unpackWords_list`, `writeWords_in`, `writeWords_out`,
`packBits_length`), and `repr_valFitsW`.

Salvaged from `bf4b7760759` (`Compile/Templates/OpCall/{OpIface,Nav,Ser,Words,OpCall}.lean`),
with the fixed codec `sEnc` / `Ty.LooseWordEnc` replaced by `enc` and abstract images.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits writeWords wordsFor
  unpackWords wordBits packBits packBitsAux)
open ReductionDsl (Sig Ty)

namespace Computational.Proofs.WordRAM.Compile.MacroExtIface

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp ValFitsW Repr)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_vac det_seq QFree)
open OracleComp OracleSpec

/-! ## 1. Registers -/

abbrev rR : Fin numRegs := ⟨2, by decide⟩
abbrev rX : Fin numRegs := ⟨3, by decide⟩
abbrev rC : Fin numRegs := ⟨4, by decide⟩
abbrev rT : Fin numRegs := ⟨5, by decide⟩
abbrev rI : Fin numRegs := ⟨6, by decide⟩
abbrev rONE : Fin numRegs := ⟨7, by decide⟩
abbrev rZ : Fin numRegs := ⟨8, by decide⟩
abbrev rWR : Fin numRegs := ⟨9, by decide⟩
abbrev rN : Fin numRegs := ⟨10, by decide⟩
abbrev rSB : Fin numRegs := ⟨11, by decide⟩
abbrev rD : Fin numRegs := ⟨12, by decide⟩
abbrev rBuf : Fin numRegs := ⟨13, by decide⟩
abbrev rBits : Fin numRegs := ⟨14, by decide⟩
abbrev rOutL : Fin numRegs := ⟨15, by decide⟩

/-- Registers a serializer / deserializer may clobber: `rR rX rC rT rI rN rSB rD`. -/
@[expose] def Scratch (i : Fin numRegs) : Prop := i.val ∈ [2, 3, 4, 5, 6, 10, 11, 12]

instance (i : Fin numRegs) : Decidable (Scratch i) := by unfold Scratch; infer_instance

/-- Registers a serializer may clobber: `Scratch` minus `rSB` (the scratch-stack base is kept). -/
@[expose] def SerScratch (i : Fin numRegs) : Prop := i.val ∈ [2, 3, 4, 5, 6, 10, 12]

instance (i : Fin numRegs) : Decidable (SerScratch i) := by unfold SerScratch; infer_instance

/-! ## 2. Contracts -/

variable {S : Sig}

/-- Entry of a serializer of `v : t` writing `n` words with a scratch stack of `stk` words: the
root of `v` is in `rR`, represented in the heap window `[hb, hp)`; the scratch stack
`[rSB, rSB + stk)` lies above `hp` and below the buffer at `rC`, which has room for `n` words. -/
@[expose] def SerIPre (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb : Nat) (t : Ty S)
    (v : t.denote) (stk n : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
  c.data.regs regHp ≤ c.data.regs rSB ∧ c.data.regs rSB + stk ≤ c.data.regs rC ∧
  Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.regs rR) ∧
  Fits w (c.data.regs rC + n)

/-- Exit of a serializer: words `ws` with `Img v ws` (`n` words) are written at the old `rC`,
`rC` advanced by `n`; outside the scratch stack `[rSB, rSB + stk)` memory is exactly the old
memory with `ws` written; `rSB` and all non-`SerScratch` registers kept. -/
@[expose] def SerIPost {t : Ty S} (Img : t.denote → List Nat → Prop) (v : t.denote) (stk n : Nat)
    (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws, Img v ws ∧ ws.length = n ∧
    (∀ a, ¬ (c.data.regs rSB ≤ a ∧ a < c.data.regs rSB + stk) →
      c'.data.mem a = writeWords c.data.mem (c.data.regs rC) ws a) ∧
    c'.data.regs rC = c.data.regs rC + n ∧
    c'.data.regs rSB = c.data.regs rSB ∧
    ∀ i, ¬ SerScratch i → c'.data.regs i = c.data.regs i

/-- Entry of a deserializer reading `ws` at `rSB` and allocating `n` words; destination cell
`D = rR` below `hp`, disjoint from the input words. -/
@[expose] def DesIPre (w : Nat) (ws : List Nat) (n : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
  c.data.regs rR < c.data.regs regHp ∧
  c.data.regs rSB + ws.length ≤ c.data.regs regHp ∧
  (c.data.regs rR + 1 ≤ c.data.regs rSB ∨ c.data.regs rSB + ws.length ≤ c.data.regs rR) ∧
  (∀ i (hi : i < ws.length), c.data.mem (c.data.regs rSB + i) = ws[i]) ∧
  Fits w (c.data.regs regHp + n + 2)

/-- Exit of a deserializer: `v` is represented at `D = rR` (old) in the fresh window
`[hp, hp + n)`, `hp` advanced by `n`; `rR` kept, `rSB` advanced past `ws`; only `D` and the window
written; non-scratch registers other than `regHp` kept. -/
@[expose] def DesIPost (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S) (v : t.denote)
    (ws : List Nat) (n : Nat) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp + n ∧
  c'.data.regs rR = c.data.regs rR ∧
  c'.data.regs rSB = c.data.regs rSB + ws.length ∧
  (∀ hb', hb' ≤ c.data.regs regHp →
    Repr w enc hb' (c.data.regs regHp + n) c'.data.mem t v (c'.data.mem (c.data.regs rR))) ∧
  (∀ a, a ≠ c.data.regs rR → (a < c.data.regs regHp ∨ c.data.regs regHp + n ≤ a) →
    c'.data.mem a = c.data.mem a) ∧
  ∀ i, ¬ Scratch i → i ≠ regHp → c'.data.regs i = c.data.regs i

/-- **Serializer of type `t`** with word image `Img`. -/
structure SerI (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (Img : t.denote → List Nat → Prop) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  /-- Static scratch-stack size (words at `[rSB, rSB + stk)`). -/
  stk : Nat
  words : t.denote → Nat
  time : t.denote → Nat
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (v : t.denote), BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len (SerIPre w enc hb t v stk (words v)) g
      (SerIPost Img v stk (words v)) (time v)

/-- **Deserializer of type `t`** from word image `Img`. -/
structure DesI (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (Img : t.denote → List Nat → Prop) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  alloc : t.denote → Nat
  time : t.denote → Nat
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote) (ws : List Nat), ValFitsW w enc t v → Img v ws →
    BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len (DesIPre w ws (alloc v)) g
      (DesIPost w enc t v ws (alloc v)) (time v)

/-! ## 3. Deterministic-block helpers -/

section Generic

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}
    {w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- Split a precondition by a parameter `φ c`: a family of deterministic blocks, one per value
of the parameter, glues to one deterministic block. -/
theorem det_param {A : Type} {o len t : Nat} (Pre : RAMCfg r → Prop) (φ : RAMCfg r → A)
    (Pa : A → RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, ∃ g, DetB (spec := spec) w M p o len (Pa a) g
      (fun c c' => φ c = a → Q c c') t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t := by
  classical
  choose G hG using h
  refine ⟨fun c => G (φ c) c, ?_⟩
  refine ⟨fun c hc T hT => ?_, fun c hc c' hc' => ?_⟩
  · exact (hG (φ c)).run c ⟨hc.1, hPa c hc.2⟩ T hT
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (hG (φ c)).post c ⟨hc.1, hPa c hc.2⟩ c' hc'
    exact ⟨⟨h1, h2, h3 rfl⟩, h4⟩

/-- Rewrite the length of a block. -/
theorem DetB.len_eq {o len len' t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} (h : DetB (spec := spec) w M p o len Pre g Q t)
    (e : len = len') : DetB (spec := spec) w M p o len' Pre g Q t := e ▸ h

/-- Prove a deterministic block pointwise, one entry configuration at a time. -/
theorem det_point {o len t : Nat} (Pre : RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop)
    (h : ∀ c0, c0.pc = o → Pre c0 → ∃ g, DetB (spec := spec) w M p o len (fun c => c = c0) g
      (fun c c' => c = c0 → Q c c') t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t := by
  refine det_param (spec := spec) Pre id (fun a c => c = a ∧ Pre c) Q (fun c h => ⟨rfl, h⟩)
    (fun a => ?_)
  by_cases ha : a.pc = o ∧ Pre a
  · obtain ⟨g, hg⟩ := h a ha.1 ha.2
    exact ⟨g, hg.mono' (fun c h => h.1) (fun c _ h hq _ => hq h.1) le_rfl⟩
  · refine ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o len t id
      (fun c c' => id c = a → Q c c')).mono (fun c h => ⟨h.1, ?_⟩) (fun _ _ _ h => h) le_rfl⟩
    obtain ⟨hpc, rfl, hP⟩ := h
    exact ha ⟨hpc, hP⟩

/-- Sequencing of deterministic blocks without post-conditions, at a given offset equation. -/
theorem det_seq' {o la o' lb tA tB : Nat} {PreA PreB : RAMCfg r → Prop}
    {gA gB : RAMCfg r → RAMCfg r}
    (hA : DetB (spec := spec) w M p o la PreA gA (fun _ _ => True) tA)
    (hB : DetB (spec := spec) w M p o' lb PreB gB (fun _ _ => True) tB) (he : o + la = o')
    (hmid : ∀ c, c.pc = o → PreA c → PreB (gA c)) :
    DetB (spec := spec) w M p o (la + lb) PreA (fun c => gB (gA c)) (fun _ _ => True) (tA + tB) :=
  (det_seq hA (he ▸ hB) (fun c hpc hp _ => hmid c hpc hp)).mono' (fun _ h => h)
    (fun _ _ _ _ => trivial) le_rfl

end Generic

theorem blockAt_app {r : Nat} {p : RAMProgram r} {o n : Nat} {b₁ b₂ : List (RAMInstr r)}
    (h : BlockAt p o (b₁ ++ b₂)) (hn : b₁.length = n) : BlockAt p o b₁ ∧ BlockAt p (o + n) b₂ :=
  ⟨h.left, hn ▸ h.right⟩

/-! ## 4. Words and fits -/

theorem fits_mono {w a b : Nat} (h : Fits w b) (hab : a ≤ b) : Fits w a := by
  unfold Fits at *; omega

theorem fits_pos {w n : Nat} (h : Fits w n) (hn : 0 < n) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [Fits] at h; omega
  · exact hw

theorem wordsFor_mul' {W : Nat} (hW : 0 < W) (n : Nat) : wordsFor W (W * n) = n := by
  unfold wordsFor
  simp only [show ¬(W = 0) by omega, ite_false]
  have : W * n + W - 1 = (W - 1) + W * n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.mul_succ]; omega
  rw [this, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega)]
  simp

theorem flatMap_wordBits_length (W : Nat) (ws : List Nat) :
    (ws.flatMap (wordBits W)).length = ws.length * W := by
  induction ws with
  | nil => simp
  | cons x ws ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp only [wordBits, List.length_ofFn]
      omega

theorem range_flatMap_eq {W : Nat} (mem : Nat → Nat) (a : Nat) :
    ∀ (ws : List Nat), (∀ i (hi : i < ws.length), mem (a + i) = ws[i]) →
      (List.range ws.length).flatMap (fun i => wordBits W (mem (a + i))) = ws.flatMap (wordBits W)
  | [], _ => by simp
  | x :: ws, h => by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_map]
      have h0 := h 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      rw [Nat.add_zero, h0]
      congr 1
      have := range_flatMap_eq (W := W) mem (a + 1) ws (fun i hi => by
        have := h (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      rw [← this]
      congr 1
      funext i
      rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- Reading `W * ws.length` bits at `a`, where the words at `a` are `ws`. -/
theorem unpackWords_list {W : Nat} (hW : 0 < W) (mem : Nat → Nat) (a : Nat) (ws : List Nat)
    (h : ∀ i (hi : i < ws.length), mem (a + i) = ws[i]) :
    unpackWords W mem a (W * ws.length) = ws.flatMap (wordBits W) := by
  unfold unpackWords
  rw [wordsFor_mul' hW, range_flatMap_eq mem a ws h, List.take_of_length_le]
  rw [flatMap_wordBits_length, Nat.mul_comm]

theorem writeWords_in (mem : Nat → Nat) (a : Nat) (ws : List Nat) (i : Nat) (hi : i < ws.length) :
    writeWords mem a ws (a + i) = ws[i] := by
  simp [writeWords, hi, List.getD_eq_getElem?_getD]

theorem writeWords_out (mem : Nat → Nat) (a : Nat) (ws : List Nat) (x : Nat)
    (hx : x < a ∨ a + ws.length ≤ x) : writeWords mem a ws x = mem x := by
  unfold writeWords
  split
  · omega
  · rfl

theorem wordsFor_succ {w L : Nat} (hw : 0 < w) (hL : 0 < L) :
    wordsFor w L = wordsFor w (L - w) + 1 := by
  unfold wordsFor
  simp only [show ¬(w = 0) by omega, ite_false]
  by_cases hLw : w ≤ L
  · rw [show L + w - 1 = (L - w + w - 1) + w by omega, Nat.add_div_right _ hw]
  · rw [show L - w + w - 1 = w - 1 by omega, Nat.div_eq_of_lt (by omega : w - 1 < w)]
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)

theorem packBitsAux_length {w : Nat} (hw : 0 < w) :
    ∀ (k : Nat) (bs : List Bool), (packBitsAux w k bs).length = min k (wordsFor w bs.length)
  | 0, _ => by simp [packBitsAux]
  | k + 1, [] => by
      simp only [packBitsAux, List.length_nil, wordsFor, show ¬(w = 0) by omega, ite_false]
      rw [Nat.div_eq_of_lt (by omega)]
      simp
  | k + 1, b :: bs => by
      have e : packBitsAux w (k + 1) (b :: bs) =
          MainSecurity.bitsToNat ((b :: bs).take w) :: packBitsAux w k ((b :: bs).drop w) := rfl
      rw [e, List.length_cons, packBitsAux_length hw k, List.length_drop,
        wordsFor_succ hw (by simp : 0 < (b :: bs).length)]
      omega

/-- `packBits` produces `wordsFor w bs.length` words. -/
theorem packBits_length {w : Nat} (hw : 0 < w) (bs : List Bool) :
    (packBits w bs).length = wordsFor w bs.length := by
  unfold packBits
  rw [packBitsAux_length hw]
  exact Nat.min_self _

/-- `wordsFor` as ceiling division. -/
theorem wordsFor_mul_ge {w : Nat} (hw : 0 < w) (L : Nat) : L ≤ wordsFor w L * w := by
  unfold wordsFor
  simp only [show ¬(w = 0) by omega, ite_false]
  have := Nat.div_add_mod (L + w - 1) w
  have := Nat.mod_lt (L + w - 1) hw
  rw [Nat.mul_comm]
  omega

/-- A represented value fits. -/
theorem repr_valFitsW {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {hb hp : Nat}
    {mem : Nat → Nat} :
    ∀ (t : Ty S) (v : t.denote) (x : Nat), Repr w enc hb hp mem t v x → ValFitsW w enc t v
  | .base _, _, _, hr => hr.2.1
  | .unit, _, _, _ => trivial
  | .bool, _, _, _ => trivial
  | .nat, _, _, hr => hr.2
  | .opt _, none, _, _ => trivial
  | .opt t, some a, _, hr => repr_valFitsW t a _ hr.2.2.2
  | .prod t u, v, _, hr =>
      ⟨repr_valFitsW t v.1 _ hr.2.2.2.1, repr_valFitsW u v.2 _ hr.2.2.2.2⟩
  | .sum t _, .inl a, _, hr => repr_valFitsW t a _ hr.2.2.2.2
  | .sum _ u, .inr b, _, hr => repr_valFitsW u b _ hr.2.2.2.2
  | .list t, l, _, hr => by
      obtain ⟨-, -, -, -, h4, h5⟩ := hr
      refine ⟨h4, fun y hy => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact repr_valFitsW t _ _ (h5 k hk).2.2
  | .tbl t, m, _, hr => fun i hi => repr_valFitsW t (m i) _ (hr.2.2.2 i hi).2

end Computational.Proofs.WordRAM.Compile.MacroExtIface
