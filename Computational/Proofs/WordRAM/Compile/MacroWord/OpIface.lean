/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import

/-!
# Operand serializer / result deserializer interface (op-call templates, H7)

**Not trusted.**

The op-call template (`OpCall.lean`) is generic over a serializer of the operand type and a
deserializer of the result type:

* `SerI w t`: query-free code of constant length that copies the heap value `v : t` rooted at `rR`
  to the word buffer at `rC` (`SerIPre → SerIPost`), writing `words v` words in a loose word image
  (`Ty.LooseWordEnc`), within `time v` steps; plus `vfits` (a represented value fits).
* `DesI w t`: query-free code of constant length that reads the loose word image `ws` of `v` at
  `rSB` and builds `v` in the fresh heap window `[hp, hp + alloc v)`, storing its root at `rR`
  (`DesIPre → DesIPost`), within `time v` steps. The result representation is stated for every
  heap base `hb' ≤ hp` (so the caller can merge the fresh window into its own heap window).

Both may clobber the scratch registers `Scratch = {rR rX rC rT rI rN rSB rD}` (2–6, 10–12); the
constants `rONE rZ rWR`, `regFp` and every register `≥ 13` are kept (the deserializer also moves
`regHp`). `serFlat` / `desFlat` are the instances for `tyFlat` types built from `ser_det` /
`des_det`; list and blob instances live in separate files.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits writeWords)
open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.OpIface

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp ValFitsW)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_vac)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree QFree.append
  QFree.cons QFree.nil isQuery)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN
  rSB rD navCode navSteps navStep copyLoop copyBody navFrom fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serCode serLen serTime
  SerPre SerPost ser_det basePre iteC serCode_length serSz det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode dstCode desAlloc desTime
  DesPre DesPost dst)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (des_det desCode_length desSz
  serSz_le desSz_le)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Scratch registers -/

/-- Registers a serializer / deserializer may clobber: `rR rX rC rT rI rN rSB rD`. -/
@[expose] def Scratch (i : Fin numRegs) : Prop := i.val ∈ [2, 3, 4, 5, 6, 10, 11, 12]

instance (i : Fin numRegs) : Decidable (Scratch i) := by unfold Scratch; infer_instance

/-- Registers a serializer may clobber: `Scratch` minus `rSB` (the scratch-stack base is kept). -/
@[expose] def SerScratch (i : Fin numRegs) : Prop := i.val ∈ [2, 3, 4, 5, 6, 10, 12]

instance (i : Fin numRegs) : Decidable (SerScratch i) := by unfold SerScratch; infer_instance

/-! ## 2. Contracts -/

/-- Entry of a serializer of `v : t` writing `n` words with a scratch stack of `stk` words: the
root of `v` is in `rR`, represented in the heap window `[hb, hp)`; the scratch stack
`[rSB, rSB + stk)` lies above `hp` and below the buffer at `rC`, which has room for `n` words. -/
@[expose] def SerIPre [SigCodec S] (w hb : Nat) (t : Ty S) (v : t.denote) (stk n : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
  c.data.regs regHp ≤ c.data.regs rSB ∧ c.data.regs rSB + stk ≤ c.data.regs rC ∧
  Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc hb (c.data.regs regHp) c.data.mem t v
    (c.data.regs rR) ∧
  Fits w (c.data.regs rC + n)

/-- Exit of a serializer: a loose word image `ws` of `v` (`n` words) is written at the old `rC`,
`rC` advanced by `n`; outside the scratch stack `[rSB, rSB + stk)` memory is exactly the old
memory with `ws` written; `rSB` and all non-`SerScratch` registers kept. -/
@[expose] def SerIPost [SigCodec S] (w : Nat) (t : Ty S) (v : t.denote) (stk n : Nat)
    (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws, t.LooseWordEnc w v ws ∧ ws.length = n ∧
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
@[expose] def DesIPost [SigCodec S] (w : Nat) (t : Ty S) (v : t.denote) (ws : List Nat) (n : Nat)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp + n ∧
  c'.data.regs rR = c.data.regs rR ∧
  c'.data.regs rSB = c.data.regs rSB + ws.length ∧
  (∀ hb', hb' ≤ c.data.regs regHp →
    Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc hb'
      (c.data.regs regHp + n) c'.data.mem t v (c'.data.mem (c.data.regs rR))) ∧
  (∀ a, a ≠ c.data.regs rR → (a < c.data.regs regHp ∨ c.data.regs regHp + n ≤ a) →
    c'.data.mem a = c.data.mem a) ∧
  ∀ i, ¬ Scratch i → i ≠ regHp → c'.data.regs i = c.data.regs i

/-- **Serializer of type `t`.** -/
structure SerI [SigCodec S] (w : Nat) (t : Ty S) where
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
    ∃ g, DetB (spec := spec) w M p o len (SerIPre w hb t v stk (words v)) g
      (SerIPost w t v stk (words v)) (time v)

/-- **Deserializer of type `t`.** -/
structure DesI [SigCodec S] (w : Nat) (t : Ty S) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  alloc : t.denote → Nat
  time : t.denote → Nat
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote) (ws : List Nat), ValFitsW w sEnc t v → t.LooseWordEnc w v ws →
    BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len (DesIPre w ws (alloc v)) g
      (DesIPost w t v ws (alloc v)) (time v)

/-! ## 3. Query-freeness of the flat (de)serializers -/

/-- A literal list of non-`query` instructions. -/
theorem qfree_lit {is : List (RAMInstr numRegs)} (h : is.all (fun i => !isQuery i) = true) :
    QFree is := by
  intro i hi
  have := List.all_eq_true.1 h i hi
  simpa using this

theorem qfree_navCode (π : List Bool) : QFree (navCode π) := by
  intro i hi
  simp only [navCode, navSteps, List.mem_cons, List.mem_flatMap] at hi
  rcases hi with rfl | ⟨b, -, hb⟩
  · rfl
  · cases b <;> simp only [navStep, List.mem_cons, List.not_mem_nil, or_false] at hb
    · subst hb; rfl
    · rcases hb with rfl | rfl <;> rfl

theorem qfree_copyLoop (o : Nat) : QFree (copyLoop o) := qfree_lit rfl

theorem qfree_basePre : QFree basePre := by
  intro i hi
  simp only [basePre, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem qfree_iteC (cnd : MainSecurity.RAMCond numRegs) (o : Nat)
    (E T : Nat → List (RAMInstr numRegs)) (hE : ∀ o, QFree (E o)) (hT : ∀ o, QFree (T o)) :
    QFree (iteC cnd o E T) := by
  unfold iteC
  exact QFree.cons rfl ((hE _).append (QFree.cons rfl (hT _)))

theorem qfree_serCode : ∀ (t : Ty S) (o : Nat) (π : List Bool), QFree (serCode t o π)
  | .unit, _, _ => QFree.nil
  | .bool, _, π => (qfree_navCode π).append (qfree_lit rfl)
  | .nat, _, π => (qfree_navCode π).append (qfree_lit rfl)
  | .base _, _, π => ((qfree_navCode π).append qfree_basePre).append (qfree_copyLoop _)
  | .opt t, _, π => (qfree_navCode π).append (qfree_iteC _ _ _ _
      (fun _ => (qfree_lit rfl).append (qfree_serCode t _ _)) (fun _ => qfree_lit rfl))
  | .sum t u, _, π => (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
      (fun _ => (qfree_lit rfl).append (qfree_serCode u _ _))
      (fun _ => (qfree_lit rfl).append (qfree_serCode t _ _))))
  | .prod t u, _, _ => (qfree_serCode t _ _).append (qfree_serCode u _ _)
  | .list _, _, _ => QFree.nil
  | .tbl _, _, _ => QFree.nil

theorem qfree_dstCode (ρ : List Bool) (b : Bool) : QFree (dstCode ρ b) := by
  unfold dstCode
  refine (qfree_navCode ρ).append ?_
  cases b <;> exact qfree_lit rfl

theorem qfree_desCode : ∀ (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool),
    QFree (desCode t o ρ b)
  | .unit, _, ρ, b => (qfree_dstCode ρ b).append (qfree_lit rfl)
  | .bool, _, ρ, b => (qfree_dstCode ρ b).append (qfree_lit rfl)
  | .nat, _, ρ, b => (qfree_dstCode ρ b).append (qfree_lit rfl)
  | .base _, _, ρ, b => (qfree_dstCode ρ b).append
      ((((qfree_lit rfl).append qfree_basePre).append (qfree_copyLoop _)).append (qfree_lit rfl))
  | .opt t, _, ρ, b => (qfree_dstCode ρ b).append ((qfree_lit rfl).append (qfree_iteC _ _ _ _
      (fun _ => (qfree_lit rfl).append (qfree_desCode t _ _ _)) (fun _ => qfree_lit rfl)))
  | .sum t u, _, ρ, b => (qfree_dstCode ρ b).append ((qfree_lit rfl).append (qfree_iteC _ _ _ _
      (fun _ => qfree_desCode u _ _ _) (fun _ => qfree_desCode t _ _ _)))
  | .prod t u, _, ρ, b => (qfree_dstCode ρ b).append ((qfree_lit rfl).append
      ((qfree_desCode t _ _ _).append (qfree_desCode u _ _ _)))
  | .list _, _, _, _ => QFree.nil
  | .tbl _, _, _, _ => QFree.nil

/-! ## 4. The flat instances -/

/-- A represented flat value fits. -/
theorem valFits_of_repr [SigCodec S] {w hb hp : Nat} {mem : Nat → Nat} :
    ∀ (t : Ty S), tyFlat t → ∀ (v : t.denote) (x : Nat),
      Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc hb hp mem t v x →
        ValFitsW w sEnc t v
  | .base _, _, _, _, hr => hr.2.1
  | .unit, _, _, _, _ => trivial
  | .bool, _, _, _, _ => trivial
  | .nat, _, _, _, hr => hr.2
  | .opt _, _, none, _, _ => trivial
  | .opt t, ht, some a, _, hr => valFits_of_repr t ht a _ hr.2.2.2
  | .prod t u, ht, _, _, hr =>
      ⟨valFits_of_repr t ht.1 _ _ hr.2.2.2.1, valFits_of_repr u ht.2 _ _ hr.2.2.2.2⟩
  | .sum t _, ht, .inl a, _, hr => valFits_of_repr t ht.1 a _ hr.2.2.2.2
  | .sum _ u, ht, .inr a, _, hr => valFits_of_repr u ht.2 a _ hr.2.2.2.2
  | .list _, ht, _, _, _ => ht.elim
  | .tbl _, ht, _, _, _ => ht.elim

/-- **Flat serializer instance** (`serCode t o []`). -/
@[expose] def serFlat [SigCodec S] (w : Nat) (hw : 0 < w) (t : Ty S) (ht : tyFlat t) : SerI w t where
  code o := serCode t o []
  len := serSz t []
  code_length o := serCode_length t o []
  qfree o := qfree_serCode t o []
  stk := 0
  words := serLen w t
  time v := serTime w t v []
  ok {ι spec _ _} M p o hb v hc := by
    refine det_param (spec := spec) (SerIPre w hb t v 0 (serLen w t v))
      (fun c => (c.data.regs regHp, c.data.regs rR))
      (fun a c => c.data.regs regHp = a.1 ∧ c.data.regs rR = a.2 ∧
        SerIPre w hb t v 0 (serLen w t v) c)
      (SerIPost w t v 0 (serLen w t v)) (fun c h => ⟨rfl, rfl, h⟩) (fun a => ?_)
    by_cases hH : Fits w a.1
    · obtain ⟨g, hg⟩ := ser_det (spec := spec) (M := M) (p := p) (hb := hb) (R := a.2) hw hH t ht
        o [] v hc
      refine ⟨g, DetB.len_eq (hg.mono' (fun c h => ?_) (fun c _ _ hq _ => ?_) le_rfl)
        (serCode_length t o [])⟩
      · obtain ⟨e1, e2, h1, h0, hwr, hle, hle', hr, hfit⟩ := h
        refine ⟨e2, h1, h0, hwr, e1 ▸ (by omega), trivial, ?_, hfit⟩
        rw [← e1]; simpa [navFrom, e2] using hr
      · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hq
        refine ⟨ws, h1, h2, fun a _ => by rw [h3], h4, h5 _ (by decide) (by decide) (by decide)
          (by decide), fun i hi => h5 i ?_ ?_ ?_ ?_⟩ <;>
          (rintro rfl; exact hi (by decide))
    · refine ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o (serSz t []) (serTime w t v [])
        id (fun c c' => _ → SerIPost w t v 0 (serLen w t v) c c')).mono' (fun c h => ?_)
        (fun _ _ _ h => h) le_rfl⟩
      obtain ⟨e1, -, -, -, -, hle, hle', -, hfit⟩ := h
      exact hH (e1 ▸ fits_mono hfit (by omega))

/-- **Flat deserializer instance** (`desCode t o [] false`, destination `rR`). -/
@[expose] def desFlat [SigCodec S] (w : Nat) (hw : 0 < w) (t : Ty S) (ht : tyFlat t) : DesI w t where
  code o := desCode t o [] false
  len := desSz t [] false
  code_length o := desCode_length t o [] false
  qfree o := qfree_desCode t o [] false
  alloc := desAlloc w t
  time v := desTime w t v [] false
  ok {ι spec _ _} M p o v ws hv he hc := by
    refine det_param (spec := spec) (DesIPre w ws (desAlloc w t v)) (fun c => c.data.regs rR)
      (fun R c => c.data.regs rR = R ∧ DesIPre w ws (desAlloc w t v) c)
      (DesIPost w t v ws (desAlloc w t v)) (fun c h => ⟨rfl, h⟩) (fun R => ?_)
    obtain ⟨g, hg⟩ := des_det (spec := spec) (M := M) (p := p) hw t ht o [] false R v ws hv he hc
    have hd : ∀ (mem : Nat → Nat), dst mem R [] false = R := fun _ => by simp [dst, navFrom]
    refine ⟨g, DetB.len_eq (hg.mono' (fun c h => ?_) (fun c _ _ hq e => ?_) le_rfl)
      (desCode_length t o [] false)⟩
    · obtain ⟨e, h1, h0, hwr, hlt, hsb, hds, hbuf, hfit⟩ := h
      exact { hR := e, one := h1, zero := h0, wr := hwr, nav := trivial,
              dlt := by rw [hd, ← e]; exact hlt, sb := hsb,
              dsb := by rw [hd, ← e]; exact hds, buf := hbuf, fit := hfit }
    · obtain ⟨q1, q2, q3, q4, q5⟩ := hq
      simp only [hd] at q3 q4
      subst e
      refine ⟨q1, q5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), q2, fun hb' hle => Des.Repr_lower hle t ht v _ q3, q4, fun i hi hh => q5 i ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh⟩ <;>
        (rintro rfl; exact hi (by decide))

/-! ## 5. Leaf instances -/

/-- Serializer of `unit` (no code, no words). -/
@[expose] def serUnit [SigCodec S] (w : Nat) (hw : 0 < w) : SerI (S := S) w .unit := serFlat w hw .unit trivial
/-- Serializer of `bool`. -/
@[expose] def serBool [SigCodec S] (w : Nat) (hw : 0 < w) : SerI (S := S) w .bool := serFlat w hw .bool trivial
/-- Serializer of `nat`. -/
@[expose] def serNat [SigCodec S] (w : Nat) (hw : 0 < w) : SerI (S := S) w .nat := serFlat w hw .nat trivial
/-- Serializer of a base sort `s`. -/
@[expose] def serBase [SigCodec S] (w : Nat) (hw : 0 < w) (s : S.Base) : SerI w (.base s) :=
  serFlat w hw (.base s) trivial
/-- Deserializer of `unit`. -/
@[expose] def desUnit [SigCodec S] (w : Nat) (hw : 0 < w) : DesI (S := S) w .unit := desFlat w hw .unit trivial
/-- Deserializer of `bool`. -/
@[expose] def desBool [SigCodec S] (w : Nat) (hw : 0 < w) : DesI (S := S) w .bool := desFlat w hw .bool trivial
/-- Deserializer of `nat`. -/
@[expose] def desNat [SigCodec S] (w : Nat) (hw : 0 < w) : DesI (S := S) w .nat := desFlat w hw .nat trivial
/-- Deserializer of a base sort `s`. -/
@[expose] def desBase [SigCodec S] (w : Nat) (hw : 0 < w) (s : S.Base) : DesI w (.base s) :=
  desFlat w hw (.base s) trivial

/-! ## 6. Code-size bounds -/

/-- Code size of the flat serializer: `tyNodes t * (2 * tyNodes t + 20)`. -/
theorem serFlat_len_le [SigCodec S] (w : Nat) (hw : 0 < w) (t : Ty S) (ht : tyFlat t) :
    (serFlat w hw t ht).len ≤ tyNodes t * (2 * tyNodes t + 20) := by
  have := serSz_le t 0 []
  simpa [serFlat, serSz] using this

/-- Code size of the flat deserializer: `tyNodes t * (2 * tyNodes t + 20)`. -/
theorem desFlat_len_le [SigCodec S] (w : Nat) (hw : 0 < w) (t : Ty S) (ht : tyFlat t) :
    (desFlat w hw t ht).len ≤ tyNodes t * (2 * tyNodes t + 20) := by
  have := desSz_le t 0 [] false
  simpa [desFlat, desSz] using this

end Computational.Proofs.WordRAM.Compile.MacroWord.OpIface
