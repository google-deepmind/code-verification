/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-!
# Operand serializer / result deserializer interface (op-call templates, H7)

**Not trusted.**
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits writeWords)
open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.OpIface

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp ValFitsW)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_vac QFree QFree.append
  QFree.cons QFree.nil isQuery)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rC rONE rZ rWR rSB navCode navSteps
  navStep copyLoop navFrom fits_mono fne_of)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serCode serLen serTime ser_det
  basePre iteC serCode_length serSz det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode dstCode desAlloc desTime dst)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (des_det desCode_length desSz
  serSz_le desSz_le)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open OracleComp OracleSpec

variable {S : Sig}

local notation "fne" => fne_of rfl

/-- Registers a serializer / deserializer may clobber: `rR rX rC rT rI rN rSB rD`. -/
@[expose] def Scratch (i : Fin numRegs) : Prop := i.val ∈ [2, 3, 4, 5, 6, 10, 11, 12]

instance (i : Fin numRegs) : Decidable (Scratch i) := by unfold Scratch; infer_instance

/-- Registers a serializer may clobber: `Scratch` minus `rSB`. -/
@[expose] def SerScratch (i : Fin numRegs) : Prop := i.val ∈ [2, 3, 4, 5, 6, 10, 12]

instance (i : Fin numRegs) : Decidable (SerScratch i) := by unfold SerScratch; infer_instance

theorem not_serScratch_of {i : Fin numRegs} (h : decide (SerScratch i) = false) : ¬ SerScratch i :=
  of_decide_eq_false h

theorem not_scratch_of {i : Fin numRegs} (h : decide (Scratch i) = false) : ¬ Scratch i :=
  of_decide_eq_false h

theorem ne_of_not_serScratch {i r : Fin numRegs} (hi : ¬ SerScratch i)
    (hr : decide (SerScratch r) = true) : i ≠ r :=
  fun e => hi (e ▸ of_decide_eq_true hr)

theorem ne_of_not_scratch {i r : Fin numRegs} (hi : ¬ Scratch i)
    (hr : decide (Scratch r) = true) : i ≠ r :=
  fun e => hi (e ▸ of_decide_eq_true hr)

/-- Entry of a serializer of `v : t` writing `n` words with scratch stack of `stk` words. -/
@[expose] def SerIPre [SigCodec S] (w hb : Nat) (t : Ty S) (v : t.denote) (stk n : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
  c.data.regs regHp ≤ c.data.regs rSB ∧ c.data.regs rSB + stk ≤ c.data.regs rC ∧
  Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc hb (c.data.regs regHp) c.data.mem t v
    (c.data.regs rR) ∧
  Fits w (c.data.regs rC + n)

/-- Exit of a serializer. -/
@[expose] def SerIPost [SigCodec S] (w : Nat) (t : Ty S) (v : t.denote) (stk n : Nat)
    (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws, t.LooseWordEnc w v ws ∧ ws.length = n ∧
    (∀ a, ¬ (c.data.regs rSB ≤ a ∧ a < c.data.regs rSB + stk) →
      c'.data.mem a = writeWords c.data.mem (c.data.regs rC) ws a) ∧
    c'.data.regs rC = c.data.regs rC + n ∧
    c'.data.regs rSB = c.data.regs rSB ∧
    ∀ i, ¬ SerScratch i → c'.data.regs i = c.data.regs i

/-- Entry of a deserializer reading `ws` at `rSB` and allocating `n` words. -/
@[expose] def DesIPre (w : Nat) (ws : List Nat) (n : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
  c.data.regs rR < c.data.regs regHp ∧
  c.data.regs rSB + ws.length ≤ c.data.regs regHp ∧
  (c.data.regs rR + 1 ≤ c.data.regs rSB ∨ c.data.regs rSB + ws.length ≤ c.data.regs rR) ∧
  (∀ i (hi : i < ws.length), c.data.mem (c.data.regs rSB + i) = ws[i]) ∧
  Fits w (c.data.regs regHp + n + 2)

/-- Exit of a deserializer. -/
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

/-- A literal list of non-`query` instructions. -/
theorem qfree_lit {is : List (RAMInstr numRegs)} (h : is.all (fun i => !isQuery i) = true) :
    QFree is := fun i hi => by simpa only [Bool.not_eq_true'] using List.all_eq_true.1 h i hi

theorem qfree_navCode (π : List Bool) : QFree (navCode π) := by
  intro i hi
  simp only [navCode, navSteps, List.mem_cons, List.mem_flatMap] at hi
  rcases hi with rfl | ⟨b, -, hb⟩
  · rfl
  · cases b <;> simp only [navStep, List.mem_cons, List.not_mem_nil, or_false] at hb
    · subst hb; rfl
    · rcases hb with rfl | rfl <;> rfl

theorem qfree_iteC (cnd : MainSecurity.RAMCond numRegs) (o : Nat)
    (E T : Nat → List (RAMInstr numRegs)) (hE : ∀ o, QFree (E o)) (hT : ∀ o, QFree (T o)) :
    QFree (iteC cnd o E T) :=
  QFree.cons rfl ((hE _).append (QFree.cons rfl (hT _)))

theorem qfree_serCode : ∀ (t : Ty S) (o : Nat) (π : List Bool), QFree (serCode t o π)
  | .unit, _, _ | .list _, _, _ | .tbl _, _, _ => QFree.nil
  | .bool, _, π | .nat, _, π => (qfree_navCode π).append (qfree_lit rfl)
  | .base _, _, π => ((qfree_navCode π).append (by ram_qfree [basePre])).append (qfree_lit rfl)
  | .opt t, _, π => (qfree_navCode π).append (qfree_iteC _ _ _ _
      (fun _ => (qfree_lit rfl).append (qfree_serCode t _ _)) (fun _ => qfree_lit rfl))
  | .sum t u, _, π => (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
      (fun _ => (qfree_lit rfl).append (qfree_serCode u _ _))
      (fun _ => (qfree_lit rfl).append (qfree_serCode t _ _))))
  | .prod t u, _, _ => (qfree_serCode t _ _).append (qfree_serCode u _ _)

theorem qfree_desCode : ∀ (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool),
    QFree (desCode t o ρ b)
  | .unit, _, ρ, b | .bool, _, ρ, b | .nat, _, ρ, b =>
      ((qfree_navCode ρ).append (by cases b <;> exact qfree_lit rfl)).append (qfree_lit rfl)
  | .base _, _, ρ, b =>
      ((qfree_navCode ρ).append (by cases b <;> exact qfree_lit rfl)).append
        ((((qfree_lit rfl).append (by ram_qfree [basePre])).append (qfree_lit rfl)).append (qfree_lit rfl))
  | .opt t, _, ρ, b =>
      ((qfree_navCode ρ).append (by cases b <;> exact qfree_lit rfl)).append
        ((qfree_lit rfl).append (qfree_iteC _ _ _ _
          (fun _ => (qfree_lit rfl).append (qfree_desCode t _ _ _)) (fun _ => qfree_lit rfl)))
  | .sum t u, _, ρ, b =>
      ((qfree_navCode ρ).append (by cases b <;> exact qfree_lit rfl)).append
        ((qfree_lit rfl).append (qfree_iteC _ _ _ _
          (fun _ => qfree_desCode u _ _ _) (fun _ => qfree_desCode t _ _ _)))
  | .prod t u, _, ρ, b =>
      ((qfree_navCode ρ).append (by cases b <;> exact qfree_lit rfl)).append
        ((qfree_lit rfl).append ((qfree_desCode t _ _ _).append (qfree_desCode u _ _ _)))
  | .list _, _, _, _ | .tbl _, _, _, _ => QFree.nil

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
    · obtain ⟨g, hg⟩ := ser_det (spec := spec) (M := M) (p := p) (hb := hb) (R := a.2) hw hH t ht o [] v hc
      refine ⟨g, DetB.len_eq (hg.mono' (fun c h => ?_) (fun c _ _ hq _ => ?_) le_rfl) (serCode_length t o [])⟩
      · obtain ⟨e1, e2, h1, h0, hwr, hle, hle', hr, hfit⟩ := h
        exact ⟨e2, h1, h0, hwr, e1 ▸ (by omega), trivial, by rw [← e1, ← e2]; exact hr, hfit⟩
      · obtain ⟨ws, h1, h2, h3, h4, h5⟩ := hq
        exact ⟨ws, h1, h2, fun a _ => by rw [h3], h4, h5 _ fne fne fne fne,
          fun i hi => h5 i (ne_of_not_serScratch hi rfl) (ne_of_not_serScratch hi rfl)
            (ne_of_not_serScratch hi rfl) (ne_of_not_serScratch hi rfl)⟩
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
    have hd : ∀ (mem : Nat → Nat), dst mem R [] false = R := fun _ => Nat.add_zero R
    refine ⟨g, DetB.len_eq (hg.mono' (fun c h => ?_) (fun c _ _ hq e => ?_) le_rfl) (desCode_length t o [] false)⟩
    · obtain ⟨e, h1, h0, hwr, hlt, hsb, hds, hbuf, hfit⟩ := h
      exact { hR := e, one := h1, zero := h0, wr := hwr, nav := trivial,
              dlt := by rw [hd, ← e]; exact hlt, sb := hsb,
              dsb := by rw [hd, ← e]; exact hds, buf := hbuf, fit := hfit }
    · obtain ⟨q1, q2, q3, q4, q5⟩ := hq
      simp only [hd] at q3 q4; subst e
      exact ⟨q1, q5 _ fne fne fne fne fne fne fne fne, q2, fun hb' hle => Des.Repr_lower hle t ht v _ q3, q4,
        fun i hi hh => q5 i (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl)
          (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl)
          (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl) hh⟩

/-- Code size of the flat serializer: `tyNodes t * (2 * tyNodes t + 20)`. -/
theorem serFlat_len_le [SigCodec S] (w : Nat) (hw : 0 < w) (t : Ty S) (ht : tyFlat t) :
    (serFlat w hw t ht).len ≤ tyNodes t * (2 * tyNodes t + 20) := by
  simpa only [serFlat, serSz, List.length_nil, Nat.mul_zero, Nat.zero_add] using serSz_le t 0 []

/-- Code size of the flat deserializer: `tyNodes t * (2 * tyNodes t + 20)`. -/
theorem desFlat_len_le [SigCodec S] (w : Nat) (hw : 0 < w) (t : Ty S) (ht : tyFlat t) :
    (desFlat w hw t ht).len ≤ tyNodes t * (2 * tyNodes t + 20) := by
  simpa only [desFlat, desSz, List.length_nil, Nat.mul_zero, Nat.zero_add] using desSz_le t 0 [] false

end Computational.Proofs.WordRAM.Compile.MacroWord.OpIface
