/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.OpIface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV  -- proof-setup: allow-public-import

/-!
# Serializer combinators (op-call templates, H12)

**Not trusted.**

Serializer instances (`OpIface.SerI`) for non-flat types, built from child instances:
`serProd` (saves the root on the scratch stack), `serOpt`, `serSum` (tag word, then the child),
and `serList` (a counted loop over the cells, cursor and count on the scratch stack). Code size is
the sum of the children's plus a constant; time is the children's times plus a constant per node
(per element for lists).
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits
  writeWords)
open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.SerComb

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append AgreeOn Repr_stable)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param writeWords_append
  writeWords_cons)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB
  rD fits_mono set_regs set_mem writeWords_nil)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out writeWords_in)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerI SerIPre SerIPost
  SerScratch qfree_lit)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Generic helpers -/

section Generic

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat} {w : Nat} {M : RAMMacros}
  {p : RAMProgram r}

/-- **Pointwise blocks.** It suffices to give a deterministic block for each single entry
configuration. -/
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

end Generic

theorem blockAt_app {r : Nat} {p : RAMProgram r} {o n : Nat} {b₁ b₂ : List (RAMInstr r)}
    (h : BlockAt p o (b₁ ++ b₂)) (hn : b₁.length = n) : BlockAt p o b₁ ∧ BlockAt p (o + n) b₂ :=
  ⟨h.left, hn ▸ h.right⟩

theorem writeWords_congr {m m' : Nat → Nat} (a : Nat) (ws : List Nat) (x : Nat)
    (h : ¬ (a ≤ x ∧ x < a + ws.length) → m x = m' x) : writeWords m a ws x = writeWords m' a ws x := by
  unfold writeWords
  split
  · rfl
  · exact h ‹_›

/-! ## 2. Products -/

/-- Prologue: push `rR`, then `rR := mem rR` (the first component). -/
@[expose] def prodP1 : List (RAMInstr numRegs) :=
  [.store rSB rR, .bin .add rSB rSB rONE, .load rR rR]

/-- Interlude: pop the root, then `rR := mem (root + 1)` (the second component). -/
@[expose] def prodP2 : List (RAMInstr numRegs) :=
  [.bin .sub rSB rSB rONE, .load rR rSB, .bin .add rR rR rONE, .load rR rR]

section Prod

variable [SigCodec S] {w : Nat} {t u : Ty S}

@[expose] def serProdCode (A : SerI w t) (B : SerI w u) (o : Nat) : List (RAMInstr numRegs) :=
  prodP1 ++ (A.code (o + 3) ++ (prodP2 ++ B.code (o + 3 + A.len + 4)))

theorem prodP1_facts (c : RAMCfg numRegs) (hne : c.data.regs rR ≠ c.data.regs rSB) :
    (execs prodP1 c).data.mem = Function.update c.data.mem (c.data.regs rSB) (c.data.regs rR) ∧
    (execs prodP1 c).data.regs rR = c.data.mem (c.data.regs rR) ∧
    (execs prodP1 c).data.regs rSB = c.data.regs rSB + c.data.regs rONE ∧
    (∀ i, i ≠ rR → i ≠ rSB → (execs prodP1 c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, fun i h1 h2 => ?_⟩ <;>
    simp +decide [prodP1, exec, set_regs, MainSecurity.RAMBinOp.eval, *]

theorem prodP2_facts (c : RAMCfg numRegs) :
    (execs prodP2 c).data.mem = c.data.mem ∧
    (execs prodP2 c).data.regs rR =
      c.data.mem (c.data.mem (c.data.regs rSB - c.data.regs rONE) + c.data.regs rONE) ∧
    (execs prodP2 c).data.regs rSB = c.data.regs rSB - c.data.regs rONE ∧
    (∀ i, i ≠ rR → i ≠ rSB → (execs prodP2 c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, fun i h1 h2 => ?_⟩ <;>
    simp +decide [prodP2, exec, set_regs, MainSecurity.RAMBinOp.eval, *]

open Computational.Proofs.WordRAM.Compile.Prims (execs_pc) in
theorem serProd_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : SerI w t) (B : SerI w u) (o hb : Nat) (v : (Ty.prod t u).denote)
    (hc : BlockAt p o (serProdCode A B o)) :
    ∃ g, DetB (spec := spec) w M p o (3 + (A.len + (4 + B.len)))
      (SerIPre w hb (.prod t u) v (max (A.stk + 1) B.stk) (A.words v.1 + B.words v.2)) g
      (SerIPost w (.prod t u) v (max (A.stk + 1) B.stk) (A.words v.1 + B.words v.2))
      (3 + (A.time v.1 + (4 + B.time v.2))) := by
  obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : prodP1.length = 3)
  obtain ⟨hAc, hrest⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨hP2, hBc⟩ := blockAt_app hrest (by rfl : prodP2.length = 4)
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (o + 3) hb v.1 hAc
  obtain ⟨gB, hB⟩ := B.ok (spec := spec) M p (o + 3 + A.len + 4) hb v.2 hBc
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  have hmA : A.stk + 1 ≤ max (A.stk + 1) B.stk := Nat.le_max_left _ _
  have hmB : B.stk ≤ max (A.stk + 1) B.stk := Nat.le_max_right _ _
  obtain ⟨h1, h0, hwr, hHS, hSC, hr, hfit⟩ := hpre
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hr
  obtain ⟨hR0, hbR, hRH, hr1, hr2⟩ := hr
  -- P1
  obtain ⟨c1, hc1⟩ : ∃ c1, execs prodP1 c0 = c1 := ⟨_, rfl⟩
  obtain ⟨m1e, r1R, r1SB, r1o⟩ := prodP1_facts c0 (by omega)
  rw [hc1] at m1e r1R r1SB r1o
  rw [h1] at r1SB
  have hsafe1 : SafeAll w prodP1 c0 := by
    simp +decide [prodP1, SafeAll, Safe, exec, MainSecurity.RAMBinOp.eval, h1]
    exact fits_mono hfit (by omega)
  have hD1 : DetB (spec := spec) w M p o 3 (fun c => c = c0) (execs prodP1) (fun _ _ => True) 3 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) prodP1 o hP1).mono'
      (fun c h => h ▸ hsafe1) (fun _ _ _ _ => trivial) le_rfl
  have hpc1 : c1.pc = o + 3 := by rw [← hc1, execs_pc, hpc]; rfl
  have hag1 : AgreeOn hb (c0.data.regs regHp) c0.data.mem c1.data.mem := fun a _ ha => by
    rw [m1e, Function.update_of_ne (by omega)]
  have hpreA : SerIPre w hb t v.1 A.stk (A.words v.1) c1 := by
    refine ⟨(r1o rONE (by decide) (by decide)).trans h1, (r1o rZ (by decide) (by decide)).trans h0,
      (r1o rWR (by decide) (by decide)).trans hwr, ?_, ?_, ?_, ?_⟩
    · rw [r1o regHp (by decide) (by decide), r1SB]; omega
    · rw [r1SB, r1o rC (by decide) (by decide)]; omega
    · rw [r1o regHp (by decide) (by decide), r1R]
      exact Repr_stable w sEnc hag1 t v.1 _ hr1
    · rw [r1o rC (by decide) (by decide)]; exact fits_mono hfit (by omega)
  have hA1 : DetB (spec := spec) w M p (o + 3) A.len (fun c => c = c1) gA
      (SerIPost w t v.1 A.stk (A.words v.1)) (A.time v.1) :=
    hA.mono' (fun c h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl
  -- A
  obtain ⟨c2, hc2⟩ : ∃ c2, gA c1 = c2 := ⟨_, rfl⟩
  obtain ⟨hpc2, ⟨wsA, encA, lenA, memA, rCA, rSBA, regsA⟩, -⟩ := hA.facts hpc1 hpreA
  rw [hc2] at hpc2 memA rCA rSBA regsA
  rw [r1SB] at memA rSBA
  rw [r1o rC (by decide) (by decide)] at memA rCA
  have hm2 : ∀ a, a < c0.data.regs rC → a ≠ c0.data.regs rSB + 1 → a < c0.data.regs rSB + 1 →
      c2.data.mem a = c0.data.mem a ∨ a = c0.data.regs rSB := by
    intro a h1a _ h3a
    rw [memA a (by omega), writeWords_out _ _ _ _ (Or.inl h1a), m1e]
    by_cases e : a = c0.data.regs rSB
    · exact Or.inr e
    · exact Or.inl (Function.update_of_ne e _ _)
  have m2SB : c2.data.mem (c0.data.regs rSB) = c0.data.regs rR := by
    rw [memA _ (by omega), writeWords_out _ _ _ _ (Or.inl (by omega)), m1e]; simp
  have m2R1 : c2.data.mem (c0.data.regs rR + 1) = c0.data.mem (c0.data.regs rR + 1) := by
    rcases hm2 (c0.data.regs rR + 1) (by omega) (by omega) (by omega) with h | h
    · exact h
    · omega
  have r2o : ∀ i, ¬ SerScratch i → i ≠ rSB → c2.data.regs i = c0.data.regs i := fun i hi hs => by
    rw [regsA i hi, r1o i (fun e => hi (e ▸ by decide)) hs]
  -- P2
  obtain ⟨c3, hc3⟩ : ∃ c3, execs prodP2 c2 = c3 := ⟨_, rfl⟩
  obtain ⟨m3e, r3R, r3SB, r3o⟩ := prodP2_facts c2
  rw [hc3] at m3e r3R r3SB r3o
  have h1' : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide)).trans h1
  rw [rSBA, h1', Nat.add_sub_cancel, m2SB, m2R1] at r3R
  rw [rSBA, h1', Nat.add_sub_cancel] at r3SB
  have hsafe2 : SafeAll w prodP2 c2 := by
    simp +decide [prodP2, SafeAll, Safe, exec, set_regs, MainSecurity.RAMBinOp.eval, h1', rSBA,
      m2SB]
    refine ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
  have hD2 : DetB (spec := spec) w M p (o + 3 + A.len) 4 (fun c => c = c2) (execs prodP2)
      (fun _ _ => True) 4 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) prodP2 _ hP2).mono'
      (fun c h => h ▸ hsafe2) (fun _ _ _ _ => trivial) le_rfl
  have hpc3 : c3.pc = o + 3 + A.len + 4 := by rw [← hc3, execs_pc, hpc2]; rfl
  have r3o' : ∀ i, ¬ SerScratch i → i ≠ rSB → c3.data.regs i = c0.data.regs i := fun i hi hs => by
    rw [r3o i (fun e => hi (e ▸ by decide)) hs, r2o i hi hs]
  have r3C : c3.data.regs rC = c0.data.regs rC + A.words v.1 := by
    rw [r3o rC (by decide) (by decide), rCA]
  have hag3 : AgreeOn hb (c0.data.regs regHp) c0.data.mem c3.data.mem := fun a _ ha => by
    rw [m3e]
    rcases hm2 a (by omega) (by omega) (by omega) with h | h
    · exact h
    · omega
  have hpreB : SerIPre w hb u v.2 B.stk (B.words v.2) c3 := by
    refine ⟨(r3o' rONE (by decide) (by decide)).trans h1,
      (r3o' rZ (by decide) (by decide)).trans h0, (r3o' rWR (by decide) (by decide)).trans hwr,
      ?_, ?_, ?_, ?_⟩
    · rw [r3o' regHp (by decide) (by decide), r3SB]; omega
    · rw [r3SB, r3C]; omega
    · rw [r3o' regHp (by decide) (by decide), r3R]
      exact Repr_stable w sEnc hag3 u v.2 _ hr2
    · rw [r3C]; exact fits_mono hfit (by omega)
  have hB3 : DetB (spec := spec) w M p (o + 3 + A.len + 4) B.len (fun c => c = c3) gB
      (SerIPost w u v.2 B.stk (B.words v.2)) (B.time v.2) :=
    hB.mono' (fun c h => h ▸ hpreB) (fun _ _ _ h => h) le_rfl
  -- B
  obtain ⟨c4, hc4⟩ : ∃ c4, gB c3 = c4 := ⟨_, rfl⟩
  obtain ⟨-, ⟨wsB, encB, lenB, memB, rCB, rSBB, regsB⟩, -⟩ := hB.facts hpc3 hpreB
  rw [hc4] at memB rCB rSBB regsB
  rw [r3SB, r3C] at memB
  -- chain
  have h23 := det_seq hD2 hB3 (fun c _ h _ => by rw [h, hc3])
  have h13 := det_seq hA1 h23 (fun c _ h _ => by rw [h, hc2])
  have h03 := det_seq hD1 h13 (fun c _ h _ => by rw [h, hc1])
  refine ⟨_, h03.mono' (fun c h => h) (fun c _ hc0 _ e => ?_) le_rfl⟩
  subst e
  show SerIPost w (.prod t u) v _ _ c (gB (execs prodP2 (gA (execs prodP1 c))))
  rw [hc1, hc2, hc3, hc4]
  refine ⟨wsA ++ wsB, ⟨wsA, wsB, rfl, encA, encB⟩, by simp [lenA, lenB], fun a ha => ?_, ?_, ?_,
    fun i hi => ?_⟩
  · rw [memB a (by omega), writeWords_append, lenA]
    refine writeWords_congr _ _ _ (fun _ => ?_)
    rw [m3e, memA a (by omega)]
    refine writeWords_congr _ _ _ (fun _ => ?_)
    rw [m1e, Function.update_of_ne (by omega)]
  · rw [rCB, r3C]; omega
  · rw [rSBB, r3SB]
  · by_cases hs : i = rSB
    · subst hs; rw [rSBB, r3SB]
    · rw [regsB i hi, r3o' i hi hs]

/-- **Product serializer.** Saves the root on the scratch stack across the first component. -/
@[expose] def serProd (A : SerI w t) (B : SerI w u) : SerI w (.prod t u) where
  code := serProdCode A B
  len := 3 + (A.len + (4 + B.len))
  code_length o := by simp [serProdCode, prodP1, prodP2, A.code_length, B.code_length]; omega
  qfree o := (qfree_lit rfl).append ((A.qfree _).append ((qfree_lit rfl).append (B.qfree _)))
  stk := max (A.stk + 1) B.stk
  words v := A.words v.1 + B.words v.2
  time v := 3 + (A.time v.1 + (4 + B.time v.2))
  ok {ι spec _ _} M p o hb v hc := serProd_ok (spec := spec) M p A B o hb v hc

end Prod

/-! ## 3. Tagged arms (options and sums) -/

/-- Arm prologue: push the tag register `k`, then `rR := mem (rR + j)` (the child). -/
@[expose] def armP (k j : Fin numRegs) : List (RAMInstr numRegs) :=
  [.store rC k, .bin .add rC rC rONE, .bin .add rR rR j, .load rR rR]

/-- A lone tag word `k`. -/
@[expose] def tagP (k : Fin numRegs) : List (RAMInstr numRegs) := [.store rC k, .bin .add rC rC rONE]

theorem armP_facts (k j : Fin numRegs) (hj : j ≠ rC) (c : RAMCfg numRegs)
    (hne : c.data.regs rR + c.data.regs j ≠ c.data.regs rC) :
    (execs (armP k j) c).data.mem = Function.update c.data.mem (c.data.regs rC) (c.data.regs k) ∧
    (execs (armP k j) c).data.regs rC = c.data.regs rC + c.data.regs rONE ∧
    (execs (armP k j) c).data.regs rR = c.data.mem (c.data.regs rR + c.data.regs j) ∧
    (∀ i, i ≠ rR → i ≠ rC → (execs (armP k j) c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, fun i h1 h2 => ?_⟩ <;>
    simp +decide [armP, exec, set_regs, MainSecurity.RAMBinOp.eval, *]

theorem tagP_facts (k : Fin numRegs) (c : RAMCfg numRegs) :
    (execs (tagP k) c).data.mem = Function.update c.data.mem (c.data.regs rC) (c.data.regs k) ∧
    (execs (tagP k) c).data.regs rC = c.data.regs rC + c.data.regs rONE ∧
    (∀ i, i ≠ rC → (execs (tagP k) c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, fun i h1 => ?_⟩ <;>
    simp +decide [tagP, exec, set_regs, MainSecurity.RAMBinOp.eval, *]

section Arm

variable [SigCodec S] {w : Nat}

/-- Transfer a serializer exit across a prologue touching only scratch registers other than
`rC`/`rSB` and no memory. -/
theorem serIPost_frame {t : Ty S} {v : t.denote} {stk n : Nat} {c c1 c' : RAMCfg numRegs}
    (hm : c1.data.mem = c.data.mem) (hC : c1.data.regs rC = c.data.regs rC)
    (hS : c1.data.regs rSB = c.data.regs rSB)
    (hr : ∀ i, ¬ SerScratch i → c1.data.regs i = c.data.regs i)
    (h : SerIPost w t v stk n c1 c') : SerIPost w t v stk n c c' := by
  obtain ⟨ws, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨ws, h1, h2, fun a ha => ?_, by rw [h4, hC], by rw [h5, hS], fun i hi => ?_⟩
  · rw [h3 a (by rw [hS]; exact ha), hm, hC]
  · rw [h6 i hi, hr i hi]

theorem serIPost_goto {t : Ty S} {v : t.denote} {stk n : Nat} {c c' : RAMCfg numRegs} (x : Nat)
    (h : SerIPost w t v stk n c c') :
    SerIPost w t v stk n (Computational.Proofs.WordRAM.RamLib.Instr.goto c x) c' := h

/-- **A tagged arm**: push tag `k` (value `kv`), then serialize the child `mem (rR + j)` with
`A`. -/
theorem ser_armK {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {t t' : Ty S} (A : SerI w t) (a : t.denote) (v' : t'.denote) (k j : Fin numRegs)
    (hj : j ≠ rC) (kv jv : Nat) (stk' : Nat) (hstk : A.stk ≤ stk')
    (o hb : Nat) (c0 : RAMCfg numRegs)
    (hc : BlockAt p o (armP k j ++ A.code (o + 4)))
    (hpre : c0.data.regs rONE = 1 ∧ c0.data.regs rZ = 0 ∧ c0.data.regs rWR = w ∧
      c0.data.regs regHp ≤ c0.data.regs rSB ∧ c0.data.regs rSB + stk' ≤ c0.data.regs rC ∧
      Fits w (c0.data.regs rC + (1 + A.words a)))
    (hkv : c0.data.regs k = kv) (hjv : c0.data.regs j = jv)
    (hx : c0.data.regs rR + jv < c0.data.regs regHp)
    (hr : Repr w sEnc hb (c0.data.regs regHp) c0.data.mem t a
      (c0.data.mem (c0.data.regs rR + jv)))
    (henc : ∀ ws, t.LooseWordEnc w a ws → t'.LooseWordEnc w v' (kv :: ws)) :
    ∃ g, DetB (spec := spec) w M p o (4 + A.len) (fun c => c = c0) g
      (fun c c' => c = c0 → SerIPost w t' v' stk' (1 + A.words a) c c') (4 + A.time a) := by
  obtain ⟨hP, hAc⟩ := blockAt_app hc (by rfl : (armP k j).length = 4)
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (o + 4) hb a hAc
  obtain ⟨h1, h0, hwr, hHS, hSC, hfit⟩ := hpre
  obtain ⟨c1, hc1⟩ : ∃ c1, execs (armP k j) c0 = c1 := ⟨_, rfl⟩
  obtain ⟨m1, r1C, r1R, r1o⟩ := armP_facts k j hj c0 (by omega)
  rw [hc1] at m1 r1C r1R r1o
  rw [h1] at r1C
  rw [hjv] at r1R
  have hsafe : SafeAll w (armP k j) c0 := by
    simp +decide [armP, SafeAll, Safe, exec, MainSecurity.RAMBinOp.eval, h1, hj]
    rw [hjv]
    exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
  have hD : DetB (spec := spec) w M p o 4 (fun c => c = c0) (execs (armP k j))
      (fun _ _ => True) 4 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (armP k j) o hP).mono'
      (fun c h => h ▸ hsafe) (fun _ _ _ _ => trivial) le_rfl
  have hag : AgreeOn hb (c0.data.regs regHp) c0.data.mem c1.data.mem := fun b _ hb' => by
    rw [m1, Function.update_of_ne (by omega)]
  have hpreA : SerIPre w hb t a A.stk (A.words a) c1 := by
    refine ⟨(r1o rONE (by decide) (by decide)).trans h1, (r1o rZ (by decide) (by decide)).trans h0,
      (r1o rWR (by decide) (by decide)).trans hwr, ?_, ?_, ?_, ?_⟩
    · rw [r1o regHp (by decide) (by decide), r1o rSB (by decide) (by decide)]; exact hHS
    · rw [r1o rSB (by decide) (by decide), r1C]; omega
    · rw [r1o regHp (by decide) (by decide), r1R]
      exact Repr_stable w sEnc hag t a _ hr
    · rw [r1C]; exact fits_mono hfit (by omega)
  have hA1 : DetB (spec := spec) w M p (o + 4) A.len (fun c => c = c1) gA
      (SerIPost w t a A.stk (A.words a)) (A.time a) :=
    hA.mono' (fun c h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl
  have h01 := det_seq hD hA1 (fun c _ h _ => by rw [h, hc1])
  refine ⟨_, h01.mono' (fun c h => h) (fun c _ hc0 hq e => ?_) le_rfl⟩
  subst e
  obtain ⟨-, ⟨ws, hen, hl, hm, hC, hS, hr'⟩⟩ := hq
  rw [hc1] at hm hC hS hr'
  rw [r1o rSB (by decide) (by decide), r1C] at hm
  rw [hc1]
  refine ⟨kv :: ws, henc ws hen, by simp [hl]; omega, fun b hb' => ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [hm b (by omega), writeWords_cons, m1, hkv]
  · rw [hC, r1C]; omega
  · rw [hS, r1o rSB (by decide) (by decide)]
  · rw [hr' i hi, r1o i (fun e => hi (e ▸ by decide)) (fun e => hi (e ▸ by decide))]

/-- **A lone tag word** `k` (value `kv`). -/
theorem ser_tagK {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {t' : Ty S} (v' : t'.denote) (k : Fin numRegs) (kv stk' o : Nat) (c0 : RAMCfg numRegs)
    (hc : BlockAt p o (tagP k))
    (h1 : c0.data.regs rONE = 1) (hSC : c0.data.regs rSB + stk' ≤ c0.data.regs rC)
    (hfit : Fits w (c0.data.regs rC + 1))
    (hkv : c0.data.regs k = kv) (henc : t'.LooseWordEnc w v' [kv]) :
    DetB (spec := spec) w M p o 2 (fun c => c = c0) (execs (tagP k))
      (fun c c' => c = c0 → SerIPost w t' v' stk' 1 c c') 2 := by
  have hsafe : SafeAll w (tagP k) c0 := by
    simp +decide [tagP, SafeAll, Safe, exec, MainSecurity.RAMBinOp.eval, h1]; exact hfit
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (tagP k) o hc).mono'
    (fun c h => h ▸ hsafe) (fun c _ _ _ e => ?_) le_rfl
  subst e
  obtain ⟨m1, r1C, r1o⟩ := tagP_facts k c
  refine ⟨[kv], henc, rfl, fun b _ => ?_, by rw [r1C, h1], r1o rSB (by decide),
    fun i hi => r1o i (fun e => hi (e ▸ by decide))⟩
  rw [m1, writeWords_cons, writeWords_nil, hkv]

end Arm

/-! ## 4. Options -/

section Opt

variable [SigCodec S] {w : Nat} {t : Ty S}

open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts)

@[expose] def serOptCode (A : SerI w t) (o : Nat) : List (RAMInstr numRegs) :=
  iteC (.eq rR rZ) o (fun o' => armP rONE rZ ++ A.code (o' + 4)) (fun _ => tagP rZ)

@[expose] def serOptWords (A : SerI w t) : (Ty.opt t).denote → Nat
  | none => 1
  | some a => 1 + A.words a

@[expose] def serOptTime (A : SerI w t) : (Ty.opt t).denote → Nat
  | none => 4
  | some a => 4 + A.time a + 2

open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds) in
open Computational.Proofs.WordRAM.Compile.MacroExtDet (det_ite_true det_ite_false) in
theorem serOpt_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : SerI w t) (o hb : Nat) (v : (Ty.opt t).denote) (hc : BlockAt p o (serOptCode A o)) :
    ∃ g, DetB (spec := spec) w M p o ((4 + A.len) + 2 + 2)
      (SerIPre w hb (.opt t) v A.stk (serOptWords A v)) g
      (SerIPost w (.opt t) v A.stk (serOptWords A v)) (serOptTime A v) := by
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hc
  have hEl : (armP rONE rZ ++ A.code (o + 1 + 4)).length = 4 + A.len := by
    simp [armP, A.code_length]; omega
  simp only [hEl] at hbr hj hT
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨h1, h0, hwr, hHS, hSC, hr, hfit⟩ := hpre
  cases v with
  | none =>
    have hR : c0.data.regs rR = 0 := hr
    have hT2 := ser_tagK (spec := spec) (M := M) (p := p) (w := w) (t' := .opt t) none rZ 0 A.stk
      _ (goto c0 (o + (4 + A.len) + 2)) hT h1 hSC (by simpa [serOptWords] using hfit) h0 rfl
    have hI := det_ite_true (.eq rR rZ) (Pre := fun c => c = c0) hbr hj hT2
      (fun c _ e => by subst e; simp [condHolds, hR, h0]) (fun c _ e => by rw [e])
    exact ⟨_, hI.mono' (fun _ h => h) (fun c _ e hq _ => by subst e; exact hq rfl)
      (by simp [serOptTime])⟩
  | some a =>
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hr
    obtain ⟨hR0, hbR, hRH, hra⟩ := hr
    obtain ⟨gE, hE2⟩ := ser_armK (spec := spec) (M := M) (p := p) (t' := .opt t) A a (some a) rONE rZ
      (by decide) 1 0 A.stk le_rfl (o + 1) hb (goto c0 (o + 1)) hE
      ⟨h1, h0, hwr, hHS, hSC, by simpa [serOptWords] using hfit⟩ h1 h0 (by simp; omega)
      (by simpa using hra) (fun ws h => ⟨ws, rfl, h⟩)
    have hI := det_ite_false (.eq rR rZ) (Pre := fun c => c = c0) hbr hj hE2
      (fun c _ e => by subst e; simp [condHolds, h0]; omega) (fun c _ e => by rw [e])
    exact ⟨_, hI.mono' (fun _ h => h) (fun c _ e hq _ => by subst e; exact hq rfl)
      (by simp [serOptTime])⟩

/-- **Option serializer**: tag word, then the child. -/
@[expose] def serOpt (A : SerI w t) : SerI w (.opt t) where
  code := serOptCode A
  len := (4 + A.len) + 2 + 2
  code_length o := by simp [serOptCode, iteC, armP, tagP, A.code_length]; omega
  qfree o := Computational.Proofs.WordRAM.Compile.MacroWord.OpIface.qfree_iteC _ _ _ _
    (fun _ => (qfree_lit rfl).append (A.qfree _)) (fun _ => qfree_lit rfl)
  stk := A.stk
  words := serOptWords A
  time := serOptTime A
  ok {ι spec _ _} M p o hb v hc := serOpt_ok (spec := spec) M p A o hb v hc

end Opt

/-! ## 5. Sums -/

/-- Load the tag word. -/
@[expose] def ldT : List (RAMInstr numRegs) := [.load rT rR]

theorem ldT_facts (c : RAMCfg numRegs) :
    (execs ldT c).data.mem = c.data.mem ∧
    (execs ldT c).data.regs rT = c.data.mem (c.data.regs rR) ∧
    (∀ i, i ≠ rT → (execs ldT c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, fun i h1 => ?_⟩ <;> simp +decide [ldT, exec, set_regs, *]

section Sum

variable [SigCodec S] {w : Nat} {t u : Ty S}

open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts)

/-- Load the tag, then branch: tag `≠ 0` (else-arm) serializes `inr` with `B`, tag `0`
(then-arm) serializes `inl` with `A`; the payload sits at `rR + 1`. -/
@[expose] def serSumCode (A : SerI w t) (B : SerI w u) (o : Nat) : List (RAMInstr numRegs) :=
  ldT ++ iteC (.eq rT rZ) (o + 1) (fun o' => armP rONE rONE ++ B.code (o' + 4))
    (fun o' => armP rZ rONE ++ A.code (o' + 4))

@[expose] def serSumWords (A : SerI w t) (B : SerI w u) : (Ty.sum t u).denote → Nat
  | .inl a => 1 + A.words a
  | .inr b => 1 + B.words b

@[expose] def serSumTime (A : SerI w t) (B : SerI w u) : (Ty.sum t u).denote → Nat
  | .inl a => 1 + (4 + A.time a + 2)
  | .inr b => 1 + (4 + B.time b + 2)

open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds) in
open Computational.Proofs.WordRAM.Compile.MacroExtDet (det_ite_true det_ite_false) in
theorem serSum_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : SerI w t) (B : SerI w u) (o hb : Nat) (v : (Ty.sum t u).denote)
    (hc : BlockAt p o (serSumCode A B o)) :
    ∃ g, DetB (spec := spec) w M p o (1 + ((4 + B.len) + 2 + (4 + A.len)))
      (SerIPre w hb (.sum t u) v (max A.stk B.stk) (serSumWords A B v)) g
      (SerIPost w (.sum t u) v (max A.stk B.stk) (serSumWords A B v)) (serSumTime A B v) := by
  obtain ⟨hL, hI⟩ := blockAt_app hc (by rfl : ldT.length = 1)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (armP rONE rONE ++ B.code (o + 1 + 1 + 4)).length = 4 + B.len := by
    simp [armP, B.code_length]; omega
  simp only [hEl] at hbr hj hT
  have hTl : (armP rZ rONE ++ A.code (o + 1 + (4 + B.len) + 2 + 4)).length = 4 + A.len := by
    simp [armP, A.code_length]; omega
  simp only [hTl] at hj
  refine det_point _ _ (fun c0 _ hpre => ?_)
  obtain ⟨h1, h0, hwr, hHS, hSC, hr, hfit⟩ := hpre
  obtain ⟨c1, hc1⟩ : ∃ c1, execs ldT c0 = c1 := ⟨_, rfl⟩
  obtain ⟨m1, r1T, r1o⟩ := ldT_facts c0
  rw [hc1] at m1 r1T r1o
  have hsafe : SafeAll w ldT c0 := by simp [ldT, SafeAll, Safe]
  have hD : DetB (spec := spec) w M p o 1 (fun c => c = c0) (execs ldT) (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) ldT o hL).mono'
      (fun c h => h ▸ hsafe) (fun _ _ _ _ => trivial) le_rfl
  have g1 : ∀ i, ¬ SerScratch i → c1.data.regs i = c0.data.regs i := fun i hi =>
    r1o i (fun e => hi (e ▸ by decide))
  have r1C : c1.data.regs rC = c0.data.regs rC := r1o rC (by decide)
  have r1S : c1.data.regs rSB = c0.data.regs rSB := r1o rSB (by decide)
  have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
  have r1H : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
  have h1' : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans h1
  have h0' : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans h0
  have hwr' : c1.data.regs rWR = w := (r1o rWR (by decide)).trans hwr
  have hHS' : c1.data.regs regHp ≤ c1.data.regs rSB := by rw [r1H, r1S]; exact hHS
  have hSC' : c1.data.regs rSB + max A.stk B.stk ≤ c1.data.regs rC := by rw [r1S, r1C]; exact hSC
  cases v with
  | inl a =>
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hr
    obtain ⟨-, -, hRH, hR1, hra⟩ := hr
    have hT1 : c1.data.regs rT = 0 := by rw [r1T, hR1]
    obtain ⟨gT, hT2⟩ := ser_armK (spec := spec) (M := M) (p := p) (t' := .sum t u) A a (.inl a)
      rZ rONE (by decide) 0 1 (max A.stk B.stk) (Nat.le_max_left _ _) _ hb
      (goto c1 (o + 1 + (4 + B.len) + 2)) hT
      ⟨h1', h0', hwr', hHS', hSC',
        (by rw [r1C]; exact hfit : Fits w (c1.data.regs rC + (1 + A.words a)))⟩ h0' h1'
      (by rw [r1R, r1H]; omega : c1.data.regs rR + 1 < c1.data.regs regHp)
      (by rw [r1H, m1, r1R]; exact hra :
        Repr w sEnc hb (c1.data.regs regHp) c1.data.mem t a (c1.data.mem (c1.data.regs rR + 1)))
      (fun ws h => ⟨ws, rfl, h⟩)
    have hI2 := det_ite_true (.eq rT rZ) (Pre := fun c => c = c1) hbr hj hT2
      (fun c _ e => by subst e; simp [condHolds, hT1, h0']) (fun c _ e => by rw [e])
    have h01 := det_seq hD hI2 (fun c _ h _ => by rw [h, hc1])
    refine ⟨_, h01.mono' (fun c h => h) (fun c _ e hq _ => ?_) (by simp [serSumTime])⟩
    subst e
    subst hc1
    exact serIPost_frame (c1 := goto (execs ldT c) (o + 1 + (4 + B.len) + 2)) m1 r1C r1S g1
      (hq.2 rfl)
  | inr b =>
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hr
    obtain ⟨-, -, hRH, hR1, hrb⟩ := hr
    have hT1 : c1.data.regs rT = 1 := by rw [r1T, hR1]
    obtain ⟨gE, hE2⟩ := ser_armK (spec := spec) (M := M) (p := p) (t' := .sum t u) B b (.inr b)
      rONE rONE (by decide) 1 1 (max A.stk B.stk) (Nat.le_max_right _ _) _ hb
      (goto c1 (o + 1 + 1)) hE
      ⟨h1', h0', hwr', hHS', hSC',
        (by rw [r1C]; exact hfit : Fits w (c1.data.regs rC + (1 + B.words b)))⟩ h1' h1'
      (by rw [r1R, r1H]; omega : c1.data.regs rR + 1 < c1.data.regs regHp)
      (by rw [r1H, m1, r1R]; exact hrb :
        Repr w sEnc hb (c1.data.regs regHp) c1.data.mem u b (c1.data.mem (c1.data.regs rR + 1)))
      (fun ws h => ⟨ws, rfl, h⟩)
    have hI2 := det_ite_false (.eq rT rZ) (Pre := fun c => c = c1) hbr hj hE2
      (fun c _ e => by subst e; simp [condHolds, hT1, h0']) (fun c _ e => by rw [e])
    have h01 := det_seq hD hI2 (fun c _ h _ => by rw [h, hc1])
    refine ⟨_, h01.mono' (fun c h => h) (fun c _ e hq _ => ?_) (by simp [serSumTime])⟩
    subst e
    subst hc1
    exact serIPost_frame (c1 := goto (execs ldT c) (o + 1 + 1)) m1 r1C r1S g1 (hq.2 rfl)

/-- **Sum serializer**: tag word, then the payload. -/
@[expose] def serSum (A : SerI w t) (B : SerI w u) : SerI w (.sum t u) where
  code := serSumCode A B
  len := 1 + ((4 + B.len) + 2 + (4 + A.len))
  code_length o := by simp [serSumCode, ldT, iteC, armP, A.code_length, B.code_length]; omega
  qfree o := (qfree_lit rfl).append
    (Computational.Proofs.WordRAM.Compile.MacroWord.OpIface.qfree_iteC _ _ _ _
      (fun _ => (qfree_lit rfl).append (B.qfree _)) (fun _ => (qfree_lit rfl).append (A.qfree _)))
  stk := max A.stk B.stk
  words := serSumWords A B
  time := serSumTime A B
  ok {ι spec _ _} M p o hb v hc := serSum_ok (spec := spec) M p A B o hb v hc

end Sum

end Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
