/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb  -- proof-setup: allow-public-import

/-!
# List serializer combinator (op-call templates, H12)

**Not trusted.**

`serList A` serializes a heap list (header `[len, first]`, cells `[head, next]`) as
`len :: ws₀ ++ … ++ ws_{len-1}`, each `wsᵢ` written by the element serializer `A`. A counted loop
(`LoopV.det_loopK`) keeps the count in `rN` and the cursor in `rT` at the loop head, and saves both
on the scratch stack (2 words) across the element serializer. Time
`5 + Σᵢ (A.time lᵢ + 14) + 1`; code `5 + (6 + (A.len + 6)) + 2` words; stack `A.stk + 2`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits
  writeWords)
open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.SerList

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr cellPtr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_stable
  execs_pc)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc writeWords_append
  writeWords_cons)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB
  rD fits_mono set_regs set_mem writeWords_nil)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerI SerIPre SerIPost
  SerScratch qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app
  writeWords_congr)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Arithmetic helpers -/

theorem cellPtr_succ (mem : Nat → Nat) (p j : Nat) :
    cellPtr mem p (j + 1) = mem (cellPtr mem p j + 1) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => exact ih (mem (p + 1))

theorem sum_take_le {α : Type} (f : α → Nat) (l : List α) (j : Nat) :
    ((l.take j).map f).sum ≤ (l.map f).sum := by
  conv_rhs => rw [← List.take_append_drop j l]
  rw [List.map_append, List.sum_append]; omega

theorem sum_take_succ {α : Type} (f : α → Nat) (l : List α) (j : Nat) (hj : j < l.length) :
    ((l.take (j + 1)).map f).sum = ((l.take j).map f).sum + f l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    List.sum_append]; simp

/-- Body time of the iteration with `k` iterations left after it (element `l[len-1-k]`). -/
@[expose] def tBL {α : Type} (f : α → Nat) (l : List α) (k : Nat) : Nat :=
  6 + ((l.reverse[k]?.map f).getD 0 + 6)

theorem loopT_tBL {α : Type} (f : α → Nat) (l : List α) :
    loopT (tBL f l) l.length = (l.map fun a => f a + 14).sum + 1 := by
  unfold loopT tBL
  congr 1
  rw [← List.sum_reverse (l.map _), ← List.map_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem (by simpa using h1 : i < l.reverse.length)]
  omega

/-! ## 2. Straight-line pieces -/

/-- Prologue: `rN := len`, push `len`, `rT := first`. -/
@[expose] def preL : List (RAMInstr numRegs) :=
  [.load rN rR, .store rC rN, .bin .add rC rC rONE, .bin .add rT rR rONE, .load rT rT]

/-- Before the element: push cursor and `count - 1`, `rR := head`. -/
@[expose] def bodyP1 : List (RAMInstr numRegs) :=
  [.store rSB rT, .bin .add rSB rSB rONE, .bin .sub rN rN rONE, .store rSB rN,
    .bin .add rSB rSB rONE, .load rR rT]

/-- After the element: pop count into `rN`, pop cursor, `rT := next`. -/
@[expose] def bodyP2 : List (RAMInstr numRegs) :=
  [.bin .sub rSB rSB rONE, .load rN rSB, .bin .sub rSB rSB rONE, .load rT rSB,
    .bin .add rT rT rONE, .load rT rT]

theorem preL_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hne : c.data.regs rR + 1 ≠ c.data.regs rC) :
    (execs preL c).data.mem = Function.update c.data.mem (c.data.regs rC)
      (c.data.mem (c.data.regs rR)) ∧
    (execs preL c).data.regs rN = c.data.mem (c.data.regs rR) ∧
    (execs preL c).data.regs rC = c.data.regs rC + 1 ∧
    (execs preL c).data.regs rT = c.data.mem (c.data.regs rR + 1) ∧
    (∀ i, i ≠ rN → i ≠ rC → i ≠ rT → (execs preL c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [preL, exec, set_regs, MainSecurity.RAMBinOp.eval, *]

theorem bodyP1_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hne : c.data.regs rT ≠ c.data.regs rSB) (hne' : c.data.regs rT ≠ c.data.regs rSB + 1) :
    (execs bodyP1 c).data.mem = Function.update (Function.update c.data.mem (c.data.regs rSB)
      (c.data.regs rT)) (c.data.regs rSB + 1) (c.data.regs rN - 1) ∧
    (execs bodyP1 c).data.regs rN = c.data.regs rN - 1 ∧
    (execs bodyP1 c).data.regs rSB = c.data.regs rSB + 2 ∧
    (execs bodyP1 c).data.regs rR = c.data.mem (c.data.regs rT) ∧
    (∀ i, i ≠ rN → i ≠ rSB → i ≠ rR → (execs bodyP1 c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [bodyP1, exec, set_regs, MainSecurity.RAMBinOp.eval, *]

theorem bodyP2_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs bodyP2 c).data.mem = c.data.mem ∧
    (execs bodyP2 c).data.regs rSB = c.data.regs rSB - 1 - 1 ∧
    (execs bodyP2 c).data.regs rN = c.data.mem (c.data.regs rSB - 1) ∧
    (execs bodyP2 c).data.regs rT = c.data.mem (c.data.mem (c.data.regs rSB - 1 - 1) + 1) ∧
    (∀ i, i ≠ rN → i ≠ rSB → i ≠ rT → (execs bodyP2 c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [bodyP2, exec, set_regs, MainSecurity.RAMBinOp.eval, *]

theorem bodyP1_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hN : Fits w (c.data.regs rN - 1)) (hS : Fits w (c.data.regs rSB + 2)) :
    SafeAll w bodyP1 c := by
  simp +decide [bodyP1, SafeAll, Safe, exec, set_regs, MainSecurity.RAMBinOp.eval, h1]
  exact ⟨fits_mono hS (by omega), hN, fits_mono hS (by omega)⟩

theorem bodyP2_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hS : Fits w (c.data.regs rSB))
    (hT : Fits w (c.data.mem (c.data.regs rSB - 1 - 1) + 1)) :
    SafeAll w bodyP2 c := by
  simp +decide [bodyP2, SafeAll, Safe, exec, set_regs, MainSecurity.RAMBinOp.eval, h1]
  exact ⟨fits_mono hS (by omega), fits_mono hS (by omega), hT⟩

section List

variable [SigCodec S] {w : Nat} {t : Ty S}

@[expose] def serListCode (A : SerI w t) (o : Nat) : List (RAMInstr numRegs) :=
  preL ++ (.branch (.eq rN rZ) (o + 5 + (6 + (A.len + 6)) + 2) ::
    (bodyP1 ++ (A.code (o + 5 + 1 + 6) ++ (bodyP2 ++ [.jump (o + 5)]))))

@[expose] def serListWords (A : SerI w t) (l : List t.denote) : Nat := 1 + (l.map A.words).sum

@[expose] def serListTime (A : SerI w t) (l : List t.denote) : Nat :=
  5 + ((l.map fun a => A.time a + 14).sum + 1)

/-- Loop invariant, `k` elements left: count in `rN`, cursor in `rT`, the first `len - k`
element images written after the length word. -/
@[expose] def listInv (A : SerI w t) (l : List t.denote) (c0 : RAMCfg numRegs) (k : Nat)
    (c : RAMCfg numRegs) : Prop :=
  k ≤ l.length ∧ c.data.regs rN = k ∧
  c.data.regs rT = cellPtr c0.data.mem (c0.data.mem (c0.data.regs rR + 1)) (l.length - k) ∧
  (∀ i, ¬ SerScratch i → c.data.regs i = c0.data.regs i) ∧
  ∃ cs : List (List Nat), List.Forall₂ (t.LooseWordEnc w) (l.take (l.length - k)) cs ∧
    cs.flatten.length = ((l.take (l.length - k)).map A.words).sum ∧
    c.data.regs rC = c0.data.regs rC + 1 + cs.flatten.length ∧
    ∀ b, ¬ (c0.data.regs rSB ≤ b ∧ b < c0.data.regs rSB + (A.stk + 2)) →
      c.data.mem b = writeWords c0.data.mem (c0.data.regs rC) (l.length :: cs.flatten) b

theorem serList_body {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : SerI w t) (l : List t.denote) (hb ob : Nat) (c0 : RAMCfg numRegs)
    (h0 : SerIPre w hb (.list t) l (A.stk + 2) (serListWords A l) c0)
    (hB1 : BlockAt p ob bodyP1) (hAc : BlockAt p (ob + 6) (A.code (ob + 6)))
    (hB2 : BlockAt p (ob + 6 + A.len) bodyP2) (k : Nat) :
    ∃ g, DetB (spec := spec) w M p ob (6 + (A.len + 6)) (listInv A l c0 (k + 1)) g
      (fun _ c' => listInv A l c0 k c') (tBL A.time l k) := by
  by_cases hk : k + 1 ≤ l.length
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) ob _ _ id
      (fun _ c' => listInv A l c0 k c')).mono' (fun c h => hk h.1) (fun _ _ _ h => h) le_rfl⟩
  have hi : l.length - (k + 1) < l.length := by omega
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (ob + 6) hb l[l.length - (k + 1)] hAc
  obtain ⟨h1, hz, hwr, hHS, hSC, hr, hfit⟩ := h0
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hr
  obtain ⟨hx0, hbx, hxh, hlen, hfn, hcells⟩ := hr
  obtain ⟨cur, hcur⟩ : ∃ cur, cellPtr c0.data.mem (c0.data.mem (c0.data.regs rR + 1))
      (l.length - (k + 1)) = cur := ⟨_, rfl⟩
  obtain ⟨hbcur, hcurh, hrepr⟩ := hcells (l.length - (k + 1)) hi
  rw [hcur] at hbcur hcurh hrepr
  have hsum_le : ((l.take (l.length - (k + 1))).map A.words).sum +
      A.words l[l.length - (k + 1)] ≤ (l.map A.words).sum := by
    rw [← sum_take_succ _ _ _ hi]; exact sum_take_le _ _ _
  refine det_point _ _ (fun c hpc hinv => ?_)
  obtain ⟨-, rNc, rTc, regc, cs, hcs, hcsl, rCc, memc⟩ := hinv
  rw [hcur] at rTc
  have cONE : c.data.regs rONE = 1 := (regc rONE (by decide)).trans h1
  have cSB : c.data.regs rSB = c0.data.regs rSB := regc rSB (by decide)
  have cHp : c.data.regs regHp = c0.data.regs regHp := regc regHp (by decide)
  have hlow : ∀ b, b < c0.data.regs rSB → c.data.mem b = c0.data.mem b := fun b hbl => by
    rw [memc b (by omega), writeWords_out _ _ _ _ (Or.inl (by omega))]
  -- B1
  obtain ⟨c1, hc1⟩ : ∃ c1, execs bodyP1 c = c1 := ⟨_, rfl⟩
  obtain ⟨m1, r1N, r1SB, r1R, r1o⟩ :=
    bodyP1_facts c cONE (by rw [rTc, cSB]; omega) (by rw [rTc, cSB]; omega)
  rw [hc1] at m1 r1N r1SB r1R r1o
  rw [rTc, rNc, cSB] at m1
  rw [rNc] at r1N
  rw [cSB] at r1SB
  rw [rTc, hlow cur (by omega)] at r1R
  have hsafe1 : SafeAll w bodyP1 c := bodyP1_safe c cONE
    (by rw [rNc]; exact fits_mono hfn (by omega)) (by rw [cSB]; exact fits_mono hfit (by omega))
  have hpc1 : c1.pc = ob + 6 := by rw [← hc1, execs_pc, hpc]; rfl
  have hagA : AgreeOn hb (c0.data.regs regHp) c0.data.mem c1.data.mem := fun b _ hb' => by
    rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hlow b (by omega)]
  have hpreA : SerIPre w hb t l[l.length - (k + 1)] A.stk (A.words l[l.length - (k + 1)]) c1 := by
    refine ⟨(r1o rONE (by decide) (by decide) (by decide)).trans cONE,
      (r1o rZ (by decide) (by decide) (by decide)).trans ((regc rZ (by decide)).trans hz),
      (r1o rWR (by decide) (by decide) (by decide)).trans ((regc rWR (by decide)).trans hwr),
      ?_, ?_, ?_, ?_⟩
    · rw [r1o regHp (by decide) (by decide) (by decide), r1SB, cHp]; omega
    · rw [r1SB, r1o rC (by decide) (by decide) (by decide), rCc]; omega
    · rw [r1o regHp (by decide) (by decide) (by decide), cHp, r1R]
      exact Repr_stable w sEnc hagA t _ _ hrepr
    · rw [r1o rC (by decide) (by decide) (by decide), rCc, hcsl]
      exact fits_mono hfit (by unfold serListWords; omega)
  have hA1 : DetB (spec := spec) w M p (ob + 6) A.len (fun c' => c' = c1) gA
      (SerIPost w t l[l.length - (k + 1)] A.stk (A.words l[l.length - (k + 1)])) _ :=
    hA.mono' (fun c' h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl
  -- A
  obtain ⟨c2, hc2⟩ : ∃ c2, gA c1 = c2 := ⟨_, rfl⟩
  obtain ⟨hpc2, ⟨wsA, encA, lenA, memA, rCA, rSBA, regsA⟩, -⟩ := hA.facts hpc1 hpreA
  rw [hc2] at hpc2 memA rCA rSBA regsA
  rw [r1SB] at memA rSBA
  rw [r1o rC (by decide) (by decide) (by decide), rCc] at memA rCA
  have m2sb : c2.data.mem (c0.data.regs rSB) = cur := by
    rw [memA _ (by omega), writeWords_out _ _ _ _ (Or.inl (by omega)), m1,
      Function.update_of_ne (by omega), Function.update_self]
  have m2sb1 : c2.data.mem (c0.data.regs rSB + 1) = k := by
    rw [memA _ (by omega), writeWords_out _ _ _ _ (Or.inl (by omega)), m1,
      Function.update_self]; omega
  have m2cur : c2.data.mem (cur + 1) = c0.data.mem (cur + 1) := by
    rw [memA _ (by omega), writeWords_out _ _ _ _ (Or.inl (by omega)), m1,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), hlow _ (by omega)]
  have r2o : ∀ j, ¬ SerScratch j → j ≠ rSB → c2.data.regs j = c0.data.regs j := fun j hj hs => by
    rw [regsA j hj, r1o j (fun e => hj (e ▸ by decide)) hs (fun e => hj (e ▸ by decide)),
      regc j hj]
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide)).trans h1
  -- B2
  obtain ⟨c3, hc3⟩ : ∃ c3, execs bodyP2 c2 = c3 := ⟨_, rfl⟩
  have hsafe2 : SafeAll w bodyP2 c2 := bodyP2_safe c2 c2ONE
    (by rw [rSBA]; exact fits_mono hfit (by omega))
    (by rw [rSBA, show c0.data.regs rSB + 2 - 1 - 1 = c0.data.regs rSB by omega, m2sb]
        exact fits_mono hfit (by omega))
  obtain ⟨m3, r3SB, r3N, r3T, r3o⟩ := bodyP2_facts c2 c2ONE
  rw [hc3] at m3 r3SB r3N r3T r3o
  rw [rSBA, show c0.data.regs rSB + 2 - 1 - 1 = c0.data.regs rSB by omega] at r3SB r3T
  rw [rSBA, show c0.data.regs rSB + 2 - 1 = c0.data.regs rSB + 1 by omega, m2sb1] at r3N
  rw [m2sb, m2cur] at r3T
  have hInvK : listInv A l c0 k c3 := by
    refine ⟨by omega, r3N, ?_, fun j hj => ?_, cs ++ [wsA], ?_, ?_, ?_, fun b hb' => ?_⟩
    · rw [r3T, show l.length - k = l.length - (k + 1) + 1 by omega, cellPtr_succ, hcur]
    · by_cases hs : j = rSB
      · subst hs; exact r3SB
      · rw [r3o j (fun e => hj (e ▸ by decide)) hs (fun e => hj (e ▸ by decide)), r2o j hj hs]
    · rw [show l.length - k = l.length - (k + 1) + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem hi, Option.toList_some]
      exact List.rel_append hcs (List.Forall₂.cons encA List.Forall₂.nil)
    · rw [show l.length - k = l.length - (k + 1) + 1 by omega, sum_take_succ _ _ _ hi,
        List.flatten_append, List.length_append, hcsl]
      simp [lenA]
    · rw [r3o rC (by decide) (by decide) (by decide), rCA, List.flatten_append,
        List.length_append]
      simp [lenA]; omega
    · rw [m3, memA b (by omega), List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, ← List.cons_append, writeWords_append, List.length_cons,
        show c0.data.regs rC + (cs.flatten.length + 1) = c0.data.regs rC + 1 + cs.flatten.length
          by omega]
      refine writeWords_congr _ _ _ (fun _ => ?_)
      rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), memc b hb']
  have hD1 : DetB (spec := spec) w M p ob 6 (fun c' => c' = c) (execs bodyP1)
      (fun _ _ => True) 6 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) bodyP1 ob hB1).mono'
      (fun c' h => h ▸ hsafe1) (fun _ _ _ _ => trivial) le_rfl
  have hD2 : DetB (spec := spec) w M p (ob + 6 + A.len) 6 (fun c' => c' = c2) (execs bodyP2)
      (fun _ _ => True) 6 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) bodyP2 _ hB2).mono'
      (fun c' h => h ▸ hsafe2) (fun _ _ _ _ => trivial) le_rfl
  have h23 := det_seq hA1 hD2 (fun c' _ h _ => by rw [h, hc2])
  have h13 := det_seq hD1 h23 (fun c' _ h _ => by rw [h, hc1])
  refine ⟨_, h13.mono' (fun c' h => h) (fun c' _ e _ _ => ?_) ?_⟩
  · subst e
    show listInv A l c0 k (execs bodyP2 (gA (execs bodyP1 _)))
    rw [hc1, hc2, hc3]; exact hInvK
  · unfold tBL
    rw [List.getElem?_reverse (by omega), show l.length - 1 - k = l.length - (k + 1) by omega,
      List.getElem?_eq_getElem hi]
    simp

theorem serList_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : SerI w t) (o hb : Nat) (l : List t.denote) (hc : BlockAt p o (serListCode A o)) :
    ∃ g, DetB (spec := spec) w M p o (5 + ((6 + (A.len + 6)) + 2))
      (SerIPre w hb (.list t) l (A.stk + 2) (serListWords A l)) g
      (SerIPost w (.list t) l (A.stk + 2) (serListWords A l)) (serListTime A l) := by
  obtain ⟨hP, hR⟩ := blockAt_app hc (by rfl : preL.length = 5)
  obtain ⟨hbrB, hR2⟩ := blockAt_app (b₁ := [_]) hR rfl
  simp only [List.length_singleton] at hR2
  obtain ⟨hB1, hR3⟩ := blockAt_app hR2 (by rfl : bodyP1.length = 6)
  obtain ⟨hAc, hR4⟩ := blockAt_app hR3 (A.code_length _)
  obtain ⟨hB2, hJ⟩ := blockAt_app hR4 (by rfl : bodyP2.length = 6)
  have hbr := hbrB.singleton
  have hj := hJ.singleton
  rw [show o + 5 + 1 + 6 + A.len + 6 = o + 5 + 1 + (6 + (A.len + 6)) by omega] at hj
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  have hBody := fun k => serList_body (spec := spec) M p A l hb (o + 5 + 1) c0 hpre hB1 hAc hB2 k
  obtain ⟨h1, hz, hwr, hHS, hSC, hr, hfit⟩ := hpre
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hr
  obtain ⟨hx0, hbx, hxh, hlen, hfn, hcells⟩ := hr
  obtain ⟨c1, hc1⟩ : ∃ c1, execs preL c0 = c1 := ⟨_, rfl⟩
  obtain ⟨m1, r1N, r1C, r1T, r1o⟩ := preL_facts c0 h1 (by omega)
  rw [hc1] at m1 r1N r1C r1T r1o
  have hsafe : SafeAll w preL c0 := by
    simp +decide [preL, SafeAll, Safe, exec, set_regs, MainSecurity.RAMBinOp.eval, h1]
    exact ⟨fits_mono hfit (by unfold serListWords; omega),
      fits_mono hfit (by unfold serListWords; omega)⟩
  have hD0 : DetB (spec := spec) w M p o 5 (fun c => c = c0) (execs preL) (fun _ _ => True) 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) preL o hP).mono'
      (fun c h => h ▸ hsafe) (fun _ _ _ _ => trivial) le_rfl
  have hInv0 : listInv A l c0 l.length c1 := by
    refine ⟨le_rfl, r1N.trans hlen, ?_, fun j hj => r1o j (fun e => hj (e ▸ by decide))
      (fun e => hj (e ▸ by decide)) (fun e => hj (e ▸ by decide)), [], ?_, ?_, ?_, fun b _ => ?_⟩
    · rw [r1T, Nat.sub_self]; rfl
    · rw [Nat.sub_self]; exact List.Forall₂.nil
    · rw [Nat.sub_self]; rfl
    · rw [r1C]; rfl
    · rw [m1, List.flatten_nil, writeWords_cons, writeWords_nil, hlen]
  obtain ⟨gL, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (o := o + 5)
    (lb := 6 + (A.len + 6)) (tBL A.time l) (.eq rN rZ) (listInv A l c0)
    (fun c => c.data.regs rN) hbr hj (fun _ _ _ h => h)
    (fun c _ h => by simp [condHolds, h.2.1, (h.2.2.2.1 rZ (by decide)).trans hz])
    (fun k c _ h => by simp [condHolds, h.2.1, (h.2.2.2.1 rZ (by decide)).trans hz])
    (fun _ _ h => h.2.1) hBody l.length
  have h01 := det_seq hD0 hL (fun c _ h _ => by rw [h, hc1]; exact hInv0)
  refine ⟨_, h01.mono' (fun c h => h) (fun c _ e hq _ => ?_)
    (Nat.le_of_eq (by rw [loopT_tBL]; rfl))⟩
  subst e
  obtain ⟨-, -, -, -, regs0, cs, hcs, hcsl, rC0, memf⟩ := hq
  rw [Nat.sub_zero, List.take_length] at hcs hcsl
  refine ⟨l.length :: cs.flatten, ⟨cs, rfl, hcs⟩, ?_, memf, ?_, regs0 rSB (by decide), regs0⟩
  · simp only [List.length_cons, serListWords]; omega
  · rw [rC0, hcsl]; unfold serListWords; omega

/-- **List serializer**: length word, then each element image, by a counted loop. -/
@[expose] def serList (A : SerI w t) : SerI w (.list t) where
  code := serListCode A
  len := 5 + ((6 + (A.len + 6)) + 2)
  code_length o := by simp [serListCode, preL, bodyP1, bodyP2, A.code_length]; omega
  qfree o := (qfree_lit rfl).append
    (Computational.Proofs.WordRAM.Compile.MacroExtDet.QFree.cons rfl
      ((qfree_lit rfl).append ((A.qfree _).append ((qfree_lit rfl).append (qfree_lit rfl)))))
  stk := A.stk + 2
  words := serListWords A
  time := serListTime A
  ok {ι spec _ _} M p o hb v hc := serList_ok (spec := spec) M p A o hb v hc

end List

end Computational.Proofs.WordRAM.Compile.MacroWord.SerList
