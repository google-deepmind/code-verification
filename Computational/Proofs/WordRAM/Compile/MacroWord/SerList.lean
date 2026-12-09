/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-!
# List serializer combinator (op-call templates, H12)

**Not trusted.**

`serList A` serializes a heap list (header `[len, first]`, cells `[head, next]`) as
`len :: ws₀ ++ … ++ ws_{len-1}` via a counted loop (`LoopV.det_loopK`).
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits
  writeWords)
open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.SerList

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr cellPtr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_stable
  execs_pc execs_cons execs_nil)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac QFree
  QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc writeWords_append writeWords_cons)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono fne_of set_regs set_mem writeWords_nil)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerI SerIPre SerIPost SerScratch
  not_serScratch_of ne_of_not_serScratch qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app det_str_pt
  writeWords_congr)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (execs_onlyWrites execs_noStore)
open OracleComp OracleSpec

variable {S : Sig}

local notation "fne" => fne_of rfl
local notation "nss" => not_serScratch_of rfl

local macro "ev_ram" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [execs_cons, execs_nil, exec, SafeAll, Safe, RAMBinOp.eval,
    set_mem, set_regs, Function.update_apply, Fin.ext_iff, show regHp.val = 0 from rfl,
    Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, $xs,*])

/-! ## 1. Arithmetic helpers -/

theorem cellPtr_succ (mem : Nat → Nat) (p : Nat) : ∀ j, cellPtr mem p (j + 1) = mem (cellPtr mem p j + 1)
  | 0 => rfl
  | j + 1 => cellPtr_succ mem (mem (p + 1)) j

theorem sum_take_le {α : Type} (f : α → Nat) (l : List α) (j : Nat) :
    ((l.take j).map f).sum ≤ (l.map f).sum := by
  conv_rhs => rw [← List.take_append_drop j l]
  rw [List.map_append, List.sum_append]; omega

theorem sum_take_succ {α : Type} (f : α → Nat) (l : List α) (j : Nat) (hj : j < l.length) :
    ((l.take (j + 1)).map f).sum = ((l.take j).map f).sum + f l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

/-- Body time of the iteration with `k` iterations left after it. -/
@[expose] def tBL {α : Type} (f : α → Nat) (l : List α) (k : Nat) : Nat :=
  6 + ((l.reverse[k]?.map f).getD 0 + 6)

theorem loopT_tBL {α : Type} (f : α → Nat) (l : List α) :
    loopT (tBL f l) l.length = (l.map fun a => f a + 14).sum + 1 := by
  unfold loopT tBL; congr 1
  rw [← List.sum_reverse (l.map _), ← List.map_reverse]; congr 1
  refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_reverse]) fun i h1 _ => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range,
    List.getElem?_eq_getElem (by simpa only [List.length_reverse] using h1 : i < l.reverse.length),
    Option.map_some, Option.getD_some]; omega

/-! ## 2. Straight-line pieces and list serializer -/

/-- Prologue: `rN := len`, push `len`, `rT := first`. -/
@[expose] def preL : List (RAMInstr numRegs) :=
  [.load rN rR, .store rC rN, .bin .add rC rC rONE, .bin .add rT rR rONE, .load rT rT]

@[expose] def bodyP1 : List (RAMInstr numRegs) :=
  [.store rSB rT, .bin .add rSB rSB rONE, .bin .sub rN rN rONE, .store rSB rN,
    .bin .add rSB rSB rONE, .load rR rT]

@[expose] def bodyP2 : List (RAMInstr numRegs) :=
  [.bin .sub rSB rSB rONE, .load rN rSB, .bin .sub rSB rSB rONE, .load rT rSB,
    .bin .add rT rT rONE, .load rT rT]

private theorem preL_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hne : c.data.regs rR + 1 ≠ c.data.regs rC) :
    (execs preL c).data.mem = Function.update c.data.mem (c.data.regs rC) (c.data.mem (c.data.regs rR)) ∧
    (execs preL c).data.regs rN = c.data.mem (c.data.regs rR) ∧
    (execs preL c).data.regs rC = c.data.regs rC + 1 ∧
    (execs preL c).data.regs rT = c.data.mem (c.data.regs rR + 1) ∧
    (∀ i, i ≠ rN → i ≠ rC → i ≠ rT → (execs preL c).data.regs i = c.data.regs i) :=
  ⟨by ev_ram [preL], by ev_ram [preL], by ev_ram [preL, h1], by ev_ram [preL, h1, hne],
    fun i h2 h3 h4 => execs_onlyWrites [rN, rC, rT] preL c rfl i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)⟩

private theorem bodyP1_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hne : c.data.regs rT ≠ c.data.regs rSB) (hne' : c.data.regs rT ≠ c.data.regs rSB + 1) :
    (execs bodyP1 c).data.mem = Function.update (Function.update c.data.mem (c.data.regs rSB)
      (c.data.regs rT)) (c.data.regs rSB + 1) (c.data.regs rN - 1) ∧
    (execs bodyP1 c).data.regs rN = c.data.regs rN - 1 ∧
    (execs bodyP1 c).data.regs rSB = c.data.regs rSB + 2 ∧
    (execs bodyP1 c).data.regs rR = c.data.mem (c.data.regs rT) ∧
    (∀ i, i ≠ rN → i ≠ rSB → i ≠ rR → (execs bodyP1 c).data.regs i = c.data.regs i) :=
  ⟨by ev_ram [bodyP1, h1], by ev_ram [bodyP1, h1], by ev_ram [bodyP1, h1],
    by ev_ram [bodyP1, h1, hne, hne'],
    fun i h2 h3 h4 => execs_onlyWrites [rSB, rN, rR] bodyP1 c rfl i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)⟩

private theorem bodyP2_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs bodyP2 c).data.mem = c.data.mem ∧
    (execs bodyP2 c).data.regs rSB = c.data.regs rSB - 1 - 1 ∧
    (execs bodyP2 c).data.regs rN = c.data.mem (c.data.regs rSB - 1) ∧
    (execs bodyP2 c).data.regs rT = c.data.mem (c.data.mem (c.data.regs rSB - 1 - 1) + 1) ∧
    (∀ i, i ≠ rN → i ≠ rSB → i ≠ rT → (execs bodyP2 c).data.regs i = c.data.regs i) :=
  ⟨execs_noStore bodyP2 c rfl, by ev_ram [bodyP2, h1], by ev_ram [bodyP2, h1], by ev_ram [bodyP2, h1],
    fun i h2 h3 h4 => execs_onlyWrites [rSB, rN, rT] bodyP2 c rfl i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)⟩

@[expose] def serListWords [SigCodec S] {w : Nat} {t : Ty S} (A : SerI w t) (l : List t.denote) : Nat :=
  1 + (l.map A.words).sum

@[expose] def serListTime [SigCodec S] {w : Nat} {t : Ty S} (A : SerI w t) (l : List t.denote) : Nat :=
  5 + ((l.map fun a => A.time a + 14).sum + 1)

private def listInv [SigCodec S] {w : Nat} {t : Ty S} (A : SerI w t) (l : List t.denote)
    (c0 : RAMCfg numRegs) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ l.length ∧ c.data.regs rN = k ∧
  c.data.regs rT = cellPtr c0.data.mem (c0.data.mem (c0.data.regs rR + 1)) (l.length - k) ∧
  (∀ i, ¬ SerScratch i → c.data.regs i = c0.data.regs i) ∧
  ∃ cs : List (List Nat), List.Forall₂ (t.LooseWordEnc w) (l.take (l.length - k)) cs ∧
    cs.flatten.length = ((l.take (l.length - k)).map A.words).sum ∧
    c.data.regs rC = c0.data.regs rC + 1 + cs.flatten.length ∧
    ∀ b, ¬ (c0.data.regs rSB ≤ b ∧ b < c0.data.regs rSB + (A.stk + 2)) →
      c.data.mem b = writeWords c0.data.mem (c0.data.regs rC) (l.length :: cs.flatten) b

private theorem serList_body [SigCodec S] {w : Nat} {t : Ty S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (A : SerI w t) (l : List t.denote) (hb ob : Nat) (c0 : RAMCfg numRegs)
    (h0 : SerIPre w hb (.list t) l (A.stk + 2) (serListWords A l) c0) (hB1 : BlockAt p ob bodyP1)
    (hAc : BlockAt p (ob + 6) (A.code (ob + 6))) (hB2 : BlockAt p (ob + 6 + A.len) bodyP2) (k : Nat) :
    ∃ g, DetB (spec := spec) w M p ob (6 + (A.len + 6)) (listInv A l c0 (k + 1)) g
      (fun _ c' => listInv A l c0 k c') (tBL A.time l k) := by
  by_cases hk : k + 1 ≤ l.length
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) ob _ _ id
      (fun _ c' => listInv A l c0 k c')).mono' (fun _ h => hk h.1) (fun _ _ _ h => h) le_rfl⟩
  have hi : l.length - (k + 1) < l.length := by omega
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (ob + 6) hb l[l.length - (k + 1)] hAc
  obtain ⟨h1, hz, hwr, hHS, hSC, hr, hfit⟩ := h0
  simp only [Interface.Repr] at hr; obtain ⟨hx0, hbx, hxh, hlen, hfn, hcells⟩ := hr
  set cur := cellPtr c0.data.mem (c0.data.mem (c0.data.regs rR + 1)) (l.length - (k + 1))
  obtain ⟨hbcur, hcurh, hrepr⟩ := hcells (l.length - (k + 1)) hi
  have hsum_le : ((l.take (l.length - (k + 1))).map A.words).sum +
      A.words l[l.length - (k + 1)] ≤ (l.map A.words).sum := by
    rw [← sum_take_succ _ _ _ hi]; exact sum_take_le _ _ _
  refine det_point _ _ fun c hpc ⟨_, rNc, rTc, regc, cs, hcs, hcsl, rCc, memc⟩ => ?_
  have cONE : c.data.regs rONE = 1 := (regc rONE nss).trans h1
  have cSB : c.data.regs rSB = c0.data.regs rSB := regc rSB nss
  have cHp : c.data.regs regHp = c0.data.regs regHp := regc regHp nss
  have hlow : ∀ b, b < c0.data.regs rSB → c.data.mem b = c0.data.mem b := fun b hbl => by
    rw [memc b (by omega), writeWords_out _ _ _ _ (Or.inl (by omega))]
  set c1 := execs bodyP1 c
  obtain ⟨m1, r1N, r1SB, r1R, r1o⟩ := bodyP1_facts c cONE (by rw [rTc, cSB]; omega) (by rw [rTc, cSB]; omega)
  rw [rTc, rNc, cSB] at m1; rw [rNc] at r1N; rw [cSB] at r1SB; rw [rTc, hlow cur (by omega)] at r1R
  have hD1 := det_str_pt (spec := spec) (M := M) bodyP1 c hB1 (by
    ev_ram [bodyP1, cONE, rNc, cSB]
    exact ⟨fits_mono hfit (by omega), fits_mono hfn (by omega), fits_mono hfit (by omega)⟩)
  have hpc1 : c1.pc = ob + 6 := by rw [execs_pc, hpc]; rfl
  have hpreA : SerIPre w hb t l[l.length - (k + 1)] A.stk (A.words l[l.length - (k + 1)]) c1 :=
    ⟨(r1o rONE fne fne fne).trans cONE, (r1o rZ fne fne fne).trans ((regc rZ nss).trans hz),
      (r1o rWR fne fne fne).trans ((regc rWR nss).trans hwr),
      by rw [r1o regHp fne fne fne, r1SB, cHp]; omega, by rw [r1SB, r1o rC fne fne fne, rCc]; omega,
      by rw [r1o regHp fne fne fne, cHp, r1R]; exact Repr_stable w sEnc (fun b _ _ => by rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hlow b (by omega)]) t _ _ hrepr,
      by rw [r1o rC fne fne fne, rCc, hcsl]; exact fits_mono hfit (by unfold serListWords; omega)⟩
  set c2 := gA c1
  obtain ⟨-, ⟨wsA, encA, lenA, memA, rCA, rSBA, regsA⟩, -⟩ := hA.facts hpc1 hpreA
  rw [r1SB] at memA rSBA; rw [r1o rC fne fne fne, rCc] at memA rCA
  have m2sb : c2.data.mem (c0.data.regs rSB) = cur := by
    rw [memA _ (by omega), writeWords_out _ _ _ _ (Or.inl (by omega)), m1, Function.update_of_ne (by omega), Function.update_self]
  have m2sb1 : c2.data.mem (c0.data.regs rSB + 1) = k := by
    rw [memA _ (by omega), writeWords_out _ _ _ _ (Or.inl (by omega)), m1, Function.update_self]; omega
  have m2cur : c2.data.mem (cur + 1) = c0.data.mem (cur + 1) := by
    rw [memA _ (by omega), writeWords_out _ _ _ _ (Or.inl (by omega)), m1,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), hlow _ (by omega)]
  have r2o : ∀ j, ¬ SerScratch j → j ≠ rSB → c2.data.regs j = c0.data.regs j := fun j hj hs => by
    rw [regsA j hj, r1o j (ne_of_not_serScratch hj rfl) hs (ne_of_not_serScratch hj rfl), regc j hj]
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE nss fne).trans h1
  set c3 := execs bodyP2 c2
  obtain ⟨m3, r3SB, r3N, r3T, r3o⟩ := bodyP2_facts c2 c2ONE
  rw [rSBA, show c0.data.regs rSB + 2 - 1 - 1 = c0.data.regs rSB by omega] at r3SB r3T
  rw [rSBA, show c0.data.regs rSB + 2 - 1 = c0.data.regs rSB + 1 by omega, m2sb1] at r3N
  rw [m2sb, m2cur] at r3T
  have hD2 := det_str_pt (spec := spec) (M := M) bodyP2 c2 hB2 (by
    ev_ram [bodyP2, c2ONE]; dsimp only [c2]; rw [rSBA, show c0.data.regs rSB + 2 - 1 - 1 = c0.data.regs rSB by omega, m2sb]
    exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩)
  have h13 := det_seq hD1 (det_seq (hA.mono' (Pre' := fun c' => c' = c1) (fun _ h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl) hD2
    fun _ _ h _ => by rw [h]) fun _ _ h _ => by rw [h]
  refine ⟨_, h13.mono' (fun _ h => h) (fun _ _ e _ _ => ?_) ?_⟩
  · subst e
    refine ⟨by omega, r3N, by rw [r3T, show l.length - k = l.length - (k + 1) + 1 by omega, cellPtr_succ],
      fun j hj => if hs : j = rSB then hs ▸ r3SB else by rw [r3o j (ne_of_not_serScratch hj rfl) hs (ne_of_not_serScratch hj rfl), r2o j hj hs],
      cs ++ [wsA], ?_, ?_, ?_, fun b hb' => ?_⟩
    · rw [show l.length - k = l.length - (k + 1) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
      exact List.rel_append hcs (List.Forall₂.cons encA List.Forall₂.nil)
    · rw [show l.length - k = l.length - (k + 1) + 1 by omega, sum_take_succ _ _ _ hi,
        List.flatten_append, List.length_append, List.flatten_singleton, hcsl, lenA]
    · rw [r3o rC fne fne fne, rCA, List.flatten_append, List.length_append, List.flatten_singleton, lenA]; omega
    · rw [m3, memA b (by omega), List.flatten_append, List.flatten_singleton, ← List.cons_append,
        writeWords_append, List.length_cons,
        show c0.data.regs rC + (cs.flatten.length + 1) = c0.data.regs rC + 1 + cs.flatten.length by omega]
      exact writeWords_congr _ _ _ fun _ => by rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), memc b hb']
  · unfold tBL; rw [List.getElem?_reverse (by omega), show l.length - 1 - k = l.length - (k + 1) by omega,
      List.getElem?_eq_getElem hi]; rfl

theorem serList_ok [SigCodec S] {w : Nat} {t : Ty S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (A : SerI w t) (o hb : Nat) (l : List t.denote)
    (hc : BlockAt p o (preL ++ (.branch (.eq rN rZ) (o + 5 + (6 + (A.len + 6)) + 2) ::
      (bodyP1 ++ (A.code (o + 5 + 1 + 6) ++ (bodyP2 ++ [.jump (o + 5)])))))) :
    ∃ g, DetB (spec := spec) w M p o (5 + ((6 + (A.len + 6)) + 2))
      (SerIPre w hb (.list t) l (A.stk + 2) (serListWords A l)) g
      (SerIPost w (.list t) l (A.stk + 2) (serListWords A l)) (serListTime A l) := by
  obtain ⟨hP, hR⟩ := blockAt_app hc (by rfl : preL.length = 5)
  obtain ⟨hbrB, hR2⟩ := blockAt_app (b₁ := [_]) hR (by rfl : ([_] : List _).length = 1)
  obtain ⟨hB1, hR3⟩ := blockAt_app hR2 (by rfl : bodyP1.length = 6)
  obtain ⟨hAc, hR4⟩ := blockAt_app hR3 (A.code_length _)
  obtain ⟨hB2, hJ⟩ := blockAt_app hR4 (by rfl : bodyP2.length = 6)
  have hbr := hbrB.singleton; have hj := hJ.singleton
  rw [show o + 5 + 1 + 6 + A.len + 6 = o + 5 + 1 + (6 + (A.len + 6)) by omega] at hj
  refine det_point _ _ fun c0 _ hpre => ?_
  have hBody := serList_body (spec := spec) M p A l hb (o + 5 + 1) c0 hpre hB1 hAc hB2
  obtain ⟨h1, hz, _, hHS, hSC, hr, hfit⟩ := hpre
  simp only [Interface.Repr] at hr; obtain ⟨_, _, hxh, hlen, _, _⟩ := hr
  set c1 := execs preL c0
  obtain ⟨m1, r1N, r1C, r1T, r1o⟩ := preL_facts c0 h1 (by omega)
  have hD0 := det_str_pt (spec := spec) (M := M) preL c0 hP (by
    ev_ram [preL, h1]
    exact ⟨fits_mono hfit (by unfold serListWords; omega), fits_mono hfit (by unfold serListWords; omega)⟩)
  have hInv0 : listInv A l c0 l.length c1 :=
    ⟨le_rfl, r1N.trans hlen, by rw [r1T, Nat.sub_self]; rfl,
      fun j hj => r1o j (ne_of_not_serScratch hj rfl) (ne_of_not_serScratch hj rfl) (ne_of_not_serScratch hj rfl),
      [], by rw [Nat.sub_self]; exact List.Forall₂.nil, by rw [Nat.sub_self]; rfl, by rw [r1C]; rfl,
      fun b _ => by rw [m1, List.flatten_nil, writeWords_cons, writeWords_nil, hlen]⟩
  obtain ⟨_, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (o := o + 5)
    (lb := 6 + (A.len + 6)) (tBL A.time l) (.eq rN rZ) (listInv A l c0)
    (fun c => c.data.regs rN) hbr hj (fun _ _ _ h => h)
    (fun _ _ h => by simp only [condHolds, h.2.1, (h.2.2.2.1 rZ nss).trans hz, decide_true])
    (fun _ _ _ h => by simp only [condHolds, h.2.1, (h.2.2.2.1 rZ nss).trans hz, Nat.succ_ne_zero, decide_false])
    (fun _ _ h => h.2.1) hBody l.length
  refine ⟨_, (det_seq hD0 hL fun _ _ h _ => by rw [h]; exact hInv0).mono' (fun _ h => h)
    (fun _ _ e ⟨_, _, _, _, regs0, cs, hcs, hcsl, rC0, memf⟩ _ => by
      subst e; rw [Nat.sub_zero, List.take_length] at hcs hcsl
      exact ⟨l.length :: cs.flatten, ⟨cs, rfl, hcs⟩, by simp only [List.length_cons, serListWords]; omega,
        memf, by rw [rC0, hcsl]; unfold serListWords; omega, regs0 rSB nss, regs0⟩)
    (Nat.le_of_eq (by rw [loopT_tBL]; rfl))⟩

/-- **List serializer**: length word, then each element image, by a counted loop. -/
@[expose] def serList [SigCodec S] {w : Nat} {t : Ty S} (A : SerI w t) : SerI w (.list t) where
  code o := preL ++ (.branch (.eq rN rZ) (o + 5 + (6 + (A.len + 6)) + 2) ::
    (bodyP1 ++ (A.code (o + 5 + 1 + 6) ++ (bodyP2 ++ [.jump (o + 5)]))))
  len := 5 + ((6 + (A.len + 6)) + 2)
  code_length o := by simp only [preL, bodyP1, bodyP2, A.code_length, List.length_append, List.length_cons, List.length_nil]; omega
  qfree o := (qfree_lit rfl).append (QFree.cons rfl
    ((qfree_lit rfl).append ((A.qfree _).append ((qfree_lit rfl).append (qfree_lit rfl)))))
  stk := A.stk + 2
  words := serListWords A
  time := serListTime A
  ok {ι spec _ _} M p o hb l hc := serList_ok (spec := spec) M p A o hb l hc

end Computational.Proofs.WordRAM.Compile.MacroWord.SerList
