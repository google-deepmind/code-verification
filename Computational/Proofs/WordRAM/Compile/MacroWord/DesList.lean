/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.SerList  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-! # List deserializer (`desList`, H12c). **Not trusted.** -/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits)
open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.DesList

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr cellPtr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_mono
  Repr_stable execs_pc execs_cons execs_nil)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac
  QFree QFree.append QFree.cons)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rT rONE rZ rWR rN rSB fits_mono fne_of
  set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (DesI DesIPre DesIPost Scratch
  not_scratch_of ne_of_not_scratch qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app det_str_pt)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (cellPtr_succ sum_take_le sum_take_succ)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (execs_onlyWrites execs_noStore)
open OracleComp OracleSpec

variable {S : Sig}

local notation "fne" => fne_of rfl
local notation "nsc" => not_scratch_of rfl

local macro "ev_ram" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [execs_cons, execs_nil, exec, SafeAll, Safe, RAMBinOp.eval,
    set_mem, set_regs, Function.update_apply, Fin.ext_iff, show regHp.val = 0 from rfl,
    Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, $xs,*])

private def tBDL {α : Type} (f : α → Nat) (l : List α) (k : Nat) : Nat :=
  9 + ((l.reverse[k]?.map f).getD 0 + 5)

private theorem loopT_tBDL {α : Type} (f : α → Nat) (l : List α) :
    loopT (tBDL f l) l.length = (l.map fun a => f a + 16).sum + 1 := by
  unfold loopT tBDL; congr 1
  rw [← List.sum_reverse (l.map _), ← List.map_reverse]; congr 1
  refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_reverse]) fun i h1 _ => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range,
    List.getElem?_eq_getElem (by simpa only [List.length_reverse] using h1 : i < l.reverse.length),
    Option.map_some, Option.getD_some]; omega

private def prevSlot (hp0 : Nat) (h : Nat → Nat) : Nat → Nat
  | 0 => hp0 + 1 | m + 1 => h m + 1

private theorem flatten_take_succ {cs : List (List Nat)} {j : Nat} (hj : j < cs.length) :
    (cs.take (j + 1)).flatten = (cs.take j).flatten ++ cs[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.flatten_append, List.flatten_singleton]

private theorem flatten_sub_len {cs : List (List Nat)} {j : Nat} (hj : j < cs.length) :
    (cs.take j).flatten.length + cs[j].length ≤ cs.flatten.length := by
  have h1 : (cs.take (j + 1)).flatten.length ≤ cs.flatten.length := by
    conv_rhs => rw [← List.take_append_drop (j + 1) cs]
    rw [List.flatten_append, List.length_append]; omega
  rwa [flatten_take_succ hj, List.length_append] at h1

private theorem flatten_sub_getElem {cs : List (List Nat)} {j m : Nat} (hj : j < cs.length)
    (hm : m < cs[j].length) :
    cs.flatten[(cs.take j).flatten.length + m]'(by have := flatten_sub_len hj; omega) = cs[j][m] := by
  have hsplit : cs = cs.take j ++ (cs[j] :: cs.drop (j + 1)) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  conv_lhs => arg 1; rw [hsplit, List.flatten_append, List.flatten_cons]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]; exact List.getElem_append_left hm

theorem cellPtr_of_links (mem : Nat → Nat) (hp0 : Nat) (h : Nat → Nat) (L : Nat)
    (h0 : 0 < L → mem (hp0 + 1) = h 0) (hs : ∀ i, i + 1 < L → mem (h i + 1) = h (i + 1)) :
    ∀ i, i < L → cellPtr mem (mem (hp0 + 1)) i = h i
  | 0, hi => h0 hi
  | i + 1, hi => by rw [cellPtr_succ, cellPtr_of_links mem hp0 h L h0 hs i (by omega), hs i hi]

@[expose] def desPreL : List (RAMInstr numRegs) :=
  [.store rR regHp, .load rN rSB, .bin .add rSB rSB rONE,
    .store regHp rN, .bin .add rT regHp rONE, .bin .add regHp rT rONE]

@[expose] def desBodyP1 : List (RAMInstr numRegs) :=
  [.store rT regHp, .bin .add rT regHp rONE, .bin .add rT rT rONE, .store rT rR,
    .bin .add rT rT rONE, .bin .sub rN rN rONE, .store rT rN, .copy rR regHp, .bin .add regHp rT rONE]

@[expose] def desBodyP2 : List (RAMInstr numRegs) :=
  [.bin .add rT rR rONE, .bin .add rN rT rONE, .load rR rN, .bin .add rN rN rONE, .load rN rN]

private theorem desPreL_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hne : c.data.regs rR ≠ c.data.regs rSB) :
    (execs desPreL c).data.mem = Function.update (Function.update c.data.mem (c.data.regs rR)
      (c.data.regs regHp)) (c.data.regs regHp) (c.data.mem (c.data.regs rSB)) ∧
    (execs desPreL c).data.regs rN = c.data.mem (c.data.regs rSB) ∧
    (execs desPreL c).data.regs rSB = c.data.regs rSB + 1 ∧
    (execs desPreL c).data.regs rT = c.data.regs regHp + 1 ∧
    (execs desPreL c).data.regs regHp = c.data.regs regHp + 1 + 1 ∧
    (∀ i, i ≠ rN → i ≠ rSB → i ≠ rT → i ≠ regHp → (execs desPreL c).data.regs i = c.data.regs i) :=
  ⟨by ev_ram [desPreL, hne.symm], by ev_ram [desPreL, hne.symm], by ev_ram [desPreL, h1],
    by ev_ram [desPreL, h1], by ev_ram [desPreL, h1],
    fun i h2 h3 h4 h5 => execs_onlyWrites [rN, rSB, rT, regHp] desPreL c rfl i (by simp [h2, h3, h4, h5])⟩

private theorem desBodyP1_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs desBodyP1 c).data.mem = Function.update (Function.update (Function.update c.data.mem
      (c.data.regs rT) (c.data.regs regHp)) (c.data.regs regHp + 1 + 1) (c.data.regs rR))
      (c.data.regs regHp + 1 + 1 + 1) (c.data.regs rN - 1) ∧
    (execs desBodyP1 c).data.regs rR = c.data.regs regHp ∧
    (execs desBodyP1 c).data.regs regHp = c.data.regs regHp + 1 + 1 + 1 + 1 ∧
    (∀ i, i ≠ rR → i ≠ rT → i ≠ rN → i ≠ regHp → (execs desBodyP1 c).data.regs i = c.data.regs i) :=
  ⟨by ev_ram [desBodyP1, h1], by ev_ram [desBodyP1], by ev_ram [desBodyP1, h1],
    fun i h2 h3 h4 h5 => execs_onlyWrites [rT, rN, rR, regHp] desBodyP1 c rfl i (by simp [h2, h3, h4, h5])⟩

private theorem desBodyP2_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs desBodyP2 c).data.mem = c.data.mem ∧ (execs desBodyP2 c).data.regs rT = c.data.regs rR + 1 ∧
    (execs desBodyP2 c).data.regs rR = c.data.mem (c.data.regs rR + 1 + 1) ∧
    (execs desBodyP2 c).data.regs rN = c.data.mem (c.data.regs rR + 1 + 1 + 1) ∧
    (∀ i, i ≠ rT → i ≠ rR → i ≠ rN → (execs desBodyP2 c).data.regs i = c.data.regs i) :=
  ⟨execs_noStore desBodyP2 c rfl, by ev_ram [desBodyP2, h1], by ev_ram [desBodyP2, h1], by ev_ram [desBodyP2, h1],
    fun i h2 h3 h4 => execs_onlyWrites [rT, rN, rR] desBodyP2 c rfl i (by simp [h2, h3, h4])⟩

@[expose] def desListAlloc [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) (l : List t.denote) : Nat :=
  2 + (l.map fun a => 4 + A.alloc a).sum

@[expose] def desListTime [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) (l : List t.denote) : Nat :=
  6 + ((l.map fun a => A.time a + 16).sum + 1)

/-- Deterministic heap offset before element `m`. -/
@[expose] def hpAt [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) (l : List t.denote) (hp0 m : Nat) : Nat :=
  hp0 + 2 + ((l.take m).map fun a => 4 + A.alloc a).sum

private theorem hpAt_succ [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) (l : List t.denote)
    (hp0 j : Nat) (hj : j < l.length) : hpAt A l hp0 (j + 1) = hpAt A l hp0 j + 4 + A.alloc l[j] := by
  simp only [hpAt, sum_take_succ _ _ _ hj]; omega

private theorem hpAt_mono [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) (l : List t.denote)
    (hp0 : Nat) {a b : Nat} (hab : a ≤ b) : hpAt A l hp0 a ≤ hpAt A l hp0 b := by
  have hle := sum_take_le (fun x => 4 + A.alloc x) (l.take b) a
  rw [List.take_take, Nat.min_eq_left hab] at hle; simp only [hpAt]; omega

private theorem hpAt_le_length [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) (l : List t.denote)
    (hp0 m : Nat) : hpAt A l hp0 m ≤ hp0 + desListAlloc A l := by
  simp only [hpAt, desListAlloc]; have := sum_take_le (fun x => 4 + A.alloc x) l m; omega

private def desListInv [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) (l : List t.denote)
    (cs : List (List Nat)) (c0 : RAMCfg numRegs) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ l.length ∧ c.data.regs rN = k ∧ c.data.regs rR = c0.data.regs rR ∧
  c.data.regs regHp = hpAt A l (c0.data.regs regHp) (l.length - k) ∧
  c.data.regs rT = prevSlot (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp)) (l.length - k) ∧
  c.data.regs rSB = c0.data.regs rSB + 1 + (cs.take (l.length - k)).flatten.length ∧
  (∀ r, ¬ Scratch r → r ≠ regHp → c.data.regs r = c0.data.regs r) ∧
  c.data.mem (c0.data.regs rR) = c0.data.regs regHp ∧ c.data.mem (c0.data.regs regHp) = l.length ∧
  (0 < l.length - k → c.data.mem (c0.data.regs regHp + 1) = hpAt A l (c0.data.regs regHp) 0) ∧
  (∀ i, i + 1 < l.length - k → c.data.mem (hpAt A l (c0.data.regs regHp) i + 1) = hpAt A l (c0.data.regs regHp) (i + 1)) ∧
  (∀ i (hi : i < l.length - k),
    Repr w sEnc (hpAt A l (c0.data.regs regHp) i + 4) (hpAt A l (c0.data.regs regHp) (i + 1))
      c.data.mem t (l[i]'(by omega)) (c.data.mem (hpAt A l (c0.data.regs regHp) i))) ∧
  (∀ a, a ≠ c0.data.regs rR → (a < c0.data.regs regHp ∨ hpAt A l (c0.data.regs regHp) (l.length - k) ≤ a) →
    c.data.mem a = c0.data.mem a)

private theorem prevSlot_bounds [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) (l : List t.denote)
    (hp0 j : Nat) (hj : j ≤ l.length) :
    hp0 + 1 ≤ prevSlot hp0 (hpAt A l hp0) j ∧ prevSlot hp0 (hpAt A l hp0) j < hpAt A l hp0 j := by
  cases j with
  | zero => simp only [prevSlot, hpAt, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]; omega
  | succ m =>
    have h1 := hpAt_succ A l hp0 m (by omega); have h0 : hp0 + 2 ≤ hpAt A l hp0 m := by unfold hpAt; omega
    simp only [prevSlot]; omega

private theorem desListInv_step [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) (l : List t.denote)
    (cs : List (List Nat)) (c0 c c2 : RAMCfg numRegs) (k : Nat) (hk : k + 1 ≤ l.length)
    (hcslen : l.length = cs.length) (h1 : c0.data.regs rONE = 1) (hRlt : c0.data.regs rR < c0.data.regs regHp)
    (hinv : desListInv A l cs c0 (k + 1) c)
    (hpostA : DesIPost w t (l[l.length - (k + 1)]'(by omega)) (cs[l.length - (k + 1)]'(by omega))
      (A.alloc (l[l.length - (k + 1)]'(by omega))) (execs desBodyP1 c) c2) :
    desListInv A l cs c0 k (execs desBodyP2 c2) := by
  dsimp only [desListInv] at hinv ⊢
  set j := l.length - (k + 1) with hj_eq; set hp0 := c0.data.regs regHp; set h := hpAt A l hp0
  have hj : j < l.length := by omega
  have hjcs : j < cs.length := by omega
  have hsucc : h (j + 1) = h j + 4 + A.alloc l[j] := hpAt_succ A l hp0 j hj
  have hprev_bds : hp0 + 1 ≤ prevSlot hp0 h j ∧ prevSlot hp0 h j < h j := prevSlot_bounds A l hp0 j (by omega)
  have h0_le_hj : hp0 + 2 ≤ h j := by unfold h hpAt; omega
  obtain ⟨-, rNc, rRc, hpc_reg, rTc, sbc, regc, mDc, m0c, m1c, mlink, mrepr, memc⟩ := hinv
  simp only [← hj_eq] at hpc_reg rTc sbc m1c mlink mrepr memc
  have cONE : c.data.regs rONE = 1 := (regc rONE nsc fne).trans h1
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := desBodyP1_facts c cONE
  rw [rTc, hpc_reg, rRc, rNc, show k + 1 - 1 = k by omega] at m1; rw [hpc_reg] at r1R r1Hp
  have r1SB : (execs desBodyP1 c).data.regs rSB = c0.data.regs rSB + 1 + (cs.take j).flatten.length := by
    rw [r1o rSB fne fne fne fne, sbc]
  obtain ⟨hpA, rRA, sbA, reprA, memA, regsA⟩ := hpostA
  simp only [← hj_eq] at hpA reprA memA sbA
  rw [r1Hp] at hpA reprA memA; rw [r1R] at rRA reprA memA; rw [r1SB] at sbA
  have hrAj : Repr w sEnc (h j + 4) (h (j + 1)) c2.data.mem t l[j] (c2.data.mem (h j)) := by
    have := reprA (h j + 1 + 1 + 1 + 1) le_rfl
    rwa [show h j + 1 + 1 + 1 + 1 + A.alloc l[j] = h (j + 1) by omega,
      show h j + 1 + 1 + 1 + 1 = h j + 4 by omega] at this
  have r2o : ∀ r, ¬ Scratch r → r ≠ regHp → c2.data.regs r = c0.data.regs r := fun r hr hh => by
    rw [regsA r hr hh, r1o r (ne_of_not_scratch hr rfl) (ne_of_not_scratch hr rfl) (ne_of_not_scratch hr rfl) hh, regc r hr hh]
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE nsc fne).trans h1
  have m2S_D : c2.data.mem (h j + 1 + 1) = c0.data.regs rR := by
    rw [memA _ (by omega) (Or.inl (by omega)), m1, Function.update_of_ne (by omega), Function.update_self]
  have m2S_N : c2.data.mem (h j + 1 + 1 + 1) = k := by rw [memA _ (by omega) (Or.inl (by omega)), m1, Function.update_self]
  have m2_low : ∀ a, a < h j → c2.data.mem a = Function.update c.data.mem (prevSlot hp0 h j) (h j) a := fun a ha => by
    rw [memA a (by omega) (Or.inl (by omega)), m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  set c3 := execs desBodyP2 c2
  obtain ⟨m3, r3T, r3R, r3N, r3o⟩ := desBodyP2_facts c2 c2ONE
  rw [rRA] at r3T r3R r3N; rw [m2S_D] at r3R; rw [m2S_N] at r3N
  have hjk : l.length - k = j + 1 := by omega
  refine ⟨by omega, r3N, r3R, by rw [r3o regHp fne fne fne, hpA, hjk]; omega,
    by rw [r3T, hjk]; rfl, by rw [r3o rSB fne fne fne, sbA, hjk, flatten_take_succ hjcs, List.length_append]; omega,
    fun r hr hh => by rw [r3o r (ne_of_not_scratch hr rfl) (ne_of_not_scratch hr rfl) (ne_of_not_scratch hr rfl), r2o r hr hh],
    by rw [m3, m2_low _ (by omega), Function.update_of_ne (by omega), mDc],
    by rw [m3, m2_low _ (by omega), Function.update_of_ne (by omega), m0c], ?_, ?_, ?_, ?_⟩
  · intro _; rw [m3, m2_low _ (by omega)]
    rcases Nat.eq_zero_or_pos j with hj0 | hjp
    · rw [hj0]; simp only [prevSlot, Function.update_self]
    · obtain ⟨m, hjm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have h0m : hp0 + 2 ≤ h m := by unfold h hpAt; omega
      rw [hjm, show prevSlot hp0 h (m + 1) = h m + 1 from rfl, Function.update_of_ne (by omega), m1c hjp]
  · intro i hi; rw [hjk] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hij | hij
    · obtain ⟨m, hjm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hsi : h (i + 1) = h i + 4 + A.alloc l[i] := hpAt_succ A l hp0 i (by omega)
      have him : h (i + 1) ≤ h m := hpAt_mono A l hp0 (show i + 1 ≤ m by omega)
      have hij' : h (i + 1) ≤ h j := hpAt_mono A l hp0 (show i + 1 ≤ j by omega)
      rw [m3, m2_low _ (by omega), hjm, show prevSlot hp0 h (m + 1) = h m + 1 from rfl, Function.update_of_ne (by omega)]
      exact mlink i hij
    · have hsi : h (i + 1) = h i + 4 + A.alloc l[i] := hpAt_succ A l hp0 i (by omega)
      rw [hij] at hsi
      rw [m3, m2_low _ (by omega), ← hij, show prevSlot hp0 h (i + 1) = h i + 1 from rfl, Function.update_self]
  · intro i hi; rw [hjk] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hij | hij
    · have hsi : h (i + 1) = h i + 4 + A.alloc l[i] := hpAt_succ A l hp0 i (by omega)
      have hij' : h (i + 1) ≤ h j := hpAt_mono A l hp0 (show i + 1 ≤ j by omega)
      obtain ⟨m, hjm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hne_prev : ∀ b, b < h (i + 1) → b ≠ h i + 1 → b ≠ prevSlot hp0 h j := fun b hb1 hb2 => by
        rw [hjm, show prevSlot hp0 h (m + 1) = h m + 1 from rfl]
        rcases Nat.lt_or_eq_of_le (show i ≤ m by omega) with him | rfl
        · have : h (i + 1) ≤ h m := hpAt_mono A l hp0 (show i + 1 ≤ m by omega); omega
        · omega
      rw [show c3.data.mem (h i) = c.data.mem (h i) by rw [m3, m2_low _ (by omega), Function.update_of_ne (hne_prev _ (by omega) (by omega))]]
      exact Repr_stable w sEnc (fun b _ hb2 => by rw [m3, m2_low b (by omega), Function.update_of_ne (hne_prev b hb2 (by omega))]) t _ _ (mrepr i hij)
    · subst i; rw [m3]; exact hrAj
  · intro a ha hout; rw [hjk] at hout
    rw [m3, memA a (by rcases hout with hh | hh <;> omega) (hout.imp (fun _ => by omega) (fun _ => by omega)), m1,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      memc a ha (hout.imp (fun _ => by omega) (fun _ => by omega))]

private theorem desList_body [SigCodec S] {w : Nat} {t : Ty S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (A : DesI w t) (l : List t.denote) (cs : List (List Nat)) (ob : Nat)
    (c0 : RAMCfg numRegs) (hv : ValFitsW w sEnc (.list t) l) (hcs : List.Forall₂ (t.LooseWordEnc w) l cs)
    (h0 : DesIPre w (l.length :: cs.flatten) (desListAlloc A l) c0) (hB1 : BlockAt p ob desBodyP1)
    (hAc : BlockAt p (ob + 9) (A.code (ob + 9))) (hB2 : BlockAt p (ob + 9 + A.len) desBodyP2) (k : Nat) :
    ∃ g, DetB (spec := spec) w M p ob (9 + (A.len + 5)) (desListInv A l cs c0 (k + 1)) g
      (fun _ c' => desListInv A l cs c0 k c') (tBDL A.time l k) := by
  by_cases hk : k + 1 ≤ l.length
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) ob _ _ id _).mono' (fun _ h => hk h.1) (fun _ _ _ h => h) le_rfl⟩
  refine det_point _ _ fun c hpc hinv => ?_
  have hinv_keep := hinv; dsimp only [desListInv] at hinv
  obtain ⟨h1, hz, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ := h0; simp only [List.length_cons] at hsb hdsb hbuf
  set j := l.length - (k + 1) with hj_eq; have hj : j < l.length := by omega
  have hcslen : l.length = cs.length := hcs.length_eq; have hjcs : j < cs.length := by omega
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (ob + 9) l[j] cs[j]
    (hv.2 _ (List.getElem_mem hj)) ((List.forall₂_iff_get.1 hcs).2 j hj hjcs) hAc
  have hsucc := hpAt_succ A l (c0.data.regs regHp) j hj
  have hle_tot := hpAt_le_length A l (c0.data.regs regHp) (j + 1)
  have hprev_bds := prevSlot_bounds A l (c0.data.regs regHp) j (by omega)
  have hsub_len := flatten_sub_len hjcs
  obtain ⟨-, rNc, rRc, hpc_reg, rTc, sbc, regc, -, -, -, -, -, memc⟩ := hinv
  simp only [← hj_eq] at hpc_reg rTc sbc memc
  have cONE : c.data.regs rONE = 1 := (regc rONE nsc fne).trans h1
  set c1 := execs desBodyP1 c
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := desBodyP1_facts c cONE
  rw [rTc, hpc_reg, rRc, rNc, show k + 1 - 1 = k by omega] at m1; rw [hpc_reg] at r1R r1Hp
  have hD1 := det_str_pt (spec := spec) (M := M) desBodyP1 c hB1 (by
    ev_ram [desBodyP1, cONE, hpc_reg, rNc]
    exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega),
      fits_mono hv.1 (by omega), fits_mono hfit (by omega)⟩)
  have r1SB : c1.data.regs rSB = c0.data.regs rSB + 1 + (cs.take j).flatten.length := by
    rw [r1o rSB fne fne fne fne, sbc]
  have h0_le_hj : c0.data.regs regHp + 2 ≤ hpAt A l (c0.data.regs regHp) j := by unfold hpAt; omega
  have hpreA : DesIPre w cs[j] (A.alloc l[j]) c1 :=
    ⟨(r1o rONE fne fne fne fne).trans cONE, (r1o rZ fne fne fne fne).trans ((regc rZ nsc fne).trans hz),
      (r1o rWR fne fne fne fne).trans ((regc rWR nsc fne).trans hwr),
      by dsimp only [c1]; rw [r1R, r1Hp]; omega, by dsimp only [c1]; rw [r1SB, r1Hp]; omega,
      Or.inr (by dsimp only [c1]; rw [r1SB, r1R]; omega),
      fun m hm => by
        dsimp only [c1]
        rw [r1SB, m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          memc _ (by rcases hdsb with h | h <;> omega) (Or.inl (by omega)),
          show c0.data.regs rSB + 1 + (cs.take j).flatten.length + m = c0.data.regs rSB + ((cs.take j).flatten.length + m + 1) by omega,
          hbuf ((cs.take j).flatten.length + m + 1) (by omega), List.getElem_cons_succ]
        exact flatten_sub_getElem hjcs hm,
      by dsimp only [c1]; rw [r1Hp]; exact fits_mono hfit (by omega)⟩
  set c2 := gA c1
  obtain ⟨-, hpostA, -⟩ := hA.facts (by rw [execs_pc, hpc]; rfl) hpreA
  have rRA : c2.data.regs rR = hpAt A l (c0.data.regs regHp) j := hpostA.2.1.trans r1R
  have c2ONE : c2.data.regs rONE = 1 :=
    (hpostA.2.2.2.2.2 rONE nsc fne).trans ((r1o rONE fne fne fne fne).trans cONE)
  have hD2 := det_str_pt (spec := spec) (M := M) desBodyP2 c2 hB2 (by
    ev_ram [desBodyP2, c2ONE, rRA]
    exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩)
  have h13 := det_seq hD1 (det_seq (hA.mono' (Pre' := (· = c1)) (fun _ h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl) hD2
    fun _ _ h' _ => by rw [h']) fun _ _ h' _ => by rw [h']
  refine ⟨_, h13.mono' (fun _ h' => h') (fun c' _ _ _ e => ?_) ?_⟩
  · subst c'; exact desListInv_step A l cs c0 c c2 k hk hcslen h1 hRlt hinv_keep hpostA
  · unfold tBDL; rw [List.getElem?_reverse (by omega), show l.length - 1 - k = j by omega,
      List.getElem?_eq_getElem hj]; rfl

theorem desList_ok [SigCodec S] {w : Nat} {t : Ty S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (A : DesI w t) (o : Nat) (l : List t.denote) (ws : List Nat)
    (hv : ValFitsW w sEnc (.list t) l) (henc : (Ty.list t).LooseWordEnc w l ws)
    (hc : BlockAt p o (desPreL ++ (.branch (.eq rN rZ) (o + 6 + (9 + (A.len + 5)) + 2) ::
      (desBodyP1 ++ (A.code (o + 6 + 1 + 9) ++ (desBodyP2 ++ [.jump (o + 6)])))))) :
    ∃ g, DetB (spec := spec) w M p o (6 + ((9 + (A.len + 5)) + 2))
      (DesIPre w ws (desListAlloc A l)) g (DesIPost w (.list t) l ws (desListAlloc A l))
      (desListTime A l) := by
  obtain ⟨cs, rfl, hcs⟩ := henc
  obtain ⟨hP, hR⟩ := blockAt_app hc (rfl : desPreL.length = 6)
  change BlockAt p (o + 6) _ at hR
  obtain ⟨hbrB, hR2⟩ := blockAt_app (b₁ := [_]) hR (rfl : ([_] : List _).length = 1)
  change BlockAt p (o + 6 + 1) _ at hR2
  obtain ⟨hB1, hR3⟩ := blockAt_app hR2 (rfl : desBodyP1.length = 9)
  change BlockAt p (o + 6 + 1 + 9) _ at hR3
  obtain ⟨hAc, hR4⟩ := blockAt_app hR3 (A.code_length _)
  obtain ⟨hB2, hJ⟩ := blockAt_app hR4 (rfl : desBodyP2.length = 5)
  change BlockAt p (o + 6 + 1 + 9 + A.len + 5) _ at hJ
  have hbr := hbrB.singleton; have hj := hJ.singleton
  rw [show o + 6 + 1 + 9 + A.len + 5 = o + 6 + 1 + (9 + (A.len + 5)) by omega] at hj
  refine det_point _ _ fun c0 _ hpre => ?_
  have hBody := desList_body (spec := spec) M p A l cs (o + 6 + 1) c0 hv hcs hpre hB1 hAc hB2
  obtain ⟨h1, hz, _, hRlt, hsb, hdsb, hbuf, hfit⟩ := hpre
  set c1 := execs desPreL c0
  obtain ⟨m1, r1N, r1SB, r1T, r1Hp, r1o⟩ := desPreL_facts c0 h1 (by simp only [List.length_cons] at hdsb; rcases hdsb with h | h <;> omega)
  have hlen0 : c0.data.mem (c0.data.regs rSB) = l.length := by simpa only [Nat.add_zero, List.getElem_cons_zero] using hbuf 0 (Nat.zero_lt_succ _)
  rw [hlen0] at m1 r1N
  have hD0 := det_str_pt (spec := spec) (M := M) desPreL c0 hP (by
    ev_ram [desPreL, h1]
    exact ⟨fits_mono hfit (by simp only [List.length_cons] at hsb; omega),
      fits_mono hfit (by unfold desListAlloc; omega), fits_mono hfit (by unfold desListAlloc; omega)⟩)
  have hInv0 : desListInv A l cs c0 l.length c1 :=
    ⟨le_rfl, r1N, r1o rR fne fne fne fne, by rw [Nat.sub_self, r1Hp]; simp only [hpAt, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero],
      by rw [Nat.sub_self]; exact r1T, by rw [Nat.sub_self, List.take_zero, List.flatten_nil, List.length_nil, r1SB],
      fun r hr hh => r1o r (ne_of_not_scratch hr rfl) (ne_of_not_scratch hr rfl) (ne_of_not_scratch hr rfl) hh,
      by rw [m1, Function.update_of_ne (by omega), Function.update_self], by rw [m1, Function.update_self],
      fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega,
      fun a ha hout => by rw [Nat.sub_self] at hout; simp only [hpAt, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at hout; rw [m1, Function.update_of_ne (by omega), Function.update_of_ne ha]⟩
  obtain ⟨_, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (o := o + 6)
    (lb := 9 + (A.len + 5)) (tBDL A.time l) (.eq rN rZ) (desListInv A l cs c0)
    (fun c => c.data.regs rN) hbr hj (fun _ _ _ h => h)
    (fun _ _ h => by simp only [condHolds, h.2.1, (h.2.2.2.2.2.2.1 rZ nsc fne).trans hz, decide_true])
    (fun _ _ _ h => by simp only [condHolds, h.2.1, (h.2.2.2.2.2.2.1 rZ nsc fne).trans hz, Nat.succ_ne_zero, decide_false])
    (fun _ _ h => h.2.1) hBody l.length
  refine ⟨_, (det_seq hD0 hL fun _ _ h _ => by rw [h]; exact hInv0).mono' (fun _ h => h) ?_ (Nat.le_of_eq (by rw [loopT_tBDL]; rfl))⟩
  rintro c - - ⟨-, -, _, rRf, hpf, -, sbf, regsf, mDf, m0f, m1f, mlinkf, mreprf, memf⟩ e
  subst c; simp only [Nat.sub_zero] at hpf sbf m1f mlinkf mreprf memf
  rw [hcs.length_eq, List.take_length] at sbf
  have hplen : hpAt A l (c0.data.regs regHp) l.length = c0.data.regs regHp + desListAlloc A l := by
    simp only [hpAt, desListAlloc, List.take_length]; omega
  rw [hplen] at hpf memf
  refine ⟨hpf, rRf, by rw [sbf, List.length_cons]; omega, fun hb' hle => ?_, memf, regsf⟩
  rw [mDf]
  have hcp := cellPtr_of_links _ (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp)) l.length m1f mlinkf
  refine ⟨by omega, hle, by unfold desListAlloc; omega, m0f, hv.1, fun k hk => ?_⟩
  rw [hcp k hk]
  have := hpAt_succ A l (c0.data.regs regHp) k hk
  have hk_le := hpAt_le_length A l (c0.data.regs regHp) (k + 1)
  have : c0.data.regs regHp + 2 ≤ hpAt A l (c0.data.regs regHp) k := by unfold hpAt; omega
  exact ⟨by omega, by omega, Repr_lower_all (by omega) t _ _ (Repr_mono w sEnc _ hk_le t _ _ (mreprf k hk))⟩

/-- **List deserializer**: reads the length word, allocates header `[len, first]`, and builds each
cons cell and element via a counted loop. -/
@[expose] def desList [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) : DesI w (.list t) where
  code o := desPreL ++ (.branch (.eq rN rZ) (o + 6 + (9 + (A.len + 5)) + 2) ::
    (desBodyP1 ++ (A.code (o + 6 + 1 + 9) ++ (desBodyP2 ++ [.jump (o + 6)]))))
  len := 6 + ((9 + (A.len + 5)) + 2)
  code_length o := by simp only [desPreL, desBodyP1, desBodyP2, A.code_length, List.length_append, List.length_cons, List.length_nil]; omega
  qfree o := (qfree_lit rfl).append (QFree.cons rfl
    ((qfree_lit rfl).append ((A.qfree _).append ((qfree_lit rfl).append (qfree_lit rfl)))))
  alloc := desListAlloc A
  time := desListTime A
  ok {ι spec _ _} M p o l ws hv henc hc := desList_ok (spec := spec) M p A o l ws hv henc hc

end Computational.Proofs.WordRAM.Compile.MacroWord.DesList
