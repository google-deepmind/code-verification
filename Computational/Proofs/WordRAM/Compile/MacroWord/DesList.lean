/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.SerList

/-!
# List deserializer combinator (op-call templates, H12b)

**Not trusted.**

`desList A` deserializes `len :: cs₀ ++ … ++ cs_{len-1}` into a heap list (header `[len, first]` at
`hp0`, cells `[head, next, savedD, savedCount]` at deterministic offsets `hpAt i`, element payloads
built in `[hpAt i + 4, hpAt (i + 1))` by `A`). At each loop head `rR = D`, `rN = k` (remaining
elements), and `rT` holds the predecessor link slot (`hp0 + 1` initially, `hpAt (j - 1) + 1`
thereafter), so even `len = 0` exits with `rR = D` and needs no epilogue.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.DesList

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr cellPtr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_mono
  Repr_stable execs_pc)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rT rONE rZ rWR rN rSB
  fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree QFree.append QFree.cons)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (DesI DesIPre DesIPost Scratch
  qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (cellPtr_succ sum_take_le
  sum_take_succ)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Arithmetic and list helpers -/

/-- Body time of the iteration with `k` elements left after it (`9 + A.time l[len-1-k] + 5`). -/
@[expose] def tBDL {α : Type} (f : α → Nat) (l : List α) (k : Nat) : Nat :=
  9 + ((l.reverse[k]?.map f).getD 0 + 5)

theorem loopT_tBDL {α : Type} (f : α → Nat) (l : List α) :
    loopT (tBDL f l) l.length = (l.map fun a => f a + 16).sum + 1 := by
  unfold loopT tBDL
  congr 1
  rw [← List.sum_reverse (l.map _), ← List.map_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 _
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem (by simpa using h1 : i < l.reverse.length)]
  omega

/-- Predecessor link slot before element `j`: header's `first` slot at `0`, previous cell's `next`
slot at `m + 1`. -/
@[expose] def prevSlot (hp0 : Nat) (h : Nat → Nat) : Nat → Nat
  | 0 => hp0 + 1
  | m + 1 => h m + 1

theorem flatten_take_succ {cs : List (List Nat)} {j : Nat} (hj : j < cs.length) :
    (cs.take (j + 1)).flatten = (cs.take j).flatten ++ cs[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.flatten_append,
    List.flatten_singleton]

theorem flatten_sub_len {cs : List (List Nat)} {j : Nat} (hj : j < cs.length) :
    (cs.take j).flatten.length + cs[j].length ≤ cs.flatten.length := by
  have h1 : (cs.take (j + 1)).flatten.length ≤ cs.flatten.length := by
    conv_rhs => rw [← List.take_append_drop (j + 1) cs]
    rw [List.flatten_append, List.length_append]; omega
  rw [flatten_take_succ hj, List.length_append] at h1
  exact h1

theorem flatten_sub_getElem {cs : List (List Nat)} {j m : Nat} (hj : j < cs.length)
    (hm : m < cs[j].length) :
    cs.flatten[(cs.take j).flatten.length + m]'(by
      have := flatten_sub_len hj; omega) = cs[j][m] := by
  have hsplit : cs = cs.take j ++ (cs[j] :: cs.drop (j + 1)) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  conv_lhs =>
    arg 1
    rw [hsplit, List.flatten_append, List.flatten_cons]
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact List.getElem_append_left hm

theorem cellPtr_of_links (mem : Nat → Nat) (hp0 : Nat) (h : Nat → Nat) (L : Nat)
    (h0 : 0 < L → mem (hp0 + 1) = h 0)
    (hs : ∀ i, i + 1 < L → mem (h i + 1) = h (i + 1)) :
    ∀ i, i < L → cellPtr mem (mem (hp0 + 1)) i = h i
  | 0, hi => h0 hi
  | i + 1, hi => by
      rw [cellPtr_succ, cellPtr_of_links mem hp0 h L h0 hs i (by omega), hs i hi]

/-! ## 2. Straight-line pieces -/

/-- Prologue: `mem[D] := hp0`, `rN := mem[rSB]`, `rSB++`, `mem[hp0] := rN`, `rT := hp0 + 1`,
`regHp := hp0 + 2` (`rR = D` kept). -/
@[expose] def desPreL : List (RAMInstr numRegs) :=
  [.store rR regHp, .load rN rSB, .bin .add rSB rSB rONE,
    .store regHp rN, .bin .add rT regHp rONE, .bin .add regHp rT rONE]

/-- Before element `j` (`cur = regHp`): link `mem[rT] := cur`, save `mem[cur + 2] := D` and
`mem[cur + 3] := rN - 1`, set `rR := cur` and `regHp := cur + 4`. -/
@[expose] def desBodyP1 : List (RAMInstr numRegs) :=
  [.store rT regHp, .bin .add rT regHp rONE, .bin .add rT rT rONE, .store rT rR,
    .bin .add rT rT rONE, .bin .sub rN rN rONE, .store rT rN, .copy rR regHp,
    .bin .add regHp rT rONE]

/-- After element `j` (`rR = cur` preserved by `A`): set `rT := cur + 1`, restore
`rR := mem[cur + 2] = D`, restore `rN := mem[cur + 3] = k`. -/
@[expose] def desBodyP2 : List (RAMInstr numRegs) :=
  [.bin .add rT rR rONE, .bin .add rN rT rONE, .load rR rN, .bin .add rN rN rONE, .load rN rN]

theorem desPreL_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hne : c.data.regs rR ≠ c.data.regs rSB) :
    (execs desPreL c).data.mem =
      Function.update (Function.update c.data.mem (c.data.regs rR) (c.data.regs regHp))
        (c.data.regs regHp) (c.data.mem (c.data.regs rSB)) ∧
    (execs desPreL c).data.regs rN = c.data.mem (c.data.regs rSB) ∧
    (execs desPreL c).data.regs rSB = c.data.regs rSB + 1 ∧
    (execs desPreL c).data.regs rT = c.data.regs regHp + 1 ∧
    (execs desPreL c).data.regs regHp = c.data.regs regHp + 1 + 1 ∧
    (∀ i, i ≠ rN → i ≠ rSB → i ≠ rT → i ≠ regHp →
      (execs desPreL c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i h2 h3 h4 h5 => ?_⟩ <;>
    simp +decide [desPreL, exec, set_regs, RAMBinOp.eval, Function.update_of_ne hne.symm, *]

theorem desBodyP1_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs desBodyP1 c).data.mem =
      Function.update
        (Function.update
          (Function.update c.data.mem (c.data.regs rT) (c.data.regs regHp))
          (c.data.regs regHp + 1 + 1) (c.data.regs rR))
        (c.data.regs regHp + 1 + 1 + 1) (c.data.regs rN - 1) ∧
    (execs desBodyP1 c).data.regs rR = c.data.regs regHp ∧
    (execs desBodyP1 c).data.regs regHp = c.data.regs regHp + 1 + 1 + 1 + 1 ∧
    (∀ i, i ≠ rR → i ≠ rT → i ≠ rN → i ≠ regHp →
      (execs desBodyP1 c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, fun i h2 h3 h4 h5 => ?_⟩ <;>
    simp +decide [desBodyP1, exec, set_regs, RAMBinOp.eval, *]

theorem desBodyP2_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs desBodyP2 c).data.mem = c.data.mem ∧
    (execs desBodyP2 c).data.regs rT = c.data.regs rR + 1 ∧
    (execs desBodyP2 c).data.regs rR = c.data.mem (c.data.regs rR + 1 + 1) ∧
    (execs desBodyP2 c).data.regs rN = c.data.mem (c.data.regs rR + 1 + 1 + 1) ∧
    (∀ i, i ≠ rT → i ≠ rR → i ≠ rN → (execs desBodyP2 c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [desBodyP2, exec, set_regs, RAMBinOp.eval, *]

theorem desPreL_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hsb : Fits w (c.data.regs rSB + 1)) (hhp : Fits w (c.data.regs regHp + 2)) :
    SafeAll w desPreL c := by
  simp +decide [desPreL, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
  exact ⟨hsb, fits_mono hhp (by omega), fits_mono hhp (by omega)⟩

theorem desBodyP1_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hhp : Fits w (c.data.regs regHp + 4)) (hn : Fits w (c.data.regs rN - 1)) :
    SafeAll w desBodyP1 c := by
  simp +decide [desBodyP1, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
  exact ⟨fits_mono hhp (by omega), fits_mono hhp (by omega), fits_mono hhp (by omega),
    hn, fits_mono hhp (by omega)⟩

theorem desBodyP2_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hrr : Fits w (c.data.regs rR + 3)) : SafeAll w desBodyP2 c := by
  simp +decide [desBodyP2, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
  exact ⟨fits_mono hrr (by omega), fits_mono hrr (by omega), fits_mono hrr (by omega)⟩

/-! ## 3. Loop invariant and proof -/

section List

variable [SigCodec S] {w : Nat} {t : Ty S}

@[expose] def desListCode (A : DesI w t) (o : Nat) : List (RAMInstr numRegs) :=
  desPreL ++ (.branch (.eq rN rZ) (o + 6 + (9 + (A.len + 5)) + 2) ::
    (desBodyP1 ++ (A.code (o + 6 + 1 + 9) ++ (desBodyP2 ++ [.jump (o + 6)]))))

@[expose] def desListAlloc (A : DesI w t) (l : List t.denote) : Nat :=
  2 + (l.map fun a => 4 + A.alloc a).sum

@[expose] def desListTime (A : DesI w t) (l : List t.denote) : Nat :=
  6 + ((l.map fun a => A.time a + 16).sum + 1)

/-- Deterministic heap offset before element `m` (`0 ≤ m ≤ l.length`). -/
@[expose] def hpAt (A : DesI w t) (l : List t.denote) (hp0 m : Nat) : Nat :=
  hp0 + 2 + ((l.take m).map fun a => 4 + A.alloc a).sum

theorem hpAt_zero (A : DesI w t) (l : List t.denote) (hp0 : Nat) :
    hpAt A l hp0 0 = hp0 + 2 := by simp [hpAt]

theorem hpAt_length (A : DesI w t) (l : List t.denote) (hp0 : Nat) :
    hpAt A l hp0 l.length = hp0 + desListAlloc A l := by
  simp [hpAt, desListAlloc]; omega

theorem hpAt_succ (A : DesI w t) (l : List t.denote) (hp0 j : Nat) (hj : j < l.length) :
    hpAt A l hp0 (j + 1) = hpAt A l hp0 j + 4 + A.alloc l[j] := by
  simp only [hpAt, sum_take_succ _ _ _ hj]; omega

theorem hpAt_mono (A : DesI w t) (l : List t.denote) (hp0 : Nat) {a b : Nat} (hab : a ≤ b) :
    hpAt A l hp0 a ≤ hpAt A l hp0 b := by
  have heq : l.take a = (l.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
  have hle := sum_take_le (fun x => 4 + A.alloc x) (l.take b) a
  rw [← heq] at hle
  simp only [hpAt]; omega

theorem hpAt_le_length (A : DesI w t) (l : List t.denote) (hp0 m : Nat) :
    hpAt A l hp0 m ≤ hp0 + desListAlloc A l := by
  simp only [hpAt, desListAlloc]
  have := sum_take_le (fun x => 4 + A.alloc x) l m
  omega

/-- Loop invariant with `k` elements remaining (`j = l.length - k` built). -/
@[expose] def desListInv (A : DesI w t) (l : List t.denote) (cs : List (List Nat)) (c0 : RAMCfg numRegs)
    (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ l.length ∧
  c.data.regs rN = k ∧
  c.data.regs rR = c0.data.regs rR ∧
  c.data.regs regHp = hpAt A l (c0.data.regs regHp) (l.length - k) ∧
  c.data.regs rT = prevSlot (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp)) (l.length - k) ∧
  c.data.regs rSB = c0.data.regs rSB + 1 + (cs.take (l.length - k)).flatten.length ∧
  (∀ r, ¬ Scratch r → r ≠ regHp → c.data.regs r = c0.data.regs r) ∧
  c.data.mem (c0.data.regs rR) = c0.data.regs regHp ∧
  c.data.mem (c0.data.regs regHp) = l.length ∧
  (0 < l.length - k →
    c.data.mem (c0.data.regs regHp + 1) = hpAt A l (c0.data.regs regHp) 0) ∧
  (∀ i, i + 1 < l.length - k →
    c.data.mem (hpAt A l (c0.data.regs regHp) i + 1) =
      hpAt A l (c0.data.regs regHp) (i + 1)) ∧
  (∀ i (hi : i < l.length - k),
    Repr w sEnc (hpAt A l (c0.data.regs regHp) i + 4) (hpAt A l (c0.data.regs regHp) (i + 1))
      c.data.mem t (l[i]'(by omega)) (c.data.mem (hpAt A l (c0.data.regs regHp) i))) ∧
  (∀ a, a ≠ c0.data.regs rR →
    (a < c0.data.regs regHp ∨ hpAt A l (c0.data.regs regHp) (l.length - k) ≤ a) →
    c.data.mem a = c0.data.mem a)

theorem prevSlot_bounds (A : DesI w t) (l : List t.denote) (hp0 j : Nat) (hj : j ≤ l.length) :
    hp0 + 1 ≤ prevSlot hp0 (hpAt A l hp0) j ∧
    prevSlot hp0 (hpAt A l hp0) j < hpAt A l hp0 j := by
  cases j with
  | zero => simp [prevSlot, hpAt_zero]
  | succ m =>
    have hm : m < l.length := by omega
    have h1 := hpAt_succ A l hp0 m hm
    have h0 := hpAt_mono A l hp0 (Nat.zero_le m)
    rw [hpAt_zero] at h0
    simp only [prevSlot]; omega

theorem desListInv_step (A : DesI w t) (l : List t.denote) (cs : List (List Nat))
    (c0 c c2 : RAMCfg numRegs) (k : Nat) (hk : k + 1 ≤ l.length) (hcslen : l.length = cs.length)
    (h1 : c0.data.regs rONE = 1) (hRlt : c0.data.regs rR < c0.data.regs regHp)
    (hinv : desListInv A l cs c0 (k + 1) c)
    (hpostA : DesIPost w t (l[l.length - (k + 1)]'(by omega)) (cs[l.length - (k + 1)]'(by omega))
      (A.alloc (l[l.length - (k + 1)]'(by omega))) (execs desBodyP1 c) c2) :
    desListInv A l cs c0 k (execs desBodyP2 c2) := by
  dsimp only [desListInv] at hinv ⊢
  have hj : l.length - (k + 1) < l.length := by omega
  have hjcs : l.length - (k + 1) < cs.length := by omega
  have hsucc : hpAt A l (c0.data.regs regHp) (l.length - (k + 1) + 1) =
      hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 4 +
        A.alloc l[l.length - (k + 1)] :=
    hpAt_succ A l (c0.data.regs regHp) (l.length - (k + 1)) hj
  have hprev_bds := prevSlot_bounds A l (c0.data.regs regHp) (l.length - (k + 1)) (by omega)
  obtain ⟨-, rNc, rRc, hpc_reg, rTc, sbc, regc, mDc, m0c, m1c, mlink, mrepr, memc⟩ := hinv
  have cONE : c.data.regs rONE = 1 := (regc rONE (by decide) (by decide)).trans h1
  obtain ⟨c1, hc1⟩ : ∃ c1, execs desBodyP1 c = c1 := ⟨_, rfl⟩
  rw [hc1] at hpostA
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := desBodyP1_facts c cONE
  rw [hc1] at m1 r1R r1Hp r1o
  rw [rTc, hpc_reg, rRc, rNc, show k + 1 - 1 = k by omega] at m1
  rw [hpc_reg] at r1R r1Hp
  have r1SB : c1.data.regs rSB =
      c0.data.regs rSB + 1 + (cs.take (l.length - (k + 1))).flatten.length := by
    rw [r1o rSB (by decide) (by decide) (by decide) (by decide), sbc]
  obtain ⟨hpA, rRA, sbA, reprA, memA, regsA⟩ := hpostA
  rw [r1Hp] at hpA reprA memA
  rw [r1R] at rRA reprA memA
  rw [r1SB] at sbA
  have hrAj : Repr w sEnc (hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 4)
      (hpAt A l (c0.data.regs regHp) (l.length - (k + 1) + 1)) c2.data.mem t
      l[l.length - (k + 1)]
      (c2.data.mem (hpAt A l (c0.data.regs regHp) (l.length - (k + 1)))) := by
    have := reprA (hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 1 + 1 + 1 + 1) le_rfl
    rwa [show hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 1 + 1 + 1 + 1 +
        A.alloc l[l.length - (k + 1)] =
        hpAt A l (c0.data.regs regHp) (l.length - (k + 1) + 1) by omega,
      show hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 1 + 1 + 1 + 1 =
        hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 4 by omega] at this
  have r2o : ∀ r, ¬ Scratch r → r ≠ regHp → c2.data.regs r = c0.data.regs r := fun r hr hh => by
    rw [regsA r hr hh,
      r1o r (fun e => hr (e ▸ by decide)) (fun e => hr (e ▸ by decide))
        (fun e => hr (e ▸ by decide)) hh,
      regc r hr hh]
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide)).trans h1
  have m2S_D :
      c2.data.mem (hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 1 + 1) =
        c0.data.regs rR := by
    rw [memA _ (by omega) (Or.inl (by omega)), m1, Function.update_of_ne (by omega),
      Function.update_self]
  have m2S_N :
      c2.data.mem (hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 1 + 1 + 1) = k := by
    rw [memA _ (by omega) (Or.inl (by omega)), m1, Function.update_self]
  have m2_low : ∀ a, a < hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) →
      c2.data.mem a = Function.update c.data.mem
        (prevSlot (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp)) (l.length - (k + 1)))
        (hpAt A l (c0.data.regs regHp) (l.length - (k + 1))) a := fun a ha => by
    rw [memA a (by omega) (Or.inl (by omega)), m1, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  obtain ⟨c3, hc3⟩ : ∃ c3, execs desBodyP2 c2 = c3 := ⟨_, rfl⟩
  obtain ⟨m3, r3T, r3R, r3N, r3o⟩ := desBodyP2_facts c2 c2ONE
  rw [hc3] at m3 r3T r3R r3N r3o ⊢
  rw [rRA] at r3T r3R r3N
  rw [m2S_D] at r3R
  rw [m2S_N] at r3N
  have hjk : l.length - k = l.length - (k + 1) + 1 := by omega
  have h0_le_hj : c0.data.regs regHp + 2 ≤
      hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) := by
    have := hpAt_mono A l (c0.data.regs regHp) (Nat.zero_le (l.length - (k + 1)))
    rwa [hpAt_zero] at this
  refine ⟨by omega, r3N, r3R, ?_, ?_, ?_, fun r hr hh => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r3o regHp (by decide) (by decide) (by decide), hpA, hjk]; omega
  · rw [r3T, hjk]; rfl
  · rw [r3o rSB (by decide) (by decide) (by decide), sbA, hjk, flatten_take_succ hjcs,
      List.length_append]; omega
  · rw [r3o r (fun e => hr (e ▸ by decide)) (fun e => hr (e ▸ by decide))
      (fun e => hr (e ▸ by decide)), r2o r hr hh]
  · rw [m3, m2_low _ (by omega), Function.update_of_ne (by omega), mDc]
  · rw [m3, m2_low _ (by omega), Function.update_of_ne (by omega), m0c]
  · intro _
    rw [m3, m2_low _ (by omega)]
    rcases Nat.eq_zero_or_pos (l.length - (k + 1)) with hj0 | hjp
    · simp [hj0, prevSlot]
    · obtain ⟨m, hm⟩ : ∃ m, l.length - (k + 1) = m + 1 := ⟨l.length - (k + 1) - 1, by omega⟩
      have h0m := hpAt_mono A l (c0.data.regs regHp) (Nat.zero_le m)
      rw [hpAt_zero] at h0m
      rw [hm,
        show prevSlot (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp)) (m + 1) =
          hpAt A l (c0.data.regs regHp) m + 1 from rfl,
        Function.update_of_ne (by omega), m1c hjp]
  · intro i hi
    rw [hjk] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hij | h_eq
    · have hi1 : hpAt A l (c0.data.regs regHp) i + 4 ≤
          hpAt A l (c0.data.regs regHp) (i + 1) := by
        have := hpAt_succ A l (c0.data.regs regHp) i (by omega); omega
      have hi2 : hpAt A l (c0.data.regs regHp) (i + 1) ≤
          hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) :=
        hpAt_mono A l (c0.data.regs regHp) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, l.length - (k + 1) = m + 1 := ⟨l.length - (k + 1) - 1, by omega⟩
      have him : hpAt A l (c0.data.regs regHp) (i + 1) ≤
          hpAt A l (c0.data.regs regHp) m :=
        hpAt_mono A l (c0.data.regs regHp) (by omega)
      rw [m3, m2_low _ (by omega), hm,
        show prevSlot (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp)) (m + 1) =
          hpAt A l (c0.data.regs regHp) m + 1 from rfl,
        Function.update_of_ne (by omega)]
      exact mlink i hij
    · rw [← h_eq] at m2_low
      have hi1 : hpAt A l (c0.data.regs regHp) i + 1 <
          hpAt A l (c0.data.regs regHp) (i + 1) := by
        have := hpAt_succ A l (c0.data.regs regHp) i (by omega); omega
      rw [m3, m2_low _ hi1]
      simp [prevSlot]
  · intro i hi
    rw [hjk] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hij | rfl
    · have hi_succ := hpAt_succ A l (c0.data.regs regHp) i (by omega)
      have hi_le : hpAt A l (c0.data.regs regHp) (i + 1) ≤
          hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) :=
        hpAt_mono A l (c0.data.regs regHp) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, l.length - (k + 1) = m + 1 := ⟨l.length - (k + 1) - 1, by omega⟩
      have hprev_ne : ∀ b, hpAt A l (c0.data.regs regHp) i + 4 ≤ b →
          b < hpAt A l (c0.data.regs regHp) (i + 1) →
          b ≠ prevSlot (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp))
            (l.length - (k + 1)) := by
        intro b hb1 hb2
        rw [hm,
          show prevSlot (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp)) (m + 1) =
            hpAt A l (c0.data.regs regHp) m + 1 from rfl]
        rcases Nat.lt_or_eq_of_le (show i ≤ m by omega) with him | rfl
        · have := hpAt_mono A l (c0.data.regs regHp) (show i + 1 ≤ m by omega); omega
        · omega
      have hhead_ne : hpAt A l (c0.data.regs regHp) i ≠
          prevSlot (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp))
            (l.length - (k + 1)) := by
        rw [hm,
          show prevSlot (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp)) (m + 1) =
            hpAt A l (c0.data.regs regHp) m + 1 from rfl]
        rcases Nat.lt_or_eq_of_le (show i ≤ m by omega) with him | rfl
        · have := hpAt_mono A l (c0.data.regs regHp) (show i + 1 ≤ m by omega); omega
        · omega
      have hag : AgreeOn (hpAt A l (c0.data.regs regHp) i + 4)
          (hpAt A l (c0.data.regs regHp) (i + 1)) c.data.mem c3.data.mem :=
        fun b hb1 hb2 => by
          rw [m3, m2_low b (by omega), Function.update_of_ne (hprev_ne b hb1 hb2)]
      have hhd : c3.data.mem (hpAt A l (c0.data.regs regHp) i) =
          c.data.mem (hpAt A l (c0.data.regs regHp) i) := by
        rw [m3, m2_low _ (by omega), Function.update_of_ne hhead_ne]
      rw [hhd]
      exact Repr_stable w sEnc hag t _ _ (mrepr i hij)
    · rw [m3]
      exact hrAj
  · intro a ha hout
    rw [hjk] at hout
    have hmA : a < hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 1 + 1 + 1 + 1 ∨
        hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 1 + 1 + 1 + 1 +
          A.alloc l[l.length - (k + 1)] ≤ a := by
      rcases hout with hh | hh
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hmC : a < c0.data.regs regHp ∨
        hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) ≤ a := by
      rcases hout with hh | hh
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hneA : a ≠ hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) := by
      rcases hout with hh | hh <;> omega
    rw [m3, memA a hneA hmA, m1,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), memc a ha hmC]

theorem desList_body {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : DesI w t) (l : List t.denote) (cs : List (List Nat)) (ob : Nat) (c0 : RAMCfg numRegs)
    (hv : ValFitsW w sEnc (.list t) l)
    (hcs : List.Forall₂ (t.LooseWordEnc w) l cs)
    (h0 : DesIPre w (l.length :: cs.flatten) (desListAlloc A l) c0)
    (hB1 : BlockAt p ob desBodyP1) (hAc : BlockAt p (ob + 9) (A.code (ob + 9)))
    (hB2 : BlockAt p (ob + 9 + A.len) desBodyP2) (k : Nat) :
    ∃ g, DetB (spec := spec) w M p ob (9 + (A.len + 5)) (desListInv A l cs c0 (k + 1)) g
      (fun _ c' => desListInv A l cs c0 k c') (tBDL A.time l k) := by
  by_cases hk : k + 1 ≤ l.length
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) ob _ _ id
      (fun _ c' => desListInv A l cs c0 k c')).mono' (fun c h => hk h.1) (fun _ _ _ h => h) le_rfl⟩
  refine det_point _ _ (fun c hpc hinv => ?_)
  have hinv_keep := hinv
  dsimp only [desListInv] at hinv
  obtain ⟨h1, hz, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ := h0
  simp only [List.length_cons] at hsb hdsb hbuf
  have hj : l.length - (k + 1) < l.length := by omega
  have hcslen : l.length = cs.length := hcs.length_eq
  have hjcs : l.length - (k + 1) < cs.length := by omega
  have hencj : t.LooseWordEnc w l[l.length - (k + 1)] cs[l.length - (k + 1)] :=
    (List.forall₂_iff_get.1 hcs).2 (l.length - (k + 1)) hj hjcs
  have hvj : ValFitsW w sEnc t l[l.length - (k + 1)] := hv.2 _ (List.getElem_mem hj)
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (ob + 9) l[l.length - (k + 1)] cs[l.length - (k + 1)]
    hvj hencj hAc
  have hsucc : hpAt A l (c0.data.regs regHp) (l.length - (k + 1) + 1) =
      hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) + 4 +
        A.alloc l[l.length - (k + 1)] :=
    hpAt_succ A l (c0.data.regs regHp) (l.length - (k + 1)) hj
  have hle_tot : hpAt A l (c0.data.regs regHp) (l.length - (k + 1) + 1) ≤
      c0.data.regs regHp + desListAlloc A l :=
    hpAt_le_length A l (c0.data.regs regHp) (l.length - (k + 1) + 1)
  have hprev_bds := prevSlot_bounds A l (c0.data.regs regHp) (l.length - (k + 1)) (by omega)
  have hsub_len := flatten_sub_len hjcs
  obtain ⟨-, rNc, rRc, hpc_reg, rTc, sbc, regc, -, -, -, -, -, memc⟩ := hinv
  have cONE : c.data.regs rONE = 1 := (regc rONE (by decide) (by decide)).trans h1
  -- B1
  obtain ⟨c1, hc1⟩ : ∃ c1, execs desBodyP1 c = c1 := ⟨_, rfl⟩
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := desBodyP1_facts c cONE
  rw [hc1] at m1 r1R r1Hp r1o
  rw [rTc, hpc_reg, rRc, rNc, show k + 1 - 1 = k by omega] at m1
  rw [hpc_reg] at r1R r1Hp
  have hsafe1 : SafeAll w desBodyP1 c := desBodyP1_safe c cONE
    (by rw [hpc_reg]; exact fits_mono hfit (by omega))
    (by rw [rNc]; exact fits_mono hv.1 (by omega))
  have hpc1 : c1.pc = ob + 9 := by rw [← hc1, execs_pc, hpc]; rfl
  have r1SB : c1.data.regs rSB =
      c0.data.regs rSB + 1 + (cs.take (l.length - (k + 1))).flatten.length := by
    rw [r1o rSB (by decide) (by decide) (by decide) (by decide), sbc]
  have h0_le_hj : c0.data.regs regHp + 2 ≤
      hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) := by
    have := hpAt_mono A l (c0.data.regs regHp) (Nat.zero_le (l.length - (k + 1)))
    rwa [hpAt_zero] at this
  have hpreA : DesIPre w cs[l.length - (k + 1)] (A.alloc l[l.length - (k + 1)]) c1 := by
    refine ⟨(r1o rONE (by decide) (by decide) (by decide) (by decide)).trans cONE,
      (r1o rZ (by decide) (by decide) (by decide) (by decide)).trans
        ((regc rZ (by decide) (by decide)).trans hz),
      (r1o rWR (by decide) (by decide) (by decide) (by decide)).trans
        ((regc rWR (by decide) (by decide)).trans hwr),
      by rw [r1R, r1Hp]; omega,
      by rw [r1SB, r1Hp]; omega,
      Or.inr (by rw [r1SB, r1R]; omega),
      fun m hm => ?_, by rw [r1Hp]; exact fits_mono hfit (by omega)⟩
    rw [r1SB, m1,
      Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),
      memc _ (by rcases hdsb with h | h <;> omega) (Or.inl (by omega)),
      show c0.data.regs rSB + 1 + (cs.take (l.length - (k + 1))).flatten.length + m =
        c0.data.regs rSB + ((cs.take (l.length - (k + 1))).flatten.length + m + 1) by omega,
      hbuf ((cs.take (l.length - (k + 1))).flatten.length + m + 1) (by omega),
      List.getElem_cons_succ]
    exact flatten_sub_getElem hjcs hm
  have hA1 : DetB (spec := spec) w M p (ob + 9) A.len (fun c' => c' = c1) gA
      (DesIPost w t l[l.length - (k + 1)] cs[l.length - (k + 1)]
        (A.alloc l[l.length - (k + 1)])) (A.time l[l.length - (k + 1)]) :=
    hA.mono' (fun c' h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl
  -- A & B2
  obtain ⟨c2, hc2⟩ : ∃ c2, gA c1 = c2 := ⟨_, rfl⟩
  obtain ⟨-, hpostA, -⟩ := hA.facts hpc1 hpreA
  rw [hc2] at hpostA
  have rRA : c2.data.regs rR = hpAt A l (c0.data.regs regHp) (l.length - (k + 1)) :=
    hpostA.2.1.trans r1R
  have c2ONE : c2.data.regs rONE = 1 :=
    (hpostA.2.2.2.2.2 rONE (by decide) (by decide)).trans
      ((r1o rONE (by decide) (by decide) (by decide) (by decide)).trans cONE)
  have hsafe2 : SafeAll w desBodyP2 c2 := desBodyP2_safe c2 c2ONE
    (by rw [rRA]; exact fits_mono hfit (by omega))
  have hInvK : desListInv A l cs c0 k (execs desBodyP2 c2) :=
    desListInv_step A l cs c0 c c2 k hk hcslen h1 hRlt hinv_keep (hc1.symm ▸ hpostA)
  have hD1 : DetB (spec := spec) w M p ob 9 (fun c' => c' = c) (execs desBodyP1)
      (fun _ _ => True) 9 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desBodyP1 ob hB1).mono'
      (fun c' h' => h' ▸ hsafe1) (fun _ _ _ _ => trivial) le_rfl
  have hD2 : DetB (spec := spec) w M p (ob + 9 + A.len) 5 (fun c' => c' = c2) (execs desBodyP2)
      (fun _ _ => True) 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desBodyP2 _ hB2).mono'
      (fun c' h' => h' ▸ hsafe2) (fun _ _ _ _ => trivial) le_rfl
  have h23 := det_seq hA1 hD2 (fun c' _ h' _ => by rw [h', hc2])
  have h13 := det_seq hD1 h23 (fun c' _ h' _ => by rw [h', hc1])
  refine ⟨_, h13.mono' (fun c' h' => h') ?_ ?_⟩
  · rintro c' - - - e
    show desListInv A l cs c0 k (execs desBodyP2 (gA (execs desBodyP1 c')))
    rw [e, hc1, hc2]; exact hInvK
  · unfold tBDL
    rw [List.getElem?_reverse (by omega), show l.length - 1 - k = l.length - (k + 1) by omega,
      List.getElem?_eq_getElem hj]
    simp

theorem desList_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : DesI w t) (o : Nat) (l : List t.denote) (ws : List Nat)
    (hv : ValFitsW w sEnc (.list t) l) (henc : (Ty.list t).LooseWordEnc w l ws)
    (hc : BlockAt p o (desListCode A o)) :
    ∃ g, DetB (spec := spec) w M p o (6 + ((9 + (A.len + 5)) + 2))
      (DesIPre w ws (desListAlloc A l)) g (DesIPost w (.list t) l ws (desListAlloc A l))
      (desListTime A l) := by
  obtain ⟨cs, rfl, hcs⟩ := henc
  obtain ⟨hP, hR⟩ := blockAt_app hc (by rfl : desPreL.length = 6)
  obtain ⟨hbrB, hR2⟩ := blockAt_app (b₁ := [_]) hR rfl
  simp only [List.length_singleton] at hR2
  obtain ⟨hB1, hR3⟩ := blockAt_app hR2 (by rfl : desBodyP1.length = 9)
  obtain ⟨hAc, hR4⟩ := blockAt_app hR3 (A.code_length _)
  obtain ⟨hB2, hJ⟩ := blockAt_app hR4 (by rfl : desBodyP2.length = 5)
  have hbr := hbrB.singleton
  have hj := hJ.singleton
  rw [show o + 6 + 1 + 9 + A.len + 5 = o + 6 + 1 + (9 + (A.len + 5)) by omega] at hj
  refine det_point _ _ (fun c0 _ hpre => ?_)
  have hBody := fun k =>
    desList_body (spec := spec) M p A l cs (o + 6 + 1) c0 hv hcs hpre hB1 hAc hB2 k
  obtain ⟨h1, hz, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ := hpre
  obtain ⟨c1, hc1⟩ : ∃ c1, execs desPreL c0 = c1 := ⟨_, rfl⟩
  obtain ⟨m1, r1N, r1SB, r1T, r1Hp, r1o⟩ :=
    desPreL_facts c0 h1 (by simp at hdsb; rcases hdsb with h | h <;> omega)
  rw [hc1] at m1 r1N r1SB r1T r1Hp r1o
  have hlen0 : c0.data.mem (c0.data.regs rSB) = l.length := by
    have hb0 := hbuf 0 (by simp)
    simp at hb0
    exact hb0
  rw [hlen0] at m1 r1N
  have hsafe : SafeAll w desPreL c0 := desPreL_safe c0 h1
    (fits_mono hfit (by simp at hsb; omega))
    (fits_mono hfit (by unfold desListAlloc; omega))
  have hD0 : DetB (spec := spec) w M p o 6 (fun c => c = c0) (execs desPreL)
      (fun _ _ => True) 6 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desPreL o hP).mono'
      (fun c h => h ▸ hsafe) (fun _ _ _ _ => trivial) le_rfl
  have hInv0 : desListInv A l cs c0 l.length c1 := by
    refine ⟨le_rfl, r1N, r1o rR (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_,
      fun r hr hh => r1o r (fun e => hr (e ▸ by decide)) (fun e => hr (e ▸ by decide))
        (fun e => hr (e ▸ by decide)) hh,
      ?_, ?_, ?_, ?_, ?_, fun a ha hout => ?_⟩
    · rw [Nat.sub_self, hpAt_zero, r1Hp]
    · rw [Nat.sub_self]; exact r1T
    · rw [Nat.sub_self, List.take_zero, List.flatten_nil, List.length_nil, r1SB]
    · rw [m1, Function.update_of_ne (by omega), Function.update_self]
    · rw [m1, Function.update_self]
    · intro hpos; rw [Nat.sub_self] at hpos; omega
    · intro i hi; rw [Nat.sub_self] at hi; omega
    · intro i hi; rw [Nat.sub_self] at hi; omega
    · rw [Nat.sub_self, hpAt_zero] at hout
      rw [m1, Function.update_of_ne (by omega), Function.update_of_ne ha]
  obtain ⟨gL, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (o := o + 6)
    (lb := 9 + (A.len + 5)) (tBDL A.time l) (.eq rN rZ) (desListInv A l cs c0)
    (fun c => c.data.regs rN) hbr hj (fun _ _ _ h => h)
    (fun c _ h => by simp [condHolds, h.2.1, (h.2.2.2.2.2.2.1 rZ (by decide) (by decide)).trans hz])
    (fun k c _ h => by
      simp [condHolds, h.2.1, (h.2.2.2.2.2.2.1 rZ (by decide) (by decide)).trans hz])
    (fun _ _ h => h.2.1) hBody l.length
  have h01 := det_seq hD0 hL (fun c _ h _ => by rw [h, hc1]; exact hInv0)
  refine ⟨_, h01.mono' (fun c h => h) ?_ (Nat.le_of_eq (by rw [loopT_tBDL]; rfl))⟩
  rintro c - - ⟨-, -, rNf, rRf, hpf, -, sbf, regsf, mDf, m0f, m1f, mlinkf, mreprf, memf⟩ e
  clear rNf
  rw [e] at rRf hpf sbf regsf mDf m0f m1f mlinkf mreprf memf ⊢
  simp only [Nat.sub_zero] at hpf sbf m1f mlinkf mreprf memf
  rw [hcs.length_eq, List.take_length] at sbf
  rw [hpAt_length] at hpf memf
  refine ⟨hpf, rRf, by rw [sbf, List.length_cons]; omega, fun hb' hle => ?_, memf, regsf⟩
  rw [mDf]
  have hcp := cellPtr_of_links _ (c0.data.regs regHp) (hpAt A l (c0.data.regs regHp)) l.length
    m1f mlinkf
  refine ⟨by omega, hle, by unfold desListAlloc; omega, m0f, hv.1, fun k hk => ?_⟩
  rw [hcp k hk]
  have hk_succ := hpAt_succ A l (c0.data.regs regHp) k hk
  have hk_le := hpAt_le_length A l (c0.data.regs regHp) (k + 1)
  have hk0 := hpAt_mono A l (c0.data.regs regHp) (Nat.zero_le k)
  rw [hpAt_zero] at hk0
  refine ⟨by omega, by omega, ?_⟩
  exact Repr_lower_all (by omega) t _ _
    (Repr_mono w sEnc _ hk_le t _ _ (mreprf k hk))

/-- **List deserializer**: reads the length word, allocates header `[len, first]`, and builds each
cons cell and element via a counted loop. -/
@[expose] def desList (A : DesI w t) : DesI w (.list t) where
  code := desListCode A
  len := 6 + ((9 + (A.len + 5)) + 2)
  code_length o := by simp [desListCode, desPreL, desBodyP1, desBodyP2, A.code_length]; omega
  qfree o := (qfree_lit rfl).append (QFree.cons rfl
    ((qfree_lit rfl).append ((A.qfree _).append ((qfree_lit rfl).append (qfree_lit rfl)))))
  alloc := desListAlloc A
  time := desListTime A
  ok {ι spec _ _} M p o v ws hv he hc := desList_ok (spec := spec) M p A o v ws hv he hc

end List

end Computational.Proofs.WordRAM.Compile.MacroWord.DesList
