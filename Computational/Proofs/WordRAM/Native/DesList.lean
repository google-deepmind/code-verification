/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.DesComb  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.SerList
import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV

/-!
# Native deserializer: lists (NativeDes)

**Not trusted.**

The native list stream is `encodeList`: per element a `true` flag bit then the element's bits,
terminated by a `false` bit. The length is not known up front, so the header
`[count, first, savedD, prevSlot]` at `H = hp₀` keeps the running count and the predecessor link
slot in memory, and every cons cell is `[head, next, savedH]`. At each loop head `rR = H` and `rN`
holds the flag just read (`1` iff an element follows); the epilogue restores `rR := mem[H + 2] = D`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open ReductionDsl (Sig Ty)

namespace Computational.Proofs.WordRAM.Native.DesList

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr cellPtr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_mono
  Repr_stable execs_pc)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac QFree
  QFree.append QFree.cons)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rONE rZ rWR rN rSB
  fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (cellPtr_succ sum_take_le
  sum_take_succ)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList LayOK LayOKList)
open Computational.Proofs.WordRAM.Native.Code (BitsAt rdFix)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI
  bitsAt_frame RdAll)
open Computational.Proofs.WordRAM.Native.DesComb (tag_read)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre)
open Computational.Proofs.WordRAM.RamLib.Instr (goto_data)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Straight-line pieces -/

/-- Prologue (`D = rR`, `H = hp`): `mem[D] := H`, `mem[H] := 0`, `mem[H + 2] := D`,
`mem[H + 3] := H + 1`, `rR := H`, `hp := H + 4`. -/
@[expose] def nlPre : List (RAMInstr numRegs) :=
  [.store rR regHp, .store regHp rZ, .bin .add rX regHp rONE, .bin .add rT rX rONE,
    .store rT rR, .bin .add rN rT rONE, .store rN rX, .copy rR regHp, .bin .add regHp rN rONE]

/-- Before an element (`rR = H`, `cur = hp`): `mem[mem[H + 3]] := cur`, `mem[H + 3] := cur + 1`,
`mem[H] += 1`, `mem[cur + 2] := H`, `rR := cur`, `hp := cur + 3`. -/
@[expose] def nlB1 : List (RAMInstr numRegs) :=
  [.bin .add rT rR rONE, .bin .add rT rT rONE, .bin .add rT rT rONE, .load rN rT,
    .store rN regHp, .bin .add rN regHp rONE, .store rT rN, .load rN rR, .bin .add rN rN rONE,
    .store rR rN, .bin .add rT regHp rONE, .bin .add rT rT rONE, .store rT rR, .copy rR regHp,
    .bin .add regHp rT rONE]

/-- `rR := mem[rR + 2]` (after an element: back to `H`; epilogue: back to `D`). -/
@[expose] def nlB2 : List (RAMInstr numRegs) :=
  [.bin .add rT rR rONE, .bin .add rT rT rONE, .load rR rT]

theorem nlPre_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) (h0 : c.data.regs rZ = 0) :
    (execs nlPre c).data.mem =
      Function.update (Function.update (Function.update (Function.update c.data.mem
        (c.data.regs rR) (c.data.regs regHp)) (c.data.regs regHp) 0)
        (c.data.regs regHp + 1 + 1) (c.data.regs rR)) (c.data.regs regHp + 1 + 1 + 1)
        (c.data.regs regHp + 1) ∧
    (execs nlPre c).data.regs rR = c.data.regs regHp ∧
    (execs nlPre c).data.regs regHp = c.data.regs regHp + 1 + 1 + 1 + 1 ∧
    (∀ i, i ≠ rR → i ≠ rX → i ≠ rT → i ≠ rN → i ≠ regHp →
      (execs nlPre c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, fun i h2 h3 h4 h5 h6 => ?_⟩ <;>
    simp +decide [nlPre, exec, set_regs, RAMBinOp.eval, *]

theorem nlPre_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hfit : Fits w (c.data.regs regHp + 4)) : SafeAll w nlPre c := by
  simp +decide [nlPre, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
  repeat' apply And.intro
  all_goals exact fits_mono hfit (by omega)

theorem nlB1_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hP : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR) :
    (execs nlB1 c).data.mem =
      Function.update (Function.update (Function.update (Function.update c.data.mem
        (c.data.mem (c.data.regs rR + 1 + 1 + 1)) (c.data.regs regHp))
        (c.data.regs rR + 1 + 1 + 1) (c.data.regs regHp + 1))
        (c.data.regs rR) (c.data.mem (c.data.regs rR) + 1))
        (c.data.regs regHp + 1 + 1) (c.data.regs rR) ∧
    (execs nlB1 c).data.regs rR = c.data.regs regHp ∧
    (execs nlB1 c).data.regs regHp = c.data.regs regHp + 1 + 1 + 1 ∧
    (∀ i, i ≠ rR → i ≠ rT → i ≠ rN → i ≠ regHp →
      (execs nlB1 c).data.regs i = c.data.regs i) := by
  have hP' := Ne.symm hP
  have h3 : c.data.regs rR ≠ c.data.regs rR + 1 + 1 + 1 := by omega
  refine ⟨?_, ?_, ?_, fun i h2 h3 h4 h5 => ?_⟩ <;>
    simp +decide [nlB1, exec, set_regs, RAMBinOp.eval, Function.update_of_ne, *]

theorem nlB1_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hP : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR)
    (hfit : Fits w (c.data.regs regHp + 3)) (hR3 : c.data.regs rR + 3 ≤ c.data.regs regHp)
    (hcnt : c.data.mem (c.data.regs rR) + 1 ≤ c.data.regs regHp) : SafeAll w nlB1 c := by
  have hP' := Ne.symm hP
  have h3 : c.data.regs rR ≠ c.data.regs rR + 1 + 1 + 1 := by omega
  simp +decide [nlB1, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, Function.update_of_ne, h1,
    hP', h3]
  repeat' apply And.intro
  all_goals exact fits_mono hfit (by omega)

theorem nlB2_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs nlB2 c).data.mem = c.data.mem ∧
    (execs nlB2 c).data.regs rR = c.data.mem (c.data.regs rR + 1 + 1) ∧
    (∀ i, i ≠ rR → i ≠ rT → (execs nlB2 c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, fun i h2 h3 => ?_⟩ <;>
    simp +decide [nlB2, exec, set_regs, RAMBinOp.eval, *]

theorem nlB2_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hfit : Fits w (c.data.regs rR + 2)) : SafeAll w nlB2 c := by
  simp +decide [nlB2, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
  repeat' apply And.intro
  all_goals exact fits_mono hfit (by omega)

/-! ## 2. Stream and heap arithmetic -/

section Arith

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {L : Lay t}

/-- The bits of the elements `xs`, each behind its `true` flag. -/
@[expose] def encPre (enc : (b : S.Base) → S.den b → List Bool) (L : Lay t)
    (xs : List t.denote) : List Bool :=
  (xs.map fun a => true :: layEnc enc L a).flatten

theorem layEncList_nil : layEncList enc L [] = [false] := by simp [layEncList]

theorem layEncList_cons (a : t.denote) (l : List t.denote) :
    layEncList enc L (a :: l) = true :: (layEnc enc L a ++ layEncList enc L l) := by
  simp [layEncList]

theorem layEncList_split (l : List t.denote) (j : Nat) :
    layEncList enc L l = encPre enc L (l.take j) ++ layEncList enc L (l.drop j) := by
  induction l generalizing j with
  | nil => simp [encPre]
  | cons a l ih =>
    cases j with
    | zero => simp [encPre]
    | succ j =>
      rw [layEncList_cons, ih j]
      simp [encPre]

theorem layEncList_head (l : List t.denote) :
    layEncList enc L l = (!l.isEmpty) :: (layEncList enc L l).tail := by
  cases l with
  | nil => simp [layEncList_nil]
  | cons a l => simp [layEncList_cons]

theorem encPre_take_succ (l : List t.denote) (j : Nat) (hj : j < l.length) :
    encPre enc L (l.take (j + 1)) = encPre enc L (l.take j) ++ (true :: layEnc enc L l[j]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  simp only [encPre, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem encPre_length_full (l : List t.denote) :
    (encPre enc L (l.take l.length)).length + 1 = (layEncList enc L l).length := by
  rw [layEncList_split (enc := enc) (L := L) l l.length, List.drop_length, layEncList_nil]
  simp

theorem layOKList_get {l : List t.denote} (h : LayOKList enc L l) :
    ∀ (j : Nat) (hj : j < l.length), LayOK enc L l[j] := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a l ih =>
    intro j hj
    have h' : LayOK enc L a ∧ LayOKList enc L l := by simpa [LayOKList] using h
    cases j with
    | zero => simpa using h'.1
    | succ j => simpa using ih h'.2 j (by simpa using hj)

/-- Heap offset before element `m`: header `[count, first, savedD, prevSlot]`, then per element
the cell `[head, next, savedH]` and the element's allocation. -/
@[expose] def nhp (A : NDesI w enc L) (l : List t.denote) (H m : Nat) : Nat :=
  H + 4 + ((l.take m).map fun a => 3 + A.alloc a).sum

@[expose] def nlAlloc (A : NDesI w enc L) (l : List t.denote) : Nat :=
  4 + (l.map fun a => 3 + A.alloc a).sum

/-- Predecessor link slot before element `j`. -/
@[expose] def nprev (A : NDesI w enc L) (l : List t.denote) (H : Nat) : Nat → Nat
  | 0 => H + 1
  | m + 1 => nhp A l H m + 1

theorem nhp_zero (A : NDesI w enc L) (l : List t.denote) (H : Nat) : nhp A l H 0 = H + 4 := by
  simp [nhp]

theorem nhp_length (A : NDesI w enc L) (l : List t.denote) (H : Nat) :
    nhp A l H l.length = H + nlAlloc A l := by
  simp [nhp, nlAlloc]; omega

theorem nhp_succ (A : NDesI w enc L) (l : List t.denote) (H j : Nat) (hj : j < l.length) :
    nhp A l H (j + 1) = nhp A l H j + 3 + A.alloc l[j] := by
  simp only [nhp, sum_take_succ _ _ _ hj]; omega

theorem nhp_mono (A : NDesI w enc L) (l : List t.denote) (H : Nat) {a b : Nat} (hab : a ≤ b) :
    nhp A l H a ≤ nhp A l H b := by
  have heq : l.take a = (l.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
  have hle := sum_take_le (fun x => 3 + A.alloc x) (l.take b) a
  rw [← heq] at hle
  simp only [nhp]; omega

theorem nhp_ge (A : NDesI w enc L) (l : List t.denote) (H m : Nat) : H + 4 ≤ nhp A l H m := by
  simp only [nhp]; omega

theorem nhp_ge_idx (A : NDesI w enc L) (l : List t.denote) (H : Nat) :
    ∀ m, m ≤ l.length → m + H + 4 ≤ nhp A l H m
  | 0, _ => by rw [nhp_zero]; omega
  | m + 1, hm => by
      have := nhp_ge_idx A l H m (by omega)
      rw [nhp_succ A l H m (by omega)]; omega

theorem nhp_le (A : NDesI w enc L) (l : List t.denote) (H m : Nat) :
    nhp A l H m ≤ H + nlAlloc A l := by
  simp only [nhp, nlAlloc]
  have := sum_take_le (fun x => 3 + A.alloc x) l m
  omega

theorem nprev_bounds (A : NDesI w enc L) (l : List t.denote) (H j : Nat) (hj : j ≤ l.length) :
    H + 1 ≤ nprev A l H j ∧ nprev A l H j + 2 ≤ nhp A l H j ∧
    (nprev A l H j = H + 1 ∨ H + 5 ≤ nprev A l H j) := by
  cases j with
  | zero => simp [nprev, nhp_zero]
  | succ m =>
    have hm : m < l.length := by omega
    have h1 := nhp_succ A l H m hm
    have h0 := nhp_mono A l H (Nat.zero_le m)
    rw [nhp_zero] at h0
    simp only [nprev]; omega

theorem cellPtr_of_links (mem : Nat → Nat) (H : Nat) (h : Nat → Nat) (n : Nat)
    (h0 : 0 < n → mem (H + 1) = h 0)
    (hs : ∀ i, i + 1 < n → mem (h i + 1) = h (i + 1)) :
    ∀ i, i < n → cellPtr mem (mem (H + 1)) i = h i
  | 0, hi => h0 hi
  | i + 1, hi => by
      rw [cellPtr_succ, cellPtr_of_links mem H h n h0 hs i (by omega), hs i hi]

/-- Body time of the iteration with `k` elements left after it. -/
@[expose] def tBL (f : t.denote → Nat) (l : List t.denote) (k : Nat) : Nat :=
  15 + ((l.reverse[k]?.map f).getD 0 + (3 + (16 * 1 + 8)))

theorem loopT_tBL (f : t.denote → Nat) (l : List t.denote) :
    loopT (tBL f l) l.length = (l.map fun a => f a + 44).sum + 1 := by
  unfold loopT tBL
  congr 1
  rw [← List.sum_reverse (l.map _), ← List.map_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 _
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem (by simpa using h1 : i < l.reverse.length)]
  omega

end Arith

/-! ## 3. Flag read, loop invariant, step -/

section Loop

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {L : Lay t}

/-- A one-bit flag read from a bare reader entry. -/
theorem flag_read {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (hR : RdAll w) (b : Bool) (o : Nat) (c0 : RAMCfg numRegs)
    (hpc : c0.pc = o) (hrd : RdPre w [b] c0) (hRd : BlockAt p o (rdFix 1 o)) :
    ∃ g, DetB (spec := spec) w M p o 16 (fun c => c = c0) g (fun _ _ => True) (16 * 1 + 8) ∧
      (g c0).pc = o + 16 ∧ (g c0).data.regs rN = (if b then 1 else 0) ∧
      (g c0).data.regs rSB = c0.data.regs rSB + 1 ∧ (g c0).data.mem = c0.data.mem ∧
      ∀ i, ¬ NScratch i → (g c0).data.regs i = c0.data.regs i := by
  obtain ⟨g, hg⟩ := (hR spec M p).2.1 1 (if b then 1 else 0) o hrd.wpos
    (by cases b <;> decide) hRd
  rw [Code.rdFix_length] at hg
  have hrd' : RdPre w (Computational.Proofs.WordRAM.Native.Layout.fixBits 1
      (if b then 1 else 0)) c0 := by
    rw [Computational.Proofs.WordRAM.Native.DesI.fixBits_one_bool]; exact hrd
  obtain ⟨hpc1, ⟨hN, hSB, hM, hRg⟩, -⟩ := hg.facts hpc hrd'
  refine ⟨g, hg.mono' (fun c h => h ▸ hrd') (fun _ _ _ _ => trivial) le_rfl, hpc1, hN,
    by rw [hSB]; cases b <;> rfl, hM, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi
  exact hRg i h1 h2 h3 h4 h5 h6

/-- Loop-head state after `j` elements (`H` header, `D` destination, `S0` entry cursor, `R0`/`m0`
entry registers/memory). -/
@[expose] def nlInvJ (A : NDesI w enc L) (l : List t.denote) (H D S0 : Nat)
    (R0 : Fin numRegs → Nat) (m0 : Nat → Nat) (j : Nat) (c : RAMCfg numRegs) : Prop :=
  j ≤ l.length ∧
  c.data.regs rN = (if j = l.length then 0 else 1) ∧
  c.data.regs rR = H ∧
  c.data.regs regHp = nhp A l H j ∧
  c.data.regs rSB = S0 + (encPre enc L (l.take j)).length + 1 ∧
  (∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → c.data.regs i = R0 i) ∧
  c.data.mem D = H ∧
  c.data.mem H = j ∧
  c.data.mem (H + 1 + 1) = D ∧
  c.data.mem (H + 1 + 1 + 1) = nprev A l H j ∧
  (0 < j → c.data.mem (H + 1) = nhp A l H 0) ∧
  (∀ i, i + 1 < j → c.data.mem (nhp A l H i + 1) = nhp A l H (i + 1)) ∧
  (∀ i (hi : i < l.length), i < j →
    Repr w enc (nhp A l H i + 3) (nhp A l H (i + 1)) c.data.mem t l[i]
      (c.data.mem (nhp A l H i))) ∧
  (∀ a, a ≠ D → (a < H ∨ nhp A l H j ≤ a) → c.data.mem a = m0 a)

/-- Loop invariant with `k` elements remaining. -/
@[expose] def nlInv (A : NDesI w enc L) (l : List t.denote) (H D S0 : Nat)
    (R0 : Fin numRegs → Nat) (m0 : Nat → Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ l.length ∧ nlInvJ A l H D S0 R0 m0 (l.length - k) c

private theorem upd4_ne {α β : Type} [DecidableEq α] (f : α → β) {a1 a2 a3 a4 x : α} {v1 v2 v3 v4 : β}
    (h1 : x ≠ a1) (h2 : x ≠ a2) (h3 : x ≠ a3) (h4 : x ≠ a4) :
    Function.update (Function.update (Function.update (Function.update f a1 v1) a2 v2) a3 v3) a4 v4 x = f x := by
  rw [Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]

theorem nlInv_step (A : NDesI w enc L) (l : List t.denote) (H D S0 : Nat)
    (R0 : Fin numRegs → Nat) (m0 : Nat → Nat) (j : Nat) (hj : j < l.length)
    (c c2 c4 : RAMCfg numRegs) (h1 : R0 rONE = 1) (hDH : D < H)
    (hinv : nlInvJ A l H D S0 R0 m0 j c)
    (hpostA : NDesPost w enc t l[j] (layEnc enc L l[j]) (A.alloc l[j]) (execs nlB1 c) c2)
    (h4N : c4.data.regs rN = (if j + 1 = l.length then 0 else 1))
    (h4SB : c4.data.regs rSB = (execs nlB2 c2).data.regs rSB + 1)
    (h4M : c4.data.mem = (execs nlB2 c2).data.mem)
    (h4o : ∀ i, ¬ NScratch i → c4.data.regs i = (execs nlB2 c2).data.regs i) :
    nlInvJ A l H D S0 R0 m0 (j + 1) c4 := by
  obtain ⟨-, -, rRc, hpc, sbc, regc, mD, mH, mS, mP, m1c, mlink, mrepr, memc⟩ := hinv
  have cONE : c.data.regs rONE = 1 := (regc rONE (by decide) (by decide) (by decide)).trans h1
  have hsucc := nhp_succ A l H j hj; have hge := nhp_ge A l H j; have hpb := nprev_bounds A l H j (by omega)
  have hP : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR := by rw [rRc, mP]; omega
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := nlB1_facts c cONE hP
  obtain ⟨c1, hc1⟩ : ∃ c1, execs nlB1 c = c1 := ⟨_, rfl⟩
  rw [hc1] at m1 r1R r1Hp r1o hpostA; rw [rRc, mP, mH, hpc] at m1; rw [hpc] at r1R r1Hp
  obtain ⟨hpA, sbA, reprA, memA, regsA⟩ := hpostA
  rw [r1Hp] at hpA reprA memA; rw [r1R] at reprA memA
  have r2R : c2.data.regs rR = nhp A l H j := (regsA rR (by decide) (by decide)).trans r1R
  have r2o : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → c2.data.regs i = R0 i := fun i hi hh hR => by
    obtain ⟨_, hT, _, _, hN, _⟩ := nscr_ne hi; rw [regsA i hi hh, r1o i hR hT hN hh, regc i hi hh hR]
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide) (by decide)).trans h1
  obtain ⟨m3, r3R, r3o⟩ := nlB2_facts c2 c2ONE
  obtain ⟨c3, hc3⟩ : ∃ c3, execs nlB2 c2 = c3 := ⟨_, rfl⟩
  rw [hc3] at m3 r3R r3o h4SB h4M h4o
  rw [r2R, memA (nhp A l H j + 1 + 1) (by omega) (Or.inl (by omega)), m1, Function.update_self] at r3R
  have m4 : ∀ a, a ≠ nhp A l H j → a < nhp A l H j + 1 + 1 + 1 → c4.data.mem a =
      Function.update (Function.update (Function.update (Function.update c.data.mem
        (nprev A l H j) (nhp A l H j)) (H + 1 + 1 + 1) (nhp A l H j + 1)) H (j + 1))
        (nhp A l H j + 1 + 1) H a := fun a ha hlt => by rw [h4M, m3, memA a ha (Or.inl hlt), m1]
  refine ⟨by omega, h4N, by rw [h4o rR (by decide), r3R],
    by rw [h4o regHp (by decide), r3o regHp (by decide) (by decide), hpA, hsucc],
    by rw [h4SB, r3o rSB (by decide) (by decide), sbA, r1o rSB (by decide) (by decide) (by decide) (by decide),
        sbc, encPre_take_succ l j hj]; simp only [List.length_append, List.length_cons]; omega,
    fun i hi hh hR => by rw [h4o i hi, r3o i hR (nscr_ne hi).2.1, r2o i hi hh hR],
    by rw [m4 D (by omega) (by omega), upd4_ne _ (by omega) (by omega) (by omega) (by omega), mD],
    by rw [m4 H (by omega) (by omega), Function.update_of_ne (by omega), Function.update_self],
    by rw [m4 (H + 1 + 1) (by omega) (by omega), upd4_ne _ (by omega) (by omega) (by omega) (by omega), mS],
    by rw [m4 (H + 1 + 1 + 1) (by omega) (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; rfl,
    ?_, ?_, ?_,
    fun a ha hout => by rw [h4M, m3, memA a (by omega) (by omega), m1, upd4_ne _ (by omega) (by omega) (by omega) (by omega), memc a ha (by omega)]⟩
  · intro _
    rw [m4 (H + 1) (by omega) (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · simp only [nprev, Function.update_self]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have := nhp_ge A l H m; simp only [nprev]; rw [Function.update_of_ne (by omega), m1c hjp]
  · intro i hi
    have := nhp_succ A l H i (by omega); have := nhp_mono A l H (show i + 1 ≤ j by omega); have := nhp_ge A l H i
    rw [m4 (nhp A l H i + 1) (by omega) (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rcases Nat.lt_or_ge (i + 1) j with hlt | hge'
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have := nhp_mono A l H (show i + 1 ≤ m by omega)
      simp only [nprev]; rw [Function.update_of_ne (by omega), mlink i hlt]
    · obtain rfl : j = i + 1 := by omega
      simp only [nprev, Function.update_self]
  · intro i hi hij
    rcases Nat.lt_or_ge i j with hlt | hge'
    · have := nhp_succ A l H i hi; have := nhp_mono A l H (show i + 1 ≤ j by omega); have := nhp_ge A l H i
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hne : ∀ b, (b = nhp A l H i ∨ nhp A l H i + 3 ≤ b) → b < nhp A l H (i + 1) → b ≠ nprev A l H (m + 1) := by
        intro b hb1 hb2; simp only [nprev]
        rcases Nat.lt_or_ge i m with him | him
        · have := nhp_mono A l H (show i + 1 ≤ m by omega); omega
        · obtain rfl : i = m := by omega
          omega
      have hsame : ∀ b, (b = nhp A l H i ∨ nhp A l H i + 3 ≤ b) → b < nhp A l H (i + 1) → c4.data.mem b = c.data.mem b :=
        fun b hb1 hb2 => by rw [m4 b (by omega) (by omega), upd4_ne _ (hne b hb1 hb2) (by omega) (by omega) (by omega)]
      rw [hsame _ (Or.inl rfl) (by omega)]
      exact Repr_stable w enc (fun b hb1 hb2 => hsame b (Or.inr hb1) hb2) t _ _ (mrepr i hi hlt)
    · obtain rfl : i = j := by omega
      have := reprA (nhp A l H i + 1 + 1 + 1) le_rfl
      rw [show nhp A l H i + 1 + 1 + 1 + A.alloc l[i] = nhp A l H (i + 1) by omega,
        show nhp A l H i + 1 + 1 + 1 = nhp A l H i + 3 by omega] at this
      rw [h4M, m3]; exact this

/-- Loop body (iteration with `k` elements left after it): cell, element, back to `H`, next flag. -/
theorem nlInv_body {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (hR : RdAll w) (A : NDesI w enc L) (l : List t.denote) (H D S0 : Nat)
    (R0 : Fin numRegs → Nat) (m0 : Nat → Nat) (ob : Nat)
    (hl : LayOKList enc L l) (hv : ValFitsW w enc (.list t) l)
    (hw : 0 < w) (h1 : R0 rONE = 1) (hz : R0 rZ = 0) (hwr : R0 rWR = w)
    (hbits : BitsAt w m0 (R0 rC) S0 (layEncList enc L l))
    (hsR : R0 rC + (S0 + (layEncList enc L l).length) / w < D) (hDH : D < H)
    (hfitS : Fits w (R0 rC + S0 + (layEncList enc L l).length))
    (hfitH : Fits w (H + nlAlloc A l + (layEncList enc L l).length + 2))
    (hB1 : BlockAt p ob nlB1) (hAc : BlockAt p (ob + 15) (A.code (ob + 15)))
    (hB2 : BlockAt p (ob + 15 + A.len) nlB2)
    (hRd : BlockAt p (ob + 15 + A.len + 3) (rdFix 1 (ob + 15 + A.len + 3))) (k : Nat) :
    ∃ g, DetB (spec := spec) w M p ob (15 + (A.len + (3 + 16)))
      (nlInv A l H D S0 R0 m0 (k + 1)) g (fun _ c' => nlInv A l H D S0 R0 m0 k c')
      (tBL A.time l k) := by
  by_cases hk : k + 1 ≤ l.length
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) ob _ _ id
      (fun _ c' => nlInv A l H D S0 R0 m0 k c')).mono' (fun c h => hk h.1)
      (fun _ _ _ h => h) le_rfl⟩
  refine det_point _ _ (fun c hpc hinv => ?_)
  obtain ⟨j, hjdef⟩ : ∃ j, l.length - (k + 1) = j := ⟨_, rfl⟩
  have hj : j < l.length := by omega
  have hinvJ : nlInvJ A l H D S0 R0 m0 j c := by have := hinv.2; rwa [hjdef] at this
  have hinvJ' := hinvJ
  obtain ⟨-, -, rRc, hpc_, sbc, regc, -, mH, -, mP, -, -, -, memc⟩ := hinvJ
  have cONE : c.data.regs rONE = 1 := (regc rONE (by decide) (by decide) (by decide)).trans h1
  have hsucc := nhp_succ A l H j hj
  have hge := nhp_ge A l H j
  have hgei := nhp_ge_idx A l H j (by omega)
  have hle1 := nhp_le A l H (j + 1)
  have hpb := nprev_bounds A l H j (by omega)
  -- the stream around element `j`
  have hsplit : layEncList enc L l = encPre enc L (l.take j) ++ ([true] ++ (layEnc enc L l[j] ++
      ([!(l.drop (j + 1)).isEmpty] ++ (layEncList enc L (l.drop (j + 1))).tail))) := by
    rw [layEncList_split (enc := enc) (L := L) l j, List.drop_eq_getElem_cons hj, layEncList_cons]
    conv_lhs => rw [layEncList_head (enc := enc) (L := L) (l.drop (j + 1))]
    rfl
  have hlen := congrArg List.length hsplit
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hb := hbits
  rw [hsplit] at hb
  obtain ⟨-, hb⟩ := bitsAt_append.mp hb
  obtain ⟨-, hb⟩ := bitsAt_append.mp hb
  obtain ⟨hbA, hb⟩ := bitsAt_append.mp hb
  obtain ⟨hbF, -⟩ := bitsAt_append.mp hb
  simp only [List.length_singleton] at hbA hbF
  -- cell
  have hP : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR := by rw [rRc, mP]; omega
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := nlB1_facts c cONE hP
  have hsafe1 : SafeAll w nlB1 c := nlB1_safe c cONE hP
    (by rw [hpc_]; exact fits_mono hfitH (by omega)) (by rw [rRc, hpc_]; omega)
    (by rw [rRc, mH, hpc_]; omega)
  obtain ⟨c1, hc1⟩ : ∃ c1, execs nlB1 c = c1 := ⟨_, rfl⟩
  rw [hc1] at m1 r1R r1Hp r1o
  rw [rRc, mP, mH, hpc_] at m1
  rw [hpc_] at r1R r1Hp
  have hpc1 : c1.pc = ob + 15 := by rw [← hc1, execs_pc, hpc]; rfl
  have r1x : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → c1.data.regs i = R0 i :=
    fun i hi hh hR' => by
      obtain ⟨_, hT, _, _, hN, _⟩ := nscr_ne hi
      rw [r1o i hR' hT hN hh, regc i hi hh hR']
  have r1C : c1.data.regs rC = R0 rC := r1x rC (by decide) (by decide) (by decide)
  have r1SB : c1.data.regs rSB = S0 + (encPre enc L (l.take j)).length + 1 := by
    rw [r1o rSB (by decide) (by decide) (by decide) (by decide), sbc]
  have m1low : ∀ x, x < D → c1.data.mem x = m0 x := fun x hx => by
    rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      memc x (by omega) (Or.inl (by omega))]
  have hdivA : (S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length) / w ≤
      (S0 + (layEncList enc L l).length) / w := Nat.div_le_div_right (by omega)
  have hpreA : NDesPre w (layEnc enc L l[j]) (A.alloc l[j]) c1 := by
    refine ⟨hw, (r1x rONE (by decide) (by decide) (by decide)).trans h1,
      (r1x rZ (by decide) (by decide) (by decide)).trans hz,
      (r1x rWR (by decide) (by decide) (by decide)).trans hwr, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r1C, r1SB]
      exact bitsAt_frame hw (fun x hx => m1low x (by omega)) hbA
    · rw [r1C, r1SB, r1R]; omega
    · rw [r1R, r1Hp]; omega
    · rw [r1C, r1SB]; exact fits_mono hfitS (by omega)
    · rw [r1Hp]; exact fits_mono hfitH (by omega)
  -- element
  have hvl : ValFitsW w enc t l[j] := hv.2 _ (List.getElem_mem hj)
  have hlj : LayOK enc L l[j] := layOKList_get hl j hj
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (ob + 15) l[j] hlj hvl hAc
  obtain ⟨hpc2, hpostA, -⟩ := hA.facts hpc1 hpreA
  obtain ⟨c2, hc2⟩ : ∃ c2, gA c1 = c2 := ⟨_, rfl⟩
  rw [hc2] at hpc2 hpostA
  have hpostA' := hpostA
  obtain ⟨hpA, sbA, -, memA, regsA⟩ := hpostA'
  rw [r1Hp] at hpA memA
  rw [r1R] at memA
  have r2x : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → c2.data.regs i = R0 i :=
    fun i hi hh hR' => by rw [regsA i hi hh, r1x i hi hh hR']
  have r2R : c2.data.regs rR = nhp A l H j := (regsA rR (by decide) (by decide)).trans r1R
  have c2ONE : c2.data.regs rONE = 1 := (r2x rONE (by decide) (by decide) (by decide)).trans h1
  have m2low : ∀ x, x < D → c2.data.mem x = m0 x := fun x hx => by
    rw [memA x (by omega) (Or.inl (by omega)), m1low x hx]
  -- back to `H`
  obtain ⟨m3, r3R, r3o⟩ := nlB2_facts c2 c2ONE
  have hsafe2 : SafeAll w nlB2 c2 :=
    nlB2_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by omega))
  obtain ⟨c3, hc3⟩ : ∃ c3, execs nlB2 c2 = c3 := ⟨_, rfl⟩
  rw [hc3] at m3 r3R r3o
  have hpc3 : c3.pc = ob + 15 + A.len + 3 := by rw [← hc3, execs_pc, hpc2]; rfl
  -- next flag
  have hrd : RdPre w [!(l.drop (j + 1)).isEmpty] c3 := by
    refine ⟨hw, by rw [r3o rONE (by decide) (by decide)]; exact c2ONE,
      by rw [r3o rZ (by decide) (by decide), r2x rZ (by decide) (by decide) (by decide)]; exact hz,
      by rw [r3o rWR (by decide) (by decide), r2x rWR (by decide) (by decide) (by decide)]
         exact hwr, ?_, ?_⟩
    · rw [r3o rC (by decide) (by decide), r2x rC (by decide) (by decide) (by decide),
        r3o rSB (by decide) (by decide), sbA, r1SB, m3]
      refine bitsAt_frame hw (fun x hx => m2low x ?_) hbF
      simp only [List.length_singleton] at hx
      have : (S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length + 1) / w ≤
          (S0 + (layEncList enc L l).length) / w := Nat.div_le_div_right (by omega)
      omega
    · rw [r3o rC (by decide) (by decide), r2x rC (by decide) (by decide) (by decide),
        r3o rSB (by decide) (by decide), sbA, r1SB]
      exact fits_mono hfitS (by simp only [List.length_singleton]; omega)
  obtain ⟨gF, hDF, -, r4N, r4SB, m4, r4o⟩ :=
    flag_read (spec := spec) (M := M) (p := p) hR _ _ c3 hpc3 hrd hRd
  have h4N : (gF c3).data.regs rN = (if j + 1 = l.length then 0 else 1) := by
    rw [r4N]
    by_cases hjn : j + 1 = l.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjn), hjn, List.drop_length]; rfl
    · have hne : l.drop (j + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hjn)]
      cases hd : l.drop (j + 1) with
      | nil => exact absurd hd hne
      | cons _ _ => rfl
  have hInvK : nlInvJ A l H D S0 R0 m0 (j + 1) (gF c3) :=
    nlInv_step A l H D S0 R0 m0 j hj c c2 (gF c3) h1 hDH hinvJ' (by rw [hc1]; exact hpostA) h4N
      (by rw [r4SB, hc3]) (by rw [m4, hc3]) (fun i hi => by rw [r4o i hi, hc3])
  have hD1 : DetB (spec := spec) w M p ob 15 (fun c' => c' = c) (execs nlB1)
      (fun _ _ => True) 15 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) nlB1 ob hB1).mono'
      (fun c' h' => h' ▸ hsafe1) (fun _ _ _ _ => trivial) le_rfl
  have hA1 : DetB (spec := spec) w M p (ob + 15) A.len (fun c' => c' = c1) gA
      (fun _ _ => True) (A.time l[j]) :=
    hA.mono' (fun c' h => h ▸ hpreA) (fun _ _ _ _ => trivial) le_rfl
  have hD2 : DetB (spec := spec) w M p (ob + 15 + A.len) 3 (fun c' => c' = c2) (execs nlB2)
      (fun _ _ => True) 3 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) nlB2 _ hB2).mono'
      (fun c' h' => h' ▸ hsafe2) (fun _ _ _ _ => trivial) le_rfl
  have h34 := det_seq hD2 hDF (fun c' _ h' _ => by rw [h', hc3])
  have h24 := det_seq hA1 h34 (fun c' _ h' _ => by rw [h', hc2])
  have h14 := det_seq hD1 h24 (fun c' _ h' _ => by rw [h', hc1])
  refine ⟨_, h14.mono' (fun c' h' => h') ?_ ?_⟩
  · rintro c' - e - -
    subst e
    show nlInv A l H D S0 R0 m0 k (gF (execs nlB2 (gA (execs nlB1 c'))))
    rw [hc1, hc2, hc3]
    refine ⟨by omega, ?_⟩
    rw [show l.length - k = j + 1 by omega]; exact hInvK
  · unfold tBL
    rw [List.getElem?_reverse (by omega), show l.length - 1 - k = j by omega,
      List.getElem?_eq_getElem hj]
    simp

end Loop

/-! ## 4. The list node -/

section Node

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {L : Lay t}

@[expose] def ndesListCode (A : NDesI w enc L) (o : Nat) : List (RAMInstr numRegs) :=
  nlPre ++ (rdFix 1 (o + 9) ++
    (.branch (.eq rN rZ) (o + 9 + 16 + (15 + (A.len + (3 + 16))) + 2) ::
      (nlB1 ++ (A.code (o + 9 + 16 + 1 + 15) ++ (nlB2 ++
        (rdFix 1 (o + 9 + 16 + 1 + 15 + A.len + 3) ++ (.jump (o + 9 + 16) :: nlB2)))))))

@[expose] def ndesListTime (A : NDesI w enc L) (l : List t.denote) : Nat :=
  9 + ((16 * 1 + 8) + (((l.map fun a => A.time a + 44).sum + 1) + 3))

theorem layEnc_list (l : List t.denote) : layEnc enc (Lay.list L) l = layEncList enc L l := by
  simp [layEnc]

theorem ndesList_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (hR : RdAll w) (A : NDesI w enc L) (o : Nat) (l : List t.denote)
    (hl : LayOK enc (Lay.list L) l) (hv : ValFitsW w enc (.list t) l)
    (hc : BlockAt p o (ndesListCode A o)) :
    ∃ g, DetB (spec := spec) w M p o (9 + (16 + ((15 + (A.len + (3 + 16)) + 2) + 3)))
      (NDesPre w (layEnc enc (Lay.list L) l) (nlAlloc A l)) g
      (NDesPost w enc (.list t) l (layEnc enc (Lay.list L) l) (nlAlloc A l))
      (ndesListTime A l) := by
  have hl' : LayOKList enc L l := by simpa [LayOK] using hl
  rw [layEnc_list]
  obtain ⟨hP, hR1⟩ := blockAt_app hc (by rfl : nlPre.length = 9)
  obtain ⟨hRd0, hR2⟩ := blockAt_app hR1 (Code.rdFix_length 1 (o + 9))
  obtain ⟨hbrB, hR3⟩ := blockAt_app (b₁ := [_]) hR2 rfl
  rw [List.length_singleton] at hR3
  obtain ⟨hB1, hR4⟩ := blockAt_app hR3 (by rfl : nlB1.length = 15)
  obtain ⟨hAc, hR5⟩ := blockAt_app hR4 (A.code_length _)
  obtain ⟨hB2, hR6⟩ := blockAt_app hR5 (by rfl : nlB2.length = 3)
  obtain ⟨hRd, hR7⟩ := blockAt_app hR6 (Code.rdFix_length 1 _)
  obtain ⟨hJB, hE⟩ := blockAt_app (b₁ := [_]) hR7 rfl
  rw [List.length_singleton] at hE
  have hbr := hbrB.singleton
  have hj := hJB.singleton
  rw [show o + 9 + 16 + 1 + 15 + A.len + 3 + 16 = o + 9 + 16 + 1 + (15 + (A.len + (3 + 16)))
    by omega] at hj
  rw [show o + 9 + 16 + 1 + 15 + A.len + 3 + 16 + 1 =
    o + 9 + 16 + (15 + (A.len + (3 + 16)) + 2) by omega] at hE
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨hw, h1, hz, hwr, hbits, hsR, hDH, hfitS, hfitH⟩ := hpre
  have hBody := fun k => nlInv_body (spec := spec) M p hR A l (c0.data.regs regHp)
    (c0.data.regs rR) (c0.data.regs rSB) c0.data.regs c0.data.mem (o + 9 + 16 + 1) hl' hv hw h1
    hz hwr hbits hsR hDH hfitS hfitH hB1 hAc hB2 hRd k
  have hbs1 : 1 ≤ (layEncList enc L l).length := by
    rw [layEncList_head (enc := enc) (L := L) l]; simp
  -- prologue
  obtain ⟨mP, rPR, rPHp, rPo⟩ := nlPre_facts c0 h1 hz
  have hsafeP : SafeAll w nlPre c0 := nlPre_safe c0 h1 (fits_mono hfitH (by unfold nlAlloc; omega))
  obtain ⟨cP, hcP⟩ : ∃ cP, execs nlPre c0 = cP := ⟨_, rfl⟩
  rw [hcP] at mP rPR rPHp rPo
  have hpcP : cP.pc = o + 9 := by rw [← hcP, execs_pc, hpc]; rfl
  have mPlow : ∀ x, x < c0.data.regs rR → cP.data.mem x = c0.data.mem x := fun x hx => by
    rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have rPx : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → cP.data.regs i = c0.data.regs i :=
    fun i hi hh hR' => by
      obtain ⟨hX, hT, _, _, hN, _⟩ := nscr_ne hi
      exact rPo i hR' hX hT hN hh
  have hb0 := hbits
  rw [layEncList_head (enc := enc) (L := L) l] at hb0
  obtain ⟨hbF0, -⟩ := (bitsAt_append (xs := [!l.isEmpty]) (ys := _)).mp hb0
  have hrd0 : RdPre w [!l.isEmpty] cP := by
    refine ⟨hw, by rw [rPx rONE (by decide) (by decide) (by decide)]; exact h1,
      by rw [rPx rZ (by decide) (by decide) (by decide)]; exact hz,
      by rw [rPx rWR (by decide) (by decide) (by decide)]; exact hwr, ?_, ?_⟩
    · rw [rPx rC (by decide) (by decide) (by decide), rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
      refine bitsAt_frame hw (fun x hx => mPlow x ?_) hbF0
      simp only [List.length_singleton] at hx
      have : (c0.data.regs rSB + 1) / w ≤ (c0.data.regs rSB + (layEncList enc L l).length) / w :=
        Nat.div_le_div_right (by omega)
      omega
    · rw [rPx rC (by decide) (by decide) (by decide), rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact fits_mono hfitS (by simp only [List.length_singleton]; omega)
  obtain ⟨gF0, hDF0, -, rFN, rFSB, mF, rFo⟩ :=
    flag_read (spec := spec) (M := M) (p := p) hR _ _ cP hpcP hrd0 hRd0
  obtain ⟨c1, hc1⟩ : ∃ c1, gF0 cP = c1 := ⟨_, rfl⟩
  rw [hc1] at rFN rFSB mF rFo
  have hInv0 : nlInv A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB)
      c0.data.regs c0.data.mem l.length c1 := by
    refine ⟨le_rfl, ?_⟩
    rw [Nat.sub_self]
    refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_, fun i hi hh hR' => ?_, ?_, ?_, ?_, ?_,
      fun h => absurd h (Nat.lt_irrefl 0), fun i hi => absurd hi (by omega),
      fun i _ hi => absurd hi (by omega), fun a ha hout => ?_⟩
    · rw [rFN]; cases l <;> rfl
    · rw [rFo rR (by decide), rPR]
    · rw [rFo regHp (by decide), rPHp, nhp_zero]
    · rw [rFSB, rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [encPre]
    · rw [rFo i hi, rPx i hi hh hR']
    · rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · rw [mF, mP, Function.update_of_ne (by omega), Function.update_self]
    · rw [mF, mP, Function.update_self]; rfl
    · rw [nhp_zero] at hout
      rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne ha]
  -- loop
  obtain ⟨gL, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (o := o + 9 + 16)
    (lb := 15 + (A.len + (3 + 16))) (tBL A.time l) (.eq rN rZ)
    (nlInv A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB) c0.data.regs
      c0.data.mem)
    (fun c => l.length - c.data.mem (c0.data.regs regHp)) hbr hj (fun _ _ _ h => h)
    (fun c _ h => by
      obtain ⟨-, -, hN, -, -, -, hregs, -⟩ := h
      simp [condHolds, hN, (hregs rZ (by decide) (by decide) (by decide)).trans hz])
    (fun k c _ h => by
      obtain ⟨hk, -, hN, -, -, -, hregs, -⟩ := h
      have hne : l.length - (k + 1) ≠ l.length := by omega
      simp [condHolds, hN, hne, (hregs rZ (by decide) (by decide) (by decide)).trans hz])
    (fun k c h => by
      obtain ⟨hk, -, -, -, -, -, -, -, hH, -⟩ := h
      simp only [hH]; omega)
    hBody l.length
  have hEp : DetB (spec := spec) w M p (o + 9 + 16 + (15 + (A.len + (3 + 16)) + 2)) 3
      (nlInv A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB) c0.data.regs
        c0.data.mem 0) (execs nlB2) (fun _ _ => True) 3 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) nlB2 _ hE).mono'
      (fun c h => by
        obtain ⟨-, -, -, hRr, -, -, hregs, -⟩ := h
        exact nlB2_safe c ((hregs rONE (by decide) (by decide) (by decide)).trans h1)
          (by rw [hRr]; exact fits_mono hfitH (by omega)))
      (fun _ _ _ _ => trivial) le_rfl
  have hLE := det_seq hL hEp (fun c _ _ h => h)
  have hFLE := det_seq hDF0 hLE (fun c _ e _ => by rw [e, hc1]; exact hInv0)
  have hD0 : DetB (spec := spec) w M p o 9 (fun c => c = c0) (execs nlPre)
      (fun _ _ => True) 9 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) nlPre o hP).mono'
      (fun c h => h ▸ hsafeP) (fun _ _ _ _ => trivial) le_rfl
  have hAll := det_seq hD0 hFLE (fun c _ e _ => by rw [e, hcP])
  refine ⟨_, hAll.mono' (fun c h => h) ?_ ?_⟩
  · rintro c - e ⟨-, -, hfin, -⟩ -
    subst e
    show NDesPost w enc (.list t) l (layEncList enc L l) (nlAlloc A l) c
      (execs nlB2 (gL (gF0 (execs nlPre c))))
    rw [hcP, hc1] at hfin ⊢
    obtain ⟨cf, hcf⟩ : ∃ cf, gL c1 = cf := ⟨_, rfl⟩
    rw [hcf] at hfin ⊢
    obtain ⟨-, hJ⟩ := hfin
    rw [Nat.sub_zero] at hJ
    obtain ⟨-, -, rRf, hpf, sbf, regsf, mDf, mHf, mSf, -, m1f, mlinkf, mreprf, memf⟩ := hJ
    rw [nhp_length] at hpf memf
    have cfONE : cf.data.regs rONE = 1 := (regsf rONE (by decide) (by decide) (by decide)).trans h1
    obtain ⟨mE, rER, rEo⟩ := nlB2_facts cf cfONE
    rw [rRf, mSf] at rER
    have hfull := encPre_length_full (enc := enc) (L := L) l
    refine ⟨by rw [rEo regHp (by decide) (by decide), hpf], ?_, fun hb' hle => ?_,
      fun a ha hout => ?_, fun i hi hh => ?_⟩
    · rw [rEo rSB (by decide) (by decide), sbf]; omega
    · rw [mE, mDf]
      have hcp := cellPtr_of_links cf.data.mem (c.data.regs regHp)
        (nhp A l (c.data.regs regHp)) l.length m1f mlinkf
      refine ⟨by omega, hle, by unfold nlAlloc; omega, mHf, hv.1, fun k hk => ?_⟩
      rw [hcp k hk]
      have hk1 := nhp_succ A l (c.data.regs regHp) k hk
      have hk2 := nhp_le A l (c.data.regs regHp) (k + 1)
      have hk0 := nhp_ge A l (c.data.regs regHp) k
      refine ⟨by omega, by omega, ?_⟩
      exact Repr_lower_all (by omega) t _ _
        (Repr_mono w enc _ hk2 t _ _ (mreprf k hk hk))
    · rw [mE, memf a ha (by omega)]
    · by_cases hRi : i = rR
      · subst hRi; exact rER
      · rw [rEo i hRi (nscr_ne hi).2.1, regsf i hi hh hRi]
  · rw [loopT_tBL]; unfold ndesListTime; omega

/-- **List node**: header `[count, first, savedD, prevSlot]`, cons cells `[head, next, savedH]`, one
flag bit before each element and a `false` terminator. -/
@[expose] def ndesList (hR : RdAll w) (A : NDesI w enc L) : NDesI w enc (Lay.list L) where
  code := ndesListCode A
  len := 9 + (16 + ((15 + (A.len + (3 + 16)) + 2) + 3))
  code_length o := by
    simp [ndesListCode, nlPre, nlB1, nlB2, A.code_length, Code.rdFix_length]; omega
  qfree o := (qfree_lit rfl).append
    ((Computational.Proofs.WordRAM.Native.DesI.qfree_rdFix 1 _).append (QFree.cons rfl
      ((qfree_lit rfl).append ((A.qfree _).append ((qfree_lit rfl).append
        ((Computational.Proofs.WordRAM.Native.DesI.qfree_rdFix 1 _).append
          (QFree.cons rfl (qfree_lit rfl))))))))
  alloc := nlAlloc A
  time := ndesListTime A
  ok {ι spec _ _} M p o v hl hv hc := ndesList_ok (spec := spec) M p hR A o v hl hv hc

end Node

end Computational.Proofs.WordRAM.Native.DesList
