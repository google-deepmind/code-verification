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
# Deserializer combinators (`desProd`, `desOpt`, `desSum`, `desList`, H12b). **Not trusted.**
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits)
open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr BlobAt triePathBelow ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_transfer
  execs_pc execs_cons execs_nil)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq
  det_ite_true det_ite_false QFree QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rT rONE rZ rWR rN rSB fits_mono fne_of
  set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (DesI DesIPre DesIPost Scratch
  not_scratch_of ne_of_not_scratch qfree_lit qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app det_str_pt)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (execs_onlyWrites execs_noStore)
open OracleComp OracleSpec

variable {S : Sig}

local notation "fne" => fne_of rfl
local notation "nsc" => not_scratch_of rfl

local macro "ev_ram" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [execs_cons, execs_nil, exec, SafeAll, Safe, RAMBinOp.eval, goto_data,
    set_mem, set_regs, Function.update_apply, Fin.ext_iff, show regHp.val = 0 from rfl,
    Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, Nat.add_zero, $xs,*])

/-! ## 1. Representation lowering and shared snippets -/

private theorem triePathBelow_lower (mem : Nat → Nat) {hb hb' hp : Nat} (h : hb' ≤ hb) :
    ∀ d p i, triePathBelow mem hb hp d p i → triePathBelow mem hb' hp d p i
  | 0, _, _, hbp => fun hp0 => ⟨h.trans (hbp hp0).1, (hbp hp0).2⟩
  | d + 1, _, i, hbp => fun hp0 =>
      let ⟨h0, h1, h2⟩ := hbp hp0; ⟨h.trans h0, h1, triePathBelow_lower mem h d _ i h2⟩

/-- Lowering the ghost heap base `hb` preserves `Repr` for every `Ty S`. -/
theorem Repr_lower_all {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {hb hb' hp : Nat} (h : hb' ≤ hb) :
    ∀ (t : Ty S) (v : t.denote) (x : Nat),
      Repr w enc hb hp mem t v x → Repr w enc hb' hp mem t v x
  | .base _, _, _, hr => ⟨hr.1, hr.2.1, hr.2.2.1, h.trans hr.2.2.2.1, hr.2.2.2.2⟩
  | .unit, _, _, hr | .bool, _, _, hr | .nat, _, _, hr | .opt _, none, _, hr => hr
  | .opt t, some a, _, hr => ⟨hr.1, h.trans hr.2.1, hr.2.2.1, Repr_lower_all h t a _ hr.2.2.2⟩
  | .prod t u, _, _, hr =>
      ⟨hr.1, h.trans hr.2.1, hr.2.2.1, Repr_lower_all h t _ _ hr.2.2.2.1,
        Repr_lower_all h u _ _ hr.2.2.2.2⟩
  | .sum t _, .inl a, _, hr =>
      ⟨hr.1, h.trans hr.2.1, hr.2.2.1, hr.2.2.2.1, Repr_lower_all h t a _ hr.2.2.2.2⟩
  | .sum _ u, .inr b, _, hr =>
      ⟨hr.1, h.trans hr.2.1, hr.2.2.1, hr.2.2.2.1, Repr_lower_all h u b _ hr.2.2.2.2⟩
  | .list t, _, _, hr =>
      ⟨hr.1, h.trans hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, fun k hk =>
        ⟨h.trans (hr.2.2.2.2.2 k hk).1, (hr.2.2.2.2.2 k hk).2.1,
          Repr_lower_all h t _ _ (hr.2.2.2.2.2 k hk).2.2⟩⟩
  | .tbl t, _, _, hr =>
      ⟨hr.1, h.trans hr.2.1, hr.2.2.1, fun i hi =>
        ⟨triePathBelow_lower mem h w _ i (hr.2.2.2 i hi).1,
          Repr_lower_all h t _ _ (hr.2.2.2 i hi).2⟩⟩

/-- Restore `rR` from the save word `mem[rR + 1]`. -/
@[expose] def desRestoreR : List (RAMInstr numRegs) := [.bin .add rR rR rONE, .load rR rR]

@[expose] def desTagPre : List (RAMInstr numRegs) := [.load rT rSB, .bin .add rSB rSB rONE]

theorem desRestoreR_facts (c : RAMCfg numRegs) :
    (execs desRestoreR c).data.mem = c.data.mem ∧
    (execs desRestoreR c).data.regs rR = c.data.mem (c.data.regs rR + c.data.regs rONE) ∧
    (∀ i, i ≠ rR → (execs desRestoreR c).data.regs i = c.data.regs i) :=
  ⟨execs_noStore desRestoreR c rfl, by ev_ram [desRestoreR],
    fun i h1 => execs_onlyWrites [rR] desRestoreR c rfl i (by simp [h1])⟩

theorem desRestoreR_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hf : Fits w (c.data.regs rR + 1)) : SafeAll w desRestoreR c := by
  ev_ram [desRestoreR, h1]; exact hf

private theorem desTagPre_facts (c : RAMCfg numRegs) :
    (execs desTagPre c).data.mem = c.data.mem ∧
    (execs desTagPre c).data.regs rT = c.data.mem (c.data.regs rSB) ∧
    (execs desTagPre c).data.regs rSB = c.data.regs rSB + c.data.regs rONE ∧
    (∀ i, i ≠ rT → i ≠ rSB → (execs desTagPre c).data.regs i = c.data.regs i) :=
  ⟨execs_noStore desTagPre c rfl, by ev_ram [desTagPre], by ev_ram [desTagPre],
    fun i h1 h2 => execs_onlyWrites [rT, rSB] desTagPre c rfl i (by simp [h1, h2])⟩

/-! ## 2. Products -/

/-- Allocate `[slot0, slot1, savedD]` at `hp`. -/
@[expose] def desProdP1 : List (RAMInstr numRegs) :=
  [.store rR regHp, .bin .add rT regHp rONE, .bin .add rT rT rONE,
    .store rT rR, .copy rR regHp, .bin .add regHp rT rONE]

/-- Advance `rR` from `slot0` (`hp`) to `slot1` (`hp + 1`). -/
@[expose] def desProdP2 : List (RAMInstr numRegs) := [.bin .add rR rR rONE]

theorem desProdP1_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs desProdP1 c).data.mem =
      Function.update (Function.update c.data.mem (c.data.regs rR) (c.data.regs regHp))
        (c.data.regs regHp + 1 + 1) (c.data.regs rR) ∧
    (execs desProdP1 c).data.regs rR = c.data.regs regHp ∧
    (execs desProdP1 c).data.regs regHp = c.data.regs regHp + 1 + 1 + 1 ∧
    (∀ i, i ≠ rR → i ≠ rT → i ≠ regHp → (execs desProdP1 c).data.regs i = c.data.regs i) :=
  ⟨by ev_ram [desProdP1, h1], by ev_ram [desProdP1], by ev_ram [desProdP1, h1],
    fun i h2 h3 h4 => execs_onlyWrites [rT, rR, regHp] desProdP1 c rfl i (by simp [h2, h3, h4])⟩

theorem desProdP1_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hf : Fits w (c.data.regs regHp + 3)) : SafeAll w desProdP1 c := by
  ev_ram [desProdP1, h1]; exact ⟨fits_mono hf (by omega), fits_mono hf (by omega), fits_mono hf (by omega)⟩

theorem desProdP2_facts (c : RAMCfg numRegs) :
    (execs desProdP2 c).data.mem = c.data.mem ∧
    (execs desProdP2 c).data.regs rR = c.data.regs rR + c.data.regs rONE ∧
    (∀ i, i ≠ rR → (execs desProdP2 c).data.regs i = c.data.regs i) :=
  ⟨execs_noStore desProdP2 c rfl, by ev_ram [desProdP2],
    fun i h1 => execs_onlyWrites [rR] desProdP2 c rfl i (by simp [h1])⟩

theorem desProdP2_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hf : Fits w (c.data.regs rR + 1)) : SafeAll w desProdP2 c := by
  ev_ram [desProdP2, h1]; exact hf

@[expose] def desProdAlloc [SigCodec S] {w : Nat} {t u : Ty S} (A : DesI w t) (B : DesI w u)
    (v : (Ty.prod t u).denote) : Nat := 3 + A.alloc v.1 + B.alloc v.2

@[expose] def desProdTime [SigCodec S] {w : Nat} {t u : Ty S} (A : DesI w t) (B : DesI w u)
    (v : (Ty.prod t u).denote) : Nat := 6 + (A.time v.1 + (1 + (B.time v.2 + 2)))

theorem desProd_ok [SigCodec S] {w : Nat} {t u : Ty S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (A : DesI w t) (B : DesI w u) (o : Nat) (v : (Ty.prod t u).denote)
    (ws : List Nat) (hv : ValFitsW w sEnc (.prod t u) v) (henc : (Ty.prod t u).LooseWordEnc w v ws)
    (hc : BlockAt p o (desProdP1 ++ (A.code (o + 6) ++ (desProdP2 ++ (B.code (o + 6 + A.len + 1) ++ desRestoreR))))) :
    ∃ g, DetB (spec := spec) w M p o (6 + (A.len + (1 + (B.len + 2))))
      (DesIPre w ws (desProdAlloc A B v)) g (DesIPost w (.prod t u) v ws (desProdAlloc A B v))
      (desProdTime A B v) := by
  obtain ⟨hP1, hr1⟩ := blockAt_app hc (rfl : desProdP1.length = 6)
  obtain ⟨hAc, hr2⟩ := blockAt_app hr1 (A.code_length _)
  obtain ⟨hP2, hr3⟩ := blockAt_app hr2 (rfl : desProdP2.length = 1)
  obtain ⟨hBc, hP3⟩ := blockAt_app hr3 (B.code_length _)
  obtain ⟨ws1, ws2, rfl, henc1, henc2⟩ := henc
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (o + 6) v.1 ws1 hv.1 henc1 hAc
  obtain ⟨gB, hB⟩ := B.ok (spec := spec) M p (o + 6 + A.len + 1) v.2 ws2 hv.2 henc2 hBc
  refine det_point _ _ fun c0 hpc ⟨h1, h0, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ => ?_
  simp only [desProdAlloc, List.length_append] at hsb hdsb hbuf hfit
  set c1 := execs desProdP1 c0
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := desProdP1_facts c0 h1
  have hD1 := det_str_pt (spec := spec) (M := M) desProdP1 c0 hP1 (desProdP1_safe c0 h1 (fits_mono hfit (by omega)))
  have hpc1 : c1.pc = o + 6 := by rw [execs_pc, hpc]; rfl
  have r1SB : c1.data.regs rSB = c0.data.regs rSB := r1o rSB fne fne fne
  have hpreA : DesIPre w ws1 (A.alloc v.1) c1 :=
    ⟨(r1o rONE fne fne fne).trans h1, (r1o rZ fne fne fne).trans h0, (r1o rWR fne fne fne).trans hwr,
      by rw [r1R, r1Hp]; omega, by rw [r1SB, r1Hp]; omega, Or.inr (by rw [r1SB, r1R]; omega),
      fun i hi => by
        rw [r1SB, m1, Function.update_of_ne (by omega), Function.update_of_ne (by rcases hdsb with h | h <;> omega),
          hbuf i (by omega), List.getElem_append_left hi],
      by rw [r1Hp]; exact fits_mono hfit (by omega)⟩
  set c2 := gA c1
  obtain ⟨hpc2, ⟨hpA, rRA, sbA, reprA, memA, regsA⟩, -⟩ := hA.facts hpc1 hpreA
  rw [r1Hp] at hpA reprA memA; rw [r1R] at rRA reprA memA; rw [r1SB] at sbA
  have r2o : ∀ i, ¬ Scratch i → i ≠ regHp → c2.data.regs i = c0.data.regs i := fun i hi hh => by
    rw [regsA i hi hh, r1o i (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl) hh]
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE nsc fne).trans h1
  have m2D : c2.data.mem (c0.data.regs rR) = c0.data.regs regHp := by
    rw [memA _ (by omega) (Or.inl (by omega)), m1, Function.update_of_ne (by omega), Function.update_self]
  have m2S : c2.data.mem (c0.data.regs regHp + 1 + 1) = c0.data.regs rR := by
    rw [memA _ (by omega) (Or.inl (by omega)), m1, Function.update_self]
  have mem2 : ∀ a, a ≠ c0.data.regs rR → (a < c0.data.regs regHp ∨ c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 ≤ a) →
      c2.data.mem a = c0.data.mem a := fun a ha hout => by
    rw [memA a (by rcases hout with h | h <;> omega) (hout.imp (fun _ => by omega) (fun _ => by omega)),
      m1, Function.update_of_ne (by rcases hout with h | h <;> omega), Function.update_of_ne ha]
  set c3 := execs desProdP2 c2
  obtain ⟨m3, r3R, r3o⟩ := desProdP2_facts c2; rw [rRA, c2ONE] at r3R
  have hD2 := det_str_pt (spec := spec) (M := M) desProdP2 c2 hP2
    (desProdP2_safe c2 c2ONE (by rw [rRA]; exact fits_mono hfit (by omega)))
  have hpc3 : c3.pc = o + 6 + A.len + 1 := by rw [execs_pc, hpc2]; rfl
  have r3Hp : c3.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 := by rw [r3o regHp fne, hpA]
  have r3SB : c3.data.regs rSB = c0.data.regs rSB + ws1.length := by rw [r3o rSB fne, sbA]
  have r3o' : ∀ i, ¬ Scratch i → i ≠ regHp → c3.data.regs i = c0.data.regs i := fun i hi hh => by
    rw [r3o i (ne_of_not_scratch hi rfl), r2o i hi hh]
  have hpreB : DesIPre w ws2 (B.alloc v.2) c3 :=
    ⟨(r3o' rONE nsc fne).trans h1, (r3o' rZ nsc fne).trans h0, (r3o' rWR nsc fne).trans hwr,
      by rw [r3R, r3Hp]; omega, by rw [r3SB, r3Hp]; omega, Or.inr (by rw [r3SB, r3R]; omega),
      fun j hj => by
        rw [r3SB, m3, Nat.add_assoc, memA _ (by omega) (Or.inl (by omega)), m1, Function.update_of_ne (by omega),
          Function.update_of_ne (by rcases hdsb with h | h <;> omega), hbuf (ws1.length + j) (by omega),
          List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left],
      by rw [r3Hp]; exact fits_mono hfit (by omega)⟩
  set c4 := gB c3
  obtain ⟨-, ⟨hpB, rRB, sbB, reprB, memB, regsB⟩, -⟩ := hB.facts hpc3 hpreB
  rw [r3Hp] at hpB reprB memB; rw [r3R] at rRB reprB memB; rw [r3SB] at sbB
  have r4o : ∀ i, ¬ Scratch i → i ≠ regHp → c4.data.regs i = c0.data.regs i := fun i hi hh => by
    rw [regsB i hi hh, r3o' i hi hh]
  have c4ONE : c4.data.regs rONE = 1 := (r4o rONE nsc fne).trans h1
  set c5 := execs desRestoreR c4
  obtain ⟨m5, r5R, r5o⟩ := desRestoreR_facts c4
  have m4S : c4.data.mem (c0.data.regs regHp + 1 + 1) = c0.data.regs rR := by
    rw [memB _ (by omega) (Or.inl (by omega)), m3, m2S]
  rw [rRB, c4ONE, m4S] at r5R
  have hD3 := det_str_pt (spec := spec) (M := M) desRestoreR c4 hP3
    (desRestoreR_safe c4 c4ONE (by rw [rRB]; exact fits_mono hfit (by omega)))
  have h04 := det_seq hD1 (det_seq (hA.mono' (Pre' := (· = c1)) (fun _ h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl)
    (det_seq hD2 (det_seq (hB.mono' (Pre' := (· = c3)) (fun _ h => h ▸ hpreB) (fun _ _ _ h => h) le_rfl) hD3
      fun _ _ h _ => by rw [h]) fun _ _ h _ => by rw [h]) fun _ _ h _ => by rw [h]) fun _ _ h _ => by rw [h]
  refine ⟨_, h04.mono' (fun _ h => h) (fun c _ _ he _ => ?_) le_rfl⟩
  subst c
  have htot : c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 + B.alloc v.2 =
      c0.data.regs regHp + desProdAlloc A B v := by unfold desProdAlloc; omega
  refine ⟨by rw [r5o regHp fne, hpB, htot], r5R,
    by rw [r5o rSB fne, sbB, List.length_append]; omega, fun hb' hle => ?_, fun a ha hout => ?_,
    fun i hi hh => by rw [r5o i (ne_of_not_scratch hi rfl), r4o i hi hh]⟩
  · rw [m5, memB _ (by omega) (Or.inl (by omega)), m3, m2D]
    refine ⟨by omega, hle, by rw [← htot]; omega, ?_, by rw [← htot]; exact Repr_lower_all (by omega) u v.2 _ (reprB _ le_rfl)⟩
    rw [memB _ (by omega) (Or.inl (by omega)), m3]
    have hAtr := Repr_transfer w sEnc (mem' := c5.data.mem)
      (fun a _ ha2 => by rw [m5, memB a (by omega) (Or.inl ha2), m3])
      (hp' := c0.data.regs regHp + desProdAlloc A B v) (by rw [← htot]; omega) t v.1 _ (reprA _ le_rfl)
    rw [m5] at hAtr; exact Repr_lower_all (by omega) t v.1 _ hAtr
  · rw [← htot] at hout
    rw [m5, memB a (by rcases hout with h | h <;> omega) (hout.imp (fun _ => by omega) (fun _ => by omega)), m3,
      mem2 a ha (hout.imp (fun _ => by omega) (fun _ => by omega))]

/-- **Product deserializer**: allocates `[slot0, slot1, savedD]`, deserializes both components, and
restores `rR`. -/
@[expose] def desProd [SigCodec S] {w : Nat} {t u : Ty S} (A : DesI w t) (B : DesI w u) :
    DesI w (.prod t u) where
  code o := desProdP1 ++ (A.code (o + 6) ++ (desProdP2 ++ (B.code (o + 6 + A.len + 1) ++ desRestoreR)))
  len := 6 + (A.len + (1 + (B.len + 2)))
  code_length o := by simp only [desProdP1, desProdP2, desRestoreR, A.code_length, B.code_length, List.length_append, List.length_cons, List.length_nil]
  qfree o := (qfree_lit rfl).append ((A.qfree _).append
    ((qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl))))
  alloc := desProdAlloc A B
  time := desProdTime A B
  ok {ι spec _ _} M p o v ws hv henc hc := desProd_ok (spec := spec) M p A B o v ws hv henc hc

/-! ## 3. Tagged-child arms, options, and sums -/

/-- `some` arm prologue: allocate `[slot0, savedD]` at `hp`. -/
@[expose] def desOptArmP : List (RAMInstr numRegs) :=
  [.store rR regHp, .bin .add rT regHp rONE, .store rT rR, .copy rR regHp, .bin .add regHp rT rONE]

/-- `sum` arm prologue (tag register `k`): allocate `[tag, slot1, savedD]` at `hp`. -/
@[expose] def desSumArmP (k : Fin numRegs) : List (RAMInstr numRegs) :=
  [.store rR regHp, .store regHp k, .bin .add rT regHp rONE, .bin .add rN rT rONE,
    .store rN rR, .copy rR rT, .bin .add regHp rN rONE]

theorem desOptArmP_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs desOptArmP c).data.mem =
      Function.update (Function.update c.data.mem (c.data.regs rR) (c.data.regs regHp))
        (c.data.regs regHp + 1) (c.data.regs rR) ∧
    (execs desOptArmP c).data.regs rR = c.data.regs regHp ∧
    (execs desOptArmP c).data.regs regHp = c.data.regs regHp + 1 + 1 ∧
    (∀ i, i ≠ rR → i ≠ rT → i ≠ regHp → (execs desOptArmP c).data.regs i = c.data.regs i) :=
  ⟨by ev_ram [desOptArmP, h1], by ev_ram [desOptArmP], by ev_ram [desOptArmP, h1],
    fun i h2 h3 h4 => execs_onlyWrites [rT, rR, regHp] desOptArmP c rfl i (by simp [h2, h3, h4])⟩

theorem desSumArmP_facts (k : Fin numRegs) (hk : k = rZ ∨ k = rONE) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) :
    (execs (desSumArmP k) c).data.mem =
      Function.update (Function.update (Function.update c.data.mem (c.data.regs rR)
        (c.data.regs regHp)) (c.data.regs regHp) (c.data.regs k))
        (c.data.regs regHp + 1 + 1) (c.data.regs rR) ∧
    (execs (desSumArmP k) c).data.regs rR = c.data.regs regHp + 1 ∧
    (execs (desSumArmP k) c).data.regs regHp = c.data.regs regHp + 1 + 1 + 1 ∧
    (∀ i, i ≠ rR → i ≠ rT → i ≠ rN → i ≠ regHp → (execs (desSumArmP k) c).data.regs i = c.data.regs i) := by
  rcases hk with rfl | rfl <;>
    exact ⟨by ev_ram [desSumArmP, h1], by ev_ram [desSumArmP, h1], by ev_ram [desSumArmP, h1],
      fun i h2 h3 h4 h5 => execs_onlyWrites [rT, rN, rR, regHp] (desSumArmP _) c rfl i (by simp [h2, h3, h4, h5])⟩

private theorem des_childK [SigCodec S] {w : Nat} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros}
    {p : RAMProgram numRegs} {t t' : Ty S} (A : DesI w t) (a : t.denote) (v' : t'.denote)
    (kv : Nat) (ws' : List Nat) (P : List (RAMInstr numRegs)) (lp j o : Nat) (c0 c1 : RAMCfg numRegs)
    (hPl : P.length = lp) (hc : BlockAt p o (P ++ (A.code (o + lp) ++ desRestoreR)))
    (hva : ValFitsW w sEnc t a) (henca : t.LooseWordEnc w a ws')
    (hpre0 : DesIPre w (kv :: ws') ((j + 2) + A.alloc a) c0) (hsafeP : SafeAll w P c1)
    (hP_rR : (execs P c1).data.regs rR = c0.data.regs regHp + j)
    (hP_hp : (execs P c1).data.regs regHp = c0.data.regs regHp + (j + 2))
    (hP_sb : (execs P c1).data.regs rSB = c0.data.regs rSB + 1)
    (hP_regs : ∀ i, ¬ Scratch i → i ≠ regHp → (execs P c1).data.regs i = c0.data.regs i)
    (hP_mD : (execs P c1).data.mem (c0.data.regs rR) = c0.data.regs regHp)
    (hP_mS : (execs P c1).data.mem (c0.data.regs regHp + j + 1) = c0.data.regs rR)
    (hP_mem : ∀ x, x ≠ c0.data.regs rR → (x < c0.data.regs regHp ∨ c0.data.regs regHp + (j + 2) ≤ x) →
      (execs P c1).data.mem x = c0.data.mem x)
    (hmk : ∀ (mem : Nat → Nat),
      (∀ x, x ≠ c0.data.regs regHp + j → x < c0.data.regs regHp + (j + 2) → mem x = (execs P c1).data.mem x) →
      Repr w sEnc (c0.data.regs regHp + (j + 2)) (c0.data.regs regHp + ((j + 2) + A.alloc a)) mem t a
        (mem (c0.data.regs regHp + j)) →
      ∀ hb', hb' ≤ c0.data.regs regHp →
        Repr w sEnc hb' (c0.data.regs regHp + ((j + 2) + A.alloc a)) mem t' v' (c0.data.regs regHp)) :
    ∃ g, DetB (spec := spec) w M p o (lp + (A.len + 2)) (· = c1) g
      (fun c c' => c = c1 → DesIPost w t' v' (kv :: ws') ((j + 2) + A.alloc a) c0 c') (lp + (A.time a + 2)) := by
  obtain ⟨hPb, hrest⟩ := blockAt_app hc hPl
  obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (o + lp) a ws' hva henca hAc
  obtain ⟨h1, h0, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ := hpre0
  simp only [List.length_cons] at hsb hdsb hbuf
  set c2 := execs P c1
  have hDP : DetB (spec := spec) w M p o lp (· = c1) (execs P) (fun _ _ => True) lp :=
    hPl ▸ det_str_pt (spec := spec) (M := M) P c1 hPb hsafeP
  have hpreA : DesIPre w ws' (A.alloc a) c2 :=
    ⟨(hP_regs rONE nsc fne).trans h1, (hP_regs rZ nsc fne).trans h0, (hP_regs rWR nsc fne).trans hwr,
      by rw [hP_rR, hP_hp]; omega, by rw [hP_sb, hP_hp]; omega, Or.inr (by rw [hP_sb, hP_rR]; omega),
      fun i hi => by
        rw [hP_sb, Nat.add_assoc, hP_mem _ (by rcases hdsb with h | h <;> omega) (Or.inl (by omega)),
          hbuf (1 + i) (by omega)]
        simp only [Nat.add_comm 1 i, List.getElem_cons_succ],
      by rw [hP_hp]; exact fits_mono hfit (by omega)⟩
  refine det_point _ _ fun c0' hpc e1 => ?_
  have hpc2 : c2.pc = o + lp := by rw [execs_pc, ← e1, hpc, hPl]
  set c3 := gA c2
  obtain ⟨-, ⟨hpA, rRA, sbA, reprA, memA, regsA⟩, -⟩ := hA.facts hpc2 hpreA
  rw [hP_hp] at hpA reprA memA; rw [hP_rR] at rRA reprA memA; rw [hP_sb] at sbA
  have r3o : ∀ i, ¬ Scratch i → i ≠ regHp → c3.data.regs i = c0.data.regs i := fun i hi hh => by
    rw [regsA i hi hh, hP_regs i hi hh]
  have c3ONE : c3.data.regs rONE = 1 := (r3o rONE nsc fne).trans h1
  set c4 := execs desRestoreR c3
  obtain ⟨m4, r4R, r4o⟩ := desRestoreR_facts c3
  have m3S : c3.data.mem (c0.data.regs regHp + j + 1) = c0.data.regs rR := by
    rw [memA _ (by omega) (Or.inl (by omega)), hP_mS]
  rw [rRA, c3ONE, m3S] at r4R
  have hDR := det_str_pt (spec := spec) (M := M) desRestoreR c3 hRb
    (desRestoreR_safe c3 c3ONE (by rw [rRA]; exact fits_mono hfit (by omega)))
  have h14 := det_seq (hDP.mono' (Pre' := (· = c0')) (Q' := fun _ _ => True) (fun _ h => h.trans e1) (fun _ _ _ h => h) le_rfl)
    (det_seq (hA.mono' (Pre' := (· = c2)) (fun _ h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl) hDR fun _ _ h _ => by rw [h])
    fun _ _ h _ => by rw [h, e1]
  refine ⟨_, h14.mono' (fun _ h => h) (fun _ _ _ _ e _ => ?_) le_rfl⟩
  subst e; subst e1
  have htot : c0.data.regs regHp + (j + 2) + A.alloc a = c0.data.regs regHp + ((j + 2) + A.alloc a) := by omega
  refine ⟨by rw [r4o regHp fne, hpA, htot], r4R,
    by rw [r4o rSB fne, sbA, List.length_cons]; omega, fun hb' hle => ?_, fun x hx hout => ?_,
    fun i hi hh => by rw [r4o i (ne_of_not_scratch hi rfl), r3o i hi hh]⟩
  · rw [m4, memA _ (by omega) (Or.inl (by omega)), hP_mD]
    exact hmk c3.data.mem (fun x hx1 hx2 => memA x hx1 (Or.inl hx2)) (by rw [← htot]; exact reprA _ le_rfl) hb' hle
  · rw [m4, memA x (by omega) (hout.imp (fun _ => by omega) (fun _ => by omega)),
      hP_mem x hx (hout.imp (fun _ => by omega) (fun _ => by omega))]

private theorem des_tag_seq [SigCodec S] {w : Nat} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros}
    {p : RAMProgram numRegs} {t' : Ty S} {o lI tI n : Nat} {v' : t'.denote} {ws : List Nat}
    {c0 : RAMCfg numRegs} {gI : RAMCfg numRegs → RAMCfg numRegs}
    {QI : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hPre : BlockAt p o desTagPre) (h1 : c0.data.regs rONE = 1) (hne : 0 < ws.length)
    (hsb : c0.data.regs rSB + ws.length ≤ c0.data.regs regHp) (hfit : Fits w (c0.data.regs regHp + n + 2))
    (hI : DetB (spec := spec) w M p (o + 2) lI (· = execs desTagPre c0) gI QI tI)
    (hQ : QI (execs desTagPre c0) (gI (execs desTagPre c0)) →
      DesIPost w t' v' ws n c0 (gI (execs desTagPre c0))) :
    ∃ g, DetB (spec := spec) w M p o (2 + lI) (· = c0) g
      (fun c c' => c = c0 → DesIPost w t' v' ws n c c') (2 + tI) :=
  ⟨_, (det_seq (det_str_pt (spec := spec) (M := M) desTagPre c0 hPre
      (by ev_ram [desTagPre, h1]; exact fits_mono hfit (by omega)))
    hI fun _ _ h _ => by rw [h]).mono' (fun _ h => h) (fun _ _ e hq _ => by subst e; exact hQ hq.2) le_rfl⟩

@[expose] def desOptAlloc [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) : (Ty.opt t).denote → Nat
  | none => 0 | some a => 2 + A.alloc a

@[expose] def desOptTime [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) : (Ty.opt t).denote → Nat
  | none => 5 | some a => 2 + ((5 + (A.time a + 2)) + 2)

theorem desOpt_ok [SigCodec S] {w : Nat} {t : Ty S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (A : DesI w t) (o : Nat) (v : (Ty.opt t).denote) (ws : List Nat)
    (hv : ValFitsW w sEnc (.opt t) v) (henc : (Ty.opt t).LooseWordEnc w v ws)
    (hc : BlockAt p o (desTagPre ++ iteC (.eq rT rZ) (o + 2)
      (fun o' => desOptArmP ++ (A.code (o' + 5) ++ desRestoreR)) (fun _ => [.store rR rZ]))) :
    ∃ g, DetB (spec := spec) w M p o (2 + ((5 + (A.len + 2)) + 2 + 1))
      (DesIPre w ws (desOptAlloc A v)) g (DesIPost w (.opt t) v ws (desOptAlloc A v))
      (desOptTime A v) := by
  obtain ⟨hPre, hI⟩ := blockAt_app hc (rfl : desTagPre.length = 2)
  change BlockAt p (o + 2) _ at hI
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desOptArmP ++ (A.code (o + 2 + 1 + 5) ++ desRestoreR)).length = 5 + (A.len + 2) := by
    simp only [desOptArmP, desRestoreR, A.code_length, List.length_append, List.length_cons, List.length_nil]
  simp only [hEl, List.length_singleton] at hbr hj hT
  refine det_point _ _ fun c0 _ hpre => ?_
  have hpre0 := hpre; obtain ⟨h1, h0, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ := hpre
  set c1 := execs desTagPre c0
  obtain ⟨m1, r1T, r1SB, r1o⟩ := desTagPre_facts c0; rw [h1] at r1SB
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ fne fne).trans h0
  cases v with
  | none =>
    subst henc
    have hT0 : c1.data.regs rT = 0 := by
      rw [r1T]; simpa only [Nat.add_zero, List.getElem_cons_zero] using hbuf 0 Nat.zero_lt_one
    have hTN := (det_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR rZ] _ hT).mono'
      (Pre' := (· = goto c1 (o + 2 + (5 + (A.len + 2)) + 2)))
      (Q' := fun c c' => c = goto c1 (o + 2 + (5 + (A.len + 2)) + 2) → DesIPost w (.opt t) none [0] 0 c0 c')
      (fun _ _ => ⟨trivial, trivial⟩) (fun c _ _ he _ => by
        subst c; dsimp only [c1] at h1Z ⊢; have r1R := r1o rR fne fne
        exact ⟨by ev_ram [r1o regHp fne fne], by ev_ram [r1R], by ev_ram [r1SB, List.length_singleton],
          fun _ _ => by ev_ram [m1, r1R, h1Z, Interface.Repr], fun a ha _ => by ev_ram [m1, r1R, ha],
          fun i hi _ => by ev_ram [r1o i (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl)]⟩) le_rfl
    exact des_tag_seq hPre h1 (by simp) hsb hfit (det_ite_true (.eq rT rZ) (Pre := (· = c1)) hbr hj hTN
      (fun _ _ e => by subst e; simp only [condHolds, hT0, h1Z, decide_true]) (fun _ _ e => by rw [e]))
      (fun h => h rfl)
  | some a =>
    obtain ⟨ws', rfl, henca⟩ := henc
    have hT1 : c1.data.regs rT = 1 := by
      rw [r1T]; simpa only [Nat.add_zero, List.getElem_cons_zero] using hbuf 0 (Nat.zero_lt_succ _)
    have h1ONE : c1.data.regs rONE = 1 := (r1o rONE fne fne).trans h1
    have r1R := r1o rR fne fne; have r1Hp := r1o regHp fne fne
    obtain ⟨mP, rPR, rPHp, rPo⟩ := desOptArmP_facts (goto c1 (o + 2 + 1)) h1ONE
    dsimp only [c1] at mP rPR rPHp rPo; simp only [goto_data, m1, r1R, r1Hp] at mP rPR rPHp rPo
    obtain ⟨_, hE2⟩ := des_childK (spec := spec) (M := M) (p := p) (t' := .opt t) A a (some a)
      1 ws' desOptArmP 5 0 (o + 2 + 1) c0 (goto c1 (o + 2 + 1)) rfl hE hv henca hpre0 (by
        ev_ram [desOptArmP, goto, h1ONE]; dsimp only [c1]; rw [r1Hp]
        simp only [desOptAlloc] at hfit; exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩)
      (by omega) (by omega) (by rw [rPo rSB fne fne fne]; exact r1SB)
      (fun i hi hh => by rw [rPo i (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl) hh]; exact r1o i (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl))
      (by rw [mP, Function.update_of_ne (by omega), Function.update_self])
      (by simp only [Nat.add_zero]; rw [mP, Function.update_self])
      (fun x hx _ => by rw [mP, Function.update_of_ne (by omega), Function.update_of_ne hx])
      (fun _ _ hr _ hle => by simp only [Nat.zero_add, Nat.add_zero] at hr ⊢; exact ⟨by omega, hle, by omega, Repr_lower_all (by omega) t a _ hr⟩)
    exact des_tag_seq hPre h1 (Nat.zero_lt_succ _) hsb hfit (det_ite_false (.eq rT rZ) (Pre := (· = c1)) hbr hj hE2
      (fun _ _ e => by subst e; simp only [condHolds, hT1, h1Z, Nat.one_ne_zero, decide_false]) (fun _ _ e => by rw [e]))
      (fun h => by simpa only [DesIPost, goto_data, desOptAlloc, Nat.zero_add] using h rfl)

/-- **Option deserializer**: reads the tag word, allocates `[slot0, savedD]` on `some`, or writes
`0` on `none`. -/
@[expose] def desOpt [SigCodec S] {w : Nat} {t : Ty S} (A : DesI w t) : DesI w (.opt t) where
  code o := desTagPre ++ iteC (.eq rT rZ) (o + 2)
    (fun o' => desOptArmP ++ (A.code (o' + 5) ++ desRestoreR)) (fun _ => [.store rR rZ])
  len := 2 + ((5 + (A.len + 2)) + 2 + 1)
  code_length o := by simp only [desTagPre, iteC, desOptArmP, desRestoreR, A.code_length, List.length_append, List.length_cons, List.length_nil]
  qfree o := (qfree_lit rfl).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl))) (fun _ => qfree_lit rfl))
  alloc := desOptAlloc A
  time := desOptTime A
  ok {ι spec _ _} M p o v ws hv henc hc := desOpt_ok (spec := spec) M p A o v ws hv henc hc

@[expose] def desSumAlloc [SigCodec S] {w : Nat} {t u : Ty S} (A : DesI w t) (B : DesI w u) :
    (Ty.sum t u).denote → Nat
  | .inl a => 3 + A.alloc a | .inr b => 3 + B.alloc b

@[expose] def desSumTime [SigCodec S] {w : Nat} {t u : Ty S} (A : DesI w t) (B : DesI w u) :
    (Ty.sum t u).denote → Nat
  | .inl a => 2 + ((7 + (A.time a + 2)) + 2) | .inr b => 2 + ((7 + (B.time b + 2)) + 2)

theorem desSum_ok [SigCodec S] {w : Nat} {t u : Ty S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (A : DesI w t) (B : DesI w u) (o : Nat) (v : (Ty.sum t u).denote)
    (ws : List Nat) (hv : ValFitsW w sEnc (.sum t u) v) (henc : (Ty.sum t u).LooseWordEnc w v ws)
    (hc : BlockAt p o (desTagPre ++ iteC (.eq rT rZ) (o + 2)
      (fun o' => desSumArmP rONE ++ (B.code (o' + 7) ++ desRestoreR))
      (fun o' => desSumArmP rZ ++ (A.code (o' + 7) ++ desRestoreR)))) :
    ∃ g, DetB (spec := spec) w M p o (2 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2))))
      (DesIPre w ws (desSumAlloc A B v)) g (DesIPost w (.sum t u) v ws (desSumAlloc A B v))
      (desSumTime A B v) := by
  obtain ⟨hPre, hI⟩ := blockAt_app hc (rfl : desTagPre.length = 2)
  change BlockAt p (o + 2) _ at hI
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  rw [show (desSumArmP rONE ++ (B.code (o + 2 + 1 + 7) ++ desRestoreR)).length = 7 + (B.len + 2) by
    simp only [desSumArmP, desRestoreR, B.code_length, List.length_append, List.length_cons, List.length_nil]] at hbr hj hT
  rw [show (desSumArmP rZ ++ (A.code _ ++ desRestoreR)).length = 7 + (A.len + 2) by
    simp only [desSumArmP, desRestoreR, A.code_length, List.length_append, List.length_cons, List.length_nil]] at hj
  refine det_point _ _ fun c0 _ hpre => ?_
  have hpre0 := hpre; obtain ⟨h1, h0, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ := hpre
  set c1 := execs desTagPre c0
  obtain ⟨m1, r1T, r1SB, r1o⟩ := desTagPre_facts c0; rw [h1] at r1SB
  have h1ONE : c1.data.regs rONE = 1 := (r1o rONE fne fne).trans h1
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ fne fne).trans h0
  have r1R := r1o rR fne fne; have r1Hp := r1o regHp fne fne
  have mkArm : ∀ {t1 : Ty S} (C : DesI w t1) (a1 : t1.denote) (k : Fin numRegs) (hk : k = rZ ∨ k = rONE)
      (kv oa : Nat) (ws' : List Nat), c1.data.regs k = kv → ws = kv :: ws' →
      desSumAlloc A B v = 3 + C.alloc a1 → ValFitsW w sEnc t1 a1 → t1.LooseWordEnc w a1 ws' →
      BlockAt p oa (desSumArmP k ++ (C.code (oa + 7) ++ desRestoreR)) →
      (∀ mem, mem (c0.data.regs regHp) = kv →
        Repr w sEnc (c0.data.regs regHp + 3) (c0.data.regs regHp + (3 + C.alloc a1)) mem t1 a1 (mem (c0.data.regs regHp + 1)) →
        ∀ hb', hb' ≤ c0.data.regs regHp →
          Repr w sEnc hb' (c0.data.regs regHp + (3 + C.alloc a1)) mem (.sum t u) v (c0.data.regs regHp)) →
      ∃ g, DetB (spec := spec) w M p oa (7 + (C.len + 2)) (· = goto c1 oa) g
        (fun c c' => c = goto c1 oa → DesIPost w (.sum t u) v (kv :: ws') (3 + C.alloc a1) c0 c')
        (7 + (C.time a1 + 2)) := by
    intro t1 C a1 k hk kv oa ws' hkv hws halloc hva henca hblk hrep; subst hws
    obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts k hk (goto c1 oa) h1ONE
    dsimp only [c1] at mP rPR rPHp rPo hkv; simp only [goto_data, m1, r1R, r1Hp, hkv] at mP rPR rPHp rPo
    rw [halloc] at hfit hpre0
    exact des_childK (spec := spec) (M := M) (p := p) (t' := .sum t u) C a1 v kv ws' (desSumArmP k)
      7 1 oa c0 (goto c1 oa) rfl hblk hva henca hpre0 (by
        ev_ram [desSumArmP, goto, h1ONE]; dsimp only [c1]; rw [r1Hp]
        exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩)
      rPR (by omega) (by rw [rPo rSB fne fne fne fne]; exact r1SB)
      (fun i hi hh => by rw [rPo i (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl) hh]; exact r1o i (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl))
      (by rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self])
      (by rw [mP, Function.update_self])
      (fun x hx _ => by rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne hx])
      (fun mem hlow hr hb' hle => hrep mem (by rw [hlow _ (by omega) (by omega), mP, Function.update_of_ne (by omega), Function.update_self]) hr hb' hle)
  cases v with
  | inl a =>
    obtain ⟨ws', rfl, henca⟩ := henc
    have hT0 : c1.data.regs rT = 0 := by rw [r1T]; simpa only [Nat.add_zero, List.getElem_cons_zero] using hbuf 0 (Nat.zero_lt_succ _)
    obtain ⟨_, hT2⟩ := mkArm A a rZ (Or.inl rfl) 0 _ ws' h1Z rfl rfl hv henca hT
      (fun _ hkv hr _ hle => ⟨by omega, hle, by omega, hkv, Repr_lower_all (by omega) t a _ hr⟩)
    exact des_tag_seq hPre h1 (Nat.zero_lt_succ _) hsb hfit (det_ite_true (.eq rT rZ) (Pre := (· = c1)) hbr hj hT2
      (fun _ _ e => by subst e; simp only [condHolds, hT0, h1Z, decide_true]) (fun _ _ e => by rw [e]))
      (fun h => h rfl)
  | inr b =>
    obtain ⟨ws', rfl, hencb⟩ := henc
    have hT1 : c1.data.regs rT = 1 := by rw [r1T]; simpa only [Nat.add_zero, List.getElem_cons_zero] using hbuf 0 (Nat.zero_lt_succ _)
    obtain ⟨_, hE2⟩ := mkArm B b rONE (Or.inr rfl) 1 _ ws' h1ONE rfl rfl hv hencb hE
      (fun _ hkv hr _ hle => ⟨by omega, hle, by omega, hkv, Repr_lower_all (by omega) u b _ hr⟩)
    exact des_tag_seq hPre h1 (Nat.zero_lt_succ _) hsb hfit (det_ite_false (.eq rT rZ) (Pre := (· = c1)) hbr hj hE2
      (fun _ _ e => by subst e; simp only [condHolds, hT1, h1Z, Nat.one_ne_zero, decide_false]) (fun _ _ e => by rw [e]))
      (fun h => by simpa only [DesIPost, goto_data, desSumAlloc] using h rfl)

/-- **Sum deserializer**: reads the tag word, allocates `[tag, slot1, savedD]`, deserializes the
payload, and restores `rR`. -/
@[expose] def desSum [SigCodec S] {w : Nat} {t u : Ty S} (A : DesI w t) (B : DesI w u) :
    DesI w (.sum t u) where
  code o := desTagPre ++ iteC (.eq rT rZ) (o + 2)
    (fun o' => desSumArmP rONE ++ (B.code (o' + 7) ++ desRestoreR))
    (fun o' => desSumArmP rZ ++ (A.code (o' + 7) ++ desRestoreR))
  len := 2 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2)))
  code_length o := by simp only [desTagPre, iteC, desSumArmP, desRestoreR, A.code_length, B.code_length, List.length_append, List.length_cons, List.length_nil]; omega
  qfree o := (qfree_lit rfl).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl)))
    (fun _ => (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl))))
  alloc := desSumAlloc A B
  time := desSumTime A B
  ok {ι spec _ _} M p o v ws hv henc hc := desSum_ok (spec := spec) M p A B o v ws hv henc hc

end Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
