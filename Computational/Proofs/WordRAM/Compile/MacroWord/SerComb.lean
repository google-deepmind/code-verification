/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.OpIface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-!
# Serializer combinators (op-call templates, H12)

**Not trusted.**

Serializer instances (`OpIface.SerI`) for non-flat types: `serProd`, `serOpt`, and `serSum`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits
  writeWords)
open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.SerComb

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_cons execs_nil AgreeOn Repr_stable execs_pc)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac
  det_ite_true det_ite_false QFree QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param writeWords_append
  writeWords_cons iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB
  rD fits_mono fne_of set_regs set_mem writeWords_nil)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out writeWords_in)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerI SerIPre SerIPost
  SerScratch not_serScratch_of ne_of_not_serScratch qfree_lit qfree_iteC)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (execs_onlyWrites execs_noStore)
open OracleComp OracleSpec

variable {S : Sig}

local notation "fne" => fne_of rfl
local notation "nss" => not_serScratch_of rfl

local macro "ev_ram" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [execs_append, execs_cons, execs_nil, exec, SafeAll, Safe, RAMBinOp.eval,
    set_mem, set_regs, goto_data, Function.update_apply, Fin.ext_iff, show regHp.val = 0 from rfl,
    Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, $xs,*])

/-! ## 1. Generic helpers -/

theorem det_point {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o len t : Nat} (Pre : RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop)
    (h : ∀ c0, c0.pc = o → Pre c0 → ∃ g, DetB (spec := spec) w M p o len (fun c => c = c0) g
      (fun c c' => c = c0 → Q c c') t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t :=
  det_param (spec := spec) Pre id (fun a c => c = a ∧ Pre c) Q (fun _ h => ⟨rfl, h⟩) fun a => by
    by_cases ha : a.pc = o ∧ Pre a
    · obtain ⟨g, hg⟩ := h a ha.1 ha.2
      exact ⟨g, hg.mono' (fun _ h => h.1) (fun _ _ h hq _ => hq h.1) le_rfl⟩
    · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o len t id
        (fun c c' => id c = a → Q c c')).mono
        (fun _ ⟨hpc, rfl, hP⟩ => ⟨hpc, ha ⟨hpc, hP⟩⟩) (fun _ _ _ h => h) le_rfl⟩

theorem blockAt_app {r : Nat} {p : RAMProgram r} {o n : Nat} {b₁ b₂ : List (RAMInstr r)}
    (h : BlockAt p o (b₁ ++ b₂)) (hn : b₁.length = n) : BlockAt p o b₁ ∧ BlockAt p (o + n) b₂ :=
  ⟨h.left, hn ▸ h.right⟩

theorem writeWords_congr {m m' : Nat → Nat} (a : Nat) (ws : List Nat) (x : Nat)
    (h : ¬ (a ≤ x ∧ x < a + ws.length) → m x = m' x) :
    writeWords m a ws x = writeWords m' a ws x := by
  unfold writeWords; split
  · rfl
  · exact h ‹_›

theorem det_str_pt {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w o : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (code : List (RAMInstr numRegs)) (c0 : RAMCfg numRegs)
    (hb : BlockAt p o code) (hs : SafeAll w code c0) :
    DetB (spec := spec) w M p o code.length (fun c => c = c0) (execs code)
      (fun _ _ => True) code.length :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb).mono'
    (fun _ h => h ▸ hs) (fun _ _ _ _ => trivial) le_rfl

/-! ## 2. Products -/

@[expose] def prodP1 : List (RAMInstr numRegs) :=
  [.store rSB rR, .bin .add rSB rSB rONE, .load rR rR]

@[expose] def prodP2 : List (RAMInstr numRegs) :=
  [.bin .sub rSB rSB rONE, .load rR rSB, .bin .add rR rR rONE, .load rR rR]

private theorem prodP1_facts (c : RAMCfg numRegs) (hne : c.data.regs rR ≠ c.data.regs rSB) :
    (execs prodP1 c).data.mem = Function.update c.data.mem (c.data.regs rSB) (c.data.regs rR) ∧
    (execs prodP1 c).data.regs rR = c.data.mem (c.data.regs rR) ∧
    (execs prodP1 c).data.regs rSB = c.data.regs rSB + c.data.regs rONE ∧
    (∀ i, i ≠ rR → i ≠ rSB → (execs prodP1 c).data.regs i = c.data.regs i) :=
  ⟨by ev_ram [prodP1], by ev_ram [prodP1, hne], by ev_ram [prodP1],
    fun i h1 h2 => execs_onlyWrites [rSB, rR] prodP1 c rfl i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)⟩

private theorem prodP2_facts (c : RAMCfg numRegs) :
    (execs prodP2 c).data.mem = c.data.mem ∧
    (execs prodP2 c).data.regs rR =
      c.data.mem (c.data.mem (c.data.regs rSB - c.data.regs rONE) + c.data.regs rONE) ∧
    (execs prodP2 c).data.regs rSB = c.data.regs rSB - c.data.regs rONE ∧
    (∀ i, i ≠ rR → i ≠ rSB → (execs prodP2 c).data.regs i = c.data.regs i) :=
  ⟨execs_noStore prodP2 c rfl, by ev_ram [prodP2], by ev_ram [prodP2],
    fun i h1 h2 => execs_onlyWrites [rSB, rR] prodP2 c rfl i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)⟩

theorem serProd_ok [SigCodec S] {w : Nat} {t u : Ty S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (A : SerI w t) (B : SerI w u) (o hb : Nat) (v : (Ty.prod t u).denote)
    (hc : BlockAt p o (prodP1 ++ (A.code (o + 3) ++ (prodP2 ++ B.code (o + 3 + A.len + 4))))) :
    ∃ g, DetB (spec := spec) w M p o (3 + (A.len + (4 + B.len)))
      (SerIPre w hb (.prod t u) v (max (A.stk + 1) B.stk) (A.words v.1 + B.words v.2)) g
      (SerIPost w (.prod t u) v (max (A.stk + 1) B.stk) (A.words v.1 + B.words v.2))
      (3 + (A.time v.1 + (4 + B.time v.2))) := by
  obtain ⟨hP1, hr1⟩ := blockAt_app hc (rfl : prodP1.length = 3)
  obtain ⟨hAc, hr2⟩ := blockAt_app hr1 (A.code_length _)
  obtain ⟨hP2, hBc⟩ := blockAt_app hr2 (rfl : prodP2.length = 4)
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (o + 3) hb v.1 hAc
  obtain ⟨gB, hB⟩ := B.ok (spec := spec) M p (o + 3 + A.len + 4) hb v.2 hBc
  refine det_point _ _ fun c0 hpc ⟨h1, h0, hwr, hHS, hSC, hr, hfit⟩ => ?_
  have hmA : A.stk + 1 ≤ max (A.stk + 1) B.stk := Nat.le_max_left _ _
  have hmB : B.stk ≤ max (A.stk + 1) B.stk := Nat.le_max_right _ _
  simp only [Interface.Repr] at hr; obtain ⟨hR0, hbR, hRH, hr1, hr2⟩ := hr
  set c1 := execs prodP1 c0
  obtain ⟨m1e, r1R, r1SB, r1o⟩ := prodP1_facts c0 (by omega); rw [h1] at r1SB
  have hD1 := det_str_pt (spec := spec) (M := M) prodP1 c0 hP1 (by ev_ram [prodP1, h1]; exact fits_mono hfit (by omega))
  have hpc1 : c1.pc = o + 3 := by rw [execs_pc, hpc]; rfl
  have hpreA : SerIPre w hb t v.1 A.stk (A.words v.1) c1 :=
    ⟨(r1o rONE fne fne).trans h1, (r1o rZ fne fne).trans h0, (r1o rWR fne fne).trans hwr,
      by rw [r1o regHp fne fne, r1SB]; omega, by rw [r1SB, r1o rC fne fne]; omega,
      by rw [r1o regHp fne fne, r1R]; exact Repr_stable w sEnc (fun a _ ha => by rw [m1e, Function.update_of_ne (by omega)]) t v.1 _ hr1,
      by rw [r1o rC fne fne]; exact fits_mono hfit (by omega)⟩
  set c2 := gA c1
  obtain ⟨hpc2, ⟨wsA, encA, lenA, memA, rCA, rSBA, regsA⟩, -⟩ := hA.facts hpc1 hpreA
  rw [r1SB] at memA rSBA; rw [r1o rC fne fne] at memA rCA
  have hm2 : ∀ a, a < c0.data.regs rC → a < c0.data.regs rSB + 1 →
      c2.data.mem a = c0.data.mem a ∨ a = c0.data.regs rSB := fun a h1a h3a => by
    rw [memA a (by omega), writeWords_out _ _ _ _ (Or.inl h1a), m1e]
    exact if e : a = c0.data.regs rSB then Or.inr e else Or.inl (Function.update_of_ne e _ _)
  have m2SB : c2.data.mem (c0.data.regs rSB) = c0.data.regs rR := by
    rw [memA _ (by omega), writeWords_out _ _ _ _ (Or.inl (by omega)), m1e, Function.update_self]
  have m2R1 : c2.data.mem (c0.data.regs rR + 1) = c0.data.mem (c0.data.regs rR + 1) :=
    (hm2 (c0.data.regs rR + 1) (by omega) (by omega)).elim id (by omega)
  have r2o : ∀ i, ¬ SerScratch i → i ≠ rSB → c2.data.regs i = c0.data.regs i := fun i hi hs => by
    rw [regsA i hi, r1o i (ne_of_not_serScratch hi rfl) hs]
  set c3 := execs prodP2 c2
  obtain ⟨m3e, r3R, r3SB, r3o⟩ := prodP2_facts c2
  have h1' : c2.data.regs rONE = 1 := (r2o rONE nss fne).trans h1
  rw [rSBA, h1', Nat.add_sub_cancel, m2SB, m2R1] at r3R; rw [rSBA, h1', Nat.add_sub_cancel] at r3SB
  have hD2 := det_str_pt (spec := spec) (M := M) prodP2 c2 hP2 (by
    ev_ram [prodP2, h1']; rw [rSBA, Nat.add_sub_cancel, m2SB]
    exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩)
  have hpc3 : c3.pc = o + 3 + A.len + 4 := by rw [execs_pc, hpc2]; rfl
  have r3o' : ∀ i, ¬ SerScratch i → i ≠ rSB → c3.data.regs i = c0.data.regs i := fun i hi hs => by
    rw [r3o i (ne_of_not_serScratch hi rfl) hs, r2o i hi hs]
  have r3C : c3.data.regs rC = c0.data.regs rC + A.words v.1 := by rw [r3o rC fne fne, rCA]
  have hpreB : SerIPre w hb u v.2 B.stk (B.words v.2) c3 :=
    ⟨(r3o' rONE nss fne).trans h1, (r3o' rZ nss fne).trans h0, (r3o' rWR nss fne).trans hwr,
      by rw [r3o' regHp nss fne, r3SB]; omega, by rw [r3SB, r3C]; omega,
      by rw [r3o' regHp nss fne, r3R]; exact Repr_stable w sEnc (fun a _ ha => by rw [m3e]; exact (hm2 a (by omega) (by omega)).elim id (by omega)) u v.2 _ hr2,
      by rw [r3C]; exact fits_mono hfit (by omega)⟩
  set c4 := gB c3
  obtain ⟨-, ⟨wsB, encB, lenB, memB, rCB, rSBB, regsB⟩, -⟩ := hB.facts hpc3 hpreB
  rw [r3SB, r3C] at memB
  have h03 := det_seq hD1 (det_seq (hA.mono' (Pre' := fun c => c = c1) (fun _ h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl)
    (det_seq hD2 (hB.mono' (Pre' := fun c => c = c3) (fun _ h => h ▸ hpreB) (fun _ _ _ h => h) le_rfl)
      fun _ _ h _ => by rw [h]) fun _ _ h _ => by rw [h]) fun _ _ h _ => by rw [h]
  refine ⟨_, h03.mono' (fun _ h => h) (fun c _ _ _ e => ?_) le_rfl⟩
  subst e
  refine ⟨wsA ++ wsB, ⟨wsA, wsB, rfl, encA, encB⟩, by simp only [List.length_append, lenA, lenB], fun a ha => ?_,
    by rw [rCB, r3C]; omega, by rw [rSBB, r3SB], fun i hi =>
      if hs : i = rSB then hs ▸ (rSBB.trans r3SB) else (regsB i hi).trans (r3o' i hi hs)⟩
  rw [memB a (by omega), writeWords_append, lenA]
  refine writeWords_congr _ _ _ fun _ => ?_
  rw [m3e, memA a (by omega)]
  exact writeWords_congr _ _ _ fun _ => by rw [m1e, Function.update_of_ne (by omega)]

/-- **Product serializer.** Saves the root on the scratch stack across the first component. -/
@[expose] def serProd [SigCodec S] {w : Nat} {t u : Ty S} (A : SerI w t) (B : SerI w u) :
    SerI w (.prod t u) where
  code o := prodP1 ++ (A.code (o + 3) ++ (prodP2 ++ B.code (o + 3 + A.len + 4)))
  len := 3 + (A.len + (4 + B.len))
  code_length o := by simp only [prodP1, prodP2, A.code_length, B.code_length, List.length_append, List.length_cons, List.length_nil]
  qfree o := (qfree_lit rfl).append ((A.qfree _).append ((qfree_lit rfl).append (B.qfree _)))
  stk := max (A.stk + 1) B.stk
  words v := A.words v.1 + B.words v.2
  time v := 3 + (A.time v.1 + (4 + B.time v.2))
  ok {ι spec _ _} M p o hb v hc := serProd_ok (spec := spec) M p A B o hb v hc

/-! ## 3. Tagged arms, options, and sums -/

@[expose] def armP (k j : Fin numRegs) : List (RAMInstr numRegs) :=
  [.store rC k, .bin .add rC rC rONE, .bin .add rR rR j, .load rR rR]

@[expose] def tagP (k : Fin numRegs) : List (RAMInstr numRegs) :=
  [.store rC k, .bin .add rC rC rONE]

private theorem armP_facts (k j : Fin numRegs) (hj : j ≠ rC) (c : RAMCfg numRegs)
    (hne : c.data.regs rR + c.data.regs j ≠ c.data.regs rC) :
    (execs (armP k j) c).data.mem = Function.update c.data.mem (c.data.regs rC) (c.data.regs k) ∧
    (execs (armP k j) c).data.regs rC = c.data.regs rC + c.data.regs rONE ∧
    (execs (armP k j) c).data.regs rR = c.data.mem (c.data.regs rR + c.data.regs j) ∧
    (∀ i, i ≠ rR → i ≠ rC → (execs (armP k j) c).data.regs i = c.data.regs i) :=
  ⟨by ev_ram [armP], by ev_ram [armP], by ev_ram [armP, hj, hne],
    fun i h1 h2 => execs_onlyWrites [rC, rR] (armP k j) c rfl i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)⟩

private theorem ser_armK [SigCodec S] {w : Nat} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros}
    {p : RAMProgram numRegs} {t t' : Ty S} (A : SerI w t) (a : t.denote) (v' : t'.denote)
    (k j : Fin numRegs) (hj : j ≠ rC) (kv jv stk' : Nat) (hstk : A.stk ≤ stk') (o hb : Nat)
    (c0 : RAMCfg numRegs) (hc : BlockAt p o (armP k j ++ A.code (o + 4)))
    (hpre : c0.data.regs rONE = 1 ∧ c0.data.regs rZ = 0 ∧ c0.data.regs rWR = w ∧
      c0.data.regs regHp ≤ c0.data.regs rSB ∧ c0.data.regs rSB + stk' ≤ c0.data.regs rC ∧
      Fits w (c0.data.regs rC + (1 + A.words a)))
    (hkv : c0.data.regs k = kv) (hjv : c0.data.regs j = jv) (hx : c0.data.regs rR + jv < c0.data.regs regHp)
    (hr : Repr w sEnc hb (c0.data.regs regHp) c0.data.mem t a (c0.data.mem (c0.data.regs rR + jv)))
    (henc : ∀ ws, t.LooseWordEnc w a ws → t'.LooseWordEnc w v' (kv :: ws)) :
    ∃ g, DetB (spec := spec) w M p o (4 + A.len) (fun c => c = c0) g
      (fun c c' => c = c0 → SerIPost w t' v' stk' (1 + A.words a) c c') (4 + A.time a) := by
  obtain ⟨hP, hAc⟩ := blockAt_app hc (rfl : (armP k j).length = 4)
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (o + 4) hb a hAc
  obtain ⟨h1, h0, hwr, hHS, hSC, hfit⟩ := hpre
  set c1 := execs (armP k j) c0
  obtain ⟨m1, r1C, r1R, r1o⟩ := armP_facts k j hj c0 (by omega); rw [h1] at r1C; rw [hjv] at r1R
  have hD := det_str_pt (spec := spec) (M := M) (armP k j) c0 hP (by
    ev_ram [armP, h1, hj]; rw [hjv]; exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩)
  have hpreA : SerIPre w hb t a A.stk (A.words a) c1 :=
    ⟨(r1o rONE fne fne).trans h1, (r1o rZ fne fne).trans h0, (r1o rWR fne fne).trans hwr,
      by rw [r1o regHp fne fne, r1o rSB fne fne]; exact hHS,
      by rw [r1o rSB fne fne, r1C]; omega,
      by rw [r1o regHp fne fne, r1R]; exact Repr_stable w sEnc (fun b _ _ => by rw [m1, Function.update_of_ne (by omega)]) t a _ hr,
      by rw [r1C]; exact fits_mono hfit (by omega)⟩
  have h01 := det_seq hD (hA.mono' (Pre' := fun c => c = c1) (fun _ h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl)
    fun _ _ h _ => by rw [h]
  refine ⟨_, h01.mono' (fun _ h => h) (fun c _ _ ⟨_, ws, hen, hl, hm, hC, hS, hr'⟩ e => ?_) le_rfl⟩
  subst e; rw [r1o rSB fne fne, r1C] at hm
  exact ⟨kv :: ws, henc ws hen, by simp only [List.length_cons, hl]; omega, fun b hb' => by rw [hm b (by omega), writeWords_cons, m1, hkv],
    by rw [hC, r1C]; omega, by rw [hS, r1o rSB fne fne],
    fun i hi => by rw [hr' i hi, r1o i (ne_of_not_serScratch hi rfl) (ne_of_not_serScratch hi rfl)]⟩

@[expose] def serOptWords [SigCodec S] {w : Nat} {t : Ty S} (A : SerI w t) : (Ty.opt t).denote → Nat
  | none => 1 | some a => 1 + A.words a

@[expose] def serOptTime [SigCodec S] {w : Nat} {t : Ty S} (A : SerI w t) : (Ty.opt t).denote → Nat
  | none => 4 | some a => 4 + A.time a + 2

theorem serOpt_ok [SigCodec S] {w : Nat} {t : Ty S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (A : SerI w t) (o hb : Nat) (v : (Ty.opt t).denote)
    (hc : BlockAt p o (iteC (.eq rR rZ) o (fun o' => armP rONE rZ ++ A.code (o' + 4)) (fun _ => tagP rZ))) :
    ∃ g, DetB (spec := spec) w M p o ((4 + A.len) + 2 + 2)
      (SerIPre w hb (.opt t) v A.stk (serOptWords A v)) g
      (SerIPost w (.opt t) v A.stk (serOptWords A v)) (serOptTime A v) := by
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hc
  have hEl : (armP rONE rZ ++ A.code (o + 1 + 4)).length = 4 + A.len := by
    simp only [armP, A.code_length, List.length_append, List.length_cons, List.length_nil]
  simp only [hEl] at hbr hj hT
  refine det_point _ _ fun c0 _ ⟨h1, h0, hwr, hHS, hSC, hr, hfit⟩ => ?_
  cases v with
  | none =>
    simp only [Interface.Repr] at hr
    have hT2 : DetB (spec := spec) w M p _ 2 (fun c => c = goto c0 (o + (4 + A.len) + 2))
        (execs (tagP rZ)) (fun c c' => c = goto c0 (o + (4 + A.len) + 2) →
          SerIPost w (.opt t) none A.stk 1 c c') 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) (tagP rZ) _ hT).mono'
        (fun _ h => by subst h; ev_ram [tagP, h1]; exact hfit)
        (fun c _ _ _ e => by
          subst e
          exact ⟨[0], rfl, rfl, fun _ _ => by ev_ram [tagP, writeWords_cons, writeWords_nil, h0],
            by ev_ram [tagP, h1], by ev_ram [tagP],
            fun i hi => execs_onlyWrites [rC] (tagP rZ) _ rfl i (by simp only [List.mem_singleton]; exact ne_of_not_serScratch hi rfl)⟩) le_rfl
    have hI := det_ite_true (.eq rR rZ) (Pre := fun c => c = c0) hbr hj hT2
      (fun _ _ e => by subst e; simp only [condHolds, hr, h0, decide_true]) (fun _ _ e => by rw [e])
    exact ⟨_, hI.mono' (fun _ h => h) (fun _ _ e hq _ => by subst e; exact hq rfl) le_rfl⟩
  | some a =>
    simp only [Interface.Repr] at hr; obtain ⟨hR0, _, hRH, hra⟩ := hr
    obtain ⟨_, hE2⟩ := ser_armK (spec := spec) (M := M) (p := p) (t' := .opt t) A a (some a) rONE rZ
      fne 1 0 A.stk le_rfl (o + 1) hb (goto c0 (o + 1)) hE ⟨h1, h0, hwr, hHS, hSC, hfit⟩ h1 h0
      (by simp only [goto_data]; omega) (by simpa only [goto_data, Nat.add_zero] using hra) fun ws h => ⟨ws, rfl, h⟩
    have hI := det_ite_false (.eq rR rZ) (Pre := fun c => c = c0) hbr hj hE2
      (fun _ _ e => by subst e; simp only [condHolds, h0, decide_eq_false_iff_not]; omega) (fun _ _ e => by rw [e])
    exact ⟨_, hI.mono' (fun _ h => h) (fun _ _ e hq _ => by subst e; exact hq rfl) le_rfl⟩

/-- **Option serializer**: tag word, then the child. -/
@[expose] def serOpt [SigCodec S] {w : Nat} {t : Ty S} (A : SerI w t) : SerI w (.opt t) where
  code o := iteC (.eq rR rZ) o (fun o' => armP rONE rZ ++ A.code (o' + 4)) (fun _ => tagP rZ)
  len := (4 + A.len) + 2 + 2
  code_length o := by simp only [iteC, armP, tagP, A.code_length, List.length_append, List.length_cons, List.length_nil]
  qfree o := qfree_iteC _ _ _ _ (fun _ => (qfree_lit rfl).append (A.qfree _)) (fun _ => qfree_lit rfl)
  stk := A.stk
  words := serOptWords A
  time := serOptTime A
  ok {ι spec _ _} M p o hb v hc := serOpt_ok (spec := spec) M p A o hb v hc

@[expose] def serSumWords [SigCodec S] {w : Nat} {t u : Ty S} (A : SerI w t) (B : SerI w u) :
    (Ty.sum t u).denote → Nat
  | .inl a => 1 + A.words a | .inr b => 1 + B.words b

@[expose] def serSumTime [SigCodec S] {w : Nat} {t u : Ty S} (A : SerI w t) (B : SerI w u) :
    (Ty.sum t u).denote → Nat
  | .inl a => 1 + (4 + A.time a + 2) | .inr b => 1 + (4 + B.time b + 2)

theorem serSum_ok [SigCodec S] {w : Nat} {t u : Ty S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros)
    (p : RAMProgram numRegs) (A : SerI w t) (B : SerI w u) (o hb : Nat) (v : (Ty.sum t u).denote)
    (hc : BlockAt p o ([.load rT rR] ++ iteC (.eq rT rZ) (o + 1)
      (fun o' => armP rONE rONE ++ B.code (o' + 4)) (fun o' => armP rZ rONE ++ A.code (o' + 4)))) :
    ∃ g, DetB (spec := spec) w M p o (1 + ((4 + B.len) + 2 + (4 + A.len)))
      (SerIPre w hb (.sum t u) v (max A.stk B.stk) (serSumWords A B v)) g
      (SerIPost w (.sum t u) v (max A.stk B.stk) (serSumWords A B v)) (serSumTime A B v) := by
  obtain ⟨hL, hI⟩ := blockAt_app hc (rfl : ([RAMInstr.load rT rR] : List (RAMInstr numRegs)).length = 1)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  rw [show (armP rONE rONE ++ B.code _).length = 4 + B.len by simp only [armP, B.code_length, List.length_append, List.length_cons, List.length_nil]] at hbr hj hT
  rw [show (armP rZ rONE ++ A.code _).length = 4 + A.len by simp only [armP, A.code_length, List.length_append, List.length_cons, List.length_nil]] at hj
  refine det_point _ _ fun c0 _ ⟨h1, h0, hwr, hHS, hSC, hr, hfit⟩ => ?_
  set c1 := execs [.load rT rR] c0
  have hD := det_str_pt (spec := spec) (w := w) (M := M) [.load rT rR] c0 hL ⟨trivial, trivial⟩
  have m1 : c1.data.mem = c0.data.mem := rfl
  have r1T : c1.data.regs rT = c0.data.mem (c0.data.regs rR) := by ev_ram [c1]
  have r1o : ∀ i, i ≠ rT → c1.data.regs i = c0.data.regs i := fun i hi => by
    simp only [c1, execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hi]
  have hframe : ∀ {n x c'}, SerIPost w (.sum t u) v (max A.stk B.stk) n (goto c1 x) c' →
      SerIPost w (.sum t u) v (max A.stk B.stk) n c0 c' := fun ⟨ws, h1', h2', h3', h4', h5', h6'⟩ => by
    simp only [goto_data] at h3' h4' h5' h6'
    exact ⟨ws, h1', h2', fun a ha => by rw [h3' a (by rw [r1o rSB fne]; exact ha), m1, r1o rC fne],
      by rw [h4', r1o rC fne], by rw [h5', r1o rSB fne], fun i hi => by rw [h6' i hi, r1o i (ne_of_not_serScratch hi rfl)]⟩
  have hpre1 : c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧ c1.data.regs rWR = w ∧
      c1.data.regs regHp ≤ c1.data.regs rSB ∧ c1.data.regs rSB + max A.stk B.stk ≤ c1.data.regs rC :=
    ⟨(r1o rONE fne).trans h1, (r1o rZ fne).trans h0, (r1o rWR fne).trans hwr,
      by rw [r1o regHp fne, r1o rSB fne]; exact hHS, by rw [r1o rSB fne, r1o rC fne]; exact hSC⟩
  cases v with
  | inl a =>
    simp only [Interface.Repr] at hr; obtain ⟨-, -, hRH, hR1, hra⟩ := hr
    obtain ⟨_, hT2⟩ := ser_armK (spec := spec) (M := M) (p := p) (t' := .sum t u) A a (.inl a)
      rZ rONE fne 0 1 (max A.stk B.stk) (Nat.le_max_left _ _) _ hb
      (goto c1 (o + 1 + (4 + B.len) + 2)) hT ⟨hpre1.1, hpre1.2.1, hpre1.2.2.1, hpre1.2.2.2.1, hpre1.2.2.2.2,
        by simp only [goto_data]; rw [r1o rC fne]; exact hfit⟩ hpre1.2.1 hpre1.1
      (by simp only [goto_data]; rw [r1o rR fne, r1o regHp fne]; omega)
      (by simp only [goto_data]; rw [r1o regHp fne, m1, r1o rR fne]; exact hra) fun ws h => ⟨ws, rfl, h⟩
    have hI2 := det_ite_true (.eq rT rZ) (Pre := fun c => c = c1) hbr hj hT2
      (fun _ _ e => by subst e; simp only [condHolds, r1T, hR1, hpre1.2.1, decide_true]) (fun _ _ e => by rw [e]; rfl)
    exact ⟨_, (det_seq hD hI2 fun _ _ h _ => by rw [h]).mono' (fun _ h => h)
      (fun _ _ e hq _ => by subst e; exact hframe (hq.2 rfl)) le_rfl⟩
  | inr b =>
    simp only [Interface.Repr] at hr; obtain ⟨-, -, hRH, hR1, hrb⟩ := hr
    obtain ⟨_, hE2⟩ := ser_armK (spec := spec) (M := M) (p := p) (t' := .sum t u) B b (.inr b)
      rONE rONE fne 1 1 (max A.stk B.stk) (Nat.le_max_right _ _) _ hb
      (goto c1 (o + 1 + 1)) hE ⟨hpre1.1, hpre1.2.1, hpre1.2.2.1, hpre1.2.2.2.1, hpre1.2.2.2.2,
        by simp only [goto_data]; rw [r1o rC fne]; exact hfit⟩ hpre1.1 hpre1.1
      (by simp only [goto_data]; rw [r1o rR fne, r1o regHp fne]; omega)
      (by simp only [goto_data]; rw [r1o regHp fne, m1, r1o rR fne]; exact hrb) fun ws h => ⟨ws, rfl, h⟩
    have hI2 := det_ite_false (.eq rT rZ) (Pre := fun c => c = c1) hbr hj hE2
      (fun _ _ e => by subst e; simp only [condHolds, r1T, hR1, hpre1.2.1, Nat.one_ne_zero, decide_false]) (fun _ _ e => by rw [e]; rfl)
    exact ⟨_, (det_seq hD hI2 fun _ _ h _ => by rw [h]).mono' (fun _ h => h)
      (fun _ _ e hq _ => by subst e; exact hframe (hq.2 rfl)) le_rfl⟩

/-- **Sum serializer**: tag word, then the payload. -/
@[expose] def serSum [SigCodec S] {w : Nat} {t u : Ty S} (A : SerI w t) (B : SerI w u) :
    SerI w (.sum t u) where
  code o := [.load rT rR] ++ iteC (.eq rT rZ) (o + 1)
    (fun o' => armP rONE rONE ++ B.code (o' + 4)) (fun o' => armP rZ rONE ++ A.code (o' + 4))
  len := 1 + ((4 + B.len) + 2 + (4 + A.len))
  code_length o := by simp only [iteC, armP, A.code_length, B.code_length, List.length_append, List.length_cons, List.length_nil]; omega
  qfree o := (qfree_lit rfl).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_lit rfl).append (B.qfree _)) (fun _ => (qfree_lit rfl).append (A.qfree _)))
  stk := max A.stk B.stk
  words := serSumWords A B
  time := serSumTime A B
  ok {ι spec _ _} M p o hb v hc := serSum_ok (spec := spec) M p A B o hb v hc

end Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
