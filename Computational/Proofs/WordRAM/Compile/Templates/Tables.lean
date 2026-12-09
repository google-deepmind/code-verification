/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Loop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Scalar  -- proof-setup: allow-public-import

/-! # Templates.Tables: sparse-trie table templates (`tconst`, `tget`, `tset`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Tables

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open RamLib.Spec (BlockSpec BlockAt)
open Interface (numRegs regHp regFp Slots Repr trieFind triePathBelow tblWord)
open Spec (FramePre ExprOK)
open Prims (exec execs SafeAll Safe AgreeOn Repr_transfer)
open Compose (FinPost)
open Templates.Common (OptTB ITchB IsTchB ExprOKB binaryBlockB ternaryBlockB)
open Templates.Scalar (pre_fits)
open Templates.Loop (loopCode loopCode_length loopFn slf_pipe)

local notation "Cfg" => RAMCfg numRegs
local notation "Data" => RAMData numRegs
local notation "Prog" => RAMProgram numRegs
local notation "Instr" => RAMInstr numRegs
local notation "Upd" => Function.update
local notation "FP" => FramePre
local notation "RP" => Interface.Repr
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local notation "r2" => (⟨2, by decide⟩ : Fin numRegs)
local notation "r3" => (⟨3, by decide⟩ : Fin numRegs)
local notation "r4" => (⟨4, by decide⟩ : Fin numRegs)
local notation "r5" => (⟨5, by decide⟩ : Fin numRegs)
local notation "r6" => (⟨6, by decide⟩ : Fin numRegs)
local notation "r7" => (⟨7, by decide⟩ : Fin numRegs)
local notation "r8" => (⟨8, by decide⟩ : Fin numRegs)
local notation "r9" => (⟨9, by decide⟩ : Fin numRegs)
local notation "r10" => (⟨10, by decide⟩ : Fin numRegs)
local notation "r11" => (⟨11, by decide⟩ : Fin numRegs)
local notation "r12" => (⟨12, by decide⟩ : Fin numRegs)
local notation "r13" => (⟨13, by decide⟩ : Fin numRegs)
local notation "r14" => (⟨14, by decide⟩ : Fin numRegs)
local notation "r15" => (⟨15, by decide⟩ : Fin numRegs)

local macro "ram_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    regFp, regHp, Fits, Nat.add_assoc, $ls,*])
local macro "ram_tch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp [IsTchB, ITchB, exec, RAMData.set, Function.update, RAMBinOp.eval,
      regFp, regHp, Nat.add_assoc, $ls,*]
    try repeat' apply And.intro
    all_goals first | exact trivial | omega))
local macro "upd_ne" : tactic => `(tactic| repeat rw [Function.update_of_ne (by omega)])

private theorem div_mul_eq (P a b : Nat) :
    a * (P / P) + (1 - P / P) * b = if P = 0 then b else a := by
  rcases Nat.eq_zero_or_pos P with rfl | h; · simp
  · simp [Nat.pos_iff_ne_zero.mp h, Nat.div_self h]

private theorem trieFind_zero (mem : Nat → Nat) : ∀ d i, trieFind mem d 0 i = none
  | 0, _ | _ + 1, _ => by simp [trieFind]
private theorem triePathBelow_zero (mem : Nat → Nat) (hb hp : Nat) : ∀ d i, triePathBelow mem hb hp d 0 i
  | 0, _ | _ + 1, _ => by simp [triePathBelow]
private theorem shiftAnd_one (i k : Nat) : (i >>> k) &&& 1 = if i.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ k) with h | h <;> simp [h]

theorem trieFind_step (mem : Nat → Nat) (k p i : Nat) :
    trieFind mem (k + 1) p i = trieFind mem k (mem (p + ((i >>> k) &&& 1)) * (p / p)) i := by
  rcases Nat.eq_zero_or_pos p with rfl | hp; · simp [trieFind_zero]
  · rw [Nat.div_self hp, Nat.mul_one, shiftAnd_one]; simp [trieFind, Nat.pos_iff_ne_zero.mp hp]

theorem triePathBelow_step (mem : Nat → Nat) (hb hp k p i : Nat) (h : triePathBelow mem hb hp (k + 1) p i) :
    triePathBelow mem hb hp k (mem (p + ((i >>> k) &&& 1)) * (p / p)) i := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0; · simpa using triePathBelow_zero mem hb hp k i
  · rw [Nat.div_self hp0, Nat.mul_one, shiftAnd_one]; exact (h (Nat.pos_iff_ne_zero.mp hp0)).2.2

theorem triePathBelow_le {mem : Nat → Nat} {hb hp d p i : Nat} (h : triePathBelow mem hb hp d p i) : p ≤ hp := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0; · omega
  · cases d with | zero => have := h (by omega); omega | succ d => obtain ⟨-, h2, -⟩ := h (by omega); omega

theorem tblWord_fin {w : Nat} {mem : Nat → Nat} {x i p : Nat} (h : trieFind mem 0 p i = trieFind mem w (mem (x + 1)) i) :
    tblWord w mem x i = mem (x * (1 - p / p) + p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0 <;> simp [tblWord, ← h, trieFind]; simp [Nat.pos_iff_ne_zero.mp hp0, Nat.div_self hp0]

private theorem trieFind_some_mem {mem : Nat → Nat} {hb hp j b : Nat} :
    ∀ d p, trieFind mem d p j = some b → triePathBelow mem hb hp d p j → hb ≤ b ∧ b + 1 ≤ hp
  | 0, p, h, ht => by by_cases hp0 : p = 0 <;> simp [trieFind, hp0] at h; subst h; exact ht hp0
  | d + 1, p, h, ht => by by_cases hp0 : p = 0 <;> simp [trieFind, hp0] at h; exact trieFind_some_mem d _ h (ht hp0).2.2

private theorem trie_stable {mem mem' : Nat → Nat} {hb hp H j : Nat}
    (hag : ∀ a, hb ≤ a → a < hp → mem' a = mem a) (hH : hp ≤ H) :
    ∀ d p, triePathBelow mem hb hp d p j → trieFind mem' d p j = trieFind mem d p j ∧ triePathBelow mem' hb H d p j
  | 0, p, ht => ⟨by simp [trieFind], fun hp0 => by have := ht hp0; omega⟩
  | d + 1, p, ht => by
      by_cases hp0 : p = 0; · subst hp0; exact ⟨by simp [trieFind_zero], triePathBelow_zero _ _ _ _ _⟩
      · obtain ⟨h1, h2, h3⟩ := ht hp0; have hm := hag (p + if j.testBit d then 1 else 0) (by omega) (by split <;> omega)
        obtain ⟨ih1, ih2⟩ := trie_stable hag hH d _ h3
        exact ⟨by simp only [trieFind, hp0, ite_false, hm]; exact ih1, fun _ => ⟨h1, by omega, by rw [hm]; exact ih2⟩⟩

@[expose] def tconstTail (dst : Nat) : List Instr :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r3 1, .bin .add r4 r2 r3, .load r4 r4, .copy r5 regHp,
   .const r6 2, .bin .add regHp regHp r6, .store r5 r4, .bin .add r6 r5 r3, .const r7 0, .store r6 r7, .store r2 r5]
theorem tconstTail_length (dst : Nat) : (tconstTail dst).length = 13 := rfl

@[expose] def tgetSetup (w dst : Nat) : List Instr :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .bin .add r7 r2 r6, .load r5 r7,
   .bin .add r7 r7 r6, .load r11 r7, .bin .add r7 r5 r6, .load r3 r7, .const r4 w, .const r9 0]
@[expose] def tgetBody : List Instr :=
  [.bin .sub r4 r4 r6, .bin .shiftRight r7 r11 r4, .bin .and r7 r7 r6, .bin .add r8 r3 r7, .bin .div r10 r3 r3, .load r8 r8, .bin .mul r3 r8 r10]
@[expose] def tgetFin : List Instr :=
  [.bin .div r10 r3 r3, .bin .sub r10 r6 r10, .bin .mul r10 r5 r10, .bin .add r10 r10 r3, .load r10 r10, .store r2 r10]
@[expose] def tgetTail (w dst o : Nat) : List Instr := tgetSetup w dst ++ loopCode r4 r9 (o + 11) tgetBody ++ tgetFin
theorem tgetTail_length (w dst o : Nat) : (tgetTail w dst o).length = 26 := by simp [tgetTail, tgetSetup, loopCode_length, tgetBody, tgetFin]

private theorem tgetSetup_exec (w dst : Nat) (c : Cfg) :
    let sc := execs (tgetSetup w dst) c
    mm sc = mm c ∧ rfp sc = rfp c ∧ rhp sc = rhp c ∧ rg sc r2 = rfp c + dst ∧ rg sc r5 = mm c (rfp c + dst + 1) ∧
    rg sc r6 = 1 ∧ rg sc r9 = 0 ∧ rg sc r11 = mm c (rfp c + dst + 2) ∧ rg sc r4 = w ∧ rg sc r3 = mm c (mm c (rfp c + dst + 1) + 1) := by
  ram_ev [tgetSetup]

private def TgetInv (w hb fp hp : Nat) (mem : Nat → Nat) (dst x i k : Nat) (d : Data) : Prop :=
  d.regs regFp = fp ∧ d.regs regHp = hp ∧ d.mem = mem ∧ d.regs r2 = fp + dst ∧ d.regs r5 = x ∧ d.regs r6 = 1 ∧
  d.regs r9 = 0 ∧ d.regs r11 = i ∧ d.regs r4 = k ∧ k ≤ w ∧ hp + 1 < 2 ^ w ∧ x + 2 ≤ hp ∧ i < 2 ^ w ∧
  trieFind mem k (d.regs r3) i = trieFind mem w (mem (x + 1)) i ∧ triePathBelow mem hb hp k (d.regs r3) i

private theorem tget_step {w hb fp hp mem dst x i k} (c : Cfg) (h : TgetInv w hb fp hp mem dst x i (k + 1) c.data) :
    SafeAll w tgetBody c ∧ TgetInv w hb fp hp mem dst x i k (execs tgetBody c).data := by
  obtain ⟨hfp, hhp, hm, h2, h5, h6, h9, h11, h4, hkw, hhp1, hx, hi, hf, ht⟩ := h
  have hk : k < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w)).le
  have ht' := triePathBelow_step mem hb hp k _ i ht; have hle := triePathBelow_le ht'
  have hle0 := triePathBelow_le ht; rw [← hm] at hle
  set p0 := rg c r3 with hp0_eq; have h3' := hp0_eq.symm
  have := Nat.mod_lt (i >>> k) (by decide : 2 > 0); have := Nat.div_le_self p0 p0
  have hnf : mm c (p0 + (i >>> k) % 2) * (p0 / p0) < 2 ^ w := by rw [← Nat.and_one_is_mod]; omega
  set bc := execs tgetBody c
  have e10 : rg bc r3 = mm c (p0 + ((i >>> k) &&& 1)) * (p0 / p0) := by ram_ev [bc, tgetBody, h3', h4, h6, h11]
  refine ⟨by ram_ev [tgetBody, h3', h4, h6, h11]; exact ⟨hk, lt_of_le_of_lt (Nat.shiftRight_le _ _) hi, by omega, by omega, by omega, hnf⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, hhp1, hx, hi,
    by rw [e10, ← hf, trieFind_step, hm], by rw [e10, hm]; exact ht'⟩
  all_goals ram_ev [bc, tgetBody, h3', h4, h6, h11]; try assumption

@[expose] def tsetSetup (w dst : Nat) : List Instr :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .bin .add r7 r2 r6, .load r5 r7, .bin .add r7 r7 r6,
   .load r11 r7, .copy r13 regHp, .load r8 r5, .bin .add r7 r5 r6, .load r3 r7, .store r13 r8, .const r12 2,
   .bin .add r12 r13 r12, .bin .add r7 r12 r6, .bin .add r8 r13 r6, .store r8 r7, .const r9 0, .store r12 r9,
   .const r7 3, .bin .add regHp regHp r7, .const r4 w, .const r15 2]
@[expose] def tsetBody : List Instr :=
  [.bin .sub r4 r4 r6, .bin .shiftRight r7 r11 r4, .bin .and r7 r7 r6, .bin .div r10 r3 r3, .bin .add r8 r3 r7,
   .load r8 r8, .bin .mul r8 r8 r10, .bin .sub r14 r6 r7, .bin .add r5 r3 r14, .bin .mul r5 r5 r10,
   .bin .sub r10 r6 r10, .bin .mul r10 r10 r12, .bin .add r5 r5 r10, .load r5 r5, .bin .add r10 regHp r14,
   .store r10 r5, .bin .add r10 regHp r15, .bin .add r14 regHp r7, .store r14 r10, .bin .add regHp regHp r15, .copy r3 r8]
@[expose] def tsetFin : List Instr :=
  [.const r7 3, .bin .add r7 r2 r7, .load r7 r7, .store regHp r7, .bin .add regHp regHp r6, .store r2 r13]
@[expose] def tsetTail (w dst o : Nat) : List Instr := tsetSetup w dst ++ loopCode r4 r9 (o + 23) tsetBody ++ tsetFin
theorem tsetTail_length (w dst o : Nat) : (tsetTail w dst o).length = 52 := by simp [tsetTail, tsetSetup, loopCode_length, tsetBody, tsetFin]

private theorem tsetSetup_exec (w dst : Nat) (c : Cfg) :
    let sc := execs (tsetSetup w dst) c
    rfp sc = rfp c ∧ rhp sc = rhp c + 3 ∧ rg sc r2 = rfp c + dst ∧ rg sc r6 = 1 ∧ rg sc r9 = 0 ∧
    rg sc r11 = mm c (rfp c + (dst + 2)) ∧ rg sc r12 = rhp c + 2 ∧ rg sc r13 = rhp c ∧ rg sc r15 = 2 ∧
    rg sc r4 = w ∧ rg sc r3 = mm c (mm c (rfp c + (dst + 1)) + 1) ∧
    mm sc = Upd (Upd (Upd (mm c) (rhp c) (mm c (mm c (rfp c + (dst + 1))))) (rhp c + 1) (rhp c + 3)) (rhp c + 2) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ram_ev [tsetSetup]

private def TsetHyp (w : Nat) (mem : Nat → Nat) (hb H i k q L : Nat) (T : Nat → Option Nat) : Prop :=
  ∀ j, j < 2 ^ w → j >>> k = i >>> k → trieFind mem k q j = (if j = i then some L else T j) ∧ triePathBelow mem hb H k q j
private def NewPath (w : Nat) (mc : Nat → Nat) (hb X i k q L root : Nat) (mem0 : Nat → Nat) : Prop :=
  ∀ (mem' : Nat → Nat) (H : Nat), (∀ a, hb ≤ a → a < q → mem' a = mc a) → q ≤ H →
    TsetHyp w mem' hb H i k q L (fun j => trieFind mem0 w root j) → TsetHyp w mem' hb H i w (X + 3) L (fun j => trieFind mem0 w root j)
private def OldPath (w : Nat) (mem0 : Nat → Nat) (hb X i k P root : Nat) : Prop :=
  ∀ j, j < 2 ^ w → j >>> k = i >>> k → trieFind mem0 k P j = trieFind mem0 w root j ∧ triePathBelow mem0 hb X k P j

private theorem old_node {w mem0 hb X i k P root} (hi : i < 2 ^ w) (hold : OldPath w mem0 hb X i (k + 1) P root) (hP : P ≠ 0) :
    hb ≤ P ∧ P + 2 ≤ X := let ⟨h1, h2, _⟩ := (hold i hi rfl).2 hP; ⟨h1, h2⟩

private theorem new_step {w mc mem0 hb X i k q L root P Z} (hb0 : 0 < hb) (hX : hb ≤ X) (hXq : X ≤ q)
    (hnew : NewPath w mc hb X i (k + 1) q L root mem0) (hold : OldPath w mem0 hb X i (k + 1) P root)
    (hmc : ∀ a, hb ≤ a → a < X → mc a = mem0 a) (hZ : mc Z = 0) :
    let b := (i >>> k) &&& 1
    NewPath w (Upd (Upd mc (q + (1 - b)) (mc ((P + (1 - b)) * (P / P) + (1 - P / P) * Z))) (q + b) (q + 2))
      hb X i k (q + 2) L root mem0 := by
  intro b mem' H hag hqH hyp; have : b ≤ 1 := Nat.and_le_right
  have hne01 : q + (1 - b) ≠ q + b := by omega
  refine hnew mem' H (fun a h1 h2 => by rw [hag a h1 (by omega)]; upd_ne) (by omega) fun j hj hjk => ?_
  have : (j >>> k) &&& 1 ≤ 1 := Nat.and_le_right; have hq0 : q ≠ 0 := by omega
  rw [trieFind_step, Nat.div_self (Nat.pos_of_ne_zero hq0), Nat.mul_one]
  have hv := hag (q + ((j >>> k) &&& 1)) (by omega) (by omega)
  have mkPB : ∀ h : triePathBelow mem' hb H k (mem' (q + ((j >>> k) &&& 1))) j, triePathBelow mem' hb H (k + 1) q j :=
    fun h _ => ⟨by omega, by omega, by rwa [← shiftAnd_one]⟩
  by_cases hbt : (j >>> k) &&& 1 = b
  · have hjk' : j >>> k = i >>> k := by
      rw [Nat.shiftRight_succ, Nat.shiftRight_succ] at hjk; simp only [b, Nat.and_one_is_mod] at hbt; omega
    rw [hbt, Function.update_self] at hv; obtain ⟨e1, e2⟩ := hyp j hj hjk'
    exact ⟨by rw [hbt, hv]; exact e1, mkPB (by rw [hbt, hv]; exact e2)⟩
  · have hji : j ≠ i := fun h => hbt (by rw [h]); have hb' : (j >>> k) &&& 1 = 1 - b := by omega
    rw [hb', Function.update_of_ne hne01, Function.update_self] at hv; obtain ⟨hf, ht⟩ := hold j hj hjk
    have hag0 : ∀ a, hb ≤ a → a < X → mem' a = mem0 a := fun a h1 h2 => by rw [hag a h1 (by omega)]; upd_ne; exact hmc a h1 h2
    have hsib : trieFind mem' k (mc ((P + (1 - b)) * (P / P) + (1 - P / P) * Z)) j = trieFind mem0 w root j ∧
        triePathBelow mem' hb H k (mc ((P + (1 - b)) * (P / P) + (1 - P / P) * Z)) j := by
      rw [div_mul_eq]; split_ifs with hPz
      · subst hPz; rw [hZ]; rw [trieFind_zero] at hf; exact ⟨by rw [trieFind_zero, ← hf], triePathBelow_zero _ _ _ _ _⟩
      · obtain ⟨hp1, hp2, -⟩ := ht hPz; have ht' := triePathBelow_step _ _ _ _ _ _ ht; rw [trieFind_step] at hf
        rw [hb', Nat.div_self (Nat.pos_of_ne_zero hPz), Nat.mul_one] at ht' hf; rw [hmc _ (by omega) (by omega)]
        obtain ⟨e1, e2⟩ := trie_stable hag0 (by omega : X ≤ H) k _ ht'; exact ⟨by rw [e1, hf], e2⟩
    rw [hb', hv]; simp only [hji, ite_false]; exact ⟨hsib.1, mkPB (by rw [hb', hv]; exact hsib.2)⟩

private def TsetInv (w hb fp dst X i : Nat) (mem0 : Nat → Nat) (root k : Nat) (d : Data) : Prop :=
  d.regs regFp = fp ∧ d.regs regHp = X + 3 + 2 * (w - k) ∧ d.regs r2 = fp + dst ∧ d.regs r6 = 1 ∧ d.regs r9 = 0 ∧
  d.regs r11 = i ∧ d.regs r12 = X + 2 ∧ d.regs r13 = X ∧ d.regs r15 = 2 ∧ d.regs r4 = k ∧ k ≤ w ∧ i < 2 ^ w ∧
  0 < hb ∧ hb ≤ X ∧ X + 2 * w + 4 < 2 ^ w ∧ (∀ a, a < X + 3 → d.mem a = mem0 a) ∧ mem0 (X + 2) = 0 ∧
  OldPath w mem0 hb X i k (d.regs r3) root ∧ NewPath w d.mem hb X i k (X + 3 + 2 * (w - k)) (X + 3 + 2 * w) root mem0

private theorem tset_step {w hb fp dst X i mem0 root k} (c : Cfg) (h : TsetInv w hb fp dst X i mem0 root (k + 1) c.data) :
    SafeAll w tsetBody c ∧ TsetInv w hb fp dst X i mem0 root k (execs tsetBody c).data := by
  obtain ⟨hfp, hhp, h2, h6, h9, h11, h12, h13, h15, h4, hkw, hi, hb0, hbX, hfit, hmem, hz, hold, hnew⟩ := h
  have := triePathBelow_le (hold i hi rfl).2
  set b := (i >>> k) &&& 1
  have hold' : OldPath w mem0 hb X i k (mem0 (rg c r3 + b) * (rg c r3 / rg c r3)) root := fun j hj hjk => by
    obtain ⟨hf, ht⟩ := hold j hj (by rw [Nat.shiftRight_succ, Nat.shiftRight_succ, hjk])
    rw [← show (j >>> k) &&& 1 = b by rw [hjk]]; exact ⟨by rw [← trieFind_step, hf], triePathBelow_step _ _ _ _ _ _ ht⟩
  have := triePathBelow_le (hold' i hi rfl).2; have : b ≤ 1 := Nat.and_le_right
  have hm' : mm c (rg c r3 + b) * (rg c r3 / rg c r3) = mem0 (rg c r3 + b) * (rg c r3 / rg c r3) := by
    rcases Nat.eq_zero_or_pos (rg c r3) with h0 | h0; · rw [h0]; simp
    · obtain ⟨-, hP2⟩ := old_node hi hold (by omega); rw [hmem _ (by omega)]
  have hk : k < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w)).le
  have hq : X + 3 + 2 * (w - (k + 1)) + 2 = X + 3 + 2 * (w - k) := by omega
  set P := rg c r3 with hP_eq; set q := X + 3 + 2 * (w - (k + 1)); set bc := execs tsetBody c
  have h3' := hP_eq.symm; simp only [regHp] at hhp
  have hsafe : SafeAll w tsetBody c := by
    have : i / 2 ^ k < 2 ^ w := by rw [← Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.shiftRight_le i k) hi
    have := Nat.mod_lt (i / 2 ^ k) (by decide : 2 > 0); have : i >>> k % 2 = i / 2 ^ k % 2 := by rw [Nat.shiftRight_eq_div_pow]
    have hnf : mm c (P + (i >>> k) % 2) * (P / P) < 2 ^ w := by rw [← Nat.and_one_is_mod]; change mm c (P + b) * (P / P) < _; rw [hm']; omega
    rcases Nat.eq_zero_or_pos P with hPz | hP0
    · ram_ev [tsetBody, h3', h4, h6, hPz, h11, h12, h15, hhp]; omega
    · ram_ev [tsetBody, h3', h4, h6, h11, h12, h15, hhp, Nat.div_self hP0]; simp [Nat.div_self hP0] at hnf; omega
  have e1 : mm bc = Upd (Upd (mm c) (q + (1 - b)) (mm c ((P + (1 - b)) * (P / P) + (1 - P / P) * (X + 2)))) (q + b) (q + 2) := by
    ram_ev [bc, tsetBody, b, h3', h4, h6, h11, h12, h15, hhp]
  have e3' : rg bc r3 = mm c (P + b) * (P / P) := by ram_ev [bc, tsetBody, b, h3', h4, h6, h11, h12, h15, hhp]
  refine ⟨hsafe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, hi, hb0, hbX, hfit,
    fun a ha => by rw [e1]; upd_ne; exact hmem a ha, hz, by rw [e3', hm']; exact hold',
    by rw [e1, ← hq]; exact new_step hb0 hbX (by omega) hnew hold (fun a _ _ => hmem a (by omega)) (by rw [hmem _ (by omega), hz])⟩
  all_goals ram_ev [bc, tsetBody, h3', h4, h6, h11, h12, h15, hhp]; try first | assumption | omega

section Spec

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros} {enc : Enc S} {p : Prog}
  {Γ : List (Ty S)} {t : Ty S} {offs : Slots} {dst room : Nat}

theorem tconst_okB {tr : Bool} {o la : Nat} {a : Expr O Γ t} {ta : Env Γ → Nat} (hroom : 2 ≤ room)
    (ha : ExprOKB tr w M enc p o la a offs (dst + 1) (room - 1) ta) (hp : BlockAt p (o + la) (tconstTail dst)) :
    ExprOKB tr w M enc p o (la + 13) (.tconst a) offs dst room (fun ρ => ta ρ + 13) := by
  refine tconstTail_length dst ▸ ExprOKB.unary (.tconst a) a offs dst room o la ta (tconstTail dst) hroom ha hp (fun _ h => h) fun _ hb c hpre _ hra => ?_
  obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre; rw [tconstTail_length] at hh; have hk1 := hk 1 (by omega); have hh2 := hh 2 (by omega)
  have hw0 : w ≠ 0 := by rintro rfl; simp [Fits] at hh2
  set sc := execs (tconstTail dst) c
  have e2 : rhp sc = rhp c + 2 := by ram_ev [sc, tconstTail]
  have e3 : mm sc = Upd (Upd (Upd (mm c) (rhp c) (mm c (rfp c + (dst + 1)))) (rhp c + 1) 0) (rfp c + dst) (rhp c) := by ram_ev [sc, tconstTail]
  have hag : AgreeOn hb (rhp c) (mm c) (mm sc) := fun _ _ _ => by rw [e3]; upd_ne
  refine ⟨by simp only [Fits, regFp, regHp] at hk1 hh2; ram_ev [tconstTail]; omega,
    ⟨by ram_ev [sc, tconstTail], by omega, by rw [tconstTail_length]; omega,
     fun _ _ hne => by rw [e3, Function.update_of_ne hne]; upd_ne, ?_⟩,
    fun _ => by simp only [regFp, regHp] at hw hbh; ram_tch [tconstTail, tconstTail_length]⟩
  change RP w enc hb _ (mm sc) _ _ (mm sc _); rw [e2, show mm sc (rfp c + dst) = rhp c by rw [e3, Function.update_self]]
  have hroot : mm sc (rhp c + 1) = 0 := by rw [e3]; upd_ne; exact Function.update_self ..
  have hdef : mm sc (rhp c) = mm c (rfp c + (dst + 1)) := by rw [e3]; upd_ne; exact Function.update_self ..
  refine ⟨by omega, hbh, by omega, fun i _ => ⟨by rw [hroot]; exact triePathBelow_zero _ _ _ _ _, ?_⟩⟩
  rw [show tblWord w (mm sc) (rhp c) i = mm sc (rhp c) by simp [tblWord, hroot, trieFind_zero], hdef]
  exact Repr_transfer w enc hag (by omega) t _ _ hra

theorem tconst_ok {o la : Nat} {a : Expr O Γ t} {ta} (hroom : 2 ≤ room)
    (ha : ExprOK w M enc p o la a offs (dst + 1) (room - 1) ta) (hp : BlockAt p (o + la) (tconstTail dst)) :
    ExprOK w M enc p o (la + 13) (.tconst a) offs dst room (fun ρ => ta ρ + 13) :=
  (tconst_okB (tr := false) hroom (.ofOK ha) hp).toOK

private def TgetPre (ρ : Env Γ) (hb : Nat) (m : (Ty.tbl t).denote) (n : Nat) (X : Prop) (c : Cfg) : Prop :=
  FP w enc ρ offs hb dst room (9 * w + 18) c ∧ X ∧
    RP w enc hb (rhp c) (mm c) (.tbl t) m (mm c (rfp c + (dst + 1))) ∧ RP w enc hb (rhp c) (mm c) .nat n (mm c (rfp c + (dst + 2)))

private def tgetG (w dst o : Nat) (c : Cfg) : Cfg :=
  execs tgetFin (loopFn (o + 11) (o + 11 + 7 + 2) tgetBody w (execs (tgetSetup w dst) c))

private theorem tgetTail_specB {tr : Bool} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ρ : Env Γ) (hb o : Nat) (m : (Ty.tbl t).denote) (n : Nat) (X : Prop) (hroom : 3 ≤ room) (hp : BlockAt p o (tgetTail w dst o)) :
    BlockSpec (spec := spec) w M p o 26 (TgetPre (w := w) (enc := enc) (offs := offs) (dst := dst) (room := room) ρ hb m n X)
      (fun c c' => c' = tgetG w dst o c ∧ c'.queries = c.queries ∧
        FinPost w enc t hb dst (9 * w + 18) (m n) c c' ∧ OptTB tr (rhp c + (9 * w + 18)) c c')
      (9 * w + 18) (fun c => pure (some (tgetG w dst o c))) := by
  refine (slf_pipe (tr := tr) (spec := spec) (w := w) (M := M) (p := p) (o := o) (ls := 11) (lb := 7) (lf := 6) (Kmax := w)
    r4 r9 (tgetSetup w dst) tgetBody tgetFin (fun _ => w) (TgetPre (w := w) (enc := enc) (offs := offs) (dst := dst) (room := room) ρ hb m n X)
    (fun c₀ k d => TgetInv w hb (rfp c₀) (rhp c₀) (mm c₀) dst (rg c₀ r5) (rg c₀ r11) k d) (fun c => rhp c + (9 * w + 18)) rfl rfl rfl hp
    (fun c ⟨hpre, _, ⟨_, _, hx2, _⟩, _⟩ => by
      obtain ⟨hk, hh, _, _, _⟩ := pre_fits hpre; have hk0 := hk 0 (by omega); have hk2 := hk 2 (by omega); have hh1 := hh 1 (by omega)
      have hw : w < 2 ^ w := Nat.lt_two_pow_self; simp only [Fits, regFp, regHp] at hk0 hk2 hh1 hx2
      ram_ev [tgetSetup]; exact ⟨by omega, by omega, by rintro rfl; simp at hh1, by omega, by omega, by omega, hw⟩)
    (fun _ _ => le_rfl)
    (fun c ⟨hpre, _, ⟨_, _, hx2, hall⟩, ⟨hn1, hn2⟩⟩ => by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := tgetSetup_exec w dst c; simp only [Nat.add_assoc] at e5 e8 e10
      have hh1 := (pre_fits hpre).2.1 1 (by omega); unfold Fits at hh1 hn2; rw [← hn1] at hn2
      exact ⟨rfl, rfl, rfl, by rw [e4, e2], rfl, e6, e7, rfl, e9, le_rfl, by rw [e3]; omega, by rw [e5, e3]; omega,
        by rw [e8]; exact hn2, by rw [e10, e5, e1], by rw [e10, e1, e3, e8]; exact (hall _ hn2).1⟩)
    (fun _ _ _ h => ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩) (fun _ _ c h => tget_step c h)
    (fun _ _ hI => by
      obtain ⟨-, _, -, -, h5, h6, -, -, -, -, hhp1, hx, -, -, ht⟩ := hI; have := triePathBelow_le ht
      set p0 := rg (loopFn ..) r3 with hp0_eq; have h3' := hp0_eq.symm
      have hw0 : w ≠ 0 := by rintro rfl; simp at hhp1
      rcases Nat.eq_zero_or_pos p0 with hpz | hp0
      · ram_ev [tgetFin, h5, h6, h3', hpz]; omega
      · ram_ev [tgetFin, h5, h6, h3', Nat.div_self hp0]; omega)
    (fun _ c ⟨hpre', _, ⟨_, _, hx2, _⟩, _⟩ => by
      obtain ⟨_, _, _, hw, hbh⟩ := pre_fits hpre'
      obtain ⟨_, e2, e3, _⟩ := tgetSetup_exec w dst c; set sc := execs (tgetSetup w dst) c
      refine ⟨by simp only [regFp, regHp] at hw hbh hx2; ram_tch [tgetSetup], fun k cL hIk => by
        obtain ⟨_, _, _, _, _, g6', _, g11', g4', _, _, _, _, _, gt'⟩ := hIk
        have : (rg sc r11 >>> k) &&& 1 ≤ 1 := Nat.and_le_right
        have hP : rg cL r3 + ((rg sc r11 >>> k) &&& 1) < rhp c + (9 * w + 18) := by
          rcases Nat.eq_zero_or_pos (rg cL r3) with h0 | h0; rw [h0]; omega; obtain ⟨_, hP2, _⟩ := gt' (by omega); rw [e3] at hP2; omega
        simp only [regHp, Nat.and_one_is_mod] at g4' g6' g11' hP; ram_tch [tgetBody, g4', g6', g11', Nat.and_one_is_mod],
        fun hIL => by
          set L := loopFn (o + 11) (o + 11 + 7 + 2) tgetBody w sc
          obtain ⟨_, _, _, g2', g5', g6', _, _, _, _, _, gx', _, _, gt'⟩ := hIL
          have hload : rg sc r5 * (1 - rg L r3 / rg L r3) + rg L r3 < rhp c + (9 * w + 18) := by
            rcases Nat.eq_zero_or_pos (rg L r3) with h0 | h0
            · rw [h0, Nat.div_zero, Nat.sub_zero, Nat.mul_one, Nat.add_zero]; rw [e3] at gx'; omega
            · rw [Nat.div_self h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add]; have hP1 := (gt' (by omega)).2; rw [e3] at hP1; omega
          simp only [regFp, regHp] at g6' g5' g2' hload e2 hw hbh; ram_tch [tgetFin, g6', g5', g2', e2]⟩)).mono (fun _ h => h) ?_ (by omega)
  rintro c _ ⟨-, hpre', _, ⟨_, _, hx2, hall⟩, ⟨hn1, hn2⟩⟩ ⟨hpc, rfl, hq, hI, hTB⟩
  obtain ⟨e1, e2, e3, _, e5, _, _, e8, _, _⟩ := tgetSetup_exec w dst c; simp only [Nat.add_assoc] at e5 e8
  obtain ⟨g1, g2, g3, g4, g5, g6, -, _, -, -, _, _, _, gf, _⟩ := hI; obtain ⟨_, _, _, hw, hbh⟩ := pre_fits hpre'
  rw [e1, e5, e8, hn1] at gf; have hval := tblWord_fin gf
  set L := loopFn (o + 11) (o + 11 + 7 + 2) tgetBody w (execs (tgetSetup w dst) c); set F := execs tgetFin L
  have ⟨f1, f2, f3⟩ : mm F = Upd (mm L) (rg L r2) (mm L (rg L r5 * (1 - rg L r3 / rg L r3) + rg L r3)) ∧
      rfp F = rfp L ∧ rhp F = rhp L := by ram_ev [F, tgetFin, g6]
  refine ⟨hpc, rfl, hq, ?_, hTB⟩; unfold FinPost; rw [f1, f2, f3, g1, g2, g3, g4, g5, e1, e2, e3, e5]
  refine ⟨rfl, le_rfl, by omega, fun _ _ hne => Function.update_of_ne hne _ _, ?_⟩
  rw [Function.update_self, ← hval]; exact Repr_transfer w enc (fun _ _ _ => by rw [Function.update_of_ne (by omega)]) le_rfl t _ _ (hall n hn2).2

theorem tget_okB {tr : Bool} {o lm li : Nat} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {tm ti : Env Γ → Nat} (hroom : 3 ≤ room)
    (hm : ExprOKB tr w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hi : ExprOKB tr w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (hp : BlockAt p (o + lm + li) (tgetTail w dst (o + lm + li))) :
    ExprOKB tr w M enc p o (lm + li + 26) (.tget m i) offs dst room (fun ρ => tm ρ + ti ρ + (9 * w + 18)) :=
  binaryBlockB (.tget m i) m i offs dst room o lm li 26 (9 * w + 18) tm ti (tgetG w dst (o + lm + li)) hroom hm hi (fun _ h => ⟨h.1, h.2⟩)
    (fun ρ hb => tgetTail_specB ρ hb (o + lm + li) (m.eval ρ) (i.eval ρ) _ hroom hp)

theorem tget_ok {o lm li : Nat} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {tm ti} (hroom : 3 ≤ room)
    (hm : ExprOK w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hi : ExprOK w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti) (hp : BlockAt p (o + lm + li) (tgetTail w dst (o + lm + li))) :
    ExprOK w M enc p o (lm + li + 26) (.tget m i) offs dst room (fun ρ => tm ρ + ti ρ + (9 * w + 18)) :=
  (tget_okB (tr := false) hroom (.ofOK hm) (.ofOK hi) hp).toOK

private def TsetPre (ρ : Env Γ) (hb : Nat) (m : (Ty.tbl t).denote) (n : Nat) (av : t.denote) (X : Prop) (c : Cfg) : Prop :=
  FP w enc ρ offs hb dst room (23 * w + 30) c ∧ X ∧ RP w enc hb (rhp c) (mm c) (.tbl t) m (mm c (rfp c + (dst + 1))) ∧
    RP w enc hb (rhp c) (mm c) .nat n (mm c (rfp c + (dst + 2))) ∧ RP w enc hb (rhp c) (mm c) t av (mm c (rfp c + (dst + 3)))

private def tsetG (w dst o : Nat) (c : Cfg) : Cfg :=
  execs tsetFin (loopFn (o + 23) (o + 23 + 21 + 2) tsetBody w (execs (tsetSetup w dst) c))

private theorem tsetTail_specB {tr : Bool} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ρ : Env Γ) (hb o : Nat) (m : (Ty.tbl t).denote) (n : Nat) (av : t.denote) (X : Prop)
    (hroom : 4 ≤ room) (hp : BlockAt p o (tsetTail w dst o)) :
    BlockSpec (spec := spec) w M p o 52 (TsetPre (w := w) (enc := enc) (offs := offs) (dst := dst) (room := room) ρ hb m n av X)
      (fun c c' => c' = tsetG w dst o c ∧ c'.queries = c.queries ∧
        FinPost w enc (.tbl t) hb dst (23 * w + 30) (fun j => if j = n then av else m j) c c' ∧ OptTB tr (rhp c + (23 * w + 30)) c c')
      (23 * w + 30) (fun c => pure (some (tsetG w dst o c))) := by
  refine (slf_pipe (tr := tr) (spec := spec) (w := w) (M := M) (p := p) (o := o) (ls := 23) (lb := 21) (lf := 6) (Kmax := w)
    r4 r9 (tsetSetup w dst) tsetBody tsetFin (fun _ => w) (TsetPre (w := w) (enc := enc) (offs := offs) (dst := dst) (room := room) ρ hb m n av X)
    (fun c₀ k d => TsetInv w hb (rfp c₀) dst (rg c₀ r13) (rg c₀ r11) (mm c₀) (rg c₀ r3) k d) (fun c => rhp c + (23 * w + 30)) rfl rfl rfl hp
    (fun c ⟨hpre, _, ⟨_, _, hx2, _⟩, _, _⟩ => by
      obtain ⟨hk, hh, _, _, _⟩ := pre_fits hpre; have hk0 := hk 0 (by omega); have hk2 := hk 2 (by omega); have hh3 := hh 3 (by omega)
      simp only [Fits, regFp, regHp] at hk0 hk2 hh3 hx2; have : 2 ≤ w := by rcases w with _ | _ | w <;> simp_all
      have := Nat.lt_two_pow_self (n := w); ram_ev [tsetSetup]; omega)
    (fun _ _ => le_rfl)
    (fun c ⟨hpre, _, ⟨_, hx1, hx2, hall⟩, ⟨hn1, hn2⟩, _⟩ => by
      obtain ⟨_, hh, hb0, _, hbh⟩ := pre_fits hpre; obtain ⟨_, e2, _, e6, e9, e11, e12, e13, e15, e4, e3', em⟩ := tsetSetup_exec w dst c
      have hfit := hh (23 * w + 30) le_rfl; unfold Fits at hfit hn2; rw [← hn1] at hn2
      have hag : ∀ a, hb ≤ a → a < rhp c → mm (execs (tsetSetup w dst) c) a = mm c a := fun _ _ _ => by rw [em]; upd_ne
      refine ⟨rfl, by rw [e2, e13]; simp, rfl, e6, e9, rfl, by rw [e12, e13], rfl, e15, e4, le_rfl,
        by rw [e11]; exact hn2, hb0, by rw [e13]; exact hbh, by rw [e13]; omega, fun _ _ => rfl,
        by rw [e13, em]; simp, fun j hj _ => ?_, by rw [e13]; exact fun _ _ _ _ h => by simpa using h⟩
      obtain ⟨-, e⟩ := trie_stable hag le_rfl w _ (hall j hj).1; rw [e3', e13]
      exact ⟨rfl, by rw [← hag _ (by omega) (by omega)] at e ⊢; exact e⟩)
    (fun _ _ _ h => ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.1⟩) (fun _ _ c h => tset_step c h)
    (fun c ⟨hpre, _, _, _, _⟩ hI => by
      obtain ⟨-, hhp, h2, h6, -, -, -, -, -, -, -, -, -, -, hfit, -⟩ := hI; obtain ⟨e1, _, _, -, -, -, -, e13, -⟩ := tsetSetup_exec w dst c
      rw [e1] at h2; rw [e13, Nat.sub_zero] at hhp; rw [e13] at hfit; have hk3 := ((pre_fits hpre).1 3 (by omega)).2; unfold Fits at hk3
      simp only [regFp, regHp] at h2 h6 hhp hfit hk3; ram_ev [tsetFin, h6, h2, hhp]; omega)
    (fun _ c ⟨hpre', _, hrm, _, _⟩ => by
      obtain ⟨_, _, _, hw, hbh⟩ := pre_fits hpre'
      obtain ⟨e1, _, _, _, _, _, _, e13, _⟩ := tsetSetup_exec w dst c; set sc := execs (tsetSetup w dst) c
      refine ⟨by have := hrm.2.2.1; simp only [regFp, regHp] at hw hbh this; ram_tch [tsetSetup], fun k cL hIk => by
        obtain ⟨_, ghp', _, g6', _, g11', g12', _, _, g4', gkw', gi', _, _, _, _, _, gold', _⟩ := hIk
        set b := (rg sc r11 >>> k) &&& 1; have hbi : b ≤ 1 := Nat.and_le_right
        have hPbit : rg cL r3 + b < rhp c + (23 * w + 30) := by
          rcases Nat.eq_zero_or_pos (rg cL r3) with h0 | h0; rw [h0]; omega; obtain ⟨_, hP2⟩ := old_node gi' gold' (by omega); rw [e13] at hP2; omega
        have hsib : (rg cL r3 + (1 - b)) * (rg cL r3 / rg cL r3) + (1 - rg cL r3 / rg cL r3) * (rg sc r13 + 2) < rhp c + (23 * w + 30) := by
          rw [div_mul_eq]; split_ifs with h0
          · rw [e13]; omega
          · obtain ⟨_, hP2⟩ := old_node gi' gold' h0; rw [e13] at hP2; omega
        rw [e13] at hsib; simp only [b, regHp, Nat.and_one_is_mod] at hbi g4' g6' g11' g12' ghp' hPbit hsib e13
        ram_tch [tsetBody, g4', g6', g11', g12', ghp', e13, Nat.and_one_is_mod],
        fun hIL => by
          obtain ⟨_, ghp', g2', _⟩ := hIL
          simp only [regFp, regHp, Nat.sub_zero] at g2' ghp' e1 e13 hw hbh; ram_tch [tsetFin, g2', ghp', e1, e13]⟩)).mono (fun _ h => h) ?_ (by omega)
  rintro c _ ⟨-, hpre', _, hrm, ⟨hn1, hn2⟩, hra⟩ ⟨hpc, rfl, hq, hI, hTB⟩
  obtain ⟨e1, _, _, _, _, e11, _, e13, _, _, e3', em⟩ := tsetSetup_exec w dst c
  set sc := execs (tsetSetup w dst) c; set H := rhp c; set L0 := H + 3 + 2 * w; set H' := L0 + 1
  obtain ⟨g1, g2, g3, g6, -, -, -, g13, -, -, -, -, -, _, _, gmem, -, -, gnew⟩ := hI; obtain ⟨_, hh, hb0, hw, hbh⟩ := pre_fits hpre'
  rw [e1] at g1 g3; rw [e13] at g2 g13 gnew gmem; rw [e11, hn1, e3'] at gnew; simp only [Nat.sub_zero] at g2 gnew
  set Lc := loopFn (o + 23) (o + 23 + 21 + 2) tsetBody w sc; set Fc := execs tsetFin Lc
  have ⟨f1, f2, f3⟩ : mm Fc = Upd (Upd (mm Lc) L0 (mm Lc (rfp c + dst + 3))) (rfp c + dst) H ∧
      rfp Fc = rfp Lc ∧ rhp Fc = H' := by simp only [regHp] at g2; ram_ev [Fc, tsetFin, g6, g3, g13, g2, H', L0]
  have hM0 : ∀ a, a < H → mm sc a = mm c a := fun _ _ => by rw [em]; upd_ne
  have hfit' := hh (23 * w + 30) le_rfl; unfold Fits at hfit'
  have hv3 : mm Lc (rfp c + dst + 3) = mm c (rfp c + dst + 3) := by rw [gmem _ (by omega), hM0 _ (by omega)]
  refine ⟨hpc, rfl, hq, ?_, hTB⟩; unfold FinPost; rw [f1, f2, f3, g1, hv3]
  set mf := Upd (Upd (mm Lc) L0 (mm c (rfp c + dst + 3))) (rfp c + dst) H
  have hag : ∀ a, hb ≤ a → a < H → mf a = mm c a := fun a _ _ => by dsimp only [mf]; upd_ne; rw [gmem a (by omega), hM0 a (by omega)]
  refine ⟨rfl, by omega, by omega, fun a ha hne => by dsimp only [mf]; rw [Function.update_of_ne hne]; upd_ne; rw [gmem a (by omega), hM0 a ha], ?_⟩
  rw [show mf (rfp c + dst) = H by simp [mf]]
  have hmX : mf H = mm c (mm c (rfp c + (dst + 1))) := by dsimp only [mf]; upd_ne; rw [gmem _ (by omega), em]; simp
  have hmX1 : mf (H + 1) = H + 3 := by dsimp only [mf]; upd_ne; rw [gmem _ (by omega), em]; simp
  have hL : RP w enc hb H' mf t av (mf L0) := by
    dsimp only [mf]; upd_ne; rw [Function.update_self]; exact Repr_transfer w enc hag (by omega) t _ _ (by simpa only [Nat.add_assoc] using hra)
  set root := mm c (mm c (rfp c + (dst + 1)) + 1)
  have hhyp : TsetHyp w mf hb H' n w (H + 3) L0 (fun j => trieFind (mm c) w root j) := fun j hj hs => by
    have h0 := gnew mf H' (fun _ _ _ => by dsimp only [mf]; upd_ne) (by omega)
      (fun j _ hs => by simp only [Nat.shiftRight_zero] at hs; subst hs; exact ⟨by simp [trieFind], fun _ => by omega⟩) j hj hs
    have htr := (trie_stable (mem' := mm sc) (fun _ _ h2 => hM0 _ h2) le_rfl w _ (hrm.2.2.2 j hj).1).1
    dsimp only at h0 ⊢; rw [htr] at h0; exact h0
  obtain ⟨-, hx1, hx2, hall⟩ := hrm; refine ⟨by omega, hbh, by omega, fun j hj => ?_⟩
  obtain ⟨e1, e2⟩ := hhyp j hj (by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hj, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn2])
  rw [hmX1]; refine ⟨e2, ?_⟩; unfold tblWord; rw [hmX1, e1]
  by_cases hji : j = n; · subst hji; simpa using hL
  · simp only [hji, ite_false]; obtain ⟨ht, hr⟩ := hall j hj; unfold tblWord at hr
    rcases hfd : trieFind (mm c) w root j with _ | b
    · rw [hfd] at hr; simp only; rw [hmX]; exact Repr_transfer w enc hag (by omega) t _ _ hr
    · rw [hfd] at hr; have := trieFind_some_mem w _ hfd ht; simp only; rw [hag b this.1 (by omega)]; exact Repr_transfer w enc hag (by omega) t _ _ hr

theorem tset_okB {tr : Bool} {o lm li la : Nat} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {a : Expr O Γ t}
    {tm ti ta : Env Γ → Nat} (hroom : 4 ≤ room) (hm : ExprOKB tr w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hi : ExprOKB tr w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (ha : ExprOKB tr w M enc p (o + lm + li) la a offs (dst + 3) (room - 3) ta)
    (hp : BlockAt p (o + lm + li + la) (tsetTail w dst (o + lm + li + la))) :
    ExprOKB tr w M enc p o (lm + li + la + 52) (.tset m i a) offs dst room (fun ρ => tm ρ + ti ρ + ta ρ + (23 * w + 30)) :=
  ternaryBlockB (.tset m i a) m i a offs dst room o lm li la 52 (23 * w + 30) tm ti ta (tsetG w dst (o + lm + li + la)) hroom hm hi ha
    (fun _ h => ⟨h.1, h.2.1, h.2.2⟩)
    (fun ρ hb => tsetTail_specB ρ hb (o + lm + li + la) (m.eval ρ) (i.eval ρ) (a.eval ρ) _ hroom hp)

theorem tset_ok {o lm li la : Nat} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {a : Expr O Γ t}
    {tm ti ta} (hroom : 4 ≤ room) (hm : ExprOK w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hi : ExprOK w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (ha : ExprOK w M enc p (o + lm + li) la a offs (dst + 3) (room - 3) ta)
    (hp : BlockAt p (o + lm + li + la) (tsetTail w dst (o + lm + li + la))) :
    ExprOK w M enc p o (lm + li + la + 52) (.tset m i a) offs dst room (fun ρ => tm ρ + ti ρ + ta ρ + (23 * w + 30)) :=
  (tset_okB (tr := false) hroom (.ofOK hm) (.ofOK hi) (.ofOK ha) hp).toOK

end Spec
end Computational.Proofs.WordRAM.Compile.Templates.Tables
