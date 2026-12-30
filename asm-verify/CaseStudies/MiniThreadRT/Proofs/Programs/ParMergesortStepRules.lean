/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface

import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Arm64.Core.MtWorld
import Iris.BI.DerivedLaws

/-!
# Stepping Rules and `ptsToU64s` Helpers for `par_mergesort`

Self-contained `MtWpUnified` single-step memory rules, `wpStop` stepping combinators, and
`ptsToU64s` / `sortStackNeed` algebra built strictly on top of `Proofs.Runtime.Interface`
(zero imports from internal runtime proof modules).
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs MachineFrag UserVaMapped SigStateInvCore
  fragPtsTo fragPtsToUninit fragCodeAt fragRegs)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. BI / BitVec Plumbing & `wpStop` Combinators -/

private theorem uPred_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1; funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv sep_comm

public theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q := by
  mt_start as ⟨hA, hK⟩; mt_apply hK; mt_apply h; mt_exact hA

public theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {A B : MtIPropFor Extra}
    (h : A = B) : A ⊢ B := by rw [h]

public theorem wpStop_pc_eq {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc1 pc2 : BitVec 64} (h : pc1 = pc2) :
    wpStop (Extra := Extra) prog stop tid E pc2 ⊢ wpStop prog stop tid E pc1 := by rw [h]

public theorem wpStop_step_one {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {A B : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B))) :
    iprop(A ∗ ▷ (B -∗ wpStop prog stop tid E pc')) ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_later (L := iprop(B -∗ wpStop prog stop tid E pc')) (R := iprop(emp))
    hstep (sep_mono .rfl sep_emp.mpr) (by
      mt_start as ⟨_, ⟨hB, ⟨hK, _⟩⟩⟩; mt_specialize hK with hB; mt_exact hK)

public theorem wpStop_pure_at {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    (base : BitVec 64) (ws : List (BitVec 32)) (idx : Nat)
    {pc' : BitVec 64} {w : BitVec 32} (rb : MachineRegs) {rb' : MachineRegs}
    (halign : (base + BitVec.ofNat 64 (4 * idx)).toNat % 4 = 0)
    (hget : ws[idx]? = some w)
    (heval : evalPureWord? (base + BitVec.ofNat 64 (4 * idx)) w rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (base + BitVec.ofNat 64 (4 * idx)) := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (wpStop_step_one (wpOneStep_evalPureWord halign heval))
  mt_splitl [hR]
  · mt_frame
    mt_apply (codeWords_lookup (pc := base) (addr := base + BitVec.ofNat 64 (4 * idx))
      (ws := ws) idx hget rfl)
    mt_exact hCode
  · mt_modintro; mt_intro hR'; mt_specialize hK with hR'; mt_exact hK

public theorem wpStop_pure_at_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    (base : BitVec 64) (ws : List (BitVec 32)) (idx : Nat)
    {pc' : BitVec 64} {w : BitVec 32} (rb : MachineRegs) {rb' : MachineRegs}
    (halign : (base + BitVec.ofNat 64 (4 * idx)).toNat % 4 = 0)
    (hget : ws[idx]? = some w)
    (heval : evalPureWord? (base + BitVec.ofNat 64 (4 * idx)) w rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (base + BitVec.ofNat 64 (4 * idx)) := by
  refine wpStop_step_run_lc
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc'))
    (wpOneStep_evalPureWord halign heval) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
    mt_splitl [hR]
    · mt_frame
      mt_apply (codeWords_lookup (pc := base) (addr := base + BitVec.ofNat 64 (4 * idx))
        (ws := ws) idx hget rfl)
      mt_exact hCode
    · mt_exact hK
  · mt_start as ⟨hLc, ⟨hR', hK⟩⟩
    mt_specialize hK with hLc hR'; mt_exact hK

public theorem mod4_add {a b : BitVec 64} (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) :
    (a + b).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; omega

/-! ## 2. `ptsToU64s` & `sortStackNeed` Algebra (Built on `Interface`) -/

public theorem u64ArrayBytes_length (xs : List (BitVec 64)) :
    (u64ArrayBytes xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    unfold u64ArrayBytes at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    change 8 + 8 * rest.length = 8 * (rest.length + 1); omega

public theorem ptsToU64s_nil {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac) :
    ptsToU64s (Extra := Extra) addr dq [] = iprop(emp) := by
  rw [ptsToU64s_eq_ptsToBytes]; exact ptsToBytes_nil addr dq

public theorem ptsToU64s_singleton {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (x : BitVec 64) :
    ptsToU64s (Extra := Extra) addr dq [x] = ptsTo64 addr dq x := by
  rw [ptsToU64s_eq_ptsToBytes]
  change ptsToBytes addr dq (leBytes64 x ++ []) = ptsTo64 addr dq x
  rw [List.append_nil, ptsToBytes_leBytes64_eq]

public theorem ptsToU64s_cons {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (x : BitVec 64) (xs : List (BitVec 64))
    (hlen : 8 * (xs.length + 1) ≤ 2 ^ 64) :
    ptsToU64s (Extra := Extra) addr dq (x :: xs) =
      iprop(ptsTo64 addr dq x ∗ ptsToU64s (addr + 8#64) dq xs) := by
  rw [ptsToU64s_eq_ptsToBytes, ptsToU64s_eq_ptsToBytes]
  change ptsToBytes addr dq (leBytes64 x ++ u64ArrayBytes xs) = _
  rw [ptsToBytes_append addr dq (leBytes64 x) (u64ArrayBytes xs)
    (by rw [u64ArrayBytes_length]; change 8 + 8 * xs.length ≤ 2 ^ 64; omega)]
  rw [ptsToBytes_leBytes64_eq]; rfl

public theorem ptsToU64s_append {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (xs ys : List (BitVec 64))
    (hlen : 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsToU64s (Extra := Extra) addr dq (xs ++ ys) =
      iprop(ptsToU64s addr dq xs ∗ ptsToU64s (addr + BitVec.ofNat 64 (8 * xs.length)) dq ys) := by
  rw [ptsToU64s_eq_ptsToBytes, ptsToU64s_eq_ptsToBytes, ptsToU64s_eq_ptsToBytes]
  have hf : u64ArrayBytes (xs ++ ys) = u64ArrayBytes xs ++ u64ArrayBytes ys := by
    simp [u64ArrayBytes, List.flatMap_append]
  rw [hf, ptsToBytes_append addr dq (u64ArrayBytes xs) (u64ArrayBytes ys)
    (by rw [u64ArrayBytes_length, u64ArrayBytes_length]; omega), u64ArrayBytes_length]

public theorem ptsToU64s_split_at {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (xs : List (BitVec 64)) (k : Nat)
    (hk : k ≤ xs.length) (hlen : 8 * xs.length ≤ 2 ^ 64) :
    ptsToU64s (Extra := Extra) addr dq xs =
      iprop(ptsToU64s addr dq (xs.take k) ∗
            ptsToU64s (addr + BitVec.ofNat 64 (8 * k)) dq (xs.drop k)) := by
  have hlen' : (xs.take k).length = k := List.length_take_of_le hk
  have h1 := ptsToU64s_append (Extra := Extra) addr dq (xs.take k) (xs.drop k)
    (by rw [List.length_take, List.length_drop]; omega)
  rw [List.take_append_drop, hlen'] at h1
  exact h1

private theorem leBytes64_loadLe64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes64 (loadLe64 b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  unfold leBytes64 loadLe64
  have hbyte : ∀ (k : Nat) (bk : BitVec 8),
      (k = 0 ∧ bk = b0 ∨ k = 8 ∧ bk = b1 ∨ k = 16 ∧ bk = b2 ∨ k = 24 ∧ bk = b3 ∨
       k = 32 ∧ bk = b4 ∨ k = 40 ∧ bk = b5 ∨ k = 48 ∧ bk = b6 ∨ k = 56 ∧ bk = b7) →
      (b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) |||
       (b3.zeroExtend 64 <<< 24) ||| (b4.zeroExtend 64 <<< 32) ||| (b5.zeroExtend 64 <<< 40) |||
       (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56)).extractLsb' k 8 = bk := by
    intro k bk hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                   ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | (simp [BitVec.getLsbD_of_ge]; done) | omega
  have h0 := hbyte 0 b0 (Or.inl ⟨rfl, rfl⟩)
  have h1 := hbyte 8 b1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h2 := hbyte 16 b2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h3 := hbyte 24 b3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h4 := hbyte 32 b4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have h5 := hbyte 40 b5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have h6 := hbyte 48 b6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  have h7 := hbyte 56 b7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem u64ArrayBytes_bytesToU64s (bs : List (BitVec 8)) (h8 : bs.length % 8 = 0) :
    u64ArrayBytes (bytesToU64s bs) = bs := by
  fun_induction bytesToU64s bs with
  | case1 b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
    have hrest : rest.length % 8 = 0 := by simp at h8; omega
    simp only [u64ArrayBytes, List.flatMap_cons] at ih ⊢
    rw [leBytes64_loadLe64, ih hrest]; rfl
  | case2 bs h =>
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
    · rfl
    all_goals first | (simp at h8; done) | exact absurd rfl (h _ _ _ _ _ _ _ _ _)

public theorem ptsToU64s_of_ptsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) (h8 : bs.length % 8 = 0) :
    ptsToBytes (Extra := Extra) addr dq bs = ptsToU64s addr dq (bytesToU64s bs) := by
  rw [ptsToU64s_eq_ptsToBytes, u64ArrayBytes_bytesToU64s bs h8]

private theorem replicate_add_eq {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl

private theorem u64ArrayBytes_replicate_zero (n : Nat) :
    u64ArrayBytes (List.replicate n 0#64) = List.replicate (8 * n) 0#8 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, show 8 * (k + 1) = 8 + 8 * k by omega, replicate_add_eq]
    unfold u64ArrayBytes at ih ⊢
    rw [List.flatMap_cons, ih]; rfl

public theorem ptsToU64s_of_ptsToBytes_zero {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (n : Nat) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate (8 * n) 0#8) =
      ptsToU64s addr dq (List.replicate n 0#64) := by
  rw [ptsToU64s_eq_ptsToBytes, u64ArrayBytes_replicate_zero]

private theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; rw [show Nat.log2 0 = 0 from rfl]; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

public theorem sortStackNeed_le_of_le {a b : Nat} (h : a ≤ b) :
    sortStackNeed a ≤ sortStackNeed b := by
  unfold sortStackNeed sortStackDepth
  by_cases ha : a ≤ 1
  · simp [ha]
  · have hb : ¬ (b ≤ 1) := by omega
    simp only [ha, hb, ↓reduceIte]
    have hlog : Nat.log2 (a - 1) ≤ Nat.log2 (b - 1) := log2_mono (by omega)
    omega

public theorem sortStackNeed_8192 : sortStackNeed 8192 = 832 := by decide

/-! ## 3. Single-Step Memory Rules (`wpOneStep_*`) -/

private theorem leBytes32_len (v : BitVec 32) : (leBytes32 v).length = 4 := rfl
private theorem leBytes64_len (v : BitVec 64) : (leBytes64 v).length = 8 := rfl

private theorem read32_of_read8_leBytes32 {m : Memory} {ea : BitVec 64} {v : BitVec 32}
    (hr : ∀ (i : Nat) (hi : i < (leBytes32 v).length),
      m.read8 (ea + BitVec.ofNat 64 i) = (leBytes32 v)[i]'hi) :
    m.read32 ea = v := by
  have h0 := hr 0 (by rw [leBytes32_len]; omega)
  have h1 := hr 1 (by rw [leBytes32_len]; omega)
  have h2 := hr 2 (by rw [leBytes32_len]; omega)
  have h3 := hr 3 (by rw [leBytes32_len]; omega)
  unfold AsmCore.Mem.read32
  rw [h0, h1, h2, h3]
  unfold leBytes32
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp [h1]
  · by_cases h2 : i < 16
    · simp [h1, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h3 : i < 24
      · simp [h1, show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega]
      · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem read64_of_read8_leBytes64 {m : Memory} {ea : BitVec 64} {v : BitVec 64}
    (hr : ∀ (i : Nat) (hi : i < (leBytes64 v).length),
      m.read8 (ea + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) :
    m.read64 ea = v := by
  have h0 := hr 0 (by rw [leBytes64_len]; omega)
  have h1 := hr 1 (by rw [leBytes64_len]; omega)
  have h2 := hr 2 (by rw [leBytes64_len]; omega)
  have h3 := hr 3 (by rw [leBytes64_len]; omega)
  have h4 := hr 4 (by rw [leBytes64_len]; omega)
  have h5 := hr 5 (by rw [leBytes64_len]; omega)
  have h6 := hr 6 (by rw [leBytes64_len]; omega)
  have h7 := hr 7 (by rw [leBytes64_len]; omega)
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  unfold leBytes64
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp [h1]
  · by_cases h2 : i < 16
    · simp [h1, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h3 : i < 24
      · simp [h1, show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega]
      · by_cases h4 : i < 32
        · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
            show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases h5 : i < 40
          · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
              show ¬ (i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
              show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases h6 : i < 48
            · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
                show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases h7 : i < 56
              · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
                  show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
                  show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem writeBytes_append_mem (m : Memory) (ea : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    (m.writeBytes ea bs1).writeBytes (ea + BitVec.ofNat 64 bs1.length) bs2 =
      m.writeBytes ea (bs1 ++ bs2) := by
  induction bs1 generalizing m ea with
  | nil => simp [AsmCore.Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.cons_append, List.length_cons, AsmCore.Mem.writeBytes]
    have haddr : ea + 1#64 + BitVec.ofNat 64 rest.length = ea + BitVec.ofNat 64 (rest.length + 1) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [← haddr]; exact ih (m.write8 ea b) (ea + 1#64)

private theorem allPerm_add (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n1 n2 : Nat) :
    m.allPerm p a (n1 + n2) = (m.allPerm p a n1 && m.allPerm p (a + BitVec.ofNat 64 n1) n2) := by
  induction n1 generalizing a with
  | zero => simp [AsmCore.Mem.allPerm]
  | succ d ih =>
    rw [show d + 1 + n2 = (d + n2) + 1 by omega]
    simp only [AsmCore.Mem.allPerm, ih (a + 1#64), Bool.and_assoc]
    have ha : a + 1#64 + BitVec.ofNat 64 d = a + BitVec.ofNat 64 (d + 1) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [ha]

private theorem allMetaReadable_add (m : Memory) (a : BitVec 64) (n1 n2 : Nat) :
    m.allMetaReadable a (n1 + n2) = (m.allMetaReadable a n1 && m.allMetaReadable (a + BitVec.ofNat 64 n1) n2) := by
  induction n1 generalizing a with
  | zero => simp [AsmCore.Mem.allMetaReadable]
  | succ d ih =>
    rw [show d + 1 + n2 = (d + n2) + 1 by omega]
    simp only [AsmCore.Mem.allMetaReadable, ih (a + 1#64), Bool.and_assoc]
    have ha : a + 1#64 + BitVec.ofNat 64 d = a + BitVec.ofNat 64 (d + 1) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [ha]

private theorem canRead_split_k {m : Memory} {ea : BitVec 64} {k : Nat}
    (h : m.canRead ea (k + k) = true) :
    m.canRead ea k = true ∧ m.canRead (ea + BitVec.ofNat 64 k) k = true := by
  simp only [AsmCore.Mem.canRead, allPerm_add, allMetaReadable_add, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

private theorem canWrite_split_k {m : Memory} {ea : BitVec 64} {k : Nat}
    (h : m.canWrite ea (k + k) = true) :
    m.canWrite ea k = true ∧ m.canWrite (ea + BitVec.ofNat 64 k) k = true := by
  simp only [AsmCore.Mem.canWrite, allPerm_add, Bool.and_eq_true] at h ⊢
  exact h

private theorem checkRegSPAligned_of_sp {s : Arm64.State} {rb : MachineRegs} {rn : Reg}
    (hrb : MachineRegs.ofState s = rb) (hsp : rn = .sp → rb.sp.toNat % 16 = 0) :
    checkRegSPAligned s rn = true := by
  cases rn with
  | sp =>
    have hsp' : s.sp.toNat % 16 = 0 := by
      have : s.sp = rb.sp := by rw [← hrb]; rfl
      rw [this]; exact hsp rfl
    simp only [checkRegSPAligned, Arm64.checkRegSPAligned, CpuState.spAligned, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have h15 : (s.sp &&& 15#64).toNat = s.sp.toNat % 16 := by
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod s.sp.toNat 4
    simpa [h15] using hsp'
  | gpr _ | xzr => rfl

private theorem checkRegSPAligned_of_ne_sp {s : Arm64.State} {rn : Reg} (hrn : rn ≠ .sp) :
    checkRegSPAligned s rn = true := by
  cases rn with
  | sp => exact absurd rfl hrn
  | gpr _ | xzr => rfl

private theorem ptsToBytes_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq bs))) :
    ms.shared.mem.canRead addr bs.length = true ∧
    ∀ (i : Nat) (hi : i < bs.length),
      ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : AtomSep.MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr dq bs • Iris.HasUnit.unit) := by rwa [Iris.ORA.unit_right_id_L]
  have hcr := AtomSep.canRead_and_readBytes_of_fragPtsToCore AtomSep.arm64LinuxCpuView hm'
  exact ⟨by simpa [AtomSep.arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using hcr.2.1,
         fun i hi => hcr.2.2.2 i hi⟩

private theorem ownMtStateAuth_ptsToBytes_read {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes addr dq bs) ⊢
      ⌜ms.shared.mem.canRead addr bs.length = true ∧
       ∀ (i : Nat) (hi : i < bs.length),
         ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi⌝ := by
  rw [ptsToBytes_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ptsToBytes_read_of_mtRel hts h.2.2)

private theorem ptsToBytes_canWrite_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) bs))) :
    ms.shared.mem.canWrite addr bs.length = true := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : AtomSep.MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr (.own 1) bs • Iris.HasUnit.unit) := by rwa [Iris.ORA.unit_right_id_L]
  have hcw := AtomSep.canWrite_of_fragPtsToUninitCore AtomSep.arm64LinuxCpuView (ptsTo_to_uninit_rel hlen hm')
  simpa [AtomSep.arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using hcw.2

private theorem ownMtStateAuth_ptsToBytes_canWrite {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes addr (.own 1) bs) ⊢
      ⌜ms.shared.mem.canWrite addr bs.length = true⌝ := by
  rw [ptsToBytes_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ptsToBytes_canWrite_of_mtRel hlen hts h.2.2)

private theorem mtHwMonRel_conc_regs_applyThreadSingle_pm
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {f f' : MachineFrag} {ff : MtMachineFrag}
    (hf_hw : f.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hf'_hw : f'.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hzva : s'.zvaGranule = ms.shared.zvaGranule)
    (hcache : s'.cacheLine = ms.shared.cacheLine)
    (hcpu : s'.cpu = ms.shared.cpu)
    (hhw : MtHwMonRel .conc ms (atTid tid f • ff)) :
    MtHwMonRel .conc (ms.applyThreadSingle tid ts s' newMon invOthers) (atTid tid f' • ff) := by
  have heq_excl : ∀ t, ((atTid tid f' • ff).threads t).exclMonAddr =
      ((atTid tid f • ff).threads t).exclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr]
    split <;> simp [hf_hw, hf'_hw]
  have heq_conc : ∀ t, ((atTid tid f' • ff).threads t).concExclMonAddr =
      ((atTid tid f • ff).threads t).concExclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]
    split <;> rfl
  have hzf : (atTid tid f').zvaGranule = (atTid tid f).zvaGranule := by simp [atTid, hf_hw, hf'_hw]
  have hcf : (atTid tid f').cacheLine = (atTid tid f).cacheLine := by simp [atTid, hf_hw, hf'_hw]
  have hcpuf : (atTid tid f').cpuBits = (atTid tid f).cpuBits := by simp [atTid, hf_hw, hf'_hw]
  refine ⟨⟨fun t => by rw [heq_excl t]; exact hhw.1.1 t, fun t ts' hts' => ?_,
    fun t => by rw [heq_conc t]; exact hhw.1.2.2.1 t,
    fun t => by rw [heq_excl t, heq_conc t]; exact hhw.1.2.2.2 t⟩,
    fun ag hag => ?_, fun ag hag => ?_, fun ag hag => ?_⟩
  · rw [heq_conc t]
    by_cases ht : t = tid
    · subst t
      have hnone : ((atTid tid f • ff).threads tid).concExclMonAddr = none :=
        mtExclMonAddrConcDisjoint_conc_none_of_excl_some hhw.1.2.2.2 (by
          simp only [MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, hf_hw]
          cases (ff.threads tid).exclMonAddr <;> rfl)
      rw [hnone]; trivial
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hhw.1.2.1 t ts' hts'
      | true =>
        simp only [↓reduceIte] at hts'
        cases hprev : ms.threads t with
        | none => rw [hprev] at hts'; cases hts'
        | some ts0 =>
          rw [hprev] at hts'; simp only [Option.map_some, Option.some.injEq] at hts'; subst hts'
          have hrel0 := hhw.1.2.1 t ts0 hprev
          unfold ThreadState.invalidateExclMonIfChanged
          cases hm0 : ts0.exclMon with
          | none => exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
          | some mon0 =>
            dsimp only
            split
            · exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
            · rw [← hm0]; exact hrel0
  · have hag' : (atTid tid f • ff).zvaGranule = some ag := by
      simpa only [MtMachineFrag.op_zvaGranule, hzf] using hag
    have hsz : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.zvaGranule =
        ms.shared.zvaGranule := hzva
    rw [hsz]; exact hhw.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cacheLine = some ag := by
      simpa only [MtMachineFrag.op_cacheLine, hcf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cacheLine =
        ms.shared.cacheLine := hcache
    rw [hsc]; exact hhw.2.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cpuBits = some ag := by
      simpa only [MtMachineFrag.op_cpuBits, hcpuf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cpu =
        ms.shared.cpu := hcpu
    rw [hsc]; exact hhw.2.2.2 ag hag'

private theorem mtStateAuth_update_regs_writeBytes_apply {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs} {ea : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hts : ms.threads tid = some ts) (hva : UserVaMapped ms.shared.mem) (hsig : MtSigStateInv ms)
    (hlen_eq : oldBs.length = newBs.length) (hlen : oldBs.length ≤ 2 ^ 64)
    (hrb' : MachineRegs.ofState s' = rb') (hmem : s'.mem = ms.shared.mem.writeBytes ea newBs)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0) (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os) (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
          ptsToBytes ea (.own 1) oldBs) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs) := by
  simp only [regsOwnAt_eq, ptsToBytes_eq_atTid tid]
  rw [← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs rb')),
      ← atTid_op, ← atTid_op]
  refine ownMtStateAuth_frag_update
    (hva' := by change UserVaMapped s'.mem; rw [hmem]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hva ea newBs)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_pm rfl rfl hzva hcache hcpu hhw)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
  · have hs := hts_mr.2.1; rw [projectTid_op, projectTid_atTid] at hs
    have hswap1 : (fragRegs rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid ff =
        fragPtsTo ea (.own 1) oldBs • (fragRegs rb • projectTid tid ff) := by
      rw [Iris.ORA.comm (x := fragRegs rb), ← Iris.ORA.assoc]
    have hswap2 : fragPtsToUninit ea newBs.length • (fragRegs rb • projectTid tid ff) =
        (fragRegs rb • fragPtsToUninit ea newBs.length) • projectTid tid ff := by
      rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragPtsToUninit ea _)]
    rw [hswap1] at hs
    have hu := ptsTo_to_uninit_rel hlen hs
    rw [hlen_eq, hswap2] at hu
    have hu_ef := machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hu
    exact AtomSep.machineRelPropCore_update_regs_writeBytes_uninit AtomSep.arm64LinuxCpuView
      (s := { ms.toThreadSingle ts with exclFails := s'.exclFails }) (s' := s')
      hrb' (by simpa [AtomSep.arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using hmem)
      htpidr ⟨congrArg (·.brkStart) hos, congrArg (·.brk) hos⟩
      (congrArg (·.physMemAvail) hos) (congrArg (·.fs) hos) (congrArg (·.trace) hos)
      (congrArg (·.sigActions) hos) (congrArg (·.sigAltStack) hos) rfl hu_ef
      (congrArg (·.sigMask) hos) (congrArg (·.sigPending) hos) hicache
      (hstk := congrArg (·.isStackByte) hos)
  · simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, fragPtsTo,
      AtomSep.fragPtsToCore] using hts_mr.2.2.2.2.1
  · have hhw := hts_mr.2.2.2.2.2.1; rw [projectTid_op, projectTid_atTid] at hhw; exact hhw

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Entails.trans BI.sep_and (BI.pure_elim_left h)

private theorem pure_intro_sep {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Entails.trans BI.emp_sep.mpr (BI.sep_mono (BI.pure_intro hφ) h)

private theorem persist_extract_pure {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q R : MtIPropFor Extra}
    (hobs : P ⊢ ⌜φ⌝) (hcont : φ → iprop(P ∗ Q) ⊢ R) : iprop(P ∗ Q) ⊢ R := by
  have h1 : iprop(P ∗ Q) ⊢ iprop((⌜φ⌝ ∧ P) ∗ Q) :=
    BI.sep_mono_left (BI.and_intro hobs .rfl)
  have h2 : iprop((⌜φ⌝ ∧ P) ∗ Q) ⊢ iprop(⌜φ⌝ ∗ (P ∗ Q)) :=
    Entails.trans (BI.sep_mono_left BI.persistent_and_sep.mp) BI.sep_assoc.mp
  exact Entails.trans (Entails.trans h1 h2) (pure_elim_sep_l hcont)

private theorem bupd_step {Extra : Nat → Iris.GFunctor} {P A B R Q : MtIPropFor Extra}
    (hupd : A ⊢ |==> B) (hsplit : P ⊢ iprop(A ∗ R)) (hcont : iprop(B ∗ R) ⊢ |==> Q) :
    P ⊢ |==> Q :=
  hsplit.trans <| (BI.sep_mono_left hupd).trans <| bupd_frame_right.trans <|
    (BIUpdate.mono hcont).trans BIUpdate.trans

private theorem wpOneStep_memRead {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {dq : DFrac} {bs : List (BitVec 8)} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec : ∀ (ms : MtState) (os : Tid) (ts : ThreadState), execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (execInstPure inst (ms.toThreadSingle ts))
        (execInstPure inst (ms.toThreadSingle ts)).exclMon false)
    (heval : ∀ s : Arm64.State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      s.mem.canRead ea bs.length = true →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.pc = pc + 4#64 ∧ s'.status = .Running ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧
      s'.os = s.os ∧ s'.exclFails = s.exclFails ∧ s'.icache = s.icache ∧ s'.fpcr = s.fpcr ∧
      s'.sve = s.sve ∧ s'.zvaGranule = s.zvaGranule ∧ s'.cacheLine = s.cacheLine ∧
      s'.cpu = s.cpu ∧ s'.exclMon = s.exclMon)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq bs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ ptsToBytes ea dq bs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_eq (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq bs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_eq (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ ptsToBytes ea dq bs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_eq (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea dq bs) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsToBytes_read hts) fun hread => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  obtain ⟨hpc', hrun', hrb', hmem', htpidr', hdit', hos', hexcl', hicache', hfpcr', hsve', hzva', hcache', hcpu', hexclMon'⟩ :=
    heval s htrun hts_pc hrb_eq hva hread.1 hread.2
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw; apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' ts.exclMon false := by
    rw [mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts), hexec, hexclMon']; rfl
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' ts.exclMon false
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
    exclMonPreserved_applyThreadSingle hts (Or.inr rfl)
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_eq (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
             erasedTrace ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htpidr' hdit' hos' (by rw [hexcl']; exact Nat.le_refl _)
      (hicache := fun a => by rw [hicache']; exact Nat.le_refl _)
      (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h)
      (hzva := hzva') (hcache := hcache') (hcpu := hcpu'))
    (entails_of_eq (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
             ptsToBytes ea dq bs ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_ro (ms' := ms') hmem' (by simp [ms', GhostMtState.applyThreadSingle]) hmon_pres)
    (entails_of_eq (show _ =
      iprop(ownExclMonAuth (Extra := Extra) ms ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ownTraceChanAuth tr rem ∗ erasedTrace ∗
             codeWord pc word ∗ ptsToBytes ea dq bs ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem)
    (entails_of_eq (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_eq (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨ms_applyThreadSingle_of_lthreads hl,
    ghostMtStepRel_applyThreadSingle ms tid ts s' ts.exclMon false⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := ts.exclMon) (invOthers := false)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_eq (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid rb' ∗ ptsToBytes ea dq bs) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  exact (BI.sep_mono_left hsi).trans <| (BI.sep_mono_right BI.sep_elim_left).trans <|
    BI.sep_mono_right <| (pure_intro_sep htn .rfl).trans <| BI.sep_emp.mpr.trans <|
    BI.sep_mono_right <| BI.sep_emp.mpr.trans (BI.sep_mono_left wokenRegsPoolU_applyThreadSingle)

private theorem wpOneStep_memWrite {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {oldBs newBs : List (BitVec 8)} {rb rb' : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec : ∀ (ms : MtState) (os : Tid) (ts : ThreadState), execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (execInstPure inst (ms.toThreadSingle ts))
        (execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (hlen_eq : oldBs.length = newBs.length) (hlen : oldBs.length ≤ 2 ^ 64)
    (heval : ∀ s : Arm64.State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      s.mem.canWrite ea oldBs.length = true →
      let s' := execInstPure inst s
      s'.pc = pc + 4#64 ∧ s'.status = .Running ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧
      s'.os = s.os ∧ s'.exclFails = s.exclFails ∧ s'.icache = s.icache ∧ s'.fpcr = s.fpcr ∧
      s'.sve = s.sve ∧ s'.zvaGranule = s.zvaGranule ∧ s'.cacheLine = s.cacheLine ∧ s'.cpu = s.cpu)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗
              exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_eq (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_eq (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_eq (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea (.own 1) oldBs) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsToBytes_canWrite hlen hts) fun hcw => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  obtain ⟨hpc', hrun', hrb', hmem', htpidr', hdit', hos', hexcl', hicache', hfpcr', hsve', hzva', hcache', hcpu'⟩ :=
    heval s htrun hts_pc hrb_eq hva hcw
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; dsimp only; rw [hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw; apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true := by
    rw [mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts), hexec]
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon true
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_eq (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs ∗
             ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_writeBytes_apply (newMon := s'.exclMon) (invOthers := true)
      hts hva hsig hlen_eq hlen hrb' hmem' htpidr' hdit' hos' (by rw [hexcl']; exact Nat.le_refl _)
      (hicache := fun a => by rw [hicache']; exact Nat.le_refl _)
      (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h)
      (hzva := hzva') (hcache := hcache') (hcpu := hcpu'))
    (entails_of_eq (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := s'.exclMon) (r := r))
    (entails_of_eq (show _ =
      iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
             ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem)
    (entails_of_eq (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             exclMonAt tid none ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
             codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_eq (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs ∗
             ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨ms_applyThreadSingle_of_lthreads hl,
    ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon true⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := s'.exclMon) (invOthers := true)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_eq (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid rb' ∗ exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  exact (BI.sep_mono_left hsi).trans <| (BI.sep_mono_right BI.sep_elim_left).trans <|
    BI.sep_mono_right <| (pure_intro_sep htn .rfl).trans <| BI.sep_emp.mpr.trans <|
    BI.sep_mono_right <| BI.sep_emp.mpr.trans (BI.sep_mono_left wokenRegsPoolU_applyThreadSingle)

public theorem wpOneStep_ldr64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  rw [← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hrun hpc hrb hva hcr hr8
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hr : s.mem.read64 ea = v := read64_of_read8_leBytes64 hr8
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcr)
  have hs' : Arm64.execInstPure (.ldr .W64 .W64 false rt (.Offset rn off)) s =
      (s.writeReg .W64 rt v).advancePC := by
    simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag, MemWidth.bytes, leBytes64_len] at hcr ⊢
    simp [hcr, AsmCore.Mem.readSized, hr]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState (s.writeReg64 rt v) = rb.writeReg64 rt v
    rw [MachineRegs.ofState_writeReg64, hrb]
  all_goals simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_ldr64_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg64 rt v) ∗
              ptsTo64 ea dq v)) := by
  rw [← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hrun hpc hrb hva hcr hr8
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hr : s.mem.read64 ea = v := read64_of_read8_leBytes64 hr8
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcr)
  have hs' : Arm64.execInstPure (.ldr .W64 .W64 false rt (.PostIndex rn off)) s =
      ((s.writeReg64 rn (ea + off)).writeReg .W64 rt v).advancePC := by
    simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, huntag, MemWidth.bytes, leBytes64_len] at hcr ⊢
    simp [hcr, AsmCore.Mem.readSized, hr]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState ((s.writeReg64 rn (ea + off)).writeReg64 rt v) = _
    rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb]
  all_goals simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_str64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hrun hpc hrb hva hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcw)
  have hs' : Arm64.execInstPure (.str .W64 rt (.Offset rn off)) s =
      (s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag, MemWidth.bytes, leBytes64_len] at hcw ⊢
    simp [hcw, hrt, AsmCore.Mem.writeSized, AtomSep.write64_eq_writeBytes_core]
  rw [hs']
  refine ⟨?_, ?_, hrb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CpuState.advancePC, CpuState.storeMem, CpuState.zvaGranule, CpuState.cacheLine, hpc, hrun]

public theorem wpOneStep_str64_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn (ea + off)) ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hrun hpc hrb hva hcw
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcw)
  have hs' : Arm64.execInstPure (.str .W64 rt (.PostIndex rn off)) s =
      ((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).writeReg64 rn (ea + off)).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, huntag, MemWidth.bytes, leBytes64_len] at hcw ⊢
    simp [hcw, hrt, AsmCore.Mem.writeSized, AtomSep.write64_eq_writeBytes_core]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState ((s.storeMem _).writeReg64 rn (ea + off)) = _
    rw [MachineRegs.ofState_writeReg64]; exact congrArg (fun x => x.writeReg64 rn (ea + off)) hrb
  all_goals simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_str64_preIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn ea) ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hrun hpc hrb hva hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcw)
  have hs' : Arm64.execInstPure (.str .W64 rt (.PreIndex rn off)) s =
      ((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt)))).writeReg64 rn ea).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag, MemWidth.bytes, leBytes64_len] at hcw ⊢
    simp [hcw, hrt, AsmCore.Mem.writeSized, AtomSep.write64_eq_writeBytes_core]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState ((s.storeMem _).writeReg64 rn ea) = _
    rw [MachineRegs.ofState_writeReg64]; exact congrArg (fun x => x.writeReg64 rn ea) hrb
  all_goals simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_stp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
              ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  have hpair : ∀ v1 v2 : BitVec 64,
      iprop(ptsTo64 (Extra := Extra) ea (.own 1) v1 ∗ ptsTo64 (ea + 8#64) (.own 1) v2) =
        ptsToBytes ea (.own 1) (leBytes64 v1 ++ leBytes64 v2) := fun v1 v2 => by
    rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq,
      ptsToBytes_append ea (.own 1) (leBytes64 v1) (leBytes64 v2) (by simp)]; rfl
  rw [show iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) =
      iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ (ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2)) by ac_rfl,
    hpair]
  have hpost : (fun tn : ThreadNextU => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
        regsOwnAt (Extra := Extra) tid rb ∗ exclMonAt tid none ∗
        ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) =
      (fun tn : ThreadNextU => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
        regsOwnAt tid rb ∗ exclMonAt tid none ∗
        ptsToBytes ea (.own 1) (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))) := by
    funext tn; rw [← hpair]
  rw [hpost]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hrun hpc hrb hva hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcw16 : s.mem.canWrite ea 16 = true := by simpa [leBytes64_len] using hcw
  obtain ⟨hcw1, hcw2⟩ := canWrite_split_k (k := 8) hcw16
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw2
  have hm : (s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2) =
      s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)) := by
    rw [AtomSep.write64_eq_writeBytes_core, AtomSep.write64_eq_writeBytes_core]
    simpa [leBytes64_len] using writeBytes_append_mem s.mem ea
      (leBytes64 (rb.readReg64 rt1)) (leBytes64 (rb.readReg64 rt2))
  have hs' : Arm64.execInstPure (.stp .W64 rt1 rt2 (.Offset rn off)) s =
      (s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))).advancePC := by
    simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag1, huntag2, MemWidth.bytes, hcw1, hcw2, Bool.and_self, hrt1, hrt2,
      AsmCore.Mem.writeSized, hm]
  rw [hs']
  refine ⟨?_, ?_, hrb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CpuState.advancePC, CpuState.storeMem, CpuState.zvaGranule, CpuState.cacheLine, hpc, hrun]

public theorem wpOneStep_stp64_preIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rn ea) ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
              ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  have hpair : ∀ v1 v2 : BitVec 64,
      iprop(ptsTo64 (Extra := Extra) ea (.own 1) v1 ∗ ptsTo64 (ea + 8#64) (.own 1) v2) =
        ptsToBytes ea (.own 1) (leBytes64 v1 ++ leBytes64 v2) := fun v1 v2 => by
    rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq,
      ptsToBytes_append ea (.own 1) (leBytes64 v1) (leBytes64 v2) (by simp)]; rfl
  rw [show iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) =
      iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ (ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2)) by ac_rfl,
    hpair]
  have hpost : (fun tn : ThreadNextU => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
        regsOwnAt (Extra := Extra) tid (rb.writeReg64 rn ea) ∗ exclMonAt tid none ∗
        ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) =
      (fun tn : ThreadNextU => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
        regsOwnAt tid (rb.writeReg64 rn ea) ∗ exclMonAt tid none ∗
        ptsToBytes ea (.own 1) (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))) := by
    funext tn; rw [← hpair]
  rw [hpost]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hrun hpc hrb hva hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcw16 : s.mem.canWrite ea 16 = true := by simpa [leBytes64_len] using hcw
  obtain ⟨hcw1, hcw2⟩ := canWrite_split_k (k := 8) hcw16
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw2
  have hm : (s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2) =
      s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)) := by
    rw [AtomSep.write64_eq_writeBytes_core, AtomSep.write64_eq_writeBytes_core]
    simpa [leBytes64_len] using writeBytes_append_mem s.mem ea
      (leBytes64 (rb.readReg64 rt1)) (leBytes64 (rb.readReg64 rt2))
  have hs' : Arm64.execInstPure (.stp .W64 rt1 rt2 (.PreIndex rn off)) s =
      ((s.storeMem (s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)))).writeReg64 rn ea).advancePC := by
    simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag1, huntag2, MemWidth.bytes, hcw1, hcw2, Bool.and_self, hrt1, hrt2,
      AsmCore.Mem.writeSized, hm]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState ((s.storeMem _).writeReg64 rn ea) = _
    rw [MachineRegs.ofState_writeReg64]; exact congrArg (fun x => x.writeReg64 rn ea) hrb
  all_goals simp [CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_ldp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
  have hpair : iprop(ptsTo64 (Extra := Extra) ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2) := by
    rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq,
      ptsToBytes_append ea dq (leBytes64 v1) (leBytes64 v2) (by simp)]; rfl
  rw [show iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        (ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) by ac_rfl, hpair]
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hrun hpc hrb hva hcr hr8
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcr16 : s.mem.canRead ea 16 = true := by simpa [leBytes64_len] using hcr
  obtain ⟨hcr1, hcr2⟩ := canRead_split_k (k := 8) hcr16
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr2
  have hr1 : s.mem.read64 ea = v1 := read64_of_read8_leBytes64 fun i hi => by
    have hi8 : i < 8 := by rw [leBytes64_len] at hi; exact hi
    have h := hr8 i (by simp; omega)
    rw [List.getElem_append_left (by rw [leBytes64_len]; omega)] at h
    exact h
  have hr2 : s.mem.read64 (ea + 8#64) = v2 := read64_of_read8_leBytes64 fun i hi => by
    have hi8 : i < 8 := by rw [leBytes64_len] at hi; exact hi
    have h := hr8 (8 + i) (by simp; omega)
    have ha : ea + 8#64 + BitVec.ofNat 64 i = ea + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [ha, h, List.getElem_append_right (by rw [leBytes64_len]; omega)]
    simp only [leBytes64_len, Nat.add_sub_cancel_left]
  have hs' : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.Offset rn off)) s =
      ((s.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).advancePC := by
    simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag1, huntag2, MemWidth.bytes, hcr1, hcr2, Bool.and_self,
      AsmCore.Mem.readSized, hr1, hr2]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState ((s.writeReg64 rt1 v1).writeReg64 rt2 v2) = _
    rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb]
  all_goals simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_ldp64_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
  have hpair : iprop(ptsTo64 (Extra := Extra) ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2) := by
    rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq,
      ptsToBytes_append ea dq (leBytes64 v1) (leBytes64 v2) (by simp)]; rfl
  rw [show iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        (ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) by ac_rfl, hpair]
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hrun hpc hrb hva hcr hr8
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hcr16 : s.mem.canRead ea 16 = true := by simpa [leBytes64_len] using hcr
  obtain ⟨hcr1, hcr2⟩ := canRead_split_k (k := 8) hcr16
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr2
  have hr1 : s.mem.read64 ea = v1 := read64_of_read8_leBytes64 fun i hi => by
    have hi8 : i < 8 := by rw [leBytes64_len] at hi; exact hi
    have h := hr8 i (by simp; omega)
    rw [List.getElem_append_left (by rw [leBytes64_len]; omega)] at h
    exact h
  have hr2 : s.mem.read64 (ea + 8#64) = v2 := read64_of_read8_leBytes64 fun i hi => by
    have hi8 : i < 8 := by rw [leBytes64_len] at hi; exact hi
    have h := hr8 (8 + i) (by simp; omega)
    have ha : ea + 8#64 + BitVec.ofNat 64 i = ea + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [ha, h, List.getElem_append_right (by rw [leBytes64_len]; omega)]
    simp only [leBytes64_len, Nat.add_sub_cancel_left]
  have hs' : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.PostIndex rn off)) s =
      (((s.writeReg64 rn (ea + off)).writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).advancePC := by
    simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, huntag1, huntag2, MemWidth.bytes, hcr1, hcr2, Bool.and_self,
      AsmCore.Mem.readSized, hr1, hr2]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState (((s.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) = _
    rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64, hrb]
  all_goals simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_stp32_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 32}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W32 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo32 ea (.own 1) old1 ∗ ptsTo32 (ea + 4#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
              ptsTo32 ea (.own 1) ((rb.readReg64 rt1).truncate 32) ∗
              ptsTo32 (ea + 4#64) (.own 1) ((rb.readReg64 rt2).truncate 32))) := by
  have hpair : ∀ v1 v2 : BitVec 32,
      iprop(ptsTo32 (Extra := Extra) ea (.own 1) v1 ∗ ptsTo32 (ea + 4#64) (.own 1) v2) =
        ptsToBytes ea (.own 1) (leBytes32 v1 ++ leBytes32 v2) := fun v1 v2 => by
    rw [← ptsToBytes_leBytes32_eq, ← ptsToBytes_leBytes32_eq,
      ptsToBytes_append ea (.own 1) (leBytes32 v1) (leBytes32 v2) (by simp)]; rfl
  rw [show iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ ptsTo32 ea (.own 1) old1 ∗ ptsTo32 (ea + 4#64) (.own 1) old2) =
      iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        exclMonAt tid r ∗ (ptsTo32 ea (.own 1) old1 ∗ ptsTo32 (ea + 4#64) (.own 1) old2)) by ac_rfl,
    hpair]
  have hpost : (fun tn : ThreadNextU => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
        regsOwnAt (Extra := Extra) tid rb ∗ exclMonAt tid none ∗
        ptsTo32 ea (.own 1) ((rb.readReg64 rt1).truncate 32) ∗
        ptsTo32 (ea + 4#64) (.own 1) ((rb.readReg64 rt2).truncate 32))) =
      (fun tn : ThreadNextU => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
        regsOwnAt tid rb ∗ exclMonAt tid none ∗
        ptsToBytes ea (.own 1) (leBytes32 ((rb.readReg64 rt1).truncate 32) ++
          leBytes32 ((rb.readReg64 rt2).truncate 32)))) := by
    funext tn; rw [← hpair]
  rw [hpost]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hrun hpc hrb hva hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcw8 : s.mem.canWrite ea 8 = true := by simpa [leBytes32_len] using hcw
  obtain ⟨hcw1, hcw2⟩ := canWrite_split_k (k := 4) hcw8
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
  have huntag2 : s.untagDataAddr (ea + 4#64) = ea + 4#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw2
  have hm : (s.mem.write32 ea ((rb.readReg64 rt1).truncate 32)).write32 (ea + 4#64)
        ((rb.readReg64 rt2).truncate 32) =
      s.mem.writeBytes ea (leBytes32 ((rb.readReg64 rt1).truncate 32) ++
        leBytes32 ((rb.readReg64 rt2).truncate 32)) := by
    rw [AtomSep.write32_eq_writeBytes_core, AtomSep.write32_eq_writeBytes_core]
    simpa [leBytes32_len] using writeBytes_append_mem s.mem ea
      (leBytes32 ((rb.readReg64 rt1).truncate 32)) (leBytes32 ((rb.readReg64 rt2).truncate 32))
  have hs' : Arm64.execInstPure (.stp .W32 rt1 rt2 (.Offset rn off)) s =
      (s.storeMem (s.mem.writeBytes ea (leBytes32 ((rb.readReg64 rt1).truncate 32) ++
        leBytes32 ((rb.readReg64 rt2).truncate 32)))).advancePC := by
    simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag1, huntag2, MemWidth.bytes, hcw1, hcw2, Bool.and_self, hrt1, hrt2,
      AsmCore.Mem.writeSized, hm]
  rw [hs']
  refine ⟨?_, ?_, hrb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CpuState.advancePC, CpuState.storeMem, CpuState.zvaGranule, CpuState.cacheLine, hpc, hrun]

public theorem wpOneStep_ldp32_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 32}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W32 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo32 ea dq v1 ∗ ptsTo32 (ea + 4#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg .W32 rt1 (v1.zeroExtend 64)).writeReg .W32 rt2 (v2.zeroExtend 64)) ∗
              ptsTo32 ea dq v1 ∗ ptsTo32 (ea + 4#64) dq v2)) := by
  have hpair : iprop(ptsTo32 (Extra := Extra) ea dq v1 ∗ ptsTo32 (ea + 4#64) dq v2) =
      ptsToBytes ea dq (leBytes32 v1 ++ leBytes32 v2) := by
    rw [← ptsToBytes_leBytes32_eq, ← ptsToBytes_leBytes32_eq,
      ptsToBytes_append ea dq (leBytes32 v1) (leBytes32 v2) (by simp)]; rfl
  rw [show iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        ptsTo32 ea dq v1 ∗ ptsTo32 (ea + 4#64) dq v2) =
      iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        (ptsTo32 ea dq v1 ∗ ptsTo32 (ea + 4#64) dq v2)) by ac_rfl, hpair]
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hrun hpc hrb hva hcr hr8
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hcr8 : s.mem.canRead ea 8 = true := by simpa [leBytes32_len] using hcr
  obtain ⟨hcr1, hcr2⟩ := canRead_split_k (k := 4) hcr8
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
  have huntag2 : s.untagDataAddr (ea + 4#64) = ea + 4#64 :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr2
  have hr1 : s.mem.read32 ea = v1 := read32_of_read8_leBytes32 fun i hi => by
    have hi4 : i < 4 := by rw [leBytes32_len] at hi; exact hi
    have h := hr8 i (by simp; omega)
    rw [List.getElem_append_left (by rw [leBytes32_len]; omega)] at h
    exact h
  have hr2 : s.mem.read32 (ea + 4#64) = v2 := read32_of_read8_leBytes32 fun i hi => by
    have hi4 : i < 4 := by rw [leBytes32_len] at hi; exact hi
    have h := hr8 (4 + i) (by simp; omega)
    have ha : ea + 4#64 + BitVec.ofNat 64 i = ea + BitVec.ofNat 64 (4 + i) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [ha, h, List.getElem_append_right (by rw [leBytes32_len]; omega)]
    simp only [leBytes32_len, Nat.add_sub_cancel_left]
  have hs' : Arm64.execInstPure (.ldp .W32 false rt1 rt2 (.Offset rn off)) s =
      ((s.writeReg .W32 rt1 (v1.zeroExtend 64)).writeReg .W32 rt2 (v2.zeroExtend 64)).advancePC := by
    simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag1, huntag2, MemWidth.bytes, hcr1, hcr2, Bool.and_self,
      AsmCore.Mem.readSized, hr1, hr2]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun]
  · change MachineRegs.ofState ((s.writeReg .W32 rt1 (v1.zeroExtend 64)).writeReg .W32 rt2 (v2.zeroExtend 64)) = _
    rw [MachineRegs.ofState_writeReg, MachineRegs.ofState_writeReg, hrb]
  all_goals simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

end CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort
