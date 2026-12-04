/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagDefs
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertA
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertB
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC1
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC2
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC3
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC5
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC6
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC7
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC8
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC9
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC10
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC11
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC12
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC13
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertC4
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertD1
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertD2
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertD3
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertD4
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertD5
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertD6
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagCertE
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealSpqrCert

/-!
# Certified 157-Node Real-Primitive DAG and Row-1 SPQR Certificates for `PromotedPrekeyHeadersCli`

Assembles the sharded `rfl_kernel` certificates over `PphRealDagDefs` to prove
`pph_nodes_ok`, `pph_topo`, `pph_ai_len8`, `pph_no_ai_0100`, and `pph_no_collision`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

@[expose] public section

open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq trieBucket trieInsert)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (firstTwoBytesKey)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay (endsWith0100)

private theorem all_range'_get_pph {p : Nat → Bool} :
    ∀ {s n x : Nat}, (List.range' s n).all p = true → s ≤ x → x < s + n → p x = true
  | _, 0, _, _, _, h2 => absurd h2 (by omega)
  | s, n + 1, x, hall, h1, h2 => by
    simp only [List.range', List.all_cons, Bool.and_eq_true] at hall
    by_cases hx : x = s
    · subst hx; exact hall.1
    · exact all_range'_get_pph hall.2 (by omega) (by omega)

theorem pph_nodes_ok : ∀ id < pphDagSize, realNodeOk157 id = true := by
  intro id hid
  change id < 157 at hid
  if h25 : id < 25 then exact all_range'_get_pph pph_nodes_ok_0_25 (Nat.zero_le _) h25
  else if he25 : id = 25 then subst he25; exact pph_nodes_ok_25
  else if h70 : id < 70 then exact all_range'_get_pph pph_nodes_ok_26_44 (by omega) (by omega)
  else if he70 : id = 70 then subst he70; exact pph_nodes_ok_70
  else if he71 : id = 71 then subst he71; exact pph_nodes_ok_71
  else if h77 : id < 77 then exact all_range'_get_pph pph_nodes_ok_72_5 (by omega) (by omega)
  else if h85 : id < 85 then exact all_range'_get_pph pph_nodes_ok_77_8 (by omega) (by omega)
  else if h87 : id < 87 then exact all_range'_get_pph pph_nodes_ok_85_2 (by omega) (by omega)
  else if h88 : id < 88 then exact all_range'_get_pph pph_nodes_ok_87_1 (by omega) (by omega)
  else if h91 : id < 91 then exact all_range'_get_pph pph_nodes_ok_88_3 (by omega) (by omega)
  else if h98 : id < 98 then exact all_range'_get_pph pph_nodes_ok_91_7 (by omega) (by omega)
  else if h100 : id < 100 then exact all_range'_get_pph pph_nodes_ok_98_2 (by omega) (by omega)
  else if h104 : id < 104 then exact all_range'_get_pph pph_nodes_ok_100_4 (by omega) (by omega)
  else if h109 : id < 109 then exact all_range'_get_pph pph_nodes_ok_104_5 (by omega) (by omega)
  else if h112 : id < 112 then exact all_range'_get_pph pph_nodes_ok_109_3 (by omega) (by omega)
  else if h114 : id < 114 then exact all_range'_get_pph pph_nodes_ok_112_2 (by omega) (by omega)
  else if h117 : id < 117 then exact all_range'_get_pph pph_nodes_ok_114_3 (by omega) (by omega)
  else if h119 : id < 119 then exact all_range'_get_pph pph_nodes_ok_117_2 (by omega) (by omega)
  else if h121 : id < 121 then exact all_range'_get_pph pph_nodes_ok_119_2 (by omega) (by omega)
  else if h141 : id < 141 then exact all_range'_get_pph pph_nodes_ok_121_20 (by omega) (by omega)
  else if h144 : id < 144 then exact all_range'_get_pph pph_nodes_ok_141_3 (by omega) (by omega)
  else if h147 : id < 147 then exact all_range'_get_pph pph_nodes_ok_144_3 (by omega) (by omega)
  else if h149 : id < 149 then exact all_range'_get_pph pph_nodes_ok_147_2 (by omega) (by omega)
  else if h152 : id < 152 then exact all_range'_get_pph pph_nodes_ok_149_3 (by omega) (by omega)
  else if h155 : id < 155 then exact all_range'_get_pph pph_nodes_ok_152_3 (by omega) (by omega)
  else exact all_range'_get_pph pph_nodes_ok_155_2 (by omega) (by omega)

theorem pph_topo : ∀ id < pphDagSize, (pphOp id).childrenLt id = true := by
  intro id hid
  have h := pph_nodes_ok id hid
  unfold realNodeOk157 at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem pph_ai_len8 {id : Nat} (hid : id < pphDagSize) (hai : (pphOp id).isAI = true) :
    8 ≤ (pphBytes id).length := by
  have h := pph_nodes_ok id hid
  unfold realNodeOk157 at h
  simp only [Bool.and_eq_true, hai, Bool.not_true, Bool.false_or, Nat.ble_eq] at h
  exact h.1.2.1

theorem pph_no_ai_0100 {id : Nat} (hid : id < pphDagSize) (hai : (pphOp id).isAI = true) :
    ¬ ([0x01#8, 0x00#8] <:+ pphBytes id) := by
  have h := pph_nodes_ok id hid
  unfold realNodeOk157 at h
  simp only [Bool.and_eq_true, hai, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
  have hok := h.1.2.2
  rintro ⟨pfx, heq⟩
  have h2 : 2 ≤ (pphBytes id).length := by rw [← heq, List.length_append]; simp
  have hd : (pphBytes id).drop ((pphBytes id).length - 2) = [0x01#8, 0x00#8] := by
    rw [← heq]
    have hsub : (pfx ++ [0x01#8, 0x00#8]).length - 2 = pfx.length := by
      rw [List.length_append]; simp
    rw [hsub, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl pfx.length),
      List.nil_append, Nat.sub_self, List.drop_zero]
  unfold endsWith0100 at hok
  simp [h2, hd] at hok

theorem pph_no_collision : ∀ id₁ < pphDagSize, ∀ id₂ < pphDagSize,
    ((pphOp id₁).isAI = true ∨ (pphOp id₂).isAI = true) →
    pphBytes id₁ = pphBytes id₂ → id₁ = id₂ := by
  intro id₁ h₁ id₂ h₂ hai hbs
  have hcert := pph_pairwise_no_collide
  unfold pphPairwiseNoCollide at hcert
  rw [forceTrieOnce_eq] at hcert
  have hall₁ := List.all_eq_true.mp hcert id₁ (List.mem_range.mpr h₁)
  have hmem₂ : id₂ ∈ trieBucket
      ((List.range 157).foldl (fun mt i => trieInsert mt (firstTwoBytesKey (pphBytes i)) i) (emptyTrie 8))
      (firstTwoBytesKey (pphBytes id₁)) := by
    rw [hbs]
    exact foldl_memoTrie_mem (fun i => firstTwoBytesKey (pphBytes i)) (List.range 157) (emptyTrie 8)
      id₂ (Or.inl (List.mem_range.mpr h₂))
  have hj := List.all_eq_true.mp hall₁ id₂ hmem₂
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hj
  rcases hj with (heq | ⟨hna1, hna2⟩) | hne
  · exact heq
  · rcases hai with ha1 | ha2
    · rw [hna1] at ha1; cases ha1
    · rw [hna2] at ha2; cases ha2
  · exact absurd hbs hne

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
