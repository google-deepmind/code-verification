/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`WCost` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
-- proof-setup: allow-public-import (`ramMPrimWordsAt`, `RAMPhaseMPrimWordsAt` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
-- proof-setup: allow-public-import (`ramCanonQueriesWhere`, `RAMPhaseCanonQueriesWhere` in statements)
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.RestrictSupport

/-!
# Per-path `MPrim` query/answer word budgets for RAM phases (`HaltedKindPhaseWords`, C11B)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMCfg RAMMacros RAMProgram ShortAnsAt
  ramCanonQueriesWhere ramRunWithin wordsFor packBits packBitsAux)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_mono
  wCost_of_bind wCost_query_inr_bind mem_supportWhere_query_inr_bind ramStepWithin_query_casesT)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)

/-! ## 1. Word arithmetic -/

theorem wordsFor_mono_w (w : ℕ) {m n : ℕ} (h : m ≤ n) : wordsFor w m ≤ wordsFor w n := by
  unfold wordsFor; split_ifs
  · exact le_rfl
  · exact Nat.div_le_div_right (by omega)

private theorem packBitsAux_length_le_fuel (w : ℕ) : ∀ (fuel : ℕ) (bs : List Bool),
    (packBitsAux w fuel bs).length ≤ fuel
  | 0, _ | _ + 1, [] => by simp [packBitsAux]
  | fuel + 1, _ :: _ => Nat.succ_le_succ (packBitsAux_length_le_fuel w fuel _)

theorem packBits_length_le_wordsFor (w : ℕ) (bs : List Bool) :
    (packBits w bs).length ≤ wordsFor w bs.length :=
  packBitsAux_length_le_fuel w _ bs

/-! ## 2. Buffer predicates -/

section Buffers

variable {ι : Type} (spec : OracleSpec ι)
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

@[expose] def qBufWD (w : ℕ) (ansB wt : spec.Domain → ℕ) (rawLen : ℕ) (bs : List Bool) : Prop :=
  bs.head? = some false → ∀ (q : spec.Domain) (rest : List Bool),
    BitCodec.decode (α := spec.Domain) bs = some (q, rest) →
    ∀ a : spec.Range q, ShortAnsAt spec ansB q a →
      wordsFor w rawLen + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length ≤
        wt q

@[expose] def qBufW (w : ℕ) (ansB wt : spec.Domain → ℕ) (rawLen : ℕ) (bs : List Bool) : Prop :=
  bs.head? = some false → ∀ (q : spec.Domain) (rest : List Bool),
    BitCodec.decode (α := spec.Domain) bs = some (q, rest) →
      wordsFor w rawLen + wordsFor w ((BitCodec.encode q).length + ansB q) ≤ wt q

@[expose] def qBufWE (w : ℕ) (ansB wt : spec.Domain → ℕ) (rawLen : ℕ) (bs : List Bool) : Prop :=
  bs.head? = some false → ∃ q : spec.Domain, bs = BitCodec.encode q ∧
    ∀ a : spec.Range q, ShortAnsAt spec ansB q a →
      wordsFor w rawLen + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length ≤
        wt q

variable {spec}

theorem qBufWE_imp_qBufWD (hLaw : LawfulBitCodec spec.Domain) (w : ℕ)
    (ansB wt : spec.Domain → ℕ) (rawLen : ℕ) (bs : List Bool)
    (h : qBufWE spec w ansB wt rawLen bs) : qBufWD spec w ansB wt rawLen bs := by
  intro hh q rest hd a ha
  obtain ⟨q₀, rfl, hq₀⟩ := h hh
  have hd0 := hLaw q₀ []; rw [List.append_nil, hd] at hd0
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hd0)
  exact hq₀ a ha

end Buffers

/-! ## 3. `WCost` + canonical word buffers ⇒ `ramMPrimWordsAt` -/

theorem ramMPrimWordsAt_of_wCost_canonD {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}
    (ansB wt : spec.Domain → ℕ) (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) :
    ∀ (fuel rem : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere spec w (qBufWD spec w ansB wt) p maxTime ansB fuel c →
      WCost (ShortAnsAt spec ansB) wt (ramRunWithin w RAMMacros.none p maxTime fuel c) rem →
      ramMPrimWordsAt spec w p maxTime ansB fuel rem c
  | 0, _, _, _, _ => trivial
  | fuel + 1, rem, c, ⟨hHere, hNextC⟩, hW => by
    simp only [ramRunWithin] at hW
    intro st hst
    have hC' := hNextC st hst
    rw [supportAnsAt_eq_supportWhere] at hst
    rcases st with c' | ⟨_, _⟩ | _
    · dsimp only at hC' ⊢
      split
      · rename_i ptr len o ol hpc
        simp only [hpc] at hHere
        rcases ramStepWithin_query_casesT (spec := spec) w RAMMacros.none maxTime p c hpc with
          hF | ⟨q, rest, _, hpre, hd, hk, hstep⟩
        · exact nomatch hF _ (supportWhere_subset_support _ _ hst)
        · rw [hstep, bind_assoc, wCost_query_inr_bind] at hW
          rw [hstep, mem_supportWhere_query_inr_bind] at hst
          obtain ⟨a, ha, hka⟩ := hst
          simp only [supportWhere, construct_pure, Set.mem_singleton_iff] at hka
          have hc := hW.2 a ha; rw [pure_bind, ← hka] at hc
          have htime := hk a c' hka.symm
          split_ifs with hh
          · have hB := hHere hpre hh q rest hd a ha
            exact ⟨by omega, ramMPrimWordsAt_of_wCost_canonD ansB wt w p maxTime fuel _ _ hC'
              (wCost_mono hc (by omega))⟩
          · exact ramMPrimWordsAt_of_wCost_canonD ansB wt w p maxTime fuel _ _ hC'
              (wCost_mono hc (by omega))
      · obtain ⟨r', hr, h⟩ := wCost_of_bind hW hst
        exact ramMPrimWordsAt_of_wCost_canonD ansB wt w p maxTime fuel _ _ hC' (wCost_mono h hr)
    · trivial
    · trivial

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
