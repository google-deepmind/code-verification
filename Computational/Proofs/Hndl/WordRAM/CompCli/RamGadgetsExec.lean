/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets -- proof-setup: allow-public-import wrapper gadgets and projections appear in public execution specs
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import restrictHonest appears in public shiftLift8/budget-congruence specs
import Computational.Proofs.WordRAM.Link.NativePhaseReloc

/-!
# Verified Execution Specs for Shared HNDL Word-RAM Gadgets (`RamGadgetsExec`)

Proves unified deterministic & single-query execution specifications for the Word-RAM gadgets in
`RamGadgets`:

1. **`PureExec`:** Deterministic pure-step execution predicate transferring simultaneously to
   `ramRunHaltsAt`, `ramCanonQueriesWhere`, and exact `ramRunWithin` equality.
2. **`shiftPrefixCode_exec`:** Proves `shiftPrefixCode w k basePC` runs via `PureExec` in
   `≤ 20 * m + 9` steps, shifting `packBits w bs` right by `k` bits in place with
   `unpackWords w mem' outPtr (bs.length - k) = bs.drop k` and touching only `[outPtr, outPtr + m)`.
3. **`revDhHandlerCode_exec`:** Proves `revDhHandlerCode` issues exactly 1 canonical `.query` for
   `qConst` (`qLen` bits), strips the `qLen`-bit prefix in place, halts with `BitCodec.encode ans`,
   and satisfies `ramRunHaltsAt`, `ramCanonQueriesWhere`, and exact `ramRunWithin` semantics.
4. **`scanSmCorrCode_exec` & `corrHandlerCode_exec`:** Proves `scanSmCorrCode` decides `SM.corr`
   in `≤ 4 * bs.length + 20` read-only steps (zero memory writes, zero new touched cells), and
   `corrHandlerCode` halts in 5 steps returning `[false]` (`none`) with 0 oracle queries.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt bitsToNat natToBits packBits
  ramCanonQueriesWhere ramInstrPreCost ramRunHaltsAt ramRunWithin ramStep ramStepWithin
  supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftLtRel CfgLiftRel
  bitsToNat_natToBits bitsToNat_take_lt_pow bitsToNat_take_succ corrEpilogueCode corrHandlerCode
  emb8 natEncode_data_bit natEncode_pair_bit packBits_getD packBits_getD_lt_two_pow proj8
  proj8Data proj8Data_set_hi proj8Lt proj8LtData revDhHandlerCode s0 s1 s2 s3 s4 s5 s6 s7
  scanSmCorrCode scanSmGuardCode shiftLiftInstr8 shiftPrefixCode shiftedWord
  shiftedWord_lt_two_pow testBit_packBits_getD two_pow_pred_le_of_natToBits_len
  unpackWords_shifted)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_length unpackWords_length)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest
  unpackWords_writeWords_packBits)

/-! ## §1. Unified Deterministic Pure Execution (`PureExec`) -/

section PureExecSec

private theorem mem_supportAnsAt_pure {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (a x : α) :
    x ∈ supportAnsAt (spec := W) ansW (pure a) ↔ x = a := by
  simp [supportAnsAt]

private theorem mem_supportAnsAt_query_inl_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (u : ℕ)
    (k : unifSpec.Range u → OracleComp (unifSpec + W) α) (x : α) :
    x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inl u) >>= k) ↔
      ∃ v : unifSpec.Range u, x ∈ supportAnsAt (spec := W) ansW (k v) := by
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  have hQ : simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ansW)
      (query (spec := unifSpec + W) (.inl u)) =
      _root_.MainSecurity.restrictAnsAt (spec := W) ansW (.inl u) := by
    simp [OracleSpec.query]
  rw [hQ]
  simp [_root_.MainSecurity.restrictAnsAt]

private theorem mem_supportAnsAt_query_inr_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (q0 : W.Domain)
    (k : W.Range q0 → OracleComp (unifSpec + W) α) (x : α) :
    x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inr q0) >>= k) ↔
      ∃ ans : W.Range q0, ShortAnsAt W ansW q0 ans ∧
        x ∈ supportAnsAt (spec := W) ansW (k ans) := by
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  have hQ : simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ansW)
      (query (spec := unifSpec + W) (.inr q0)) =
      _root_.MainSecurity.restrictAnsAt (spec := W) ansW (.inr q0) := by
    simp [OracleSpec.query]
  rw [hQ]
  constructor
  · rintro ⟨ans, hMem, hk⟩
    simp only [_root_.MainSecurity.restrictAnsAt, support_map, Set.mem_image] at hMem
    rcases hMem with ⟨⟨a, ha⟩, _, rfl⟩
    exact ⟨a, ha, hk⟩
  · rintro ⟨ans, hSh, hk⟩
    refine ⟨ans, ?_, hk⟩
    simp only [_root_.MainSecurity.restrictAnsAt, support_map, Set.mem_image]
    exact ⟨⟨ans, hSh⟩, by simp, rfl⟩

/-- Deterministic pure execution of `k` non-query/non-rand/non-macro/non-halt instructions of `p`
within time `T`, touched-cell cap `S`, and region predicate `memOK`. -/
inductive PureExec {r : ℕ} (w T S : ℕ) (memOK : Finset ℕ → Prop) (p : RAMProgram r) :
    ℕ → RAMCfg r → RAMCfg r → Prop
  | refl (c : RAMCfg r) : PureExec w T S memOK p 0 c c
  | step {k : ℕ} {c c₁ c₂ : RAMCfg r}
      (hNotQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
      (ht : c.time ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched)
      (hQEq : c₁.queries = c.queries)
      (hDet : ∀ {ι : Type} {W : OracleSpec ι}
        [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)],
        ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c₁))
      (hRest : PureExec w T S memOK p k c₁ c₂) :
      PureExec w T S memOK p (k + 1) c c₂

theorem PureExec.trans {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {k₁ k₂ : ℕ} {c₀ c₁ c₂ : RAMCfg r}
    (h₁ : PureExec w T S memOK p k₁ c₀ c₁) (h₂ : PureExec w T S memOK p k₂ c₁ c₂) :
    PureExec w T S memOK p (k₁ + k₂) c₀ c₂ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hNQ ht hs hm hQ hD _ ih =>
      rw [Nat.succ_add]
      exact PureExec.step hNQ ht hs hm hQ hD (ih h₂)

theorem PureExec.queries_eq {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {k : ℕ} {c₀ c₁ : RAMCfg r} (h : PureExec w T S memOK p k c₀ c₁) :
    c₁.queries = c₀.queries := by
  induction h with
  | refl _ => rfl
  | step _ _ _ _ hQ _ _ ih => exact ih.trans hQ

theorem PureExec.ramRunHaltsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {ansW : W.Domain → ℕ} {post : List Bool → RAMSnapshot r → Prop}
    {k fuel : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁) (hq : c₀.queries ≤ Q)
    (hRest : ramRunHaltsAt W w p T Q S ansW memOK post fuel c₁) :
    ramRunHaltsAt W w p T Q S ansW memOK post (k + fuel) c₀ := by
  induction h with
  | refl _ => simpa using hRest
  | @step _ c _ _ hNQ ht hs hm hQ hD _ ih =>
      rw [Nat.succ_add]
      refine ⟨ht, hq, hs, hm, ?_, fun st hst => ?_⟩
      · unfold _root_.MainSecurity.ramQueryPreOK
        cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len o ol => exact False.elim (hNQ ptr len o ol hpc)
            | _ => trivial
      · rw [hD, mem_supportAnsAt_pure] at hst
        subst hst
        exact ih (hQ.symm ▸ hq) hRest

theorem PureExec.ramCanonQueriesWhere {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {ansW : W.Domain → ℕ} {qBufOK : ℕ → List Bool → Prop}
    {k fuel : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁)
    (hRest : ramCanonQueriesWhere W w qBufOK p T ansW fuel c₁) :
    ramCanonQueriesWhere W w qBufOK p T ansW (k + fuel) c₀ := by
  induction h with
  | refl _ => simpa using hRest
  | @step _ c _ _ hNQ _ _ _ _ hD _ ih =>
      rw [Nat.succ_add]
      refine ⟨?_, fun st hst => ?_⟩
      · cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len o ol => exact False.elim (hNQ ptr len o ol hpc)
            | _ => trivial
      · rw [hD, mem_supportAnsAt_pure] at hst
        subst hst
        exact ih hRest

theorem PureExec.ramRunWithin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {k fuel : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁) :
    ramRunWithin (spec := W) w RAMMacros.none p T (k + fuel) c₀ =
      ramRunWithin (spec := W) w RAMMacros.none p T fuel c₁ := by
  induction h with
  | refl _ => simp
  | step _ _ _ _ _ hD _ ih =>
      rw [Nat.succ_add, _root_.MainSecurity.ramRunWithin.eq_def]
      dsimp only
      rw [hD, pure_bind]
      exact ih

theorem ramRunHaltsAt_mono_fuel {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {f₁ f₂ : ℕ} {c : RAMCfg r}, f₁ ≤ f₂ →
      ramRunHaltsAt W w p T Q S ansW memOK post f₁ c →
      ramRunHaltsAt W w p T Q S ansW memOK post f₂ c
  | 0, _, _, _, h => False.elim h
  | _ + 1, 0, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, c, hle, ⟨ht, hq, hs, hm, hPre, hNext⟩ =>
      ⟨ht, hq, hs, hm, hPre, fun st hst => by
        have hN := hNext st hst
        cases st with
        | fault => exact hN
        | halt _ _ => exact hN
        | next c' => exact ramRunHaltsAt_mono_fuel (by omega) hN⟩

theorem ramCanonQueriesWhere_mono_fuel_of_halts {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop} :
    ∀ {f₁ f₂ : ℕ} {c : RAMCfg r}, f₁ ≤ f₂ →
      ramRunHaltsAt W w p T Q S ansW memOK post f₁ c →
      ramCanonQueriesWhere W w qBufOK p T ansW f₁ c →
      ramCanonQueriesWhere W w qBufOK p T ansW f₂ c
  | 0, _, _, _, hH, _ => False.elim hH
  | _ + 1, 0, _, hle, _, _ => by omega
  | f₁ + 1, f₂ + 1, c, hle, hH, ⟨hCan, hNext⟩ =>
      ⟨hCan, fun st hst => by
        have hHN := hH.2.2.2.2.2 st hst
        have hCN := hNext st hst
        cases st with
        | fault => exact False.elim hHN
        | halt _ _ => trivial
        | next c' => exact ramCanonQueriesWhere_mono_fuel_of_halts (by omega) hHN hCN⟩

theorem ramRunWithin_mono_fuel_of_halts {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {f₁ f₂ : ℕ} {c : RAMCfg r}, f₁ ≤ f₂ →
      ramRunHaltsAt W w p T Q S ansW memOK post f₁ c →
      _root_.MainSecurity.eqOnAnsAt (spec := W) ansW
        (ramRunWithin (spec := W) w RAMMacros.none p T f₁ c)
        (ramRunWithin (spec := W) w RAMMacros.none p T f₂ c)
  | 0, _, _, _, hH => False.elim hH
  | _ + 1, 0, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, c, hle, hH => by
      unfold _root_.MainSecurity.eqOnAnsAt
      simp only [ramRunWithin, simulateQ_bind]
      have hCongr : ∀ {α β : Type} (oa : OracleComp (unifSpec + _root_.MainSecurity.specAnsAt W ansW) α)
          (g₁ g₂ : α → OracleComp (unifSpec + _root_.MainSecurity.specAnsAt W ansW) β),
          (∀ x ∈ support oa, g₁ x = g₂ x) → (oa >>= g₁) = (oa >>= g₂) := by
        intro α β oa g₁ g₂ hEq
        induction oa using OracleComp.inductionOn with
        | pure a => simp [hEq a (by simp)]
        | query_bind t k ih =>
            simp only [bind_assoc]
            congr 1; funext u
            exact ih u fun x hx => hEq x (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hx⟩)
      refine hCongr _ _ _ fun st hst => ?_
      have hst' : st ∈ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T p c) := hst
      have hN := hH.2.2.2.2.2 st hst'
      cases st with
      | fault => exact False.elim hN
      | halt out c' => simp
      | next c' => exact ramRunWithin_mono_fuel_of_halts (by omega) hN

/-! ### Single-instruction `PureExec` constructors -/

private theorem pureExec_const {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {d : Fin r} {v : ℕ}
    (hpc : p[c.pc]? = some (.const d v)) (hf : Fits w v)
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 } :=
  PureExec.step (c₁ := { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by
      unfold ramStepWithin ramInstrPreCost ramStep
      rw [hpc]
      simp [hf, ht])
    (PureExec.refl _)

private theorem pureExec_bin {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {f : RAMBinOp} {d i j : Fin r}
    (hpc : p[c.pc]? = some (.bin f d i j))
    (hf : Fits w (f.eval (c.data.regs i) (c.data.regs j)))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := c.pc + 1, data := c.data.set d (f.eval (c.data.regs i) (c.data.regs j)),
               time := c.time + 1 } :=
  PureExec.step (c₁ := { c with
                         pc := c.pc + 1,
                         data := c.data.set d (f.eval (c.data.regs i) (c.data.regs j)), time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by
      unfold ramStepWithin ramInstrPreCost ramStep
      rw [hpc]
      simp [hf, ht])
    (PureExec.refl _)

private theorem pureExec_load {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {d a : Fin r}
    (hpc : p[c.pc]? = some (.load d a))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := c.pc + 1, data := c.data.set d (c.data.mem (c.data.regs a)),
               time := c.time + 1, touched := insert (c.data.regs a) c.touched } :=
  PureExec.step (c₁ := { c with
                         pc := c.pc + 1, data := c.data.set d (c.data.mem (c.data.regs a)),
                         time := c.time + 1, touched := insert (c.data.regs a) c.touched })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by
      unfold ramStepWithin ramInstrPreCost ramStep
      rw [hpc]
      simp [ht])
    (PureExec.refl _)

private theorem pureExec_store {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {a s : Fin r}
    (hpc : p[c.pc]? = some (.store a s))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := c.pc + 1,
               data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
               time := c.time + 1, touched := insert (c.data.regs a) c.touched } :=
  PureExec.step (c₁ := { c with
                         pc := c.pc + 1,
                         data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
                         time := c.time + 1, touched := insert (c.data.regs a) c.touched })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by
      unfold ramStepWithin ramInstrPreCost ramStep
      rw [hpc]
      simp [ht])
    (PureExec.refl _)

private theorem pureExec_jump {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {t : ℕ}
    (hpc : p[c.pc]? = some (.jump t))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c { c with pc := t, time := c.time + 1 } :=
  PureExec.step (c₁ := { c with pc := t, time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by
      unfold ramStepWithin ramInstrPreCost ramStep
      rw [hpc]
      simp [ht])
    (PureExec.refl _)

private theorem pureExec_branch_eq {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {i j : Fin r} {t : ℕ}
    (hpc : p[c.pc]? = some (.branch (.eq i j) t))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with pc := if c.data.regs i = c.data.regs j then t else c.pc + 1, time := c.time + 1 } :=
  PureExec.step (c₁ := { c with
                         pc := if c.data.regs i = c.data.regs j then t else c.pc + 1,
                         time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by
      unfold ramStepWithin ramInstrPreCost ramStep
      rw [hpc]
      simp [ht])
    (PureExec.refl _)

private theorem pureExec_branch_lt {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {i j : Fin r} {t : ℕ}
    (hpc : p[c.pc]? = some (.branch (.lt i j) t))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with pc := if c.data.regs i < c.data.regs j then t else c.pc + 1, time := c.time + 1 } :=
  PureExec.step (c₁ := { c with
                         pc := if c.data.regs i < c.data.regs j then t else c.pc + 1,
                         time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (fun {ι W _ _} => by
      unfold ramStepWithin ramInstrPreCost ramStep
      rw [hpc]
      simp [ht])
    (PureExec.refl _)

private theorem proj8_regs_set_s {r : ℕ} (d : RAMData (r + 8)) (k : ℕ) (hk : k < 8) (v : ℕ) :
    proj8Data (d.set ⟨r + k, by omega⟩ v) = proj8Data d :=
  proj8Data_set_hi d ⟨r + k, by omega⟩ (by dsimp; omega) v

private theorem mem_card_of_subset_bound {S : ℕ}
    {s base : Finset ℕ} (hsub : s ⊆ base) (hcard : base.card ≤ S) :
    s.card ≤ S := le_trans (Finset.card_le_card hsub) hcard

end PureExecSec

@[local simp] private theorem s0_ne_s1 {r : ℕ} : (s0 (r := r)) ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [s0, s1] at this; omega
@[local simp] private theorem s0_ne_s2 {r : ℕ} : (s0 (r := r)) ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [s0, s2] at this; omega
@[local simp] private theorem s0_ne_s3 {r : ℕ} : (s0 (r := r)) ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [s0, s3] at this; omega
@[local simp] private theorem s0_ne_s4 {r : ℕ} : (s0 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s0, s4] at this; omega
@[local simp] private theorem s0_ne_s5 {r : ℕ} : (s0 (r := r)) ≠ s5 := fun h => by have := congrArg Fin.val h; dsimp [s0, s5] at this; omega
@[local simp] private theorem s0_ne_s6 {r : ℕ} : (s0 (r := r)) ≠ s6 := fun h => by have := congrArg Fin.val h; dsimp [s0, s6] at this; omega
@[local simp] private theorem s0_ne_s7 {r : ℕ} : (s0 (r := r)) ≠ s7 := fun h => by have := congrArg Fin.val h; dsimp [s0, s7] at this; omega
@[local simp] private theorem s1_ne_s0 {r : ℕ} : (s1 (r := r)) ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [s1, s0] at this; omega
@[local simp] private theorem s1_ne_s2 {r : ℕ} : (s1 (r := r)) ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [s1, s2] at this; omega
@[local simp] private theorem s1_ne_s3 {r : ℕ} : (s1 (r := r)) ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [s1, s3] at this; omega
@[local simp] private theorem s1_ne_s4 {r : ℕ} : (s1 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s1, s4] at this; omega
@[local simp] private theorem s1_ne_s5 {r : ℕ} : (s1 (r := r)) ≠ s5 := fun h => by have := congrArg Fin.val h; dsimp [s1, s5] at this; omega
@[local simp] private theorem s1_ne_s6 {r : ℕ} : (s1 (r := r)) ≠ s6 := fun h => by have := congrArg Fin.val h; dsimp [s1, s6] at this; omega
@[local simp] private theorem s1_ne_s7 {r : ℕ} : (s1 (r := r)) ≠ s7 := fun h => by have := congrArg Fin.val h; dsimp [s1, s7] at this; omega
@[local simp] private theorem s2_ne_s0 {r : ℕ} : (s2 (r := r)) ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [s2, s0] at this; omega
@[local simp] private theorem s2_ne_s1 {r : ℕ} : (s2 (r := r)) ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [s2, s1] at this; omega
@[local simp] private theorem s2_ne_s3 {r : ℕ} : (s2 (r := r)) ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [s2, s3] at this; omega
@[local simp] private theorem s2_ne_s4 {r : ℕ} : (s2 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s2, s4] at this; omega
@[local simp] private theorem s2_ne_s5 {r : ℕ} : (s2 (r := r)) ≠ s5 := fun h => by have := congrArg Fin.val h; dsimp [s2, s5] at this; omega
@[local simp] private theorem s2_ne_s6 {r : ℕ} : (s2 (r := r)) ≠ s6 := fun h => by have := congrArg Fin.val h; dsimp [s2, s6] at this; omega
@[local simp] private theorem s2_ne_s7 {r : ℕ} : (s2 (r := r)) ≠ s7 := fun h => by have := congrArg Fin.val h; dsimp [s2, s7] at this; omega
@[local simp] private theorem s3_ne_s0 {r : ℕ} : (s3 (r := r)) ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [s3, s0] at this; omega
@[local simp] private theorem s3_ne_s1 {r : ℕ} : (s3 (r := r)) ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [s3, s1] at this; omega
@[local simp] private theorem s3_ne_s2 {r : ℕ} : (s3 (r := r)) ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [s3, s2] at this; omega
@[local simp] private theorem s3_ne_s4 {r : ℕ} : (s3 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s3, s4] at this; omega
@[local simp] private theorem s3_ne_s5 {r : ℕ} : (s3 (r := r)) ≠ s5 := fun h => by have := congrArg Fin.val h; dsimp [s3, s5] at this; omega
@[local simp] private theorem s3_ne_s6 {r : ℕ} : (s3 (r := r)) ≠ s6 := fun h => by have := congrArg Fin.val h; dsimp [s3, s6] at this; omega
@[local simp] private theorem s3_ne_s7 {r : ℕ} : (s3 (r := r)) ≠ s7 := fun h => by have := congrArg Fin.val h; dsimp [s3, s7] at this; omega
@[local simp] private theorem s4_ne_s0 {r : ℕ} : (s4 (r := r)) ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [s4, s0] at this; omega
@[local simp] private theorem s4_ne_s1 {r : ℕ} : (s4 (r := r)) ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [s4, s1] at this; omega
@[local simp] private theorem s4_ne_s2 {r : ℕ} : (s4 (r := r)) ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [s4, s2] at this; omega
@[local simp] private theorem s4_ne_s3 {r : ℕ} : (s4 (r := r)) ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [s4, s3] at this; omega
@[local simp] private theorem s4_ne_s5 {r : ℕ} : (s4 (r := r)) ≠ s5 := fun h => by have := congrArg Fin.val h; dsimp [s4, s5] at this; omega
@[local simp] private theorem s4_ne_s6 {r : ℕ} : (s4 (r := r)) ≠ s6 := fun h => by have := congrArg Fin.val h; dsimp [s4, s6] at this; omega
@[local simp] private theorem s4_ne_s7 {r : ℕ} : (s4 (r := r)) ≠ s7 := fun h => by have := congrArg Fin.val h; dsimp [s4, s7] at this; omega
@[local simp] private theorem s5_ne_s0 {r : ℕ} : (s5 (r := r)) ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [s5, s0] at this; omega
@[local simp] private theorem s5_ne_s1 {r : ℕ} : (s5 (r := r)) ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [s5, s1] at this; omega
@[local simp] private theorem s5_ne_s2 {r : ℕ} : (s5 (r := r)) ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [s5, s2] at this; omega
@[local simp] private theorem s5_ne_s3 {r : ℕ} : (s5 (r := r)) ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [s5, s3] at this; omega
@[local simp] private theorem s5_ne_s4 {r : ℕ} : (s5 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s5, s4] at this; omega
@[local simp] private theorem s5_ne_s6 {r : ℕ} : (s5 (r := r)) ≠ s6 := fun h => by have := congrArg Fin.val h; dsimp [s5, s6] at this; omega
@[local simp] private theorem s5_ne_s7 {r : ℕ} : (s5 (r := r)) ≠ s7 := fun h => by have := congrArg Fin.val h; dsimp [s5, s7] at this; omega
@[local simp] private theorem s6_ne_s0 {r : ℕ} : (s6 (r := r)) ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [s6, s0] at this; omega
@[local simp] private theorem s6_ne_s1 {r : ℕ} : (s6 (r := r)) ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [s6, s1] at this; omega
@[local simp] private theorem s6_ne_s2 {r : ℕ} : (s6 (r := r)) ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [s6, s2] at this; omega
@[local simp] private theorem s6_ne_s3 {r : ℕ} : (s6 (r := r)) ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [s6, s3] at this; omega
@[local simp] private theorem s6_ne_s4 {r : ℕ} : (s6 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s6, s4] at this; omega
@[local simp] private theorem s6_ne_s5 {r : ℕ} : (s6 (r := r)) ≠ s5 := fun h => by have := congrArg Fin.val h; dsimp [s6, s5] at this; omega
@[local simp] private theorem s6_ne_s7 {r : ℕ} : (s6 (r := r)) ≠ s7 := fun h => by have := congrArg Fin.val h; dsimp [s6, s7] at this; omega
@[local simp] private theorem s7_ne_s0 {r : ℕ} : (s7 (r := r)) ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [s7, s0] at this; omega
@[local simp] private theorem s7_ne_s1 {r : ℕ} : (s7 (r := r)) ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [s7, s1] at this; omega
@[local simp] private theorem s7_ne_s2 {r : ℕ} : (s7 (r := r)) ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [s7, s2] at this; omega
@[local simp] private theorem s7_ne_s3 {r : ℕ} : (s7 (r := r)) ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [s7, s3] at this; omega
@[local simp] private theorem s7_ne_s4 {r : ℕ} : (s7 (r := r)) ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [s7, s4] at this; omega
@[local simp] private theorem s7_ne_s5 {r : ℕ} : (s7 (r := r)) ≠ s5 := fun h => by have := congrArg Fin.val h; dsimp [s7, s5] at this; omega
@[local simp] private theorem s7_ne_s6 {r : ℕ} : (s7 (r := r)) ≠ s6 := fun h => by have := congrArg Fin.val h; dsimp [s7, s6] at this; omega
@[local simp] private theorem emb8_ne_s0 {r : ℕ} (j : Fin r) : emb8 j ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s0] at this; omega
@[local simp] private theorem emb8_ne_s1 {r : ℕ} (j : Fin r) : emb8 j ≠ s1 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s1] at this; omega
@[local simp] private theorem emb8_ne_s2 {r : ℕ} (j : Fin r) : emb8 j ≠ s2 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s2] at this; omega
@[local simp] private theorem emb8_ne_s3 {r : ℕ} (j : Fin r) : emb8 j ≠ s3 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s3] at this; omega
@[local simp] private theorem emb8_ne_s4 {r : ℕ} (j : Fin r) : emb8 j ≠ s4 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s4] at this; omega
@[local simp] private theorem emb8_ne_s5 {r : ℕ} (j : Fin r) : emb8 j ≠ s5 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s5] at this; omega
@[local simp] private theorem emb8_ne_s6 {r : ℕ} (j : Fin r) : emb8 j ≠ s6 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s6] at this; omega
@[local simp] private theorem emb8_ne_s7 {r : ℕ} (j : Fin r) : emb8 j ≠ s7 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s7] at this; omega

/-! ## §2. `shiftPrefixCode` Execution Proof -/

section ShiftPrefixExec

private theorem shiftPrefixLoop_exec {r w k basePC T S : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 28, p[basePC + j]? = (shiftPrefixCode (r := r) w k basePC)[j]?)
    (hk : 0 < k) (hkw : k < w)
    (outPtr totalLen m : ℕ) (mem₀ : ℕ → ℕ) (touchedBase : Finset ℕ)
    (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hIcoSub : Finset.Ico outPtr (outPtr + m) ⊆ touchedBase)
    (hFitK : Fits w (2 ^ k - 1)) (hFitW : Fits w w) (hFitOutM : Fits w (outPtr + m))
    (hCurLt : ∀ j < m, mem₀ (outPtr + j) < 2 ^ w) :
    ∀ (d i : ℕ) (c : RAMCfg (r + 8)),
      i + d = m →
      c.pc = basePC + 7 →
      c.data.regs s0 = outPtr →
      c.data.regs s1 = totalLen - k →
      c.data.regs s2 = m →
      c.data.regs s3 = i →
      c.touched ⊆ touchedBase →
      c.time + 20 * d + 2 ≤ T →
      (∀ j < i, c.data.mem (outPtr + j) = shiftedWord w k m mem₀ outPtr j) →
      (∀ a, a < outPtr ∨ outPtr + i ≤ a → c.data.mem a = mem₀ a) →
      ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
        steps ≤ 20 * d + 2 ∧
        PureExec w T S memOK p steps c c' ∧
        c'.pc = basePC + 28 ∧
        c'.data.regs s0 = outPtr ∧
        c'.data.regs s1 = totalLen - k ∧
        (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
        c'.time = c.time + steps ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ touchedBase ∧
        (∀ j < m, c'.data.mem (outPtr + j) = shiftedWord w k m mem₀ outPtr j) ∧
        (∀ a, a < outPtr ∨ outPtr + m ≤ a → c'.data.mem a = mem₀ a) := by
  intro d
  induction d with
  | zero =>
      intro i c him hpc hs0 hs1 hs2 hs3 htch htime hDone hRest
      have him' : i = m := by omega
      subst him'
      have h7 : p[c.pc]? = some (.branch (.lt s3 s2) (basePC + 9)) := by
        rw [hpc]; exact hSlice 7 (by decide)
      have e1 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK) h7 (by omega)
        (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
      have hNotLt : ¬ c.data.regs s3 < c.data.regs s2 := by rw [hs3, hs2]; omega
      simp only [hNotLt, ↓reduceIte, hpc] at e1
      let c1 : RAMCfg (r + 8) := { c with pc := basePC + 8, time := c.time + 1 }
      have h8 : p[c1.pc]? = some (.jump (basePC + 28)) := hSlice 8 (by decide)
      have e2 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) h8 (by omega)
        (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
      exact ⟨2, _, le_rfl, e1.trans e2, rfl, hs0, hs1, fun _ => rfl, rfl, rfl,
        htch, hDone, hRest⟩
  | succ d ih =>
      intro i c him hpc hs0 hs1 hs2 hs3 htch htime hDone hRest
      have hiLt : i < m := by omega
      have hFitI1 : Fits w (i + 1) := lt_of_le_of_lt (by omega) hFitOutM
      have hFitOI : Fits w (outPtr + i) := lt_of_le_of_lt (by omega) hFitOutM
      have hFit1 : Fits w 1 := lt_of_le_of_lt (by omega) hFitW
      have hFitk : Fits w k := lt_trans hkw hFitW
      have hFitWK : Fits w (w - k) := lt_of_le_of_lt (by omega) hFitW
      have h7 : p[c.pc]? = some (.branch (.lt s3 s2) (basePC + 9)) := by
        rw [hpc]; exact hSlice 7 (by decide)
      have e7 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK) h7 (by omega)
        (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
      have hLt : c.data.regs s3 < c.data.regs s2 := by rw [hs3, hs2]; exact hiLt
      simp only [hLt, ↓reduceIte] at e7
      set c9 := { c with pc := basePC + 9, time := c.time + 1 }
      have h9 : p[c9.pc]? = some (.bin .add s4 s0 s3) := hSlice 9 (by decide)
      have e9 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h9
        (by dsimp [c9, RAMBinOp.eval]; rw [hs0, hs3]; exact hFitOI)
        (by dsimp [c9]; omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
      set c10 := { c9 with pc := c9.pc + 1, data := c9.data.set s4 (outPtr + i), time := c9.time + 1 }
      have hEq10 :
          { c9 with
            pc := c9.pc + 1,
            data := c9.data.set s4 (RAMBinOp.add.eval (c9.data.regs s0) (c9.data.regs s3)),
            time := c9.time + 1 } = c10 := by
        simp [c10, c9, RAMBinOp.eval, hs0, hs3]
      rw [hEq10] at e9
      have h10 : p[c10.pc]? = some (.load s5 s4) := hSlice 10 (by decide)
      have e10 := pureExec_load (w := w) (T := T) (S := S) (memOK := memOK) h10
        (by dsimp [c10, c9]; omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
      have hMemI : c10.data.mem (c10.data.regs s4) = mem₀ (outPtr + i) := by
        have hreg : c10.data.regs s4 = outPtr + i := by simp [c10, RAMData.set]
        rw [hreg]; exact hRest (outPtr + i) (Or.inr le_rfl)
      have htch11 : insert (c10.data.regs s4) c10.touched ⊆ touchedBase := by
        have hreg : c10.data.regs s4 = outPtr + i := by simp [c10, RAMData.set]
        rw [hreg]
        exact Finset.insert_subset_iff.mpr ⟨hIcoSub (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), htch⟩
      set c11 :=
          { c10 with
            pc := c10.pc + 1,
            data := c10.data.set s5 (c10.data.mem (c10.data.regs s4)),
            time := c10.time + 1, touched := insert (c10.data.regs s4) c10.touched }
      have h11 : p[c11.pc]? = some (.const s6 k) := hSlice 11 (by decide)
      have e11 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h11 hFitk
        (by dsimp [c11, c10, c9]; omega)
        (mem_card_of_subset_bound htch11 hBaseCard) (hMemMono _ _ htch11 hBaseMem)
      set c12 := { c11 with pc := c11.pc + 1, data := c11.data.set s6 k, time := c11.time + 1 }
      have h12 : p[c12.pc]? = some (.bin .shiftRight s5 s5 s6) := hSlice 12 (by decide)
      have hs5_12 : c12.data.regs s5 = mem₀ (outPtr + i) := by
        simp [c12, c11, RAMData.set, hMemI]
      have hs6_12 : c12.data.regs s6 = k := by simp [c12, RAMData.set]
      have hFitLo : Fits w (mem₀ (outPtr + i) >>> k) := by
        rw [Fits, Nat.shiftRight_eq_div_pow]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) (hCurLt i hiLt)
      have e12 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h12
        (by dsimp [RAMBinOp.eval]; rw [hs5_12, hs6_12]; exact hFitLo)
        (by dsimp [c12, c11, c10, c9]; omega)
        (mem_card_of_subset_bound htch11 hBaseCard) (hMemMono _ _ htch11 hBaseMem)
      set c13 :=
          { c12 with
            pc := c12.pc + 1,
            data := c12.data.set s5 (RAMBinOp.shiftRight.eval (c12.data.regs s5) (c12.data.regs s6)),
            time := c12.time + 1 }
      have h13 : p[c13.pc]? = some (.const s6 1) := hSlice 13 (by decide)
      have e13 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h13 hFit1
        (by dsimp [c13, c12, c11, c10, c9]; omega)
        (mem_card_of_subset_bound htch11 hBaseCard) (hMemMono _ _ htch11 hBaseMem)
      set c14 := { c13 with pc := c13.pc + 1, data := c13.data.set s6 1, time := c13.time + 1 }
      have hs3_14 : c14.data.regs s3 = i := by
        simp [c14, c13, c12, c11, c10, c9, RAMData.set, hs3]
      have hs6_14 : c14.data.regs s6 = 1 := by simp [c14, RAMData.set]
      have h14 : p[c14.pc]? = some (.bin .add s6 s3 s6) := hSlice 14 (by decide)
      have e14 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h14
        (by dsimp [RAMBinOp.eval]; rw [hs3_14, hs6_14]; exact hFitI1)
        (by dsimp [c14, c13, c12, c11, c10, c9]; omega)
        (mem_card_of_subset_bound htch11 hBaseCard) (hMemMono _ _ htch11 hBaseMem)
      set c15 :=
          { c14 with
            pc := c14.pc + 1,
            data := c14.data.set s6 (RAMBinOp.add.eval (c14.data.regs s3) (c14.data.regs s6)),
            time := c14.time + 1 }
      have hs6_15 : c15.data.regs s6 = i + 1 := by
        simp [c15, RAMData.set, RAMBinOp.eval, hs3_14, hs6_14]
      have hs2_15 : c15.data.regs s2 = m := by
        simp [c15, c14, c13, c12, c11, c10, c9, RAMData.set, hs2]
      have hs0_15 : c15.data.regs s0 = outPtr := by
        simp [c15, c14, c13, c12, c11, c10, c9, RAMData.set, hs0]
      have hs1_15 : c15.data.regs s1 = totalLen - k := by
        simp [c15, c14, c13, c12, c11, c10, c9, RAMData.set, hs1]
      have hs3_15 : c15.data.regs s3 = i := by
        simp [c15, RAMData.set, hs3_14]
      have hs4_15 : c15.data.regs s4 = outPtr + i := by
        simp [c15, c14, c13, c12, c11, c10, RAMData.set]
      have hs5_15 : c15.data.regs s5 = mem₀ (outPtr + i) >>> k := by
        simp [c15, c14, c13, RAMData.set, RAMBinOp.eval, hs5_12, hs6_12]
      have hEmb15 : ∀ j : Fin r, c15.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
        simp [c15, c14, c13, c12, c11, c10, c9, RAMData.set]
      have h15 : p[c15.pc]? = some (.branch (.lt s6 s2) (basePC + 17)) := hSlice 15 (by decide)
      have e15 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK) h15
        (by dsimp [c15, c14, c13, c12, c11, c10, c9]; omega)
        (mem_card_of_subset_bound htch11 hBaseCard) (hMemMono _ _ htch11 hBaseMem)
      have ePre := ((((((e7.trans e9).trans e10).trans e11).trans e12).trans e13).trans e14).trans e15
      -- Merge both branches (`i + 1 < m` vs `i + 1 = m`) at `pc = basePC + 24`!
      have hTo24 : ∃ (k24 : ℕ) (c24 : RAMCfg (r + 8)),
          k24 ≤ 16 ∧
          PureExec w T S memOK p k24 c c24 ∧
          c24.pc = basePC + 24 ∧
          c24.data.regs s0 = outPtr ∧
          c24.data.regs s1 = totalLen - k ∧
          c24.data.regs s2 = m ∧
          c24.data.regs s3 = i ∧
          c24.data.regs s4 = outPtr + i ∧
          c24.data.regs s5 = shiftedWord w k m mem₀ outPtr i ∧
          c24.data.mem = c.data.mem ∧
          (∀ j : Fin r, c24.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
          c24.time = c.time + k24 ∧
          c24.queries = c.queries ∧
          c24.touched ⊆ touchedBase := by
        by_cases hNextLt : i + 1 < m
        · have hCond : c15.data.regs s6 < c15.data.regs s2 := by rw [hs6_15, hs2_15]; exact hNextLt
          simp only [hCond, ↓reduceIte] at ePre
          set c17 := { c15 with pc := basePC + 17, time := c15.time + 1 }
          have h17 : p[c17.pc]? = some (.bin .add s7 s0 s6) := hSlice 17 (by decide)
          have hFitOI1 : Fits w (outPtr + (i + 1)) := lt_of_le_of_lt (by omega) hFitOutM
          have e17 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h17
            (by dsimp [c17, RAMBinOp.eval]; rw [hs0_15, hs6_15]; exact hFitOI1)
            (by dsimp [c17, c15, c14, c13, c12, c11, c10, c9]; omega)
            (mem_card_of_subset_bound htch11 hBaseCard) (hMemMono _ _ htch11 hBaseMem)
          set c18 :=
              { c17 with
                pc := c17.pc + 1,
                data := c17.data.set s7 (RAMBinOp.add.eval (c17.data.regs s0) (c17.data.regs s6)),
                time := c17.time + 1 }
          have hs7_18 : c18.data.regs s7 = outPtr + (i + 1) := by
            simp [c18, c17, RAMData.set, RAMBinOp.eval, hs0_15, hs6_15]
          have h18 : p[c18.pc]? = some (.load s7 s7) := hSlice 18 (by decide)
          have e18 := pureExec_load (w := w) (T := T) (S := S) (memOK := memOK) h18
            (by dsimp [c18, c17, c15, c14, c13, c12, c11, c10, c9]; omega)
            (mem_card_of_subset_bound htch11 hBaseCard) (hMemMono _ _ htch11 hBaseMem)
          have htch19 : insert (c18.data.regs s7) c18.touched ⊆ touchedBase := by
            rw [hs7_18]
            exact Finset.insert_subset_iff.mpr
              ⟨hIcoSub (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), htch11⟩
          set c19 :=
              { c18 with
                pc := c18.pc + 1,
                data := c18.data.set s7 (c18.data.mem (c18.data.regs s7)),
                time := c18.time + 1, touched := insert (c18.data.regs s7) c18.touched }
          have hs7_19 : c19.data.regs s7 = mem₀ (outPtr + i + 1) := by
            simp only [c19, RAMData.set, Function.update_self, hs7_18]
            have hmem : c18.data.mem (outPtr + (i + 1)) = mem₀ (outPtr + (i + 1)) :=
              hRest _ (Or.inr (by omega))
            simpa [Nat.add_assoc] using hmem
          have h19 : p[c19.pc]? = some (.const s6 (2 ^ k - 1)) := hSlice 19 (by decide)
          have e19 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h19 hFitK
            (by dsimp [c19, c18, c17, c15, c14, c13, c12, c11, c10, c9]; omega)
            (mem_card_of_subset_bound htch19 hBaseCard) (hMemMono _ _ htch19 hBaseMem)
          set c20 :=
              { c19 with
                pc := c19.pc + 1, data := c19.data.set s6 (2 ^ k - 1),
                time := c19.time + 1 }
          have hs7_20 : c20.data.regs s7 = mem₀ (outPtr + i + 1) := by
            simp [c20, RAMData.set, hs7_19]
          have hs6_20 : c20.data.regs s6 = 2 ^ k - 1 := by simp [c20, RAMData.set]
          have hAndLt : mem₀ (outPtr + i + 1) &&& (2 ^ k - 1) < 2 ^ k :=
            Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
          have hFitAnd : Fits w (mem₀ (outPtr + i + 1) &&& (2 ^ k - 1)) :=
            lt_of_lt_of_le hAndLt (Nat.pow_le_pow_right (by decide) hkw.le)
          have h20 : p[c20.pc]? = some (.bin .and s7 s7 s6) := hSlice 20 (by decide)
          have e20 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h20
            (by dsimp [RAMBinOp.eval]; rw [hs7_20, hs6_20]; exact hFitAnd)
            (by dsimp [c20, c19, c18, c17, c15, c14, c13, c12, c11, c10, c9]; omega)
            (mem_card_of_subset_bound htch19 hBaseCard) (hMemMono _ _ htch19 hBaseMem)
          set c21 :=
              { c20 with
                pc := c20.pc + 1,
                data := c20.data.set s7 (RAMBinOp.and.eval (c20.data.regs s7) (c20.data.regs s6)),
                time := c20.time + 1 }
          have h21 : p[c21.pc]? = some (.const s6 (w - k)) := hSlice 21 (by decide)
          have e21 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h21 hFitWK
            (by dsimp [c21, c20, c19, c18, c17, c15, c14, c13, c12, c11, c10, c9]; omega)
            (mem_card_of_subset_bound htch19 hBaseCard) (hMemMono _ _ htch19 hBaseMem)
          set c22 :=
              { c21 with
                pc := c21.pc + 1, data := c21.data.set s6 (w - k),
                time := c21.time + 1 }
          have hs7_22 : c22.data.regs s7 = mem₀ (outPtr + i + 1) &&& (2 ^ k - 1) := by
            simp [c22, c21, RAMData.set, RAMBinOp.eval, hs7_20, hs6_20]
          have hs6_22 : c22.data.regs s6 = w - k := by simp [c22, RAMData.set]
          have hFitShl : Fits w ((mem₀ (outPtr + i + 1) &&& (2 ^ k - 1)) <<< (w - k)) := by
            rw [Fits, Nat.shiftLeft_eq]
            have hmul := Nat.mul_lt_mul_of_pos_right hAndLt (Nat.two_pow_pos (w - k))
            rw [← Nat.pow_add, Nat.add_sub_cancel' hkw.le] at hmul
            exact hmul
          have h22 : p[c22.pc]? = some (.bin .shiftLeft s7 s7 s6) := hSlice 22 (by decide)
          have e22 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h22
            (by dsimp [RAMBinOp.eval]; rw [hs7_22, hs6_22]; exact hFitShl)
            (by dsimp [c22, c21, c20, c19, c18, c17, c15, c14, c13, c12, c11, c10, c9]; omega)
            (mem_card_of_subset_bound htch19 hBaseCard) (hMemMono _ _ htch19 hBaseMem)
          set c23 :=
              { c22 with
                pc := c22.pc + 1,
                data := c22.data.set s7 (RAMBinOp.shiftLeft.eval (c22.data.regs s7) (c22.data.regs s6)),
                time := c22.time + 1 }
          have hs5_23 : c23.data.regs s5 = mem₀ (outPtr + i) >>> k := by
            simp [c23, c22, c21, c20, c19, c18, c17, RAMData.set, hs5_15]
          have hs7_23 : c23.data.regs s7 = (mem₀ (outPtr + i + 1) &&& (2 ^ k - 1)) <<< (w - k) := by
            simp [c23, RAMData.set, RAMBinOp.eval, hs7_22, hs6_22]
          have h23 : p[c23.pc]? = some (.bin .or s5 s5 s7) := hSlice 23 (by decide)
          have e23 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h23
            (by dsimp [RAMBinOp.eval]; rw [hs5_23, hs7_23]
                exact Nat.or_lt_two_pow hFitLo hFitShl)
            (by dsimp [c23, c22, c21, c20, c19, c18, c17, c15, c14, c13, c12, c11, c10, c9]; omega)
            (mem_card_of_subset_bound htch19 hBaseCard) (hMemMono _ _ htch19 hBaseMem)
          refine ⟨15, _, by decide, ((((((ePre.trans e17).trans e18).trans e19).trans e20).trans e21).trans e22).trans e23,
            rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, rfl, htch19⟩
          · simp [c23, c22, c21, c20, c19, c18, c17, RAMData.set, hs0_15]
          · simp [c23, c22, c21, c20, c19, c18, c17, RAMData.set, hs1_15]
          · simp [c23, c22, c21, c20, c19, c18, c17, RAMData.set, hs2_15]
          · simp [c23, c22, c21, c20, c19, c18, c17, RAMData.set, hs3_15]
          · simp [c23, c22, c21, c20, c19, c18, c17, RAMData.set, hs4_15]
          · simp [shiftedWord, hNextLt, RAMData.set, RAMBinOp.eval, hs5_23, hs7_23]
          · intro j
            simp [c23, c22, c21, c20, c19, c18, c17, RAMData.set, hEmb15 j]
        · have hCond : ¬ c15.data.regs s6 < c15.data.regs s2 := by rw [hs6_15, hs2_15]; exact hNextLt
          simp only [hCond, ↓reduceIte] at ePre
          set c16 := { c15 with pc := c15.pc + 1, time := c15.time + 1 }
          have h16 : p[c16.pc]? = some (.jump (basePC + 24)) := hSlice 16 (by decide)
          have e16 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) h16
            (by dsimp [c16, c15, c14, c13, c12, c11, c10, c9]; omega)
            (mem_card_of_subset_bound htch11 hBaseCard) (hMemMono _ _ htch11 hBaseMem)
          exact ⟨9, _, by decide, ePre.trans e16, rfl, hs0_15, hs1_15, hs2_15, hs3_15, hs4_15,
            by dsimp [c16]; simp [shiftedWord, hNextLt, hs5_15], rfl, hEmb15,
            by dsimp [c16, c15, c14, c13, c12, c11, c10, c9], rfl, htch11⟩
      obtain ⟨k24, c24, hk24, e24, hpc24, hs0_24, hs1_24, hs2_24, hs3_24, hs4_24, hs5_24,
        hmem24, hemb24, htime24, hq24, htch24⟩ := hTo24
      have h24 : p[c24.pc]? = some (.store s4 s5) := by rw [hpc24]; exact hSlice 24 (by decide)
      have eStore := pureExec_store (w := w) (T := T) (S := S) (memOK := memOK) h24
        (by omega) (mem_card_of_subset_bound htch24 hBaseCard) (hMemMono _ _ htch24 hBaseMem)
      have htch25 : insert (c24.data.regs s4) c24.touched ⊆ touchedBase := by
        rw [hs4_24]
        exact Finset.insert_subset_iff.mpr
          ⟨hIcoSub (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), htch24⟩
      set c25 :=
          { c24 with
            pc := c24.pc + 1,
            data := ⟨c24.data.regs, Function.update c24.data.mem (c24.data.regs s4) (c24.data.regs s5)⟩,
            time := c24.time + 1, touched := insert (c24.data.regs s4) c24.touched }
      have h25 : p[c25.pc]? = some (.const s6 1) := by
        have : c25.pc = basePC + 25 := by dsimp [c25]; omega
        rw [this]; exact hSlice 25 (by decide)
      have e25 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h25 hFit1
        (by dsimp [c25]; omega)
        (mem_card_of_subset_bound htch25 hBaseCard) (hMemMono _ _ htch25 hBaseMem)
      set c26 := { c25 with pc := c25.pc + 1, data := c25.data.set s6 1, time := c25.time + 1 }
      have hs3_26 : c26.data.regs s3 = i := by
        simp [c26, c25, RAMData.set, hs3_24]
      have hs6_26 : c26.data.regs s6 = 1 := by simp [c26, RAMData.set]
      have h26 : p[c26.pc]? = some (.bin .add s3 s3 s6) := by
        have : c26.pc = basePC + 26 := by dsimp [c26, c25]; omega
        rw [this]; exact hSlice 26 (by decide)
      have e26 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h26
        (by dsimp [RAMBinOp.eval]; rw [hs3_26, hs6_26]; exact hFitI1)
        (by dsimp [c26, c25]; omega)
        (mem_card_of_subset_bound htch25 hBaseCard) (hMemMono _ _ htch25 hBaseMem)
      set c27 :=
          { c26 with
            pc := c26.pc + 1,
            data := c26.data.set s3 (RAMBinOp.add.eval (c26.data.regs s3) (c26.data.regs s6)),
            time := c26.time + 1 }
      have h27 : p[c27.pc]? = some (.jump (basePC + 7)) := by
        have : c27.pc = basePC + 27 := by dsimp [c27, c26, c25]; omega
        rw [this]; exact hSlice 27 (by decide)
      have e27 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) h27
        (by dsimp [c27, c26, c25]; omega)
        (mem_card_of_subset_bound htch25 hBaseCard) (hMemMono _ _ htch25 hBaseMem)
      set cNext := { c27 with pc := basePC + 7, time := c27.time + 1 }
      have hIter : PureExec w T S memOK p (k24 + 4) c cNext := by
        have := (((e24.trans eStore).trans e25).trans e26).trans e27
        simpa [Nat.add_assoc] using this
      obtain ⟨stepsRest, cEnd, hStepsRest, eRest, hpcE, hs0E, hs1E, hembE, htimeE, hqE, htchE,
        hDoneE, hRestE⟩ :=
        ih (i + 1) cNext (by omega) rfl
          (by simp [cNext, c27, c26, c25, RAMData.set, hs0_24])
          (by simp [cNext, c27, c26, c25, RAMData.set, hs1_24])
          (by simp [cNext, c27, c26, c25, RAMData.set, hs2_24])
          (by simp [cNext, c27, RAMData.set, RAMBinOp.eval, hs3_26, hs6_26])
          htch25 (by dsimp [cNext, c27, c26, c25]; omega)
          (fun j hj => by
            simp only [cNext, c27, c26, c25, RAMData.set, hs4_24, hs5_24]
            by_cases hji : j = i
            · subst hji; simp
            · have hne : outPtr + j ≠ outPtr + i := by omega
              simp only [Function.update_of_ne hne, hmem24]
              exact hDone j (by omega))
          (fun a ha => by
            simp only [cNext, c27, c26, c25, RAMData.set, hs4_24]
            have hne : a ≠ outPtr + i := by omega
            rw [Function.update_of_ne hne, hmem24]
            exact hRest a (by omega))
      refine ⟨(k24 + 4) + stepsRest, cEnd, by omega, hIter.trans eRest, hpcE, hs0E, hs1E,
        fun j => (hembE j).trans ?_, by dsimp [cNext, c27, c26, c25] at htimeE; omega,
        hqE.trans hq24, htchE, hDoneE, hRestE⟩
      simp [cNext, c27, c26, c25, RAMData.set, hemb24 j]

/-- Complete `PureExec` specification of `shiftPrefixCode w k basePC` (`≤ 20 * m + 9` steps). -/
theorem shiftPrefixCode_exec {r w k basePC T S : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 28, p[basePC + j]? = (shiftPrefixCode (r := r) w k basePC)[j]?)
    (hk : 0 < k) (hkw : k < w)
    (outPtr : ℕ) (bs : List Bool) (hkl : k ≤ bs.length)
    (c : RAMCfg (r + 8)) (touchedBase : Finset ℕ)
    (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hIcoSub : Finset.Ico outPtr (outPtr + wordsFor w bs.length) ⊆ touchedBase)
    (htch : c.touched ⊆ touchedBase)
    (hpc : c.pc = basePC) (hs0 : c.data.regs s0 = outPtr) (hs1 : c.data.regs s1 = bs.length)
    (hMem : ∀ i < wordsFor w bs.length, c.data.mem (outPtr + i) = (packBits w bs).getD i 0)
    (hFitK : Fits w (2 ^ k - 1)) (hFitW : Fits w w)
    (hFitLen : Fits w (bs.length + w - 1)) (hFitOutM : Fits w (outPtr + wordsFor w bs.length))
    (hTime : c.time + 20 * wordsFor w bs.length + 9 ≤ T) :
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ 20 * wordsFor w bs.length + 9 ∧
      PureExec w T S memOK p steps c c' ∧
      c'.pc = basePC + 28 ∧
      c'.data.regs s0 = outPtr ∧
      c'.data.regs s1 = bs.length - k ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + steps ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ touchedBase ∧
      unpackWords w c'.data.mem outPtr (bs.length - k) = bs.drop k ∧
      (∀ a, a < outPtr ∨ outPtr + wordsFor w bs.length ≤ a → c'.data.mem a = c.data.mem a) := by
  have hw0 : 0 < w := by omega
  have hFitW1 : Fits w (w - 1) := lt_of_le_of_lt (by omega) hFitW
  have hFitk : Fits w k := lt_trans hkw hFitW
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFitLenSub : Fits w (bs.length - k) := lt_of_le_of_lt (by omega) hFitLen
  have hFitM : Fits w (wordsFor w bs.length) := lt_of_le_of_lt (by omega) hFitOutM
  have h0 : p[c.pc]? = some (.const s3 (w - 1)) := by rw [hpc]; exact hSlice 0 (by decide)
  have e0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h0 hFitW1
    (by omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
  set c1 := { c with pc := c.pc + 1, data := c.data.set s3 (w - 1), time := c.time + 1 }
  have hs1_1 : c1.data.regs s1 = bs.length := by
    simp [c1, RAMData.set, hs1]
  have hs3_1 : c1.data.regs s3 = w - 1 := by simp [c1, RAMData.set]
  have h1 : p[c1.pc]? = some (.bin .add s2 s1 s3) := by
    have : c1.pc = basePC + 1 := by dsimp [c1]; omega
    rw [this]; exact hSlice 1 (by decide)
  have e1 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h1
    (by dsimp [RAMBinOp.eval]; rw [hs1_1, hs3_1]; simpa [Nat.add_sub_assoc hw0] using hFitLen)
    (by dsimp [c1]; omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
  set c2 :=
      { c1 with
        pc := c1.pc + 1,
        data := c1.data.set s2 (RAMBinOp.add.eval (c1.data.regs s1) (c1.data.regs s3)),
        time := c1.time + 1 }
  have h2 : p[c2.pc]? = some (.const s3 w) := by
    have : c2.pc = basePC + 2 := by dsimp [c2, c1]; omega
    rw [this]; exact hSlice 2 (by decide)
  have e2 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h2 hFitW
    (by dsimp [c2, c1]; omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
  set c3 := { c2 with pc := c2.pc + 1, data := c2.data.set s3 w, time := c2.time + 1 }
  have hs2_3 : c3.data.regs s2 = bs.length + (w - 1) := by
    simp [c3, c2, RAMData.set, RAMBinOp.eval, hs1_1, hs3_1]
  have hs3_3 : c3.data.regs s3 = w := by simp [c3, RAMData.set]
  have hDivEq : (bs.length + (w - 1)) / w = wordsFor w bs.length := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; congr 1; omega
  have h3 : p[c3.pc]? = some (.bin .div s2 s2 s3) := by
    have : c3.pc = basePC + 3 := by dsimp [c3, c2, c1]; omega
    rw [this]; exact hSlice 3 (by decide)
  have e3 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h3
    (by dsimp [RAMBinOp.eval]; rw [hs2_3, hs3_3, hDivEq]; exact hFitM)
    (by dsimp [c3, c2, c1]; omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
  set c4 :=
      { c3 with
        pc := c3.pc + 1,
        data := c3.data.set s2 (RAMBinOp.div.eval (c3.data.regs s2) (c3.data.regs s3)),
        time := c3.time + 1 }
  have h4 : p[c4.pc]? = some (.const s3 k) := by
    have : c4.pc = basePC + 4 := by dsimp [c4, c3, c2, c1]; omega
    rw [this]; exact hSlice 4 (by decide)
  have e4 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h4 hFitk
    (by dsimp [c4, c3, c2, c1]; omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
  set c5 := { c4 with pc := c4.pc + 1, data := c4.data.set s3 k, time := c4.time + 1 }
  have hs1_5 : c5.data.regs s1 = bs.length := by
    simp [c5, c4, c3, c2, c1, RAMData.set, hs1]
  have hs3_5 : c5.data.regs s3 = k := by simp [c5, RAMData.set]
  have h5 : p[c5.pc]? = some (.bin .sub s1 s1 s3) := by
    have : c5.pc = basePC + 5 := by dsimp [c5, c4, c3, c2, c1]; omega
    rw [this]; exact hSlice 5 (by decide)
  have e5 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h5
    (by dsimp [RAMBinOp.eval]; rw [hs1_5, hs3_5]; exact hFitLenSub)
    (by dsimp [c5, c4, c3, c2, c1]; omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
  set c6 :=
      { c5 with
        pc := c5.pc + 1,
        data := c5.data.set s1 (RAMBinOp.sub.eval (c5.data.regs s1) (c5.data.regs s3)),
        time := c5.time + 1 }
  have h6 : p[c6.pc]? = some (.const s3 0) := by
    have : c6.pc = basePC + 6 := by dsimp [c6, c5, c4, c3, c2, c1]; omega
    rw [this]; exact hSlice 6 (by decide)
  have e6 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h6 hFit0
    (by dsimp [c6, c5, c4, c3, c2, c1]; omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
  set c7 := { c6 with pc := c6.pc + 1, data := c6.data.set s3 0, time := c6.time + 1 }
  have ePre : PureExec w T S memOK p 7 c c7 :=
    (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6
  obtain ⟨stepsL, c', hStepsL, eLoop, hpc', hs0', hs1', hemb', htime', hq', htch', hDone, hRest⟩ :=
    shiftPrefixLoop_exec (T := T) hMemMono p hSlice hk hkw outPtr bs.length (wordsFor w bs.length)
      c.data.mem touchedBase hBaseCard hBaseMem hIcoSub hFitK hFitW hFitOutM
      (fun j hj => by rw [hMem j hj]; exact packBits_getD_lt_two_pow hw0 bs j)
      (wordsFor w bs.length) 0 c7 (Nat.zero_add _)
      (by dsimp [c7, c6, c5, c4, c3, c2, c1]; omega)
      (by simp [c7, c6, c5, c4, c3, c2, c1, RAMData.set, hs0])
      (by simp [c7, c6, RAMData.set, RAMBinOp.eval, hs1_5, hs3_5])
      (by simp [c7, c6, c5, c4, RAMData.set, RAMBinOp.eval, hs2_3, hs3_3, hDivEq])
      (by simp [c7, RAMData.set])
      htch (by dsimp [c7, c6, c5, c4, c3, c2, c1]; omega)
      (fun _ h => by omega) (fun _ _ => rfl)
  refine ⟨7 + stepsL, c', by omega, ePre.trans eLoop, hpc', hs0', hs1',
    fun j => (hemb' j).trans (by simp [c7, c6, c5, c4, c3, c2, c1, RAMData.set]),
    by dsimp [c7, c6, c5, c4, c3, c2, c1] at htime'; omega, hq', htch',
    unpackWords_shifted hk hkw c.data.mem c'.data.mem outPtr bs hkl hMem hDone, hRest⟩

end ShiftPrefixExec

/-! ## §3. `scanSmCorrCode` & `corrHandlerCode` Execution Proofs -/

section ScanSmCorrExec

private theorem scanSmCorrLoop_exec {r w basePC corrPC fallPC T S : ℕ}
    {memOK : Finset ℕ → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 20, p[basePC + j]? = (scanSmCorrCode (r := r) w basePC corrPC fallPC)[j]?)
    (hw64 : 64 ≤ w) (i : ℕ) (tail : List Bool) (bs : List Bool)
    (hbs : bs = true :: BitCodec.encode i ++ tail) (htail : 0 < tail.length)
    (hFitLen : Fits w bs.length)
    (hFitW : Fits w w)
    (c0 : RAMCfg (r + 8)) (hCard : c0.touched.card ≤ S) (hMemOK : memOK c0.touched)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c0.touched)
    (hMem : ∀ j < wordsFor w bs.length, c0.data.mem (1 + j) = (packBits w bs).getD j 0) :
    ∀ (d idx : ℕ) (c : RAMCfg (r + 8)),
      idx + d = (natToBits i).length →
      c.pc = basePC + 4 →
      c.data.regs s0 = 1 + 2 * idx →
      c.data.regs s1 = w →
      c.data.regs s2 = 1 →
      c.data.regs s3 = 2 →
      c.data.mem = c0.data.mem →
      c.touched = c0.touched →
      c.time + 8 * (d + 1) ≤ T →
      ∃ c' : RAMCfg (r + 8),
        PureExec w T S memOK p (8 * (d + 1)) c c' ∧
        c'.pc = basePC + 12 ∧
        c'.data.regs s0 = 1 + (BitCodec.encode i).length ∧
        c'.data.regs s1 = w ∧
        c'.data.regs s2 = 1 ∧
        c'.data.regs s3 = 2 ∧
        c'.data.mem = c0.data.mem ∧
        c'.touched = c0.touched ∧
        (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
        c'.time = c.time + 8 * (d + 1) ∧
        c'.queries = c.queries := by
  have hw0 : 0 < w := by omega
  obtain ⟨hPair1, hPair0, hILen⟩ := natEncode_pair_bit i tail
  have hbsLen : bs.length = 1 + (2 * (natToBits i).length + 2) + tail.length := by
    rw [hbs]; simp [hILen]; omega
  intro d
  induction d with
  | zero =>
      intro idx c hidx hpc hs0 hs1 hs2 hs3 hmem htch htime
      have hidxEq : idx = (natToBits i).length := by omega
      subst hidxEq
      have hPosLt : 1 + 2 * (natToBits i).length < bs.length := by omega
      have hPosNext : 1 + 2 * (natToBits i).length + 2 < bs.length := by omega
      have hDivLt : (1 + 2 * (natToBits i).length) / w < wordsFor w bs.length := by
        unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
        apply Nat.div_lt_of_lt_mul
        have h1 := Nat.div_add_mod (bs.length + w - 1) w
        have h2 := Nat.mod_lt (bs.length + w - 1) hw0
        omega
      have hFitDiv : Fits w ((1 + 2 * (natToBits i).length) / w) :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hPosLt hFitLen)
      have hFitAddr : Fits w ((1 + 2 * (natToBits i).length) / w + 1) := by
        have hle := Nat.div_le_self (1 + 2 * (natToBits i).length) w
        exact lt_of_le_of_lt (by omega) (lt_trans hPosNext hFitLen)
      have hFitMod : Fits w ((1 + 2 * (natToBits i).length) % w) :=
        lt_trans (Nat.mod_lt _ hw0) hFitW
      have hFitNext : Fits w (1 + 2 * (natToBits i).length + 2) := lt_trans hPosNext hFitLen
      have h4 : p[c.pc]? = some (.bin .div s4 s0 s1) := by rw [hpc]; exact hSlice 4 (by decide)
      have e4 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h4
        (by dsimp [RAMBinOp.eval]; rw [hs0, hs1]; exact hFitDiv) (by omega)
        (htch ▸ hCard) (htch ▸ hMemOK)
      set c5 :=
          { c with
            pc := c.pc + 1, data := c.data.set s4 ((1 + 2 * (natToBits i).length) / w),
            time := c.time + 1 }
      have hEq5 :
          { c with
            pc := c.pc + 1,
            data := c.data.set s4 (RAMBinOp.div.eval (c.data.regs s0) (c.data.regs s1)),
            time := c.time + 1 } = c5 := by simp [c5, RAMBinOp.eval, hs0, hs1]
      rw [hEq5] at e4
      have hs2_5 : c5.data.regs s2 = 1 := by
        simp [c5, RAMData.set, hs2]
      have h5 : p[c5.pc]? = some (.bin .add s4 s4 s2) := by
        have : c5.pc = basePC + 5 := by dsimp [c5]; omega
        rw [this]; exact hSlice 5 (by decide)
      have e5 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h5
        (by dsimp [RAMBinOp.eval]; rw [hs2_5]; simp [c5, RAMData.set, hFitAddr])
        (by dsimp [c5]; omega) (htch ▸ hCard) (htch ▸ hMemOK)
      set c6 :=
          { c5 with
            pc := c5.pc + 1,
            data := c5.data.set s4 (RAMBinOp.add.eval (c5.data.regs s4) (c5.data.regs s2)),
            time := c5.time + 1 }
      have hs4_6 : c6.data.regs s4 = 1 + (1 + 2 * (natToBits i).length) / w := by
        simp [c6, c5, RAMData.set, RAMBinOp.eval, hs2, Nat.add_comm]
      have h6 : p[c6.pc]? = some (.load s5 s4) := by
        have : c6.pc = basePC + 6 := by dsimp [c6, c5]; omega
        rw [this]; exact hSlice 6 (by decide)
      have e6 := pureExec_load (w := w) (T := T) (S := S) (memOK := memOK) h6
        (by dsimp [c6, c5]; omega) (htch ▸ hCard) (htch ▸ hMemOK)
      have htch6 : insert (c6.data.regs s4) c6.touched = c0.touched := by
        rw [hs4_6, show c6.touched = c0.touched from htch]
        exact Finset.insert_eq_of_mem (hInTch (Finset.mem_range.mpr (by omega)))
      set c7 :=
          { c6 with
            pc := c6.pc + 1,
            data := c6.data.set s5 (c6.data.mem (c6.data.regs s4)),
            time := c6.time + 1, touched := insert (c6.data.regs s4) c6.touched }
      have hs5_7 : c7.data.regs s5 = (packBits w bs).getD ((1 + 2 * (natToBits i).length) / w) 0 := by
        simp only [c7, RAMData.set, Function.update_self, hs4_6]
        exact (congrFun hmem _).trans (hMem _ hDivLt)
      have hs0_7 : c7.data.regs s0 = 1 + 2 * (natToBits i).length := by
        simp [c7, c6, c5, RAMData.set, hs0]
      have hs1_7 : c7.data.regs s1 = w := by
        simp [c7, c6, c5, RAMData.set, hs1]
      have h7 : p[c7.pc]? = some (.bin .mod s6 s0 s1) := by
        have : c7.pc = basePC + 7 := by dsimp [c7, c6, c5]; omega
        rw [this]; exact hSlice 7 (by decide)
      have htch7 : c7.touched = c0.touched := htch6
      have hCard7 : c7.touched.card ≤ S := htch7 ▸ hCard
      have hMem7 : memOK c7.touched := htch7 ▸ hMemOK
      have e7 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h7
        (by dsimp [RAMBinOp.eval]; rw [hs0_7, hs1_7]; exact hFitMod)
        (by dsimp [c7, c6, c5]; omega) hCard7 hMem7
      set c8 :=
          { c7 with
            pc := c7.pc + 1,
            data := c7.data.set s6 (RAMBinOp.mod.eval (c7.data.regs s0) (c7.data.regs s1)),
            time := c7.time + 1 }
      have hs5_8 : c8.data.regs s5 = (packBits w bs).getD ((1 + 2 * (natToBits i).length) / w) 0 := by
        simp [c8, RAMData.set, hs5_7]
      have hs6_8 : c8.data.regs s6 = (1 + 2 * (natToBits i).length) % w := by
        simp [c8, RAMData.set, RAMBinOp.eval, hs0_7, hs1_7]
      have hFitShr : Fits w (c8.data.regs s5 >>> c8.data.regs s6) := by
        rw [Fits, Nat.shiftRight_eq_div_pow, hs5_8]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) (packBits_getD_lt_two_pow hw0 bs _)
      have h8 : p[c8.pc]? = some (.bin .shiftRight s5 s5 s6) := by
        have : c8.pc = basePC + 8 := by dsimp [c8, c7, c6, c5]; omega
        rw [this]; exact hSlice 8 (by decide)
      have e8 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h8 hFitShr
        (by dsimp [c8, c7, c6, c5]; omega) hCard7 hMem7
      set c9 :=
          { c8 with
            pc := c8.pc + 1,
            data := c8.data.set s5 (RAMBinOp.shiftRight.eval (c8.data.regs s5) (c8.data.regs s6)),
            time := c8.time + 1 }
      have hs2_9 : c9.data.regs s2 = 1 := by
        simp [c9, c8, c7, c6, c5, RAMData.set, hs2]
      have hBitEq : (c9.data.regs s5 &&& 1) = 0 := by
        have htb : ((packBits w bs).getD ((1 + 2 * (natToBits i).length) / w) 0).testBit
            ((1 + 2 * (natToBits i).length) % w) = false := by
          rw [testBit_packBits_getD hw0, hbs]
          have hIdx : 1 + 2 * (natToBits i).length = 2 * (natToBits i).length + 1 := by omega
          rw [hIdx]
          simpa using hPair0
        have h9s5 : c9.data.regs s5 =
            ((packBits w bs).getD ((1 + 2 * (natToBits i).length) / w) 0) >>>
              ((1 + 2 * (natToBits i).length) % w) := by
          simp [c9, RAMData.set, RAMBinOp.eval, hs5_8, hs6_8]
        rw [h9s5]
        have hAnd : ∀ n, (n &&& 1) = if n.testBit 0 then 1 else 0 := fun n => by
          rw [Nat.and_one_is_mod, Nat.testBit_zero]
          cases Nat.mod_two_eq_zero_or_one n with
          | inl h => simp [h]
          | inr h => simp [h]
        rw [hAnd, Nat.testBit_shiftRight, Nat.add_zero, htb]; rfl
      have h9 : p[c9.pc]? = some (.bin .and s5 s5 s2) := by
        have : c9.pc = basePC + 9 := by dsimp [c9, c8, c7, c6, c5]; omega
        rw [this]; exact hSlice 9 (by decide)
      have e9 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h9
        (by dsimp [RAMBinOp.eval]; rw [hs2_9, hBitEq]; exact Nat.two_pow_pos w)
        (by dsimp [c9, c8, c7, c6, c5]; omega) hCard7 hMem7
      set c10 :=
          { c9 with
            pc := c9.pc + 1,
            data := c9.data.set s5 (RAMBinOp.and.eval (c9.data.regs s5) (c9.data.regs s2)),
            time := c9.time + 1 }
      have hs0_10 : c10.data.regs s0 = 1 + 2 * (natToBits i).length := by
        simp [c10, c9, c8, RAMData.set, hs0_7]
      have hs3_10 : c10.data.regs s3 = 2 := by
        simp [c10, c9, c8, c7, c6, c5, RAMData.set, hs3]
      have h10 : p[c10.pc]? = some (.bin .add s0 s0 s3) := by
        have : c10.pc = basePC + 10 := by dsimp [c10, c9, c8, c7, c6, c5]; omega
        rw [this]; exact hSlice 10 (by decide)
      have e10 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h10
        (by dsimp [RAMBinOp.eval]; rw [hs0_10, hs3_10]; exact hFitNext)
        (by dsimp [c10, c9, c8, c7, c6, c5]; omega) hCard7 hMem7
      set c11 :=
          { c10 with
            pc := c10.pc + 1,
            data := c10.data.set s0 (RAMBinOp.add.eval (c10.data.regs s0) (c10.data.regs s3)),
            time := c10.time + 1 }
      have hs5_11 : c11.data.regs s5 = 0 := by
        simp [c11, c10, RAMData.set, RAMBinOp.eval, hs2_9, hBitEq]
      have hs2_11 : c11.data.regs s2 = 1 := by
        simp [c11, c10, RAMData.set, hs2_9]
      have h11 : p[c11.pc]? = some (.branch (.eq s5 s2) (basePC + 4)) := by
        have : c11.pc = basePC + 11 := by dsimp [c11, c10, c9, c8, c7, c6, c5]; omega
        rw [this]; exact hSlice 11 (by decide)
      have e11 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) h11
        (by dsimp [c11, c10, c9, c8, c7, c6, c5]; omega) hCard7 hMem7
      have hNe : c11.data.regs s5 ≠ c11.data.regs s2 := by rw [hs5_11, hs2_11]; decide
      simp only [hNe, ↓reduceIte] at e11
      refine ⟨_, ((((((e4.trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11,
        by dsimp [c11, c10, c9, c8, c7, c6, c5]; omega,
        by simp [c11, RAMData.set, RAMBinOp.eval, hs0_10, hs3_10, hILen]; omega,
        by simp [c11, c10, c9, c8, RAMData.set, hs1_7],
        hs2_11,
        by simp [c11, RAMData.set, hs3_10],
        hmem, htch6, fun j => by simp [c11, c10, c9, c8, c7, c6, c5, RAMData.set],
        by dsimp [c11, c10, c9, c8, c7, c6, c5], rfl⟩
  | succ d ih =>
      intro idx c hidx hpc hs0 hs1 hs2 hs3 hmem htch htime
      have hidxLt : idx < (natToBits i).length := by omega
      have hPosLt : 1 + 2 * idx < bs.length := by omega
      have hPosNext : 1 + 2 * idx + 2 < bs.length := by omega
      have hDivLt : (1 + 2 * idx) / w < wordsFor w bs.length := by
        unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
        apply Nat.div_lt_of_lt_mul
        have h1 := Nat.div_add_mod (bs.length + w - 1) w
        have h2 := Nat.mod_lt (bs.length + w - 1) hw0
        omega
      have hFitDiv : Fits w ((1 + 2 * idx) / w) :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hPosLt hFitLen)
      have hFitAddr : Fits w ((1 + 2 * idx) / w + 1) := by
        have hle := Nat.div_le_self (1 + 2 * idx) w
        exact lt_of_le_of_lt (by omega) (lt_trans hPosNext hFitLen)
      have hFitMod : Fits w ((1 + 2 * idx) % w) := lt_trans (Nat.mod_lt _ hw0) hFitW
      have hFitNext : Fits w (1 + 2 * idx + 2) := lt_trans hPosNext hFitLen
      have h4 : p[c.pc]? = some (.bin .div s4 s0 s1) := by rw [hpc]; exact hSlice 4 (by decide)
      have e4 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h4
        (by dsimp [RAMBinOp.eval]; rw [hs0, hs1]; exact hFitDiv) (by omega)
        (htch ▸ hCard) (htch ▸ hMemOK)
      set c5 :=
          { c with
            pc := c.pc + 1, data := c.data.set s4 ((1 + 2 * idx) / w),
            time := c.time + 1 }
      have hEq5 :
          { c with
            pc := c.pc + 1,
            data := c.data.set s4 (RAMBinOp.div.eval (c.data.regs s0) (c.data.regs s1)),
            time := c.time + 1 } = c5 := by simp [c5, RAMBinOp.eval, hs0, hs1]
      rw [hEq5] at e4
      have hs2_5 : c5.data.regs s2 = 1 := by
        simp [c5, RAMData.set, hs2]
      have h5 : p[c5.pc]? = some (.bin .add s4 s4 s2) := by
        have : c5.pc = basePC + 5 := by dsimp [c5]; omega
        rw [this]; exact hSlice 5 (by decide)
      have e5 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h5
        (by dsimp [RAMBinOp.eval]; rw [hs2_5]; simp [c5, RAMData.set, hFitAddr])
        (by dsimp [c5]; omega) (htch ▸ hCard) (htch ▸ hMemOK)
      set c6 :=
          { c5 with
            pc := c5.pc + 1,
            data := c5.data.set s4 (RAMBinOp.add.eval (c5.data.regs s4) (c5.data.regs s2)),
            time := c5.time + 1 }
      have hs4_6 : c6.data.regs s4 = 1 + (1 + 2 * idx) / w := by
        simp [c6, c5, RAMData.set, RAMBinOp.eval, hs2, Nat.add_comm]
      have h6 : p[c6.pc]? = some (.load s5 s4) := by
        have : c6.pc = basePC + 6 := by dsimp [c6, c5]; omega
        rw [this]; exact hSlice 6 (by decide)
      have e6 := pureExec_load (w := w) (T := T) (S := S) (memOK := memOK) h6
        (by dsimp [c6, c5]; omega) (htch ▸ hCard) (htch ▸ hMemOK)
      have htch6 : insert (c6.data.regs s4) c6.touched = c0.touched := by
        rw [hs4_6, show c6.touched = c0.touched from htch]
        exact Finset.insert_eq_of_mem (hInTch (Finset.mem_range.mpr (by omega)))
      set c7 :=
          { c6 with
            pc := c6.pc + 1,
            data := c6.data.set s5 (c6.data.mem (c6.data.regs s4)),
            time := c6.time + 1, touched := insert (c6.data.regs s4) c6.touched }
      have hs5_7 : c7.data.regs s5 = (packBits w bs).getD ((1 + 2 * idx) / w) 0 := by
        simp only [c7, RAMData.set, Function.update_self, hs4_6]
        exact (congrFun hmem _).trans (hMem _ hDivLt)
      have hs0_7 : c7.data.regs s0 = 1 + 2 * idx := by
        simp [c7, c6, c5, RAMData.set, hs0]
      have hs1_7 : c7.data.regs s1 = w := by
        simp [c7, c6, c5, RAMData.set, hs1]
      have h7 : p[c7.pc]? = some (.bin .mod s6 s0 s1) := by
        have : c7.pc = basePC + 7 := by dsimp [c7, c6, c5]; omega
        rw [this]; exact hSlice 7 (by decide)
      have htch7 : c7.touched = c0.touched := htch6
      have hCard7 : c7.touched.card ≤ S := htch7 ▸ hCard
      have hMem7 : memOK c7.touched := htch7 ▸ hMemOK
      have e7 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h7
        (by dsimp [RAMBinOp.eval]; rw [hs0_7, hs1_7]; exact hFitMod)
        (by dsimp [c7, c6, c5]; omega) hCard7 hMem7
      set c8 :=
          { c7 with
            pc := c7.pc + 1,
            data := c7.data.set s6 (RAMBinOp.mod.eval (c7.data.regs s0) (c7.data.regs s1)),
            time := c7.time + 1 }
      have hs5_8 : c8.data.regs s5 = (packBits w bs).getD ((1 + 2 * idx) / w) 0 := by
        simp [c8, RAMData.set, hs5_7]
      have hs6_8 : c8.data.regs s6 = (1 + 2 * idx) % w := by
        simp [c8, RAMData.set, RAMBinOp.eval, hs0_7, hs1_7]
      have hFitShr : Fits w (c8.data.regs s5 >>> c8.data.regs s6) := by
        rw [Fits, Nat.shiftRight_eq_div_pow, hs5_8]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) (packBits_getD_lt_two_pow hw0 bs _)
      have h8 : p[c8.pc]? = some (.bin .shiftRight s5 s5 s6) := by
        have : c8.pc = basePC + 8 := by dsimp [c8, c7, c6, c5]; omega
        rw [this]; exact hSlice 8 (by decide)
      have e8 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h8 hFitShr
        (by dsimp [c8, c7, c6, c5]; omega) hCard7 hMem7
      set c9 :=
          { c8 with
            pc := c8.pc + 1,
            data := c8.data.set s5 (RAMBinOp.shiftRight.eval (c8.data.regs s5) (c8.data.regs s6)),
            time := c8.time + 1 }
      have hs2_9 : c9.data.regs s2 = 1 := by
        simp [c9, c8, c7, c6, c5, RAMData.set, hs2]
      have hBitEq : (c9.data.regs s5 &&& 1) = 1 := by
        have htb : ((packBits w bs).getD ((1 + 2 * idx) / w) 0).testBit ((1 + 2 * idx) % w) = true := by
          rw [testBit_packBits_getD hw0, hbs]
          have hIdx : 1 + 2 * idx = 2 * idx + 1 := by omega
          rw [hIdx]
          simpa using hPair1 idx hidxLt
        have h9s5 : c9.data.regs s5 =
            ((packBits w bs).getD ((1 + 2 * idx) / w) 0) >>> ((1 + 2 * idx) % w) := by
          simp [c9, RAMData.set, RAMBinOp.eval, hs5_8, hs6_8]
        rw [h9s5]
        have hAnd : ∀ n, (n &&& 1) = if n.testBit 0 then 1 else 0 := fun n => by
          rw [Nat.and_one_is_mod, Nat.testBit_zero]
          cases Nat.mod_two_eq_zero_or_one n with
          | inl h => simp [h]
          | inr h => simp [h]
        rw [hAnd, Nat.testBit_shiftRight, Nat.add_zero, htb]; rfl
      have h9 : p[c9.pc]? = some (.bin .and s5 s5 s2) := by
        have : c9.pc = basePC + 9 := by dsimp [c9, c8, c7, c6, c5]; omega
        rw [this]; exact hSlice 9 (by decide)
      have e9 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h9
        (by dsimp [RAMBinOp.eval]; rw [hs2_9, hBitEq]; exact lt_trans (by omega) hFitW)
        (by dsimp [c9, c8, c7, c6, c5]; omega) hCard7 hMem7
      set c10 :=
          { c9 with
            pc := c9.pc + 1,
            data := c9.data.set s5 (RAMBinOp.and.eval (c9.data.regs s5) (c9.data.regs s2)),
            time := c9.time + 1 }
      have hs0_10 : c10.data.regs s0 = 1 + 2 * idx := by
        simp [c10, c9, c8, RAMData.set, hs0_7]
      have hs3_10 : c10.data.regs s3 = 2 := by
        simp [c10, c9, c8, c7, c6, c5, RAMData.set, hs3]
      have h10 : p[c10.pc]? = some (.bin .add s0 s0 s3) := by
        have : c10.pc = basePC + 10 := by dsimp [c10, c9, c8, c7, c6, c5]; omega
        rw [this]; exact hSlice 10 (by decide)
      have e10 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h10
        (by dsimp [RAMBinOp.eval]; rw [hs0_10, hs3_10]; exact hFitNext)
        (by dsimp [c10, c9, c8, c7, c6, c5]; omega) hCard7 hMem7
      set c11 :=
          { c10 with
            pc := c10.pc + 1,
            data := c10.data.set s0 (RAMBinOp.add.eval (c10.data.regs s0) (c10.data.regs s3)),
            time := c10.time + 1 }
      have hs5_11 : c11.data.regs s5 = 1 := by
        simp [c11, c10, RAMData.set, RAMBinOp.eval, hs2_9, hBitEq]
      have hs2_11 : c11.data.regs s2 = 1 := by
        simp [c11, c10, RAMData.set, hs2_9]
      have h11 : p[c11.pc]? = some (.branch (.eq s5 s2) (basePC + 4)) := by
        have : c11.pc = basePC + 11 := by dsimp [c11, c10, c9, c8, c7, c6, c5]; omega
        rw [this]; exact hSlice 11 (by decide)
      have e11 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) h11
        (by dsimp [c11, c10, c9, c8, c7, c6, c5]; omega) hCard7 hMem7
      have hEqB : c11.data.regs s5 = c11.data.regs s2 := by rw [hs5_11, hs2_11]
      simp only [hEqB, ↓reduceIte] at e11
      set cNext := { c11 with pc := basePC + 4, time := c11.time + 1 }
      have eIter : PureExec w T S memOK p 8 c cNext :=
        ((((((e4.trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11
      obtain ⟨cEnd, eRest, hpcE, hs0E, hs1E, hs2E, hs3E, hmemE, htchE, hembE, htimeE, hqE⟩ :=
        ih (idx + 1) cNext (by omega) rfl
          (by simp [cNext, c11, RAMData.set, RAMBinOp.eval, hs0_10, hs3_10]; omega)
          (by simp [cNext, c11, c10, c9, c8, RAMData.set, hs1_7])
          hs2_11
          (by simp [cNext, c11, RAMData.set, hs3_10])
          hmem htch6 (by dsimp [cNext, c11, c10, c9, c8, c7, c6, c5]; omega)
      have hStepAdd : 8 + 8 * (d + 1) = 8 * (d + 1 + 1) := by omega
      refine ⟨cEnd, hStepAdd ▸ (eIter.trans eRest), hpcE, hs0E, hs1E, hs2E, hs3E, hmemE, htchE,
        fun j => (hembE j).trans (by simp [cNext, c11, c10, c9, c8, c7, c6, c5, RAMData.set]),
        by dsimp [cNext, c11, c10, c9, c8, c7, c6, c5] at htimeE; omega, hqE⟩

/-- Complete `PureExec` specification of `scanSmCorrCode`: reads `mem[1..]` without any writes or
new touched cells and jumps to `corrPC` iff `tail.headD false = true`, else `fallPC`, in
`≤ 4 * bs.length + 20` steps. -/
theorem scanSmCorrCode_exec {r w basePC corrPC fallPC T S : ℕ}
    {memOK : Finset ℕ → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 20, p[basePC + j]? = (scanSmCorrCode (r := r) w basePC corrPC fallPC)[j]?)
    (hw64 : 64 ≤ w) (i : ℕ) (tail : List Bool) (bs : List Bool)
    (hbs : bs = true :: BitCodec.encode i ++ tail) (htail : 0 < tail.length)
    (hFitLen : Fits w bs.length) (hFitW : Fits w w)
    (c : RAMCfg (r + 8)) (hpc : c.pc = basePC)
    (hCard : c.touched.card ≤ S) (hMemOK : memOK c.touched)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c.touched)
    (hMem : ∀ j < wordsFor w bs.length, c.data.mem (1 + j) = (packBits w bs).getD j 0)
    (hTime : c.time + 4 * bs.length + 20 ≤ T) :
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ 4 * bs.length + 20 ∧
      PureExec w T S memOK p steps c c' ∧
      c'.pc = (if tail.headD false then corrPC else fallPC) ∧
      c'.data.mem = c.data.mem ∧
      c'.touched = c.touched ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + steps ∧
      c'.queries = c.queries := by
  have hw0 : 0 < w := by omega
  have hILen := (natEncode_pair_bit i tail).2.2
  have hbsLen : bs.length = 1 + (2 * (natToBits i).length + 2) + tail.length := by
    rw [hbs]; simp [hILen]; omega
  have hFit1 : Fits w 1 := lt_of_le_of_lt (by omega) hFitW
  have hFit2 : Fits w 2 := lt_of_le_of_lt (by omega) hFitW
  have h0 : p[c.pc]? = some (.const s0 1) := by rw [hpc]; exact hSlice 0 (by decide)
  have e0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h0 hFit1 (by omega) hCard hMemOK
  set c1 := { c with pc := c.pc + 1, data := c.data.set s0 1, time := c.time + 1 }
  have h1 : p[c1.pc]? = some (.const s1 w) := by
    have : c1.pc = basePC + 1 := by dsimp [c1]; omega
    rw [this]; exact hSlice 1 (by decide)
  have e1 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h1 hFitW
    (by dsimp [c1]; omega) hCard hMemOK
  set c2 := { c1 with pc := c1.pc + 1, data := c1.data.set s1 w, time := c1.time + 1 }
  have h2 : p[c2.pc]? = some (.const s2 1) := by
    have : c2.pc = basePC + 2 := by dsimp [c2, c1]; omega
    rw [this]; exact hSlice 2 (by decide)
  have e2 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h2 hFit1
    (by dsimp [c2, c1]; omega) hCard hMemOK
  set c3 := { c2 with pc := c2.pc + 1, data := c2.data.set s2 1, time := c2.time + 1 }
  have h3 : p[c3.pc]? = some (.const s3 2) := by
    have : c3.pc = basePC + 3 := by dsimp [c3, c2, c1]; omega
    rw [this]; exact hSlice 3 (by decide)
  have e3 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h3 hFit2
    (by dsimp [c3, c2, c1]; omega) hCard hMemOK
  set c4 := { c3 with pc := c3.pc + 1, data := c3.data.set s3 2, time := c3.time + 1 }
  have ePre : PureExec w T S memOK p 4 c c4 := ((e0.trans e1).trans e2).trans e3
  obtain ⟨c12, eLoop, hpc12, hs0_12, hs1_12, hs2_12, _, hmem12, htch12, hemb12, htime12, hq12⟩ :=
    scanSmCorrLoop_exec (T := T) p hSlice hw64 i tail bs hbs htail hFitLen hFitW c hCard hMemOK
      hInTch hMem (natToBits i).length 0 c4 (Nat.zero_add _)
      (by dsimp [c4, c3, c2, c1]; omega)
      (by simp [c4, c3, c2, c1, RAMData.set])
      (by simp [c4, c3, c2, RAMData.set])
      (by simp [c4, c3, RAMData.set])
      (by simp [c4, RAMData.set])
      rfl rfl (by dsimp [c4, c3, c2, c1]; omega)
  let pos := 1 + (BitCodec.encode i).length
  have hPosLt : pos < bs.length := by dsimp [pos]; omega
  have hDivLt : pos / w < wordsFor w bs.length := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    apply Nat.div_lt_of_lt_mul
    have h1 := Nat.div_add_mod (bs.length + w - 1) w
    have h2 := Nat.mod_lt (bs.length + w - 1) hw0
    omega
  have hFitDiv : Fits w (pos / w) := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hPosLt hFitLen)
  have hFitAddr : Fits w (pos / w + 1) := by
    have hle : pos / w + 1 ≤ bs.length := by
      have h2 : pos / w ≤ pos / 2 := Nat.div_le_div_left (by omega) (by decide)
      omega
    exact lt_of_le_of_lt hle hFitLen
  have hFitMod : Fits w (pos % w) := lt_trans (Nat.mod_lt _ hw0) hFitW
  have h12 : p[c12.pc]? = some (.bin .div s4 s0 s1) := by rw [hpc12]; exact hSlice 12 (by decide)
  have e12 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h12
    (by dsimp [RAMBinOp.eval]; rw [hs0_12, hs1_12]; exact hFitDiv)
    (by dsimp [c4, c3, c2, c1] at htime12; omega) (htch12 ▸ hCard) (htch12 ▸ hMemOK)
  set c13 :=
      { c12 with
        pc := c12.pc + 1,
        data := c12.data.set s4 (RAMBinOp.div.eval (c12.data.regs s0) (c12.data.regs s1)),
        time := c12.time + 1 }
  have hs4_13 : c13.data.regs s4 = pos / w := by simp [c13, RAMData.set, RAMBinOp.eval, hs0_12, hs1_12, pos]
  have hs2_13 : c13.data.regs s2 = 1 := by
    simp [c13, RAMData.set, hs2_12]
  have h13 : p[c13.pc]? = some (.bin .add s4 s4 s2) := by
    have : c13.pc = basePC + 13 := by dsimp [c13]; omega
    rw [this]; exact hSlice 13 (by decide)
  have e13 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h13
    (by dsimp [RAMBinOp.eval]; rw [hs4_13, hs2_13]; exact hFitAddr)
    (by dsimp [c13, c4, c3, c2, c1] at htime12 ⊢; omega) (htch12 ▸ hCard) (htch12 ▸ hMemOK)
  set c14 :=
      { c13 with
        pc := c13.pc + 1,
        data := c13.data.set s4 (RAMBinOp.add.eval (c13.data.regs s4) (c13.data.regs s2)),
        time := c13.time + 1 }
  have hs4_14 : c14.data.regs s4 = 1 + pos / w := by
    simp [c14, RAMData.set, RAMBinOp.eval, hs4_13, hs2_13, Nat.add_comm]
  have h14 : p[c14.pc]? = some (.load s5 s4) := by
    have : c14.pc = basePC + 14 := by dsimp [c14, c13]; omega
    rw [this]; exact hSlice 14 (by decide)
  have e14 := pureExec_load (w := w) (T := T) (S := S) (memOK := memOK) h14
    (by dsimp [c14, c13, c4, c3, c2, c1] at htime12 ⊢; omega) (htch12 ▸ hCard) (htch12 ▸ hMemOK)
  have htch14 : insert (c14.data.regs s4) c14.touched = c.touched := by
    rw [hs4_14, show c14.touched = c.touched from htch12]
    exact Finset.insert_eq_of_mem (hInTch (Finset.mem_range.mpr (by omega)))
  set c15 :=
      { c14 with
        pc := c14.pc + 1,
        data := c14.data.set s5 (c14.data.mem (c14.data.regs s4)),
        time := c14.time + 1, touched := insert (c14.data.regs s4) c14.touched }
  have hs5_15 : c15.data.regs s5 = (packBits w bs).getD (pos / w) 0 := by
    simp only [c15, RAMData.set, Function.update_self, hs4_14]
    exact (congrFun hmem12 _).trans (hMem _ hDivLt)
  have hs0_15 : c15.data.regs s0 = pos := by
    simp [c15, c14, c13, RAMData.set, hs0_12, pos]
  have hs1_15 : c15.data.regs s1 = w := by
    simp [c15, c14, c13, RAMData.set, hs1_12]
  have h15 : p[c15.pc]? = some (.bin .mod s6 s0 s1) := by
    have : c15.pc = basePC + 15 := by dsimp [c15, c14, c13]; omega
    rw [this]; exact hSlice 15 (by decide)
  have htch15 : c15.touched = c.touched := htch14
  have hCard15 : c15.touched.card ≤ S := htch15 ▸ hCard
  have hMem15 : memOK c15.touched := htch15 ▸ hMemOK
  have e15 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h15
    (by dsimp [RAMBinOp.eval]; rw [hs0_15, hs1_15]; exact hFitMod)
    (by dsimp [c15, c14, c13, c4, c3, c2, c1] at htime12 ⊢; omega) hCard15 hMem15
  set c16 :=
      { c15 with
        pc := c15.pc + 1,
        data := c15.data.set s6 (RAMBinOp.mod.eval (c15.data.regs s0) (c15.data.regs s1)),
        time := c15.time + 1 }
  have hs5_16 : c16.data.regs s5 = (packBits w bs).getD (pos / w) 0 := by
    simp [c16, RAMData.set, hs5_15]
  have hs6_16 : c16.data.regs s6 = pos % w := by
    simp [c16, RAMData.set, RAMBinOp.eval, hs0_15, hs1_15]
  have hFitShr : Fits w (c16.data.regs s5 >>> c16.data.regs s6) := by
    rw [Fits, Nat.shiftRight_eq_div_pow, hs5_16]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (packBits_getD_lt_two_pow hw0 bs _)
  have h16 : p[c16.pc]? = some (.bin .shiftRight s5 s5 s6) := by
    have : c16.pc = basePC + 16 := by dsimp [c16, c15, c14, c13]; omega
    rw [this]; exact hSlice 16 (by decide)
  have e16 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h16 hFitShr
    (by dsimp [c16, c15, c14, c13, c4, c3, c2, c1] at htime12 ⊢; omega) hCard15 hMem15
  set c17 :=
      { c16 with
        pc := c16.pc + 1,
        data := c16.data.set s5 (RAMBinOp.shiftRight.eval (c16.data.regs s5) (c16.data.regs s6)),
        time := c16.time + 1 }
  have hs2_17 : c17.data.regs s2 = 1 := by
    simp [c17, c16, c15, c14, c13, RAMData.set, hs2_12]
  have hTailBit : (c17.data.regs s5 &&& 1) = if tail.headD false then 1 else 0 := by
    have htb : ((packBits w bs).getD (pos / w) 0).testBit (pos % w) = tail.headD false := by
      rw [testBit_packBits_getD hw0, hbs]
      cases tail with
      | nil => simp at htail
      | cons b rest =>
          simp only [List.headD_cons, pos, List.cons_append, List.getD_eq_getElem?_getD]
          rw [Nat.add_comm]
          simp only [List.getElem?_cons_succ]
          rw [List.getElem?_append_right le_rfl]
          simp
    have h17s5 : c17.data.regs s5 = ((packBits w bs).getD (pos / w) 0) >>> (pos % w) := by
      simp [c17, RAMData.set, RAMBinOp.eval, hs5_16, hs6_16]
    rw [h17s5]
    have hAnd : ∀ n, (n &&& 1) = if n.testBit 0 then 1 else 0 := fun n => by
      rw [Nat.and_one_is_mod, Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one n with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hAnd, Nat.testBit_shiftRight, Nat.add_zero, htb]
  have h17 : p[c17.pc]? = some (.bin .and s5 s5 s2) := by
    have : c17.pc = basePC + 17 := by dsimp [c17, c16, c15, c14, c13]; omega
    rw [this]; exact hSlice 17 (by decide)
  have e17 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h17
    (by dsimp [RAMBinOp.eval]; rw [hs2_17, hTailBit]; split_ifs <;> exact lt_of_le_of_lt (by omega) hFitW)
    (by dsimp [c17, c16, c15, c14, c13, c4, c3, c2, c1] at htime12 ⊢; omega) hCard15 hMem15
  set c18 :=
      { c17 with
        pc := c17.pc + 1,
        data := c17.data.set s5 (RAMBinOp.and.eval (c17.data.regs s5) (c17.data.regs s2)),
        time := c17.time + 1 }
  have hs5_18 : c18.data.regs s5 = if tail.headD false then 1 else 0 := by
    simp [c18, RAMData.set, RAMBinOp.eval, hs2_17, hTailBit]
  have hs2_18 : c18.data.regs s2 = 1 := by
    simp [c18, RAMData.set, hs2_17]
  have h18 : p[c18.pc]? = some (.branch (.eq s5 s2) corrPC) := by
    have : c18.pc = basePC + 18 := by dsimp [c18, c17, c16, c15, c14, c13]; omega
    rw [this]; exact hSlice 18 (by decide)
  have e18 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) h18
    (by dsimp [c18, c17, c16, c15, c14, c13, c4, c3, c2, c1] at htime12 ⊢; omega) hCard15 hMem15
  have eAll := (((((((ePre.trans eLoop).trans e12).trans e13).trans e14).trans e15).trans e16).trans e17).trans e18
  have hEmb18 : ∀ j : Fin r, c18.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
    have h1 : c18.data.regs (emb8 j) = c12.data.regs (emb8 j) := by
      simp [c18, c17, c16, c15, c14, c13, RAMData.set]
    have h2 : c4.data.regs (emb8 j) = c.data.regs (emb8 j) := by
      simp [c4, c3, c2, c1, RAMData.set]
    exact (h1.trans (hemb12 j)).trans h2
  cases hHead : tail.headD false
  · have hNe : c18.data.regs s5 ≠ c18.data.regs s2 := by rw [hs5_18, hs2_18, hHead]; decide
    simp only [hNe, ↓reduceIte] at eAll
    set c19 := { c18 with pc := c18.pc + 1, time := c18.time + 1 }
    have h19 : p[c19.pc]? = some (.jump fallPC) := by
      have : c19.pc = basePC + 19 := by dsimp [c19, c18, c17, c16, c15, c14, c13]; omega
      rw [this]; exact hSlice 19 (by decide)
    have e19 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) h19
      (by dsimp [c19, c18, c17, c16, c15, c14, c13, c4, c3, c2, c1] at htime12 ⊢; omega)
      hCard15 hMem15
    refine ⟨_, _, by omega, eAll.trans e19, rfl, hmem12, htch14, hEmb18,
      by dsimp [c19, c18, c17, c16, c15, c14, c13, c4, c3, c2, c1] at htime12 ⊢; omega, hq12⟩
  · have hEq : c18.data.regs s5 = c18.data.regs s2 := by rw [hs5_18, hs2_18, hHead]; rfl
    simp only [hEq, ↓reduceIte] at eAll
    refine ⟨_, _, by omega, eAll, rfl, hmem12, htch14, hEmb18,
      by dsimp [c18, c17, c16, c15, c14, c13, c4, c3, c2, c1] at htime12 ⊢; omega, hq12⟩

/-- Complete execution of `corrHandlerCode`: 4 pure steps + 1 `.halt`, returning `[false]` (`none`)
with 0 oracle queries, touching only `mem[0]` (`0 ∈ c.touched`). -/
theorem corrHandlerCode_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w basePC T Q S fuel : ℕ} {memOK : Finset ℕ → Prop} {ansW : W.Domain → ℕ}
    {qBufOK : ℕ → List Bool → Prop} {post : List Bool → RAMSnapshot (r + 8) → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 5, p[basePC + j]? = (corrHandlerCode (r := r))[j]?)
    (hw0 : 0 < w) (hFit1 : Fits w 1)
    {c : RAMCfg (r + 8)} (h0Tch : 0 ∈ c.touched) (hpc : c.pc = basePC)
    (hTime : c.time + 6 ≤ T) (hFuel : 5 ≤ fuel) (hq : c.queries ≤ Q)
    (hCard : c.touched.card ≤ S) (hMemOK : memOK c.touched)
    (hPost : ∀ c' : RAMCfg (r + 8),
      c'.data.mem = Function.update c.data.mem 0 0 →
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) →
      c'.touched = c.touched →
      c'.queries = c.queries →
      c'.time = c.time + 6 →
      post [false] ⟨c'.data, c'.touched⟩) :
    ramRunHaltsAt W w p T Q S ansW memOK post fuel c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel c ∧
    ∃ c' : RAMCfg (r + 8),
      c'.data.mem = Function.update c.data.mem 0 0 ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.touched = c.touched ∧
      ramRunWithin (spec := W) w RAMMacros.none p T fuel c = pure (some ([false], c')) := by
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have h0 : p[c.pc]? = some (.const s0 0) := by rw [hpc]; exact hSlice 0 (by decide)
  have e0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h0 hFit0 (by omega) hCard hMemOK
  set c1 := { c with pc := c.pc + 1, data := c.data.set s0 0, time := c.time + 1 }
  have h1 : p[c1.pc]? = some (.const s1 0) := by
    have : c1.pc = basePC + 1 := by dsimp [c1]; omega
    rw [this]; exact hSlice 1 (by decide)
  have e1 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h1 hFit0
    (by dsimp [c1]; omega) hCard hMemOK
  set c2 := { c1 with pc := c1.pc + 1, data := c1.data.set s1 0, time := c1.time + 1 }
  have hs0_2 : c2.data.regs s0 = 0 := by
    simp [c2, c1, RAMData.set]
  have hs1_2 : c2.data.regs s1 = 0 := by simp [c2, RAMData.set]
  have h2 : p[c2.pc]? = some (.store s0 s1) := by
    have : c2.pc = basePC + 2 := by dsimp [c2, c1]; omega
    rw [this]; exact hSlice 2 (by decide)
  have e2 := pureExec_store (w := w) (T := T) (S := S) (memOK := memOK) h2
    (by dsimp [c2, c1]; omega) hCard hMemOK
  have htch3 : insert (c2.data.regs s0) c2.touched = c.touched := by
    rw [hs0_2]; exact Finset.insert_eq_of_mem h0Tch
  set c3 :=
      { c2 with
        pc := c2.pc + 1,
        data := ⟨c2.data.regs, Function.update c2.data.mem (c2.data.regs s0) (c2.data.regs s1)⟩,
        time := c2.time + 1, touched := insert (c2.data.regs s0) c2.touched }
  have htch3' : c3.touched = c.touched := htch3
  have hCard3 : c3.touched.card ≤ S := htch3' ▸ hCard
  have hMem3 : memOK c3.touched := htch3' ▸ hMemOK
  have h3 : p[c3.pc]? = some (.const s1 1) := by
    have : c3.pc = basePC + 3 := by dsimp [c3, c2, c1]; omega
    rw [this]; exact hSlice 3 (by decide)
  have e3 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h3 hFit1
    (by dsimp [c3, c2, c1]; omega) hCard3 hMem3
  set c4 := { c3 with pc := c3.pc + 1, data := c3.data.set s1 1, time := c3.time + 1 }
  have ePre : PureExec w T S memOK p 4 c c4 := ((e0.trans e1).trans e2).trans e3
  have hs0_4 : c4.data.regs s0 = 0 := by
    simp [c4, c3, RAMData.set, hs0_2]
  have hs1_4 : c4.data.regs s1 = 1 := by simp [c4, RAMData.set]
  have hwf1 : wordsFor w 1 = 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    have : 1 + w - 1 = w := by omega
    rw [this, Nat.div_self hw0]
  have hIco : Finset.Ico 0 1 = {0} := by ext x; simp
  have h4 : p[c4.pc]? = some (.halt s0 s1) := by
    have : c4.pc = basePC + 4 := by dsimp [c4, c3, c2, c1]; omega
    rw [this]; exact hSlice 4 (by decide)
  have hOut : unpackWords w c4.data.mem 0 1 = [false] := by
    have hMem0 : c4.data.mem 0 = 0 := by simp [c4, c3, RAMData.set, hs0_2, hs1_2]
    unfold unpackWords
    rw [hwf1]
    simp only [List.range_one, List.flatMap_singleton, add_zero, hMem0, _root_.MainSecurity.wordBits]
    cases w with
    | zero => omega
    | succ w' => simp [List.ofFn_succ]
  set cEnd := { c4 with time := c4.time + 2, touched := c4.touched ∪ Finset.Ico 0 1 }
  have hStep4 : ramStepWithin (spec := W) w RAMMacros.none T p c4 = pure (.halt [false] cEnd) := by
    unfold ramStepWithin ramInstrPreCost ramStep
    rw [h4]
    dsimp only
    simp only [hs0_4, hs1_4, hwf1, Nat.zero_add]
    have hle' : c4.time + (1 + 1) ≤ T := by dsimp [c4, c3, c2, c1]; omega
    simp [hle', hFit1, hOut, cEnd, Nat.add_assoc]
  have htchEnd : cEnd.touched = c.touched := by
    dsimp [cEnd, c4, c3]; rw [htch3, hIco]; ext x; simp; intro hx; subst hx; exact h0Tch
  have hmemEnd : cEnd.data.mem = Function.update c.data.mem 0 0 := by
    simp [cEnd, c4, c3, c2, c1, RAMData.set]
  have hembEnd : ∀ j : Fin r, cEnd.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
    simp [cEnd, c4, c3, c2, c1, RAMData.set]
  have htimeEnd : cEnd.time = c.time + 6 := by dsimp [cEnd, c4, c3, c2, c1]
  obtain ⟨f', rfl⟩ : ∃ f', fuel = 4 + (f' + 1) := ⟨fuel - 5, by omega⟩
  refine ⟨ePre.ramRunHaltsAt hq ?_, ePre.ramCanonQueriesWhere ?_, cEnd, hmemEnd, hembEnd, htchEnd, ?_⟩
  · refine ⟨by dsimp [c4, c3, c2, c1]; omega, hq, hCard3, hMem3,
      by unfold _root_.MainSecurity.ramQueryPreOK; rw [h4]; trivial, fun st hst => ?_⟩
    rw [hStep4, mem_supportAnsAt_pure] at hst
    subst hst
    exact ⟨by omega, hq, htchEnd ▸ hCard, htchEnd ▸ hMemOK,
      hPost cEnd hmemEnd hembEnd htchEnd rfl htimeEnd⟩
  · refine ⟨by rw [h4]; trivial, fun st hst => ?_⟩
    rw [hStep4, mem_supportAnsAt_pure] at hst
    subst hst; trivial
  · rw [ePre.ramRunWithin, _root_.MainSecurity.ramRunWithin.eq_def]
    dsimp only
    rw [hStep4, pure_bind]

end ScanSmCorrExec

/-! ## §4. `revDhHandlerCode` Execution Proof -/

section RevDhExec

/-- Complete execution of `revDhHandlerCode w qConst qLen basePC`:
writes `qConst` (`qLen` bits) at `mem[0]`, issues 1 canonical `.query` for `q0 : W.Domain`,
shifts out the `qLen`-bit prefix in place via `shiftPrefixCode`, and halts with
`BitCodec.encode ans` (`= (BitCodec.encode ⟨q0, ans⟩).drop qLen`), touching only
`[0, wordsFor w (qLen + ansW q0))` and leaving registers `0..r-1` and memory `≥ wordsFor w (qLen + ansW q0)`
completely untouched. -/
theorem revDhHandlerCode_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w qConst qLen basePC T Q S fuel : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {ansW : W.Domain → ℕ} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot (r + 8) → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 34, p[basePC + j]? = (revDhHandlerCode (r := r) w qConst qLen basePC)[j]?)
    (hqLen0 : 0 < qLen) (hqLenW : qLen < w)
    (q0 : W.Domain) [BitCodec (W.Range q0)]
    (hQEncLen : (BitCodec.encode q0).length = qLen)
    (hQEncNat : bitsToNat (BitCodec.encode q0) = qConst)
    (hQDec : BitCodec.decode (α := W.Domain) (BitCodec.encode q0) = some (q0, []))
    (hQBuf : qBufOK qLen (BitCodec.encode q0))
    (hPairEnc : ∀ ans : W.Range q0,
      (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).drop qLen =
        BitCodec.encode (α := W.Range q0) ans ∧
      qLen ≤ (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length)
    (c : RAMCfg (r + 8)) (hpc : c.pc = basePC)
    (mMax : ℕ) (hmMax : max 1 (wordsFor w (qLen + ansW q0)) ≤ mMax)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hRangeSub : Finset.range mMax ⊆ touchedBase) (htch : c.touched ⊆ touchedBase)
    (hFitK : Fits w (2 ^ qLen - 1)) (hFitW : Fits w w)
    (hFitAns : Fits w (qLen + ansW q0 + w - 1)) (hFitM : Fits w mMax)
    (hq1 : c.queries + 1 ≤ Q)
    (hTime : c.time + 22 * mMax + 20 ≤ T)
    (hFuel : 20 * mMax + 15 ≤ fuel)
    (hPost : ∀ (ans : W.Range q0) (c' : RAMCfg (r + 8)),
      (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 →
      (∀ a ≥ mMax, c'.data.mem a = c.data.mem a) →
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) →
      c'.touched ⊆ touchedBase →
      c'.queries = c.queries + 1 →
      post (BitCodec.encode (α := W.Range q0) ans) ⟨c'.data, c'.touched⟩) :
    ramRunHaltsAt W w p T Q S ansW memOK post fuel c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel c ∧
    ∃ snapOf : W.Range q0 → RAMSnapshot (r + 8),
      (∀ ans, ShortAnsAt W ansW q0 ans → post (BitCodec.encode (α := W.Range q0) ans) (snapOf ans)) ∧
      _root_.MainSecurity.eqOnAnsAt (spec := W) ansW
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
          ramRunWithin (spec := W) w RAMMacros.none p T fuel c)
        (do let ans ← (query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0))
            pure (some (BitCodec.encode (α := W.Range q0) ans, snapOf ans))) := by
  have hw0 : 0 < w := by omega
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit1 : Fits w 1 := lt_of_le_of_lt (by omega) hFitW
  have hBitsLt : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length := by
    intro bs
    induction bs with
    | nil => simp [bitsToNat]
    | cons b bs ih =>
        simp only [bitsToNat, List.length_cons, Nat.pow_succ]
        cases b <;> simp <;> omega
  have hFitQConst : Fits w qConst := by
    rw [← hQEncNat, Fits]
    exact lt_of_lt_of_le (hBitsLt _) (Nat.pow_le_pow_right (by decide) (by rw [hQEncLen]; omega))
  have hFitQLen : Fits w qLen := lt_trans hqLenW hFitW
  have hwfQ : wordsFor w qLen = 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    have h1 : w ≤ qLen + w - 1 := by omega
    have h2 : qLen + w - 1 < 2 * w := by omega
    apply Nat.div_eq_of_lt_le <;> omega
  have hm1 : 1 ≤ mMax := le_trans (le_max_left _ _) hmMax
  have h0Mem : 0 ∈ touchedBase := hRangeSub (Finset.mem_range.mpr (by omega))
  -- Steps 0..3: `const s0 0; const s1 qConst; store s0 s1; const s2 qLen`
  have h0 : p[c.pc]? = some (.const s0 0) := by rw [hpc]; exact hSlice 0 (by decide)
  have e0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h0 hFit0
    (by omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
  set c1 := { c with pc := c.pc + 1, data := c.data.set s0 0, time := c.time + 1 }
  have h1 : p[c1.pc]? = some (.const s1 qConst) := by
    have : c1.pc = basePC + 1 := by dsimp [c1]; omega
    rw [this]; exact hSlice 1 (by decide)
  have e1 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h1 hFitQConst
    (by dsimp [c1]; omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
  set c2 := { c1 with pc := c1.pc + 1, data := c1.data.set s1 qConst, time := c1.time + 1 }
  have hs0_2 : c2.data.regs s0 = 0 := by
    simp [c2, c1, RAMData.set]
  have hs1_2 : c2.data.regs s1 = qConst := by simp [c2, RAMData.set]
  have h2 : p[c2.pc]? = some (.store s0 s1) := by
    have : c2.pc = basePC + 2 := by dsimp [c2, c1]; omega
    rw [this]; exact hSlice 2 (by decide)
  have e2 := pureExec_store (w := w) (T := T) (S := S) (memOK := memOK) h2
    (by dsimp [c2, c1]; omega) (mem_card_of_subset_bound htch hBaseCard) (hMemMono _ _ htch hBaseMem)
  have htch3 : insert (c2.data.regs s0) c2.touched ⊆ touchedBase := by
    rw [hs0_2]; exact Finset.insert_subset_iff.mpr ⟨h0Mem, htch⟩
  set c3 :=
      { c2 with
        pc := c2.pc + 1,
        data := ⟨c2.data.regs, Function.update c2.data.mem (c2.data.regs s0) (c2.data.regs s1)⟩,
        time := c2.time + 1, touched := insert (c2.data.regs s0) c2.touched }
  have h3 : p[c3.pc]? = some (.const s2 qLen) := by
    have : c3.pc = basePC + 3 := by dsimp [c3, c2, c1]; omega
    rw [this]; exact hSlice 3 (by decide)
  have e3 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h3 hFitQLen
    (by dsimp [c3, c2, c1]; omega) (mem_card_of_subset_bound htch3 hBaseCard) (hMemMono _ _ htch3 hBaseMem)
  set c4 := { c3 with pc := c3.pc + 1, data := c3.data.set s2 qLen, time := c3.time + 1 }
  have ePre : PureExec w T S memOK p 4 c c4 := ((e0.trans e1).trans e2).trans e3
  have hs0_4 : c4.data.regs s0 = 0 := by
    simp [c4, c3, RAMData.set, hs0_2]
  have hs2_4 : c4.data.regs s2 = qLen := by simp [c4, RAMData.set]
  have hUnpackQ : unpackWords w c4.data.mem 0 qLen = BitCodec.encode q0 := by
    have hmem0 : c4.data.mem 0 = bitsToNat (BitCodec.encode q0) := by
      simp [c4, c3, RAMData.set, hs0_2, hs1_2, hQEncNat]
    have hpack : packBits w (BitCodec.encode q0) = [bitsToNat (BitCodec.encode q0)] := by
      unfold packBits
      rw [hQEncLen, hwfQ]
      cases hq : BitCodec.encode q0 with
      | nil => rw [hq] at hQEncLen; simp at hQEncLen; omega
      | cons b bs =>
          have htake : (b :: bs).take w = b :: bs := List.take_of_length_le (by rw [← hq, hQEncLen]; omega)
          simp [_root_.MainSecurity.packBitsAux, htake]
    have hww : ∀ a, writeWords c4.data.mem 0 (packBits w (BitCodec.encode q0)) a = c4.data.mem a := by
      intro a
      rw [hpack]
      simp only [writeWords, List.length_singleton]
      split_ifs with h
      · have ha0 : a = 0 := by omega
        subst ha0; simp [hmem0]
      · rfl
    have := unpackWords_writeWords_packBits hw0 c4.data.mem 0 (BitCodec.encode q0)
    rw [hQEncLen] at this
    simpa only [funext hww] using this
  have h4 : p[c4.pc]? = some (.query s0 s2 s0 s1) := by
    have : c4.pc = basePC + 4 := by dsimp [c4, c3, c2, c1]; omega
    rw [this]; exact hSlice 4 (by decide)
  -- Per-answer continuation after `.query` at step 4:
  let mkC5 (ans : W.Range q0) : RAMCfg (r + 8) :=
    let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
    let ws := packBits w bits
    { pc := basePC + 5
      data := ⟨Function.update c4.data.regs s1 bits.length, writeWords c4.data.mem 0 ws⟩
      time := c4.time + 1 + 1 + ws.length
      queries := c4.queries + 1
      touched := c4.touched ∪ Finset.Ico 0 1 ∪ Finset.Ico 0 ws.length }
  have hStep4 :
      ramStepWithin (spec := W) w RAMMacros.none T p c4 =
        (do let ans ← (query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0))
            let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
            let ws := packBits w bits
            if Fits w bits.length ∧ Fits w (0 + ws.length) then
              if c4.time + 1 + 1 + ws.length ≤ T then pure (.next (mkC5 ans))
              else pure .fault
            else pure .fault) := by
    unfold ramStepWithin ramInstrPreCost ramStep
    rw [h4]
    dsimp only
    simp only [hs0_4, hs2_4, hwfQ, Nat.zero_add]
    have hlePre : c4.time + (1 + 1) ≤ T := by dsimp [c4, c3, c2, c1]; omega
    simp only [hlePre, ↓reduceIte, hFit1, hUnpackQ, hQDec, bind_assoc]
    congr 1; funext ans
    by_cases hF : Fits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ∧
        Fits w (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length
    · simp only [hF, and_self, ↓reduceIte, pure_bind]
      by_cases hT : c4.time + 1 + 1 + (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ T
      · simp only [hT, ↓reduceIte, mkC5]
        congr 2; congr 1; dsimp [c4, c3, c2, c1]; omega
      · simp only [hT, ↓reduceIte]
    · simp only [hF, ↓reduceIte, pure_bind]
  have hCont : ∀ (ans : W.Range q0),
      (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 →
      let c5 := mkC5 ans
      ramRunHaltsAt W w p T Q S ansW memOK post (fuel - 5) c5 ∧
      ramCanonQueriesWhere W w qBufOK p T ansW (fuel - 5) c5 ∧
      ∃ cEnd, post (BitCodec.encode ans) ⟨cEnd.data, cEnd.touched⟩ ∧
        ramRunWithin (spec := W) w RAMMacros.none p T (fuel - 5) c5 =
          pure (some (BitCodec.encode ans, cEnd)) := by
    intro ans hSh
    let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
    let ws := packBits w bits
    have hwsLen : ws.length = wordsFor w bits.length := packBits_length hw0 bits
    have hmLe : wordsFor w bits.length ≤ mMax :=
      le_trans (Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_mono w hSh)
        (le_trans (le_max_right _ _) hmMax)
    have hwsLeM : ws.length ≤ mMax := hwsLen ▸ hmLe
    have hwsLen' : (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ mMax := hwsLeM
    let c5 := mkC5 ans
    have htch5 : c5.touched ⊆ touchedBase := by
      dsimp [c5, mkC5]
      refine Finset.union_subset (Finset.union_subset htch3 ?_) ?_
      · intro x hx; rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega))
      · intro x hx; rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega))
    have hShiftSlice : ∀ j < 28, p[(basePC + 5) + j]? = (shiftPrefixCode (r := r) w qLen (basePC + 5))[j]? := by
      intro j hj
      have h1 := hSlice (5 + j) (by omega)
      have hpcEq : basePC + (5 + j) = (basePC + 5) + j := by omega
      rw [hpcEq] at h1; rw [h1]
      dsimp only [revDhHandlerCode]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
      simp
    have hMem5 : ∀ j < wordsFor w bits.length, c5.data.mem (0 + j) = (packBits w bits).getD j 0 := by
      intro j hj
      dsimp only [c5, mkC5, writeWords]
      simp only [Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero]
      rw [ite_eq_left_iff]
      intro h; exfalso; exact h (by rw [hwsLen]; exact hj)
    obtain ⟨hDrop, hQLenLe⟩ := hPairEnc ans
    obtain ⟨stepsS, cSh, hStepsS, eShift, hpcSh, hs0Sh, hs1Sh, hembSh, htimeSh, hqSh, htchSh,
      hUnpackSh, hMemOutSh⟩ :=
      shiftPrefixCode_exec (T := T) hMemMono p hShiftSlice hqLen0 hqLenW 0 bits hQLenLe c5 touchedBase
        hBaseCard hBaseMem
        (fun x hx => by rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega)))
        htch5 rfl
        (by simp [c5, mkC5, hs0_4])
        (by dsimp [c5, mkC5]; exact Function.update_self _ _ _) hMem5 hFitK hFitW
        (lt_of_le_of_lt (by dsimp only [bits]; omega) hFitAns) (lt_of_le_of_lt (by omega) hFitM)
        (by dsimp [c5, mkC5, c4, c3, c2, c1]; omega)
    have hHaltPC : p[cSh.pc]? = some (.halt s0 s1) := by
      have h1 := hSlice 33 (by decide)
      have hpcEq : basePC + 33 = cSh.pc := by omega
      rw [← hpcEq, h1]; rfl
    have hNwLe : wordsFor w (bits.length - qLen) ≤ mMax :=
      le_trans (Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_mono w (Nat.sub_le _ _)) hmLe
    have hFitNw : Fits w (wordsFor w (bits.length - qLen)) := lt_of_le_of_lt (by omega) hFitM
    set cEnd :=
        { cSh with
          time := cSh.time + 1 + wordsFor w (bits.length - qLen),
          touched := cSh.touched ∪ Finset.Ico 0 (0 + wordsFor w (bits.length - qLen)) }
    have hStepHalt : ramStepWithin (spec := W) w RAMMacros.none T p cSh =
        pure (.halt (BitCodec.encode (α := W.Range q0) ans) cEnd) := by
      unfold ramStepWithin ramInstrPreCost ramStep
      rw [hHaltPC]
      dsimp only
      simp only [hs0Sh, hs1Sh, Nat.zero_add]
      have hlePre : cSh.time + (1 + wordsFor w (bits.length - qLen)) ≤ T := by
        dsimp [c5, mkC5, c4, c3, c2, c1] at htimeSh; omega
      have hle : cSh.time + 1 + wordsFor w (bits.length - qLen) ≤ T := by omega
      simp only [hlePre, hFitNw, hle, ↓reduceIte, pure_bind, hUnpackSh, cEnd, Nat.zero_add]
      dsimp only [bits]; rw [hDrop]
    have htchEnd : cEnd.touched ⊆ touchedBase :=
      Finset.union_subset htchSh fun x hx => by
        rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega))
    have hMemEnd : ∀ a ≥ mMax, cEnd.data.mem a = c.data.mem a := fun a ha => by
      have h1 := hMemOutSh a (Or.inr (by omega))
      have h2 : c5.data.mem a = c4.data.mem a := by
        dsimp only [c5, mkC5, writeWords]
        rw [ite_eq_right_iff]; intro h; exfalso; omega
      have h3 : c4.data.mem a = c.data.mem a := by
        simp [c4, c3, c2, c1, RAMData.set]
        exact Function.update_of_ne (by omega) _ _
      exact h1.trans (h2.trans h3)
    have hembEnd : ∀ j : Fin r, cEnd.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
      have h1 : c5.data.regs (emb8 j) = c4.data.regs (emb8 j) := by
        simp [c5, mkC5]
      have h2 : c4.data.regs (emb8 j) = c.data.regs (emb8 j) := by
        simp [c4, c3, c2, c1, RAMData.set]
      exact (hembSh j).trans (h1.trans h2)
    obtain ⟨fRem, hfRem⟩ : ∃ fRem, fuel - 5 = stepsS + (fRem + 1) :=
      ⟨fuel - 5 - stepsS - 1, by omega⟩
    rw [hfRem]
    refine ⟨eShift.ramRunHaltsAt hq1 ?_, eShift.ramCanonQueriesWhere ?_, cEnd,
      hPost ans cEnd hSh hMemEnd hembEnd htchEnd hqSh, ?_⟩
    · refine ⟨by dsimp [c5, mkC5, c4, c3, c2, c1] at htimeSh; omega, hqSh ▸ hq1,
        mem_card_of_subset_bound htchSh hBaseCard, hMemMono _ _ htchSh hBaseMem,
        by unfold _root_.MainSecurity.ramQueryPreOK; rw [hHaltPC]; trivial, fun st hst => ?_⟩
      rw [hStepHalt, mem_supportAnsAt_pure] at hst
      subst hst
      exact ⟨by dsimp [cEnd, c5, mkC5, c4, c3, c2, c1] at htimeSh ⊢; omega, hqSh ▸ hq1,
        mem_card_of_subset_bound htchEnd hBaseCard, hMemMono _ _ htchEnd hBaseMem,
        hPost ans cEnd hSh hMemEnd hembEnd htchEnd hqSh⟩
    · refine ⟨by rw [hHaltPC]; trivial, fun st hst => ?_⟩
      rw [hStepHalt, mem_supportAnsAt_pure] at hst
      subst hst; trivial
    · rw [eShift.ramRunWithin, _root_.MainSecurity.ramRunWithin.eq_def]
      dsimp only
      rw [hStepHalt, pure_bind]
  -- Assemble step 4 + continuation for all three goals!
  obtain ⟨f4, hf4⟩ : ∃ f4, fuel = 4 + (f4 + 1) := ⟨fuel - 5, by omega⟩
  have hf4Eq : f4 = fuel - 5 := by omega
  rw [hf4]
  refine ⟨ePre.ramRunHaltsAt (by omega) ?_, ePre.ramCanonQueriesWhere ?_, ?_⟩
  · refine ⟨by dsimp [c4, c3, c2, c1]; omega, by dsimp [c4, c3, c2, c1]; omega,
      mem_card_of_subset_bound htch3 hBaseCard, hMemMono _ _ htch3 hBaseMem, ?_, fun st hst => ?_⟩
    · unfold _root_.MainSecurity.ramQueryPreOK
      rw [h4]
      dsimp only
      simp only [hs0_4, hs2_4, hwfQ, Nat.zero_add]
      have hSub : c4.touched ∪ Finset.Ico 0 1 ⊆ touchedBase :=
        Finset.union_subset htch3 fun x hx => by
          rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega))
      exact ⟨hq1, mem_card_of_subset_bound hSub hBaseCard, hMemMono _ _ hSub hBaseMem⟩
    · rw [hStep4, mem_supportAnsAt_query_inr_bind] at hst
      obtain ⟨ans, hSh, hst⟩ := hst
      have hSh' : (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 := by
        rw [← hQEncLen]; exact hSh
      have hwsLe : (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ mMax := by
        rw [packBits_length hw0]
        exact le_trans (Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_mono w hSh')
          (le_trans (le_max_right _ _) hmMax)
      have hFitsB : Fits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ∧
          Fits w (0 + (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length) :=
        ⟨lt_of_le_of_lt (by omega) hFitAns, lt_of_le_of_lt (by omega) hFitM⟩
      have hTLe : c4.time + 1 + 1 +
          (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ T := by
        dsimp [c4, c3, c2, c1]; omega
      simp only [hFitsB, and_self, ↓reduceIte, hTLe, mem_supportAnsAt_pure] at hst
      subst hst
      rw [hf4Eq]
      exact (hCont ans hSh').1
  · refine ⟨?_, fun st hst => ?_⟩
    · rw [h4]; intro _; rw [hs0_4, hs2_4, hUnpackQ]; exact hQBuf
    · rw [hStep4, mem_supportAnsAt_query_inr_bind] at hst
      obtain ⟨ans, hSh, hst⟩ := hst
      have hSh' : (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 := by
        rw [← hQEncLen]; exact hSh
      have hwsLe : (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ mMax := by
        rw [packBits_length hw0]
        exact le_trans (Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_mono w hSh')
          (le_trans (le_max_right _ _) hmMax)
      have hFitsB : Fits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ∧
          Fits w (0 + (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length) :=
        ⟨lt_of_le_of_lt (by omega) hFitAns, lt_of_le_of_lt (by omega) hFitM⟩
      have hTLe : c4.time + 1 + 1 +
          (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ T := by
        dsimp [c4, c3, c2, c1]; omega
      simp only [hFitsB, and_self, ↓reduceIte, hTLe, mem_supportAnsAt_pure] at hst
      subst hst
      rw [hf4Eq]
      exact (hCont ans hSh').2.1
  · classical
    let snapOf : W.Range q0 → RAMSnapshot (r + 8) := fun ans =>
      if h : ShortAnsAt W ansW q0 ans then
        let hSh' : (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 := by
          rw [← hQEncLen]; exact h
        let cEnd := (hCont ans hSh').2.2.choose
        ⟨cEnd.data, cEnd.touched⟩
      else RAMSnapshot.empty (r + 8)
    refine ⟨snapOf, fun ans hSh => ?_, ?_⟩
    · simp only [snapOf, hSh, ↓reduceDIte]
      have hSh' : (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 := by
        rw [← hQEncLen]; exact hSh
      exact (hCont ans hSh').2.2.choose_spec.1
    · unfold _root_.MainSecurity.eqOnAnsAt
      rw [ePre.ramRunWithin, _root_.MainSecurity.ramRunWithin.eq_def]
      dsimp only
      rw [hStep4]
      have hQ : simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ansW)
          (query (spec := unifSpec + W) (.inr q0)) =
          _root_.MainSecurity.restrictAnsAt (spec := W) ansW (.inr q0) := by simp [OracleSpec.query]
      simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp, simulateQ_bind, hQ,
        _root_.MainSecurity.restrictAnsAt, pure_bind]
      congr 1; funext ⟨ans, hSh⟩
      have hSh' : (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 := by
        rw [← hQEncLen]; exact hSh
      have hwsLe : (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ mMax := by
        rw [packBits_length hw0]
        exact le_trans (Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_mono w hSh')
          (le_trans (le_max_right _ _) hmMax)
      have hFitsB : Fits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ∧
          Fits w (0 + (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length) :=
        ⟨lt_of_le_of_lt (by omega) hFitAns, lt_of_le_of_lt (by omega) hFitM⟩
      have hTLe : c4.time + 1 + 1 +
          (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ T := by
        dsimp [c4, c3, c2, c1]; omega
      simp only [hFitsB, and_self, ↓reduceIte, hTLe, simulateQ_pure, pure_bind]
      rw [hf4Eq]
      have hRunEnd := (hCont ans hSh').2.2.choose_spec.2
      rw [hRunEnd]
      simp [snapOf, hSh]

end RevDhExec

/-! ## §5. `shiftLift8` Honest-Oracle Transfer & `Q ≤ 1` Answer-Budget Congruence -/

section ShiftLiftAndOneQuery

/-- Restore the upper 8 scratch registers `hiRegs[r..r+7]` onto a `RAMData r`. -/
@[expose] def unproj8Data {r : ℕ} (hiRegs : Fin (r + 8) → ℕ) (d : RAMData r) : RAMData (r + 8) :=
  ⟨fun j => if h : j.val < r then d.regs ⟨j.val, h⟩ else hiRegs j, d.mem⟩

/-- Restore the upper 8 scratch registers `hiRegs[r..r+7]` onto a `RAMSnapshot r`. -/
@[expose] def unproj8 {r : ℕ} (hiRegs : Fin (r + 8) → ℕ) (s : RAMSnapshot r) : RAMSnapshot (r + 8) :=
  ⟨unproj8Data hiRegs s.data, s.touched⟩

theorem proj8_unproj8 {r : ℕ} (hiRegs : Fin (r + 8) → ℕ) (s : RAMSnapshot r) :
    proj8 (unproj8 hiRegs s) = s := by
  cases s with
  | mk d t =>
      cases d with
      | mk regs mem =>
          simp only [proj8, proj8Data, unproj8, unproj8Data, emb8]
          congr 1; congr 1; funext j
          simp [j.isLt]

private theorem hiRegs_set_emb8 {r : ℕ} {hiRegs : Fin (r + 8) → ℕ} {d : RAMData (r + 8)}
    (hHi : ∀ j : Fin (r + 8), r ≤ j.val → d.regs j = hiRegs j) (dst : Fin r) (v : ℕ) :
    ∀ j : Fin (r + 8), r ≤ j.val → (d.set (emb8 dst) v).regs j = hiRegs j := by
  intro j hj
  have hne : j ≠ emb8 dst := by
    intro h; have := congrArg Fin.val h; dsimp [emb8] at this; omega
  simp only [RAMData.set, Function.update_of_ne hne]
  exact hHi j hj

/-- Transfer `eqOnAnsAt ansW` to `simulateQ (restrictHonest P)` whenever `P` refines
`ShortAnsAt W ansW`. -/
theorem eqOnAnsAt_to_restrictHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a) {α : Type}
    {x y : OracleComp (unifSpec + W) α}
    (hEq : _root_.MainSecurity.eqOnAnsAt (spec := W) ansW x y) :
    simulateQ (restrictHonest (spec := W) P) x = simulateQ (restrictHonest (spec := W) P) y := by
  let dropImpl : QueryImpl (unifSpec + _root_.MainSecurity.specAnsAt (spec := W) ansW)
      (OracleComp (unifSpec + specHonest (spec := W) P)) := fun q =>
    match q with
    | .inl u => liftM ((unifSpec + specHonest (spec := W) P).query (.inl u))
    | .inr q' => (fun ⟨a, ha⟩ => ⟨a, hP q' a ha⟩) <$>
        liftM ((unifSpec + specHonest (spec := W) P).query (.inr q'))
  have hComp : ∀ z : OracleComp (unifSpec + W) α,
      simulateQ dropImpl (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ansW) z) =
        simulateQ (restrictHonest (spec := W) P) z := by
    intro z
    induction z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | q'
        · simp only [_root_.MainSecurity.restrictAnsAt, restrictHonest, simulateQ_bind,
            simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, dropImpl]
          exact bind_congr ih
        · simp only [_root_.MainSecurity.restrictAnsAt, restrictHonest, map_eq_bind_pure_comp,
            Function.comp, bind_assoc, pure_bind, simulateQ_bind, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, dropImpl]
          refine bind_congr fun (x : Subtype _) => ih x.1
  rw [← hComp x, ← hComp y, hEq]

/-- Exact `simulateQ (restrictHonest P)` transfer across `shiftLift8` (preserving all upper
scratch registers `hiRegs[r..r+7]` via `unproj8`), whenever `p₀` halts under `ansW` and `P`
refines `ShortAnsAt W ansW`. -/
theorem ramRunWithin_shiftLift8_restrictHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hiRegs : Fin (r + 8) → ℕ) :
    ∀ (fuel fuel' : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      fuel ≤ fuel' →
      CfgLiftRel off Δt c c₀ →
      (∀ j : Fin (r + 8), r ≤ j.val → c.data.regs j = hiRegs j) →
      ramRunHaltsAt W w p₀ T₀ Q S ansW memOK post fuel c₀ →
      (fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
          simulateQ (restrictHonest (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p T fuel' c) =
        (fun o => o.map fun (out, c') => (out, unproj8 hiRegs ⟨c'.data, c'.touched⟩)) <$>
          simulateQ (restrictHonest (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)
  | 0, _, _, _, _, _, _, hH => False.elim hH
  | fuel + 1, 0, _, _, hle, _, _, _ => by omega
  | fuel + 1, fuel' + 1, c, c₀, hle, hRel, hHi, hH => by
      obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by
        rw [← hdata]; rfl
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
      have hNextH := hH.2.2.2.2.2
      have hpc' : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by rw [hpc, hSlice c₀.pc]
      have hNotFault₀ : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNextH .fault hf
      cases hIns : p₀[c₀.pc]? with
      | none =>
          exfalso; apply hNotFault₀
          simp [ramStepWithin, hIns, supportAnsAt]
      | some ins =>
          have hPre₀ : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
            by_contra hOver
            apply hNotFault₀
            simp [ramStepWithin, hIns, hOver, supportAnsAt]
          have hPreCostEq : ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs =
              ramInstrPreCost w RAMMacros.none ins c₀.data.regs := by
            cases ins <;> simp [shiftLiftInstr8, ramInstrPreCost, hRegEq]
          have hPre : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs ≤ T := by
            rw [hPreCostEq]; omega
          simp only [ramRunWithin, ramStepWithin, hpc', hIns, Option.map_some,
            hPre, hPre₀, ↓reduceIte]
          cases ins with
          | const dst val =>
              have hf : Fits w val := by
                by_contra hnf; apply hNotFault₀
                simp [ramStepWithin, hIns, hPre₀, ramStep, hnf, supportAnsAt]
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hf, ↓reduceIte,
                ht0, ht1, pure_bind]
              have hStepMem : RAMStep.next
                  { c₀ with
                    pc := c₀.pc + 1, data := c₀.data.set dst val,
                    time := c₀.time + 1 } ∈ supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, hf, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictHonest hSlice hT hP hiRegs fuel fuel' (by omega)
                ⟨by dsimp; omega, ?_, by dsimp; omega, hq, htch⟩ (hiRegs_set_emb8 hHi dst val)
                (hNextH _ hStepMem)
              dsimp only; rw [← hdata]; exact RamGadgets.proj8Data_set_emb8 _ _ _
          | copy dst src =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq,
                ht0, ht1, ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next
                  { c₀ with
                    pc := c₀.pc + 1,
                    data := c₀.data.set dst (c₀.data.regs src), time := c₀.time + 1 } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictHonest hSlice hT hP hiRegs fuel fuel' (by omega)
                ⟨by dsimp; omega, ?_, by dsimp; omega, hq, htch⟩
                (hiRegs_set_emb8 hHi dst (c₀.data.regs src)) (hNextH _ hStepMem)
              dsimp only; rw [← hdata]; exact RamGadgets.proj8Data_set_emb8 _ _ _
          | bin op dst a b =>
              have hf : Fits w (op.eval (c₀.data.regs a) (c₀.data.regs b)) := by
                by_contra hnf; apply hNotFault₀
                simp [ramStepWithin, hIns, hPre₀, ramStep, hnf, supportAnsAt]
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq, hf,
                ht0, ht1, ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next
                  { c₀ with
                    pc := c₀.pc + 1,
                    data := c₀.data.set dst (op.eval (c₀.data.regs a) (c₀.data.regs b)),
                    time := c₀.time + 1 } ∈ supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, hf, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictHonest hSlice hT hP hiRegs fuel fuel' (by omega)
                ⟨by dsimp; omega, ?_, by dsimp; omega, hq, htch⟩
                (hiRegs_set_emb8 hHi dst (op.eval (c₀.data.regs a) (c₀.data.regs b)))
                (hNextH _ hStepMem)
              dsimp only; rw [← hdata]; exact RamGadgets.proj8Data_set_emb8 _ _ _
          | load dst addr =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq, hMemEq,
                ht0, ht1, ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next
                  { c₀ with
                    pc := c₀.pc + 1,
                    data := c₀.data.set dst (c₀.data.mem (c₀.data.regs addr)), time := c₀.time + 1,
                    touched := insert (c₀.data.regs addr) c₀.touched } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictHonest hSlice hT hP hiRegs fuel fuel' (by omega)
                ⟨by dsimp; omega, ?_, by dsimp; omega, hq, by dsimp; rw [htch]⟩
                (hiRegs_set_emb8 hHi dst (c₀.data.mem (c₀.data.regs addr))) (hNextH _ hStepMem)
              dsimp only; rw [← hdata]; exact RamGadgets.proj8Data_set_emb8 _ _ _
          | store addr src =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq,
                ht0, ht1, ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next
                  { c₀ with
                    pc := c₀.pc + 1,
                    data := ⟨c₀.data.regs, Function.update c₀.data.mem (c₀.data.regs addr) (c₀.data.regs src)⟩,
                    time := c₀.time + 1, touched := insert (c₀.data.regs addr) c₀.touched } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictHonest hSlice hT hP hiRegs fuel fuel' (by omega)
                ⟨by dsimp; omega, ?_, by dsimp; omega, hq, by dsimp; rw [htch]⟩ hHi
                (hNextH _ hStepMem)
              simp only [proj8Data, hRegEq, hMemEq]
          | jump tgt =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
                ht0, ht1, ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next { c₀ with pc := tgt, time := c₀.time + 1 } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictHonest hSlice hT hP hiRegs fuel fuel' (by omega)
                ⟨by dsimp, hdata, by dsimp; omega, hq, htch⟩ hHi (hNextH _ hStepMem)
          | branch cnd tgt =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              cases cnd with
              | eq i j =>
                  simp only [shiftLiftInstr8, RamGadgets.liftCond8, ramStep, hpc', hIns,
                    Option.map_some, hRegEq, ht0, ht1, ↓reduceIte, pure_bind]
                  have hStepMem : RAMStep.next
                      { c₀ with
                        pc := if decide (c₀.data.regs i = c₀.data.regs j) = true then tgt else c₀.pc + 1,
                        time := c₀.time + 1 } ∈
                      supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                    simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
                  refine ramRunWithin_shiftLift8_restrictHonest hSlice hT hP hiRegs fuel fuel' (by omega)
                    ⟨by dsimp; split_ifs <;> omega, hdata, by dsimp; omega, hq, htch⟩ hHi
                    (hNextH _ hStepMem)
              | lt i j =>
                  simp only [shiftLiftInstr8, RamGadgets.liftCond8, ramStep, hpc', hIns,
                    Option.map_some, hRegEq, ht0, ht1, ↓reduceIte, pure_bind]
                  have hStepMem : RAMStep.next
                      { c₀ with
                        pc := if decide (c₀.data.regs i < c₀.data.regs j) = true then tgt else c₀.pc + 1,
                        time := c₀.time + 1 } ∈
                      supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                    simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
                  refine ramRunWithin_shiftLift8_restrictHonest hSlice hT hP hiRegs fuel fuel' (by omega)
                    ⟨by dsimp; split_ifs <;> omega, hdata, by dsimp; omega, hq, htch⟩ hHi
                    (hNextH _ hStepMem)
          | rand dst hi =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
                bind_assoc, pure_bind, simulateQ_bind, map_bind]
              rw [hRegEq hi]
              congr 1; funext x
              have hfX : Fits w x.val := by
                by_contra hnf; apply hNotFault₀
                simp only [ramStepWithin, hIns, hPre₀, ↓reduceIte, ramStep, bind_assoc, pure_bind]
                rw [mem_supportAnsAt_query_inl_bind]
                exact ⟨x, by simp [hnf, mem_supportAnsAt_pure]⟩
              simp only [hfX, ↓reduceIte, ht0, ht1]
              have hStepMem : RAMStep.next
                  { c₀ with
                    pc := c₀.pc + 1, data := c₀.data.set dst x.val,
                    time := c₀.time + 1 } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp only [ramStepWithin, hIns, hPre₀, ↓reduceIte, ramStep, bind_assoc, pure_bind]
                rw [mem_supportAnsAt_query_inl_bind]
                exact ⟨x, by simp [hfX, ht0, mem_supportAnsAt_pure]⟩
              refine ramRunWithin_shiftLift8_restrictHonest hSlice hT hP hiRegs fuel fuel' (by omega)
                ⟨by dsimp; omega, ?_, by dsimp; omega, hq, htch⟩ (hiRegs_set_emb8 hHi dst x.val)
                (hNextH _ hStepMem)
              dsimp only; rw [RamGadgets.proj8Data_set_emb8, hdata]
          | query ptr len out outLen =>
              have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
                by_contra hnf; apply hNotFault₀
                simp [ramStepWithin, hIns, hPre₀, ramStep, hnf, supportAnsAt]
              have hDecSome : ∃ q0 rem, BitCodec.decode (α := W.Domain)
                  (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (q0, rem) := by
                cases hd : BitCodec.decode (α := W.Domain)
                    (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
                | none =>
                    exfalso; apply hNotFault₀
                    simp [ramStepWithin, hIns, hPre₀, ramStep, hfA, hd, supportAnsAt]
                | some qr => exact ⟨qr.1, qr.2, rfl⟩
              obtain ⟨q0, rem, hDec⟩ := hDecSome
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq, hMemEq,
                hfA, ↓reduceIte, hDec, bind_assoc, simulateQ_bind]
              have hQEq : simulateQ (restrictHonest (spec := W) P)
                  (query (spec := unifSpec + W) (.inr q0)) =
                  restrictHonest (spec := W) P (.inr q0) := by simp [OracleSpec.query]
              rw [hQEq]
              simp only [restrictHonest, bind_map_left, map_bind]
              congr 1; funext ⟨ans, hPans⟩
              have hSh : ShortAnsAt W ansW q0 ans := hP q0 ans hPans
              let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q : W.Domain, W.Range q)
              let ws := packBits w bits
              let o := c₀.data.regs out
              have hfB : Fits w bits.length ∧ Fits w (o + ws.length) := by
                by_contra hnf; apply hNotFault₀
                simp only [ramStepWithin, hIns, hPre₀, ↓reduceIte, ramStep, hfA, hDec,
                  bind_assoc]
                rw [mem_supportAnsAt_query_inr_bind]
                exact ⟨ans, hSh, by simp [bits, ws, o, hnf, mem_supportAnsAt_pure]⟩
              have hT2₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ := by
                by_contra hOver; apply hNotFault₀
                simp only [ramStepWithin, hIns, hPre₀, ↓reduceIte, ramStep, hfA, hDec,
                  bind_assoc]
                rw [mem_supportAnsAt_query_inr_bind]
                exact ⟨ans, hSh, by simp [bits, ws, o, hfB, hOver, mem_supportAnsAt_pure]⟩
              have hT2 : c.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T := by omega
              dsimp only [bits, ws, o] at hfB hT2 hT2₀
              simp only [hfB, and_self, ↓reduceIte, simulateQ_pure, pure_bind]
              simp only [hT2, hT2₀, ↓reduceIte, simulateQ_pure, pure_bind]
              have hStepMem : RAMStep.next
                  { c₀ with
                    pc := c₀.pc + 1,
                    data := (⟨c₀.data.regs, writeWords c₀.data.mem o ws⟩ : RAMData r).set outLen bits.length,
                    time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length,
                    queries := c₀.queries + 1,
                    touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                      Finset.Ico o (o + ws.length) } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp only [ramStepWithin, hIns, hPre₀, ↓reduceIte, ramStep, hfA, hDec,
                  bind_assoc]
                rw [mem_supportAnsAt_query_inr_bind]
                exact ⟨ans, hSh, by simp [bits, ws, o, hfB, hT2₀, mem_supportAnsAt_pure, RAMData.set]⟩
              refine ramRunWithin_shiftLift8_restrictHonest hSlice hT hP hiRegs fuel fuel' (by omega)
                ⟨by dsimp; omega, ?_, by dsimp only [o, ws]; omega, by dsimp; omega, by dsimp; rw [htch]⟩
                (hiRegs_set_emb8 (d := ⟨c.data.regs, writeWords c.data.mem o ws⟩) hHi outLen bits.length)
                (hNextH _ hStepMem)
              dsimp only; rw [← hdata]
              exact RamGadgets.proj8Data_set_emb8
                ⟨c.data.regs, writeWords (proj8Data c.data).mem ((proj8Data c.data).regs out)
                  (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q : W.Domain, W.Range q)))⟩
                outLen (BitCodec.encode (⟨q0, ans⟩ : Σ q : W.Domain, W.Range q)).length
          | «macro» _ _ _ _ _ =>
              exfalso; apply hNotFault₀
              simp [ramStepWithin, hIns, ramStep, RAMMacros.none, supportAnsAt]
          | halt ptr len =>
              have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
                by_contra hnf; apply hNotFault₀
                simp [ramStepWithin, hIns, hPre₀, ramStep, hnf, supportAnsAt]
              have hT2₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
                by_contra hOver; apply hNotFault₀
                simp [ramStepWithin, hIns, hPre₀, ramStep, hfA, hOver, supportAnsAt]
              have hT2 : c.time + 1 + wordsFor w (c₀.data.regs len) ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq, hMemEq,
                hfA, ↓reduceIte, hT2, hT2₀, pure_bind, simulateQ_pure, map_pure]
              congr 1; congr 1; congr 1
              cases c with
              | mk pc d tm q tch =>
                  cases d with
                  | mk regs mem =>
                      simp only [unproj8, unproj8Data]
                      have hDataEq : (⟨regs, c₀.data.mem⟩ : RAMData (r + 8)) =
                          ⟨fun j => if h : j.val < r then c₀.data.regs ⟨j.val, h⟩ else hiRegs j, c₀.data.mem⟩ := by
                        congr 1
                        funext j
                        split_ifs with hlt
                        · exact hRegEq ⟨j.val, hlt⟩
                        · exact hHi j (Nat.le_of_not_lt hlt)
                      have hMem : mem = c₀.data.mem := hMemEq
                      have hTchEq : tch = c₀.touched := htch
                      rw [hMem, hDataEq, hTchEq]

/-- Exact `evalRAMPhase` transfer across a pure prologue `PureExec` followed by `shiftLift8`. -/
theorem evalRAMPhase_shiftLift8_restrictHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off steps T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + steps ≤ T) {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    {c₀ c : RAMCfg (r + 8)} {c₁ : RAMCfg r}
    (hLoad : _root_.MainSecurity.ramLoad w snap bs = some c₀)
    (hLoad₁ : _root_.MainSecurity.ramLoad w (proj8 snap) bs = some c₁)
    (hProl : PureExec w T S memOK p steps c₀ c)
    (hRel : CfgLiftRel off steps c c₁)
    (hHalt : ramRunHaltsAt W w p₀ T₀ Q S ansW memOK post T₀ c₁) :
    simulateQ (restrictHonest (spec := W) P)
        (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      (fun (out, s₀) => (out, unproj8 c.data.regs s₀)) <$>
        simulateQ (restrictHonest (spec := W) P)
          (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) bs) := by
  have hUnwrap : ∀ {r' : ℕ} (hi : Option (List Bool × RAMSnapshot r') → List Bool × RAMSnapshot (r + 8))
      (f : Option (List Bool × RAMCfg r') → Option (List Bool × RAMSnapshot r'))
      (g : Option (List Bool × RAMCfg r') → List Bool × RAMSnapshot (r + 8)),
      (∀ o, hi (f o) = g o) →
      ∀ (comp : OracleComp (unifSpec + specHonest (spec := W) P) (Option (List Bool × RAMCfg r'))),
        hi <$> (f <$> comp) = g <$> comp := fun hi f g hfg comp => by
    rw [Functor.map_map]; congr 1; funext o; exact hfg o
  have hBase := ramRunWithin_shiftLift8_restrictHonest hSlice hT hP c.data.regs T₀ (T - steps)
    (by omega) hRel (fun _ _ => rfl) hHalt
  have hFuelEq : steps + (T - steps) = T := Nat.add_sub_cancel' (by omega)
  have hLHS : simulateQ (restrictHonest (spec := W) P)
        (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      (fun o => match o with | some p' => p' | none => ([], RAMSnapshot.empty (r + 8))) <$>
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
          simulateQ (restrictHonest (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p T (T - steps) c)) := by
    unfold _root_.MainSecurity.evalRAMPhase _root_.MainSecurity.ramRunPhase
    rw [hLoad]
    dsimp only
    have hR := hProl.ramRunWithin (W := W) (fuel := T - steps)
    rw [hFuelEq] at hR
    rw [hR]
    simp only [simulateQ_bind, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun o => ?_
    cases o <;> simp
  have hRHS : (fun (out, s₀) => (out, unproj8 c.data.regs s₀)) <$>
        simulateQ (restrictHonest (spec := W) P)
          (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) bs) =
      (fun o => match o with
        | some p' => p'
        | none => ([], unproj8 c.data.regs (RAMSnapshot.empty r))) <$>
        ((fun o => o.map fun (out, c') => (out, unproj8 c.data.regs ⟨c'.data, c'.touched⟩)) <$>
          simulateQ (restrictHonest (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₁)) := by
    unfold _root_.MainSecurity.evalRAMPhase _root_.MainSecurity.ramRunPhase
    rw [hLoad₁]
    dsimp only
    simp only [simulateQ_bind, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun o => ?_
    cases o <;> simp
  -- Neither side ever produces `none` because `p₀` halts (`hHalt`)!
  have hNoNone : ∀ (o : Option (List Bool × RAMCfg r)),
      o ∈ support (simulateQ (restrictHonest (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₁)) →
      o ≠ none := by
    intro o ho
    have hAux : ∀ (fuel : ℕ) {c' : RAMCfg r},
        ramRunHaltsAt W w p₀ T₀ Q S ansW memOK post fuel c' →
        none ∉ support (simulateQ (restrictHonest (spec := W) P)
          (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c')) := by
      intro fuel
      induction fuel with
      | zero => intro _ h; exact False.elim h
      | succ fuel ih =>
          intro c' hH
          have hNext := hH.2.2.2.2.2
          have hNF : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c') := fun hf => hNext .fault hf
          rw [ramRunWithin, simulateQ_bind, mem_support_bind_iff]
          rintro ⟨st, hst, hnone⟩
          have hInSupp : st ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c') := by
            have hSub : ∀ {α : Type} (oa : OracleComp (unifSpec + W) α) (x : α),
                x ∈ support (simulateQ (restrictHonest (spec := W) P) oa) →
                x ∈ supportAnsAt (spec := W) ansW oa := by
              intro α oa
              induction oa using OracleComp.inductionOn with
              | pure a => intro x hx; simpa [supportAnsAt] using hx
              | query_bind q mx ihq =>
                  intro x hx
                  rcases q with u | q'
                  · simp only [simulateQ_query_bind, restrictHonest, mem_support_bind_iff] at hx
                    obtain ⟨a, _, hx⟩ := hx
                    change x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inl u) >>= mx)
                    rw [mem_supportAnsAt_query_inl_bind]
                    exact ⟨a, ihq a x hx⟩
                  · simp only [simulateQ_query_bind, restrictHonest, mem_support_bind_iff] at hx
                    obtain ⟨a, haMem, hx⟩ := hx
                    simp at haMem
                    change x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inr q') >>= mx)
                    rw [mem_supportAnsAt_query_inr_bind]
                    exact ⟨a, hP q' a haMem, ihq a x hx⟩
            exact hSub _ st hst
          cases st with
          | fault => exact hNF hInSupp
          | halt _ _ => simp at hnone
          | next c'' => exact ih (hNext (.next c'') hInSupp) hnone
    intro hEq; subst hEq; exact hAux T₀ hHalt ho
  rw [hLHS, hRHS, hBase, Functor.map_map, Functor.map_map]
  simp only [map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun o ho => ?_
  cases o with
  | none => exact absurd rfl (hNoNone none ho)
  | some p' => rfl

/-- Auxiliary lemma: once `c.queries = Q`, `ramRunHaltsAt` forbids any further `.query`
instructions, so `ramRunHaltsAt` and `ramCanonQueriesWhere` transfer to any `ans₂` and any
`qBufOK'`. -/
theorem ramRunHaltsAt_zeroRemQueries_congr {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK' : ℕ → List Bool → Prop} :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      c.queries = Q →
      ramRunHaltsAt W w p T Q S ans₁ memOK post fuel c →
      ramRunHaltsAt W w p T Q S ans₂ memOK post fuel c ∧
      ramCanonQueriesWhere W w qBufOK' p T ans₂ fuel c
  | 0, _, _, hH => False.elim hH
  | fuel + 1, c, hqEq, ⟨ht, hq, hs, hm, hPre, hNext⟩ => by
      have hNotQ : ∀ ptr len out outLen, p[c.pc]? ≠ some (.query ptr len out outLen) := by
        intro ptr len out outLen hp
        unfold _root_.MainSecurity.ramQueryPreOK at hPre
        rw [hp] at hPre
        omega
      have hStepEq : supportAnsAt (spec := W) ans₂ (ramStepWithin (spec := W) w RAMMacros.none T p c) =
          supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
        unfold ramStepWithin
        cases hp : p[c.pc]? with
        | none => rfl
        | some ins =>
            dsimp only
            split_ifs with hPreT
            · cases ins with
              | query ptr len out outLen => exact absurd hp (hNotQ ptr len out outLen)
              | rand dst hi =>
                  ext st
                  simp only [ramStep, hp, bind_assoc, pure_bind, mem_supportAnsAt_query_inl_bind]
                  constructor <;> (rintro ⟨v, hv⟩; refine ⟨v, ?_⟩; split_ifs at hv ⊢ <;>
                    (try simp only [mem_supportAnsAt_pure] at hv ⊢) <;>
                    (try split_ifs at hv ⊢ <;> simp only [mem_supportAnsAt_pure] at hv ⊢) <;> exact hv)
              | «macro» _ _ _ _ _ =>
                  ext st
                  simp [ramStep, hp, RAMMacros.none, mem_supportAnsAt_pure]
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
              | halt _ _ =>
                  ext st
                  simp only [ramStep, hp]
                  (try split_ifs) <;> simp only [pure_bind, mem_supportAnsAt_pure] <;>
                    (try split_ifs <;> simp only [mem_supportAnsAt_pure])
            · rfl
      have hQPres : ∀ c', RAMStep.next c' ∈ supportAnsAt (spec := W) ans₁
          (ramStepWithin (spec := W) w RAMMacros.none T p c) → c'.queries = c.queries := by
        intro c' hmem
        unfold ramStepWithin at hmem
        cases hp : p[c.pc]? with
        | none => rw [hp] at hmem; simp [mem_supportAnsAt_pure] at hmem
        | some ins =>
            rw [hp] at hmem; dsimp only at hmem
            split_ifs at hmem with hPreT
            · cases ins with
              | query ptr len out outLen => exact absurd hp (hNotQ ptr len out outLen)
              | «macro» _ _ _ _ _ =>
                  simp [ramStep, hp, RAMMacros.none, mem_supportAnsAt_pure] at hmem
              | rand dst hi =>
                  simp only [ramStep, hp, bind_assoc, pure_bind] at hmem
                  rw [mem_supportAnsAt_query_inl_bind] at hmem
                  obtain ⟨v, hv⟩ := hmem
                  split_ifs at hv <;> simp only [mem_supportAnsAt_pure] at hv
                  · split_ifs at hv <;> simp only [mem_supportAnsAt_pure] at hv
                    · cases hv; rfl
                    · cases hv
                  · cases hv
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
              | halt _ _ =>
                  simp only [ramStep, hp] at hmem
                  (try split_ifs at hmem) <;> simp only [pure_bind, mem_supportAnsAt_pure] at hmem <;>
                    (try split_ifs at hmem <;> simp only [mem_supportAnsAt_pure] at hmem) <;>
                    (try cases hmem) <;> rfl
            · simp [mem_supportAnsAt_pure] at hmem
      refine ⟨⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩, ?_, fun st hst => ?_⟩
      · rw [hStepEq] at hst
        have hN := hNext st hst
        cases st with
        | fault => exact hN
        | halt _ _ => exact hN
        | next c' =>
            exact (ramRunHaltsAt_zeroRemQueries_congr (ans₁ := ans₁) (ans₂ := ans₂)
              (qBufOK' := qBufOK') fuel (by rw [hQPres c' hst, hqEq]) hN).1
      · cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len out outLen => exact absurd hp (hNotQ ptr len out outLen)
            | _ => trivial
      · rw [hStepEq] at hst
        have hN := hNext st hst
        cases st with
        | fault => exact False.elim hN
        | halt _ _ => trivial
        | next c' =>
            exact (ramRunHaltsAt_zeroRemQueries_congr (ans₁ := ans₁) (ans₂ := ans₂)
              (qBufOK' := qBufOK') fuel (by rw [hQPres c' hst, hqEq]) hN).2

@[expose] def isBadSum {ι : Type} {W : OracleSpec ι} (bad : W.Domain → Prop) :
    (unifSpec + W).Domain → Prop
  | .inl _ => False
  | .inr q => bad q

instance instDecidablePredIsBadSum {ι : Type} {W : OracleSpec ι}
    (bad : W.Domain → Prop) [DecidablePred bad] :
    DecidablePred (isBadSum (W := W) bad) := fun t =>
  match t with
  | .inl _ => isFalse id
  | .inr q => inferInstanceAs (Decidable (bad q))

/-- **Single-query (`Q = 1`) answer-budget congruence & canonical-query strengthening:**
if `p` halts in `≤ 1` query under `ans₁` (starting with `c.queries = 0`) and NEVER issues a `bad`
query along `simulateQ (restrictHonest P)` (where `¬ bad q → ans₁ q = ans₂ q`), then `p` ALSO halts
under `ans₂` with the same postcondition AND every canonical query buffer satisfies `¬ bad q`! -/
theorem ramRunHaltsAt_congr_ansBudget_oneQuery {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hLaw : LawfulBitCodec W.Domain)
    {r w T S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    {bad : W.Domain → Prop} [DecidablePred bad]
    (hAnsEq : ∀ q, ¬ bad q → ans₁ q = ans₂ q)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    (hCanQ : ∀ rawLen bs, qBufOK rawLen bs → ∃ q : W.Domain, bs = BitCodec.encode q) :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      c.queries = 0 →
      ramRunHaltsAt W w p T 1 S ans₁ memOK post fuel c →
      ramCanonQueriesWhere W w qBufOK p T ans₁ fuel c →
      OracleComp.IsQueryBoundP
        (simulateQ (restrictHonest (spec := W) P) (ramRunWithin (spec := W) w RAMMacros.none p T fuel c))
        (isBadSum (W := W) bad) 0 →
      ramRunHaltsAt W w p T 1 S ans₂ memOK post fuel c ∧
      ramCanonQueriesWhere W w
        (fun rawLen bs => qBufOK rawLen bs ∧ ∀ q, BitCodec.decode bs = some (q, []) → ¬ bad q)
        p T ans₂ fuel c
  | 0, _, _, hH, _, _ => False.elim hH
  | fuel + 1, c, hq0, hH, hC, hNoBad => by
      obtain ⟨ht, hq, hs, hm, hPre, hNext⟩ := hH
      obtain ⟨hCan, hCanN⟩ := hC
      have hNotFault : RAMStep.fault ∉ supportAnsAt (spec := W) ans₁
          (ramStepWithin (spec := W) w RAMMacros.none T p c) := fun hf => hNext .fault hf
      have hPureNext : ∀ (c' : RAMCfg r),
          (∀ ptr len out outLen, p[c.pc]? ≠ some (.query ptr len out outLen)) →
          ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') →
          c'.queries = 0 →
          ramRunHaltsAt W w p T 1 S ans₂ memOK post (fuel + 1) c ∧
          ramCanonQueriesWhere W w
            (fun rawLen bs => qBufOK rawLen bs ∧ ∀ q, BitCodec.decode bs = some (q, []) → ¬ bad q)
            p T ans₂ (fuel + 1) c := by
        intro c' hNQ hStep hq'
        rw [_root_.MainSecurity.ramRunWithin.eq_def] at hNoBad
        dsimp only at hNoBad
        rw [hStep, pure_bind] at hNoBad
        have hMem : RAMStep.next c' ∈ supportAnsAt (spec := W) ans₁
            (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
          rw [hStep, mem_supportAnsAt_pure]
        have hRec := ramRunHaltsAt_congr_ansBudget_oneQuery hLaw hAnsEq hCanQ fuel hq'
          (hNext _ hMem) (hCanN _ hMem) hNoBad
        refine ⟨⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩, ?_, fun st hst => ?_⟩
        · rw [hStep, mem_supportAnsAt_pure] at hst; subst hst; exact hRec.1
        · cases hp : p[c.pc]? with
          | none => trivial
          | some ins =>
              cases ins with
              | query ptr len o ol => exact absurd hp (hNQ ptr len o ol)
              | _ => trivial
        · rw [hStep, mem_supportAnsAt_pure] at hst; subst hst; exact hRec.2
      cases hp : p[c.pc]? with
      | none =>
          exfalso; apply hNotFault; simp [ramStepWithin, hp, supportAnsAt]
      | some ins =>
          have hPreT : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T := by
            by_contra hOver; apply hNotFault
            simp [ramStepWithin, hp, hOver, supportAnsAt]
          cases ins with
          | query ptr len out outLen =>
              have hBud : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
                dsimp only [ramInstrPreCost] at hPreT; omega
              have hQBuf : qBufOK (c.data.regs len)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) := by
                rw [hp] at hCan; exact hCan hBud
              obtain ⟨q0, hBs⟩ := hCanQ _ _ hQBuf
              have hDec : BitCodec.decode (α := W.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q0, []) := by
                rw [hBs]; simpa using hLaw q0 []
              have hfA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
                by_contra hnf; apply hNotFault
                simp [ramStepWithin, hp, hPreT, ramStep, hnf, supportAnsAt]
              have hNotBad0 : ¬ bad q0 := by
                rw [_root_.MainSecurity.ramRunWithin.eq_def] at hNoBad
                dsimp only at hNoBad
                have hQ : simulateQ (restrictHonest (spec := W) P)
                    (query (spec := unifSpec + W) (.inr q0)) =
                    restrictHonest (spec := W) P (.inr q0) := by simp [OracleSpec.query]
                simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, hfA, hDec, bind_assoc,
                  simulateQ_bind, hQ, restrictHonest, map_eq_bind_pure_comp, Function.comp,
                  pure_bind] at hNoBad
                rw [OracleComp.isQueryBoundP_query_bind_iff] at hNoBad
                exact hNoBad.1.resolve_right (by omega)
              have hAEq : ans₁ q0 = ans₂ q0 := hAnsEq q0 hNotBad0
              have hSuppEq : supportAnsAt (spec := W) ans₂
                    (ramStepWithin (spec := W) w RAMMacros.none T p c) =
                  supportAnsAt (spec := W) ans₁
                    (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
                ext st
                simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, hfA, hDec, bind_assoc,
                  mem_supportAnsAt_query_inr_bind]
                constructor
                · rintro ⟨ans, hSh, hst⟩
                  refine ⟨ans, by unfold ShortAnsAt at hSh ⊢; omega, ?_⟩
                  split_ifs at hst ⊢ <;> simp only [pure_bind, mem_supportAnsAt_pure] at hst ⊢ <;>
                    (try split_ifs at hst ⊢ <;> simp only [mem_supportAnsAt_pure] at hst ⊢) <;>
                    exact hst
                · rintro ⟨ans, hSh, hst⟩
                  refine ⟨ans, by unfold ShortAnsAt at hSh ⊢; omega, ?_⟩
                  split_ifs at hst ⊢ <;> simp only [pure_bind, mem_supportAnsAt_pure] at hst ⊢ <;>
                    (try split_ifs at hst ⊢ <;> simp only [mem_supportAnsAt_pure] at hst ⊢) <;>
                    exact hst
              have hNextQ : ∀ c', RAMStep.next c' ∈ supportAnsAt (spec := W) ans₁
                  (ramStepWithin (spec := W) w RAMMacros.none T p c) → c'.queries = 1 := by
                intro c' hmem
                simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, hfA, hDec, bind_assoc,
                  mem_supportAnsAt_query_inr_bind] at hmem
                obtain ⟨ans, _, hmem⟩ := hmem
                split_ifs at hmem <;> simp only [pure_bind, mem_supportAnsAt_pure] at hmem
                · split_ifs at hmem <;> simp only [mem_supportAnsAt_pure] at hmem
                  · cases hmem; dsimp; omega
                  · cases hmem
                · cases hmem
              refine ⟨⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩, ?_, fun st hst => ?_⟩
              · rw [hSuppEq] at hst
                have hN := hNext st hst
                cases st with
                | fault => exact hN
                | halt _ _ => exact hN
                | next c' =>
                    exact (ramRunHaltsAt_zeroRemQueries_congr (ans₁ := ans₁) (ans₂ := ans₂)
                      (qBufOK' := fun rawLen bs => qBufOK rawLen bs ∧
                        ∀ q, BitCodec.decode bs = some (q, []) → ¬ bad q)
                      fuel (hNextQ c' hst) hN).1
              · rw [hp]; intro _
                refine ⟨hQBuf, fun q hqD => ?_⟩
                rw [hDec] at hqD; cases hqD; exact hNotBad0
              · rw [hSuppEq] at hst
                have hN := hNext st hst
                cases st with
                | fault => exact False.elim hN
                | halt _ _ => trivial
                | next c' =>
                    exact (ramRunHaltsAt_zeroRemQueries_congr (ans₁ := ans₁) (ans₂ := ans₂)
                      (qBufOK' := fun rawLen bs => qBufOK rawLen bs ∧
                        ∀ q, BitCodec.decode bs = some (q, []) → ¬ bad q)
                      fuel (hNextQ c' hst) hN).2
          | rand dst hi =>
              have ht1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreT; omega
              have hSuppEq : supportAnsAt (spec := W) ans₂
                    (ramStepWithin (spec := W) w RAMMacros.none T p c) =
                  supportAnsAt (spec := W) ans₁
                    (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
                ext st
                simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, bind_assoc, pure_bind,
                  mem_supportAnsAt_query_inl_bind]
                constructor <;>
                  (rintro ⟨v, hv⟩; refine ⟨v, ?_⟩; split_ifs at hv ⊢
                   · by_cases hT : c.time + 1 ≤ T <;>
                       (simp only [hT, ↓reduceIte, mem_supportAnsAt_pure] at hv ⊢; exact hv)
                   · simp only [mem_supportAnsAt_pure] at hv ⊢; exact hv)
              rw [_root_.MainSecurity.ramRunWithin.eq_def] at hNoBad
              dsimp only at hNoBad
              have hQ : simulateQ (restrictHonest (spec := W) P)
                  (query (spec := unifSpec + W) (.inl (c.data.regs hi))) =
                  restrictHonest (spec := W) P (.inl (c.data.regs hi)) := by simp [OracleSpec.query]
              simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, bind_assoc, pure_bind,
                simulateQ_bind, hQ, restrictHonest] at hNoBad
              rw [OracleComp.isQueryBoundP_query_bind_iff] at hNoBad
              refine ⟨⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩, by rw [hp]; trivial, fun st hst => ?_⟩
              · rw [hSuppEq] at hst
                have hN := hNext st hst
                have hCN := hCanN st hst
                simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, bind_assoc, pure_bind,
                  mem_supportAnsAt_query_inl_bind] at hst
                obtain ⟨x, hx⟩ := hst
                have hfX : Fits w x.val := by
                  by_contra hnf; simp [hnf, mem_supportAnsAt_pure] at hx
                  subst hx; exact hN
                simp only [hfX, ↓reduceIte, ht1, mem_supportAnsAt_pure] at hx
                subst hx
                have hNBx := hNoBad.2 x
                simp only [isBadSum, ↓reduceIte, hfX, ht1, simulateQ_pure, pure_bind] at hNBx
                exact (ramRunHaltsAt_congr_ansBudget_oneQuery hLaw hAnsEq hCanQ fuel (by dsimp; exact hq0) hN hCN hNBx).1
              · rw [hSuppEq] at hst
                have hN := hNext st hst
                have hCN := hCanN st hst
                simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, bind_assoc, pure_bind,
                  mem_supportAnsAt_query_inl_bind] at hst
                obtain ⟨x, hx⟩ := hst
                have hfX : Fits w x.val := by
                  by_contra hnf; simp [hnf, mem_supportAnsAt_pure] at hx
                  subst hx; exact hN
                simp only [hfX, ↓reduceIte, ht1, mem_supportAnsAt_pure] at hx
                subst hx
                have hNBx := hNoBad.2 x
                simp only [isBadSum, ↓reduceIte, hfX, ht1, simulateQ_pure, pure_bind] at hNBx
                exact (ramRunHaltsAt_congr_ansBudget_oneQuery hLaw hAnsEq hCanQ fuel (by dsimp; exact hq0) hN hCN hNBx).2
          | const dst val =>
              have ht1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreT; omega
              have hf : Fits w val := by
                by_contra hnf; apply hNotFault
                simp [ramStepWithin, hp, hPreT, ramStep, hnf, supportAnsAt]
              exact hPureNext { c with pc := c.pc + 1, data := c.data.set dst val, time := c.time + 1 }
                (fun _ _ _ _ h => by rw [hp] at h; cases h)
                (by simp [ramStepWithin, hp, hPreT, ramStep, hf, ht1]) hq0
          | copy dst src =>
              have ht1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreT; omega
              exact hPureNext
                { c with pc := c.pc + 1, data := c.data.set dst (c.data.regs src), time := c.time + 1 }
                (fun _ _ _ _ h => by rw [hp] at h; cases h)
                (by simp [ramStepWithin, hp, hPreT, ramStep, ht1]) hq0
          | bin op dst a b =>
              have ht1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreT; omega
              have hf : Fits w (op.eval (c.data.regs a) (c.data.regs b)) := by
                by_contra hnf; apply hNotFault
                simp [ramStepWithin, hp, hPreT, ramStep, hnf, supportAnsAt]
              exact hPureNext
                { c with
                  pc := c.pc + 1,
                  data := c.data.set dst (op.eval (c.data.regs a) (c.data.regs b)),
                  time := c.time + 1 }
                (fun _ _ _ _ h => by rw [hp] at h; cases h)
                (by simp [ramStepWithin, hp, hPreT, ramStep, hf, ht1]) hq0
          | load dst addr =>
              have ht1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreT; omega
              exact hPureNext
                { c with
                  pc := c.pc + 1,
                  data := c.data.set dst (c.data.mem (c.data.regs addr)),
                  time := c.time + 1,
                  touched := insert (c.data.regs addr) c.touched }
                (fun _ _ _ _ h => by rw [hp] at h; cases h)
                (by simp [ramStepWithin, hp, hPreT, ramStep, ht1]) hq0
          | store addr src =>
              have ht1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreT; omega
              exact hPureNext
                { c with
                  pc := c.pc + 1,
                  data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs addr) (c.data.regs src)⟩,
                  time := c.time + 1,
                  touched := insert (c.data.regs addr) c.touched }
                (fun _ _ _ _ h => by rw [hp] at h; cases h)
                (by simp [ramStepWithin, hp, hPreT, ramStep, ht1]) hq0
          | jump tgt =>
              have ht1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreT; omega
              exact hPureNext { c with pc := tgt, time := c.time + 1 }
                (fun _ _ _ _ h => by rw [hp] at h; cases h)
                (by simp [ramStepWithin, hp, hPreT, ramStep, ht1]) hq0
          | branch cnd tgt =>
              have ht1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreT; omega
              exact hPureNext
                { c with
                  pc := if (match cnd with
                    | .eq i j => decide (c.data.regs i = c.data.regs j)
                    | .lt i j => decide (c.data.regs i < c.data.regs j)) = true then tgt else c.pc + 1,
                  time := c.time + 1 }
                (fun _ _ _ _ h => by rw [hp] at h; cases h)
                (by cases cnd <;> simp [ramStepWithin, hp, hPreT, ramStep, ht1]) hq0
          | «macro» _ _ _ _ _ =>
              exfalso; apply hNotFault
              simp [ramStepWithin, hp, ramStep, RAMMacros.none, supportAnsAt]
          | halt ptr len =>
              have hSuppEq : supportAnsAt (spec := W) ans₂
                    (ramStepWithin (spec := W) w RAMMacros.none T p c) =
                  supportAnsAt (spec := W) ans₁
                    (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
                ext st
                simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep]
                split_ifs <;> simp only [pure_bind, mem_supportAnsAt_pure]
                split_ifs <;> simp only [mem_supportAnsAt_pure]
              refine ⟨⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩, by rw [hp]; trivial, fun st hst => ?_⟩
              · rw [hSuppEq] at hst
                have hN := hNext st hst
                cases st with
                | fault => exact hN
                | halt _ _ => exact hN
                | next _ =>
                    simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep] at hst
                    split_ifs at hst <;> simp only [pure_bind, mem_supportAnsAt_pure] at hst
                    · split_ifs at hst <;> simp only [mem_supportAnsAt_pure] at hst <;> cases hst
                    · cases hst
              · rw [hSuppEq] at hst
                have hN := hNext st hst
                cases st with
                | fault => exact False.elim hN
                | halt _ _ => trivial
                | next _ =>
                    simp only [ramStepWithin, hp, hPreT, ↓reduceIte, ramStep] at hst
                    split_ifs at hst <;> simp only [pure_bind, mem_supportAnsAt_pure] at hst
                    · split_ifs at hst <;> simp only [mem_supportAnsAt_pure] at hst <;> cases hst
                    · cases hst

end ShiftLiftAndOneQuery

/-! ## §6. Forward-Secrecy Guard (`scanSmGuardCode`, `corrEpilogueCode`, `CfgLiftLtRel`) -/

section FsGuardExec

private theorem readBitAt_exec {r w T S : ℕ} {memOK : Finset ℕ → Prop}
    (p : RAMProgram (r + 8)) (pc0 : ℕ)
    (h0 : p[pc0]? = some (.bin .div s4 s0 s1))
    (h1 : p[pc0 + 1]? = some (.bin .add s4 s4 s2))
    (h2 : p[pc0 + 2]? = some (.load s5 s4))
    (h3 : p[pc0 + 3]? = some (.bin .mod s6 s0 s1))
    (h4 : p[pc0 + 4]? = some (.bin .shiftRight s5 s5 s6))
    (h5 : p[pc0 + 5]? = some (.bin .and s5 s5 s2))
    (hw0 : 0 < w) (bs : List Bool) (pos : ℕ) (hPos : pos < bs.length)
    (hFitLen : Fits w bs.length) (hFitW : Fits w w)
    (c : RAMCfg (r + 8)) (hpc : c.pc = pc0)
    (hs0 : c.data.regs s0 = pos) (hs1 : c.data.regs s1 = w) (hs2 : c.data.regs s2 = 1)
    (hCard : c.touched.card ≤ S) (hMemOK : memOK c.touched)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c.touched)
    (hMem : ∀ j < wordsFor w bs.length, c.data.mem (1 + j) = (packBits w bs).getD j 0)
    (hTime : c.time + 6 ≤ T) :
    ∃ c' : RAMCfg (r + 8),
      PureExec w T S memOK p 6 c c' ∧
      c'.pc = pc0 + 6 ∧
      c'.data.regs s0 = pos ∧
      c'.data.regs s1 = w ∧
      c'.data.regs s2 = 1 ∧
      c'.data.regs s3 = c.data.regs s3 ∧
      c'.data.regs s5 = (if bs.getD pos false then 1 else 0) ∧
      c'.data.regs s7 = c.data.regs s7 ∧
      c'.data.mem = c.data.mem ∧
      c'.touched = c.touched ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + 6 ∧
      c'.queries = c.queries := by
  have hDivLt : pos / w < wordsFor w bs.length := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    apply Nat.div_lt_of_lt_mul
    have hdm := Nat.div_add_mod (bs.length + w - 1) w
    have hmod := Nat.mod_lt (bs.length + w - 1) hw0
    omega
  have hFitDiv : Fits w (pos / w) := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hPos hFitLen)
  have hFitAddr : Fits w (pos / w + 1) := by
    have hle := Nat.div_le_self pos w
    exact lt_of_le_of_lt (by omega) hFitLen
  have hFitMod : Fits w (pos % w) := lt_trans (Nat.mod_lt _ hw0) hFitW
  have hFit1 : Fits w 1 := lt_of_le_of_lt hw0 hFitW
  have h0' : p[c.pc]? = some (.bin .div s4 s0 s1) := by rw [hpc]; exact h0
  have e0 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h0'
    (by dsimp [RAMBinOp.eval]; rw [hs0, hs1]; exact hFitDiv) (by omega) hCard hMemOK
  set c1 := { c with pc := c.pc + 1, data := c.data.set s4 (pos / w), time := c.time + 1 }
  have hEq1 :
      ({ c with
          pc := c.pc + 1,
          data := c.data.set s4 (RAMBinOp.div.eval (c.data.regs s0) (c.data.regs s1)),
          time := c.time + 1 } : RAMCfg (r + 8)) = c1 := by simp [c1, RAMBinOp.eval, hs0, hs1]
  rw [hEq1] at e0
  have h1' : p[c1.pc]? = some (.bin .add s4 s4 s2) := by
    have : c1.pc = pc0 + 1 := by dsimp [c1]; omega
    rw [this]; exact h1
  have e1 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h1'
    (by dsimp [RAMBinOp.eval]; simp [c1, RAMData.set, hs2, hFitAddr])
    (by dsimp [c1]; omega) hCard hMemOK
  set c2 := { c1 with
      pc := c1.pc + 1,
      data := c1.data.set s4 (RAMBinOp.add.eval (c1.data.regs s4) (c1.data.regs s2)),
      time := c1.time + 1 }
  have hs4_2 : c2.data.regs s4 = 1 + pos / w := by
    simp [c2, c1, RAMData.set, RAMBinOp.eval, hs2, Nat.add_comm]
  have h2' : p[c2.pc]? = some (.load s5 s4) := by
    have : c2.pc = pc0 + 2 := by dsimp [c2, c1]; omega
    rw [this]; exact h2
  have e2 := pureExec_load (w := w) (T := T) (S := S) (memOK := memOK) h2'
    (by dsimp [c2, c1]; omega) hCard hMemOK
  have htch3 : insert (c2.data.regs s4) c2.touched = c.touched := by
    rw [hs4_2]
    exact Finset.insert_eq_of_mem (hInTch (Finset.mem_range.mpr (by omega)))
  set c3 := { c2 with
      pc := c2.pc + 1,
      data := c2.data.set s5 (c2.data.mem (c2.data.regs s4)),
      time := c2.time + 1, touched := insert (c2.data.regs s4) c2.touched }
  have hs5_3 : c3.data.regs s5 = (packBits w bs).getD (pos / w) 0 := by
    simp only [c3, RAMData.set, Function.update_self, hs4_2]
    exact hMem _ hDivLt
  have hs0_3 : c3.data.regs s0 = pos := by simp [c3, c2, c1, RAMData.set, hs0]
  have hs1_3 : c3.data.regs s1 = w := by simp [c3, c2, c1, RAMData.set, hs1]
  have htch3' : c3.touched = c.touched := htch3
  have hCard3 : c3.touched.card ≤ S := htch3' ▸ hCard
  have hMem3 : memOK c3.touched := htch3' ▸ hMemOK
  have h3' : p[c3.pc]? = some (.bin .mod s6 s0 s1) := by
    have : c3.pc = pc0 + 3 := by dsimp [c3, c2, c1]; omega
    rw [this]; exact h3
  have e3 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h3'
    (by dsimp [RAMBinOp.eval]; rw [hs0_3, hs1_3]; exact hFitMod)
    (by dsimp [c3, c2, c1]; omega) hCard3 hMem3
  set c4 := { c3 with
      pc := c3.pc + 1,
      data := c3.data.set s6 (RAMBinOp.mod.eval (c3.data.regs s0) (c3.data.regs s1)),
      time := c3.time + 1 }
  have hs5_4 : c4.data.regs s5 = (packBits w bs).getD (pos / w) 0 := by
    simp [c4, RAMData.set, hs5_3]
  have hs6_4 : c4.data.regs s6 = pos % w := by
    simp [c4, RAMData.set, RAMBinOp.eval, hs0_3, hs1_3]
  have hFitShr : Fits w (c4.data.regs s5 >>> c4.data.regs s6) := by
    rw [Fits, Nat.shiftRight_eq_div_pow, hs5_4]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (packBits_getD_lt_two_pow hw0 bs _)
  have h4' : p[c4.pc]? = some (.bin .shiftRight s5 s5 s6) := by
    have : c4.pc = pc0 + 4 := by dsimp [c4, c3, c2, c1]; omega
    rw [this]; exact h4
  have e4 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h4' hFitShr
    (by dsimp [c4, c3, c2, c1]; omega) hCard3 hMem3
  set c5 := { c4 with
      pc := c4.pc + 1,
      data := c4.data.set s5 (RAMBinOp.shiftRight.eval (c4.data.regs s5) (c4.data.regs s6)),
      time := c4.time + 1 }
  have hs2_5 : c5.data.regs s2 = 1 := by simp [c5, c4, c3, c2, c1, RAMData.set, hs2]
  have hBitEq : (c5.data.regs s5 &&& 1) = if bs.getD pos false then 1 else 0 := by
    have htb : ((packBits w bs).getD (pos / w) 0).testBit (pos % w) = bs.getD pos false :=
      testBit_packBits_getD hw0 bs pos
    have h5s5 : c5.data.regs s5 = ((packBits w bs).getD (pos / w) 0) >>> (pos % w) := by
      simp [c5, RAMData.set, RAMBinOp.eval, hs5_4, hs6_4]
    rw [h5s5]
    have hAnd : ∀ n, (n &&& 1) = if n.testBit 0 then 1 else 0 := fun n => by
      rw [Nat.and_one_is_mod, Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one n with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hAnd, Nat.testBit_shiftRight, Nat.add_zero, htb]
  have hFitAnd : Fits w (c5.data.regs s5 &&& 1) := by
    rw [hBitEq]; split_ifs <;> [exact hFit1; exact Nat.two_pow_pos w]
  have h5' : p[c5.pc]? = some (.bin .and s5 s5 s2) := by
    have : c5.pc = pc0 + 5 := by dsimp [c5, c4, c3, c2, c1]; omega
    rw [this]; exact h5
  have e5 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h5'
    (by dsimp [RAMBinOp.eval]; rw [hs2_5]; exact hFitAnd)
    (by dsimp [c5, c4, c3, c2, c1]; omega) hCard3 hMem3
  set c6 := { c5 with
      pc := c5.pc + 1,
      data := c5.data.set s5 (RAMBinOp.and.eval (c5.data.regs s5) (c5.data.regs s2)),
      time := c5.time + 1 }
  refine ⟨c6, ((((e0.trans e1).trans e2).trans e3).trans e4).trans e5,
    by dsimp [c6, c5, c4, c3, c2, c1]; omega,
    by simp [c6, c5, c4, RAMData.set, hs0_3],
    by simp [c6, c5, c4, RAMData.set, hs1_3],
    by simp [c6, RAMData.set, hs2_5],
    by simp [c6, c5, c4, c3, c2, c1, RAMData.set],
    by simp [c6, RAMData.set, RAMBinOp.eval, hs2_5, hBitEq],
    by simp [c6, c5, c4, c3, c2, c1, RAMData.set],
    rfl, htch3, fun j => by simp [c6, c5, c4, c3, c2, c1, RAMData.set],
    by dsimp [c6, c5, c4, c3, c2, c1], rfl⟩

private theorem scanSmGuardDecodeLoop_exec {r w qStart corrBase basePC refPC fallPC T S : ℕ}
    {memOK : Finset ℕ → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 59, p[basePC + j]? = (scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC)[j]?)
    (hw4 : 4 ≤ w) (i : ℕ) (tail bs : List Bool)
    (hbs : bs = true :: BitCodec.encode i ++ tail) (htail : 0 < tail.length)
    (hFitLen : Fits w bs.length) (hFitW : Fits w w) (hFit2W : Fits w (2 * w - 1))
    (c0 : RAMCfg (r + 8)) (hCard : c0.touched.card ≤ S) (hMemOK : memOK c0.touched)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c0.touched)
    (hMem : ∀ j < wordsFor w bs.length, c0.data.mem (1 + j) = (packBits w bs).getD j 0) :
    ∀ (d k : ℕ) (c : RAMCfg (r + 8)),
      k + d = min (natToBits i).length (w - 1) →
      k < w - 1 →
      c.pc = basePC + 5 →
      c.data.regs s0 = 1 + 2 * k →
      c.data.regs s1 = w →
      c.data.regs s2 = 1 →
      c.data.regs s3 = 2 ^ k →
      c.data.regs s7 = bitsToNat ((natToBits i).take k) →
      c.data.mem = c0.data.mem →
      c.touched = c0.touched →
      c.time + 23 * d + 8 ≤ T →
      ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
        steps ≤ 23 * d + 8 ∧
        PureExec w T S memOK p steps c c' ∧
        (if (natToBits i).length < w - 1 then
          c'.pc = basePC + 39 ∧ c'.data.regs s0 = 1 + 2 * (natToBits i).length ∧
          c'.data.regs s7 = i
        else
          c'.pc = basePC + 28 ∧ c'.data.regs s0 = 2 * w - 1) ∧
        c'.data.regs s1 = w ∧
        c'.data.regs s2 = 1 ∧
        c'.data.mem = c0.data.mem ∧
        c'.touched = c0.touched ∧
        (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
        c'.time = c.time + steps ∧
        c'.queries = c.queries := by
  have hw0 : 0 < w := by omega
  obtain ⟨hPair1, hPair0, hILen⟩ := natEncode_pair_bit i tail
  have hData := natEncode_data_bit i tail
  have hbsLen : bs.length = 1 + (2 * (natToBits i).length + 2) + tail.length := by
    rw [hbs]; simp [hILen]; omega
  have hSliceAt : ∀ j (hj : j < 59), p[basePC + j]? = (scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC)[j]? :=
    hSlice
  intro d
  induction d with
  | zero =>
      intro k c hkd hkLt hpc hs0 hs1 hs2 hs3 hs7 hmem htch htime
      have hLtW : (natToBits i).length < w - 1 := by omega
      have hkEq : k = (natToBits i).length := by omega
      subst hkEq
      have hPos : 1 + 2 * (natToBits i).length < bs.length := by omega
      obtain ⟨c11, eRead, hpc11, hs0_11, hs1_11, hs2_11, _, hs5_11, hs7_11, hmem11, htch11, hemb11, htime11, hq11⟩ :=
        readBitAt_exec (T := T) (S := S) (memOK := memOK) p (basePC + 5) (hSliceAt 5 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 6 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 7 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 8 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 9 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 10 (by decide))
          hw0 bs (1 + 2 * (natToBits i).length) hPos hFitLen hFitW c hpc hs0 hs1 hs2
          (htch ▸ hCard) (htch ▸ hMemOK) (htch ▸ hInTch) (fun j hj => (congrFun hmem _).trans (hMem j hj))
          (by omega)
      have hBitF : bs.getD (1 + 2 * (natToBits i).length) false = false := by
        rw [hbs, List.getD_eq_getElem?_getD, Nat.add_comm 1]
        exact hPair0
      rw [hBitF] at hs5_11; simp only [Bool.false_eq_true, ↓reduceIte] at hs5_11
      have h11 : p[c11.pc]? = some (.branch (.eq s5 s2) (basePC + 13)) := by
        rw [hpc11]; exact hSliceAt 11 (by decide)
      have e11 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) h11
        (by omega) (htch11 ▸ htch ▸ hCard) (htch11 ▸ htch ▸ hMemOK)
      have hNe : c11.data.regs s5 ≠ c11.data.regs s2 := by rw [hs5_11, hs2_11]; decide
      simp only [hNe, ↓reduceIte] at e11
      set c12 := { c11 with pc := c11.pc + 1, time := c11.time + 1 }
      have h12 : p[c12.pc]? = some (.jump (basePC + 39)) := by
        have : c12.pc = basePC + 12 := by dsimp [c12]; omega
        rw [this]; exact hSliceAt 12 (by decide)
      have e12 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) h12
        (by dsimp [c12]; omega) (htch11 ▸ htch ▸ hCard) (htch11 ▸ htch ▸ hMemOK)
      set cEnd := { c12 with pc := basePC + 39, time := c12.time + 1 }
      have hs7Eq : cEnd.data.regs s7 = i := by
        change c11.data.regs s7 = i
        rw [hs7_11, hs7, List.take_length, bitsToNat_natToBits]
      refine ⟨8, cEnd, le_rfl, (eRead.trans e11).trans e12, ?_, hs1_11, hs2_11,
        hmem11.trans hmem, htch11.trans htch, hemb11, by dsimp [cEnd, c12]; omega, hq11⟩
      simp only [hLtW, ↓reduceIte]
      exact ⟨rfl, hs0_11, hs7Eq⟩
  | succ d ih =>
      intro k c hkd hkLt hpc hs0 hs1 hs2 hs3 hs7 hmem htch htime
      have hkL : k < (natToBits i).length := by omega
      have hPos1 : 1 + 2 * k < bs.length := by omega
      have hPos2 : 2 + 2 * k < bs.length := by omega
      have hPos3 : 3 + 2 * k < bs.length := by omega
      have hFitPos2 : Fits w (2 + 2 * k) := lt_trans hPos2 hFitLen
      have hFitPos3 : Fits w (3 + 2 * k) := lt_trans hPos3 hFitLen
      -- Steps 5..10: read continuation bit `bs[1 + 2*k] = true`
      obtain ⟨c11, eRead1, hpc11, hs0_11, hs1_11, hs2_11, hs3_11, hs5_11, hs7_11, hmem11, htch11, hemb11, htime11, hq11⟩ :=
        readBitAt_exec (T := T) (S := S) (memOK := memOK) p (basePC + 5) (hSliceAt 5 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 6 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 7 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 8 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 9 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 10 (by decide))
          hw0 bs (1 + 2 * k) hPos1 hFitLen hFitW c hpc hs0 hs1 hs2
          (htch ▸ hCard) (htch ▸ hMemOK) (htch ▸ hInTch) (fun j hj => (congrFun hmem _).trans (hMem j hj))
          (by omega)
      have hBitT : bs.getD (1 + 2 * k) false = true := by
        rw [hbs, List.getD_eq_getElem?_getD, Nat.add_comm 1]
        exact hPair1 k hkL
      rw [hBitT] at hs5_11; simp only [↓reduceIte] at hs5_11
      -- Step 11: branch to basePC + 13
      have h11 : p[c11.pc]? = some (.branch (.eq s5 s2) (basePC + 13)) := by
        rw [hpc11]; exact hSliceAt 11 (by decide)
      have e11 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) h11
        (by omega) (htch11 ▸ htch ▸ hCard) (htch11 ▸ htch ▸ hMemOK)
      have hEq11 : c11.data.regs s5 = c11.data.regs s2 := by rw [hs5_11, hs2_11]
      simp only [hEq11, ↓reduceIte] at e11
      set c13 := { c11 with pc := basePC + 13, time := c11.time + 1 }
      -- Step 13: add s0 s0 s2 (`s0 := 2 + 2*k`)
      have h13 : p[c13.pc]? = some (.bin .add s0 s0 s2) := hSliceAt 13 (by decide)
      have e13 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h13
        (by dsimp [c13, RAMBinOp.eval]; rw [hs0_11, hs2_11]; exact lt_of_le_of_lt (by omega) hFitPos2)
        (by dsimp [c13]; omega) (htch11 ▸ htch ▸ hCard) (htch11 ▸ htch ▸ hMemOK)
      set c14 := { c13 with
          pc := c13.pc + 1,
          data := c13.data.set s0 (RAMBinOp.add.eval (c13.data.regs s0) (c13.data.regs s2)),
          time := c13.time + 1 }
      have hs0_14 : c14.data.regs s0 = 2 + 2 * k := by
        simp [c14, c13, RAMData.set, RAMBinOp.eval, hs0_11, hs2_11]; omega
      have hs1_14 : c14.data.regs s1 = w := by simp [c14, c13, RAMData.set, hs1_11]
      have hs2_14 : c14.data.regs s2 = 1 := by simp [c14, c13, RAMData.set, hs2_11]
      have hs3_14 : c14.data.regs s3 = 2 ^ k := by simp [c14, c13, RAMData.set, hs3_11, hs3]
      have hs7_14 : c14.data.regs s7 = bitsToNat ((natToBits i).take k) := by
        simp [c14, c13, RAMData.set, hs7_11, hs7]
      have htch14 : c14.touched = c0.touched := htch11.trans htch
      have hmem14 : c14.data.mem = c0.data.mem := hmem11.trans hmem
      -- Steps 14..19: read data bit `bs[2 + 2*k] = (natToBits i).getD k false`
      obtain ⟨c20, eRead2, hpc20, hs0_20, hs1_20, hs2_20, hs3_20, hs5_20, hs7_20, hmem20, htch20, hemb20, htime20, hq20⟩ :=
        readBitAt_exec (T := T) (S := S) (memOK := memOK) p (basePC + 14) (hSliceAt 14 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 15 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 16 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 17 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 18 (by decide))
          (by rw [Nat.add_assoc]; exact hSliceAt 19 (by decide))
          hw0 bs (2 + 2 * k) hPos2 hFitLen hFitW c14 rfl
          hs0_14 hs1_14 hs2_14 (htch14 ▸ hCard) (htch14 ▸ hMemOK) (htch14 ▸ hInTch)
          (fun j hj => (congrFun hmem14 _).trans (hMem j hj)) (by dsimp [c14, c13]; omega)
      have hDataBit : bs.getD (2 + 2 * k) false = (natToBits i).getD k false := by
        rw [hbs]
        have hIdx : 2 + 2 * k = (2 * k + 1) + 1 := by omega
        rw [hIdx]; simpa using hData k hkL
      rw [hDataBit] at hs5_20
      have htch20' : c20.touched = c0.touched := htch20.trans htch14
      have hmem20' : c20.data.mem = c0.data.mem := hmem20.trans hmem14
      -- Steps 20..22: conditionally add `s3 = 2 ^ k` to `s7` -> arrive at `basePC + 23` in 2 steps!
      have hTo23 : ∃ c23 : RAMCfg (r + 8),
          PureExec w T S memOK p 2 c20 c23 ∧
          c23.pc = basePC + 23 ∧
          c23.data.regs s0 = 2 + 2 * k ∧
          c23.data.regs s1 = w ∧
          c23.data.regs s2 = 1 ∧
          c23.data.regs s3 = 2 ^ k ∧
          c23.data.regs s7 = bitsToNat ((natToBits i).take (k + 1)) ∧
          c23.data.mem = c0.data.mem ∧
          c23.touched = c0.touched ∧
          (∀ j : Fin r, c23.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
          c23.time = c20.time + 2 ∧
          c23.queries = c.queries := by
        have h20 : p[c20.pc]? = some (.branch (.eq s5 s2) (basePC + 22)) := by
          rw [hpc20]; exact hSliceAt 20 (by decide)
        have e20 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) h20
          (by dsimp [c14, c13] at htime20; omega) (htch20' ▸ hCard) (htch20' ▸ hMemOK)
        cases hdk : (natToBits i).getD k false with
        | false =>
            have hNe : c20.data.regs s5 ≠ c20.data.regs s2 := by rw [hs5_20, hdk, hs2_20]; decide
            simp only [hNe, ↓reduceIte] at e20
            set c21 := { c20 with pc := c20.pc + 1, time := c20.time + 1 }
            have h21 : p[c21.pc]? = some (.jump (basePC + 23)) := by
              have : c21.pc = basePC + 21 := by dsimp [c21]; omega
              rw [this]; exact hSliceAt 21 (by decide)
            have e21 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) h21
              (by dsimp [c21, c14, c13] at htime20 ⊢; omega) (htch20' ▸ hCard) (htch20' ▸ hMemOK)
            refine ⟨_, e20.trans e21, rfl, hs0_20, hs1_20, hs2_20, hs3_20.trans hs3_14, ?_,
              hmem20', htch20', fun j => (hemb20 j).trans (by simp [c14, c13, RAMData.set, hemb11 j]),
              rfl, hq20.trans hq11⟩
            rw [bitsToNat_take_succ (natToBits i) hkL, hdk]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact hs7_20.trans hs7_14
        | true =>
            have hEq : c20.data.regs s5 = c20.data.regs s2 := by rw [hs5_20, hdk, hs2_20]; rfl
            simp only [hEq, ↓reduceIte] at e20
            set c22 := { c20 with pc := basePC + 22, time := c20.time + 1 }
            have h22 : p[c22.pc]? = some (.bin .add s7 s7 s3) := hSliceAt 22 (by decide)
            have hFitAdd : Fits w (bitsToNat ((natToBits i).take (k + 1))) :=
              lt_of_lt_of_le (bitsToNat_take_lt_pow (natToBits i) (k + 1))
                (Nat.pow_le_pow_right (by decide) (by omega))
            have hSumEq : RAMBinOp.add.eval (c22.data.regs s7) (c22.data.regs s3) =
                bitsToNat ((natToBits i).take (k + 1)) := by
              dsimp [c22, RAMBinOp.eval]; rw [hs7_20, hs7_14, hs3_20, hs3_14,
                bitsToNat_take_succ (natToBits i) hkL, hdk]; rfl
            have e22 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h22
              (by rw [hSumEq]; exact hFitAdd)
              (by dsimp [c22, c14, c13] at htime20 ⊢; omega) (htch20' ▸ hCard) (htch20' ▸ hMemOK)
            refine ⟨_, e20.trans e22, rfl,
              by simp [c22, RAMData.set, hs0_20],
              by simp [c22, RAMData.set, hs1_20],
              by simp [c22, RAMData.set, hs2_20],
              by simp [c22, RAMData.set, hs3_20, hs3_14],
              by simp [RAMData.set, hSumEq],
              hmem20', htch20',
              fun j => by simp [c22, RAMData.set]; exact (hemb20 j).trans (by simp [c14, c13, RAMData.set, hemb11 j]),
              by dsimp [c22], hq20.trans hq11⟩
      obtain ⟨c23, e20_22, hpc23, hs0_23, hs1_23, hs2_23, hs3_23, hs7_23, hmem23, htch23, hemb23, htime23, hq23⟩ := hTo23
      -- Step 23: `add s0 s0 s2` -> `s0 = 3 + 2 * k = 1 + 2 * (k + 1)`
      have h23 : p[c23.pc]? = some (.bin .add s0 s0 s2) := by rw [hpc23]; exact hSliceAt 23 (by decide)
      have e23 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h23
        (by dsimp [RAMBinOp.eval]; rw [hs0_23, hs2_23]; exact lt_of_le_of_lt (by omega) hFitPos3)
        (by dsimp [c14, c13] at htime20 htime23; omega) (htch23 ▸ hCard) (htch23 ▸ hMemOK)
      set c24 := { c23 with
          pc := c23.pc + 1,
          data := c23.data.set s0 (RAMBinOp.add.eval (c23.data.regs s0) (c23.data.regs s2)),
          time := c23.time + 1 }
      -- Step 24: `const s6 (2 * w - 1)`
      have h24 : p[c24.pc]? = some (.const s6 (2 * w - 1)) := by
        have : c24.pc = basePC + 24 := by dsimp [c24]; omega
        rw [this]; exact hSliceAt 24 (by decide)
      have e24 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) h24 hFit2W
        (by dsimp [c24, c14, c13] at htime20 htime23 ⊢; omega) (htch23 ▸ hCard) (htch23 ▸ hMemOK)
      set c25 := { c24 with pc := c24.pc + 1, data := c24.data.set s6 (2 * w - 1), time := c24.time + 1 }
      have hs0_25 : c25.data.regs s0 = 1 + 2 * (k + 1) := by
        simp [c25, c24, RAMData.set, RAMBinOp.eval, hs0_23, hs2_23]; omega
      have hs6_25 : c25.data.regs s6 = 2 * w - 1 := by simp [c25, RAMData.set]
      -- Step 25: `branch (.eq s0 s6) (basePC + 28)`
      have h25 : p[c25.pc]? = some (.branch (.eq s0 s6) (basePC + 28)) := by
        have : c25.pc = basePC + 25 := by dsimp [c25, c24]; omega
        rw [this]; exact hSliceAt 25 (by decide)
      have e25 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) h25
        (by dsimp [c25, c24, c14, c13] at htime20 htime23 ⊢; omega) (htch23 ▸ hCard) (htch23 ▸ hMemOK)
      have eIterPre : PureExec w T S memOK p 19 c _ :=
        ((((((eRead1.trans e11).trans e13).trans eRead2).trans e20_22).trans e23).trans e24).trans e25
      by_cases hCap : k + 1 = w - 1
      · have hEq25 : c25.data.regs s0 = c25.data.regs s6 := by rw [hs0_25, hs6_25]; omega
        simp only [hEq25, ↓reduceIte] at eIterPre
        have hNotLt : ¬ (natToBits i).length < w - 1 := by omega
        refine ⟨19, _, by omega, eIterPre, ?_,
          by simp [c25, c24, RAMData.set, hs1_23],
          by simp [c25, c24, RAMData.set, hs2_23],
          hmem23, htch23, fun j => by simp [c25, c24, RAMData.set, hemb23 j],
          by dsimp [c25, c24, c14, c13] at htime20 htime23 ⊢; omega, hq23⟩
        simp only [hNotLt, ↓reduceIte]
        exact ⟨trivial, by rw [hs0_25]; omega⟩
      · have hNe25 : c25.data.regs s0 ≠ c25.data.regs s6 := by rw [hs0_25, hs6_25]; omega
        simp only [hNe25, ↓reduceIte] at eIterPre
        set c26 := { c25 with pc := c25.pc + 1, time := c25.time + 1 }
        have hs3_26 : c26.data.regs s3 = 2 ^ k := by simp [c26, c25, c24, RAMData.set, hs3_23]
        have h26 : p[c26.pc]? = some (.bin .add s3 s3 s3) := by
          have : c26.pc = basePC + 26 := by dsimp [c26, c25, c24]; omega
          rw [this]; exact hSliceAt 26 (by decide)
        have hFitPow : Fits w (2 ^ (k + 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
        have e26 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h26
          (by dsimp [RAMBinOp.eval]; rw [hs3_26, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega]; exact hFitPow)
          (by dsimp [c26, c25, c24, c14, c13] at htime20 htime23 ⊢; omega) (htch23 ▸ hCard) (htch23 ▸ hMemOK)
        set c27 := { c26 with
            pc := c26.pc + 1,
            data := c26.data.set s3 (RAMBinOp.add.eval (c26.data.regs s3) (c26.data.regs s3)),
            time := c26.time + 1 }
        have h27 : p[c27.pc]? = some (.jump (basePC + 5)) := by
          have : c27.pc = basePC + 27 := by dsimp [c27, c26, c25, c24]; omega
          rw [this]; exact hSliceAt 27 (by decide)
        have e27 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) h27
          (by dsimp [c27, c26, c25, c24, c14, c13] at htime20 htime23 ⊢; omega) (htch23 ▸ hCard) (htch23 ▸ hMemOK)
        set cNext := { c27 with pc := basePC + 5, time := c27.time + 1 }
        have eIter : PureExec w T S memOK p 21 c cNext := (eIterPre.trans e26).trans e27
        obtain ⟨stepsR, cEnd, hStepsR, eRest, hCondE, hs1E, hs2E, hmemE, htchE, hembE, htimeE, hqE⟩ :=
          ih (k + 1) cNext (by omega) (by omega) rfl
            (by simp [cNext, c27, c26, RAMData.set, hs0_25])
            (by simp [cNext, c27, c26, c25, c24, RAMData.set, hs1_23])
            (by simp [cNext, c27, c26, c25, c24, RAMData.set, hs2_23])
            (by simp [cNext, c27, RAMData.set, RAMBinOp.eval, hs3_26, Nat.pow_succ]; omega)
            (by simp [cNext, c27, c26, c25, c24, RAMData.set, hs7_23])
            hmem23 htch23
            (by dsimp [cNext, c27, c26, c25, c24, c14, c13] at htime20 htime23 ⊢; omega)
        refine ⟨21 + stepsR, cEnd, by omega, eIter.trans eRest, hCondE, hs1E, hs2E, hmemE, htchE,
          fun j => (hembE j).trans (by simp [cNext, c27, c26, c25, c24, RAMData.set, hemb23 j]),
          by dsimp [cNext, c27, c26, c25, c24, c14, c13] at htime20 htime23 htimeE; omega,
          hqE.trans hq23⟩

private theorem scanSmGuardFastSkip_exec {r w qStart corrBase basePC refPC fallPC T S : ℕ}
    {memOK : Finset ℕ → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 59, p[basePC + j]? = (scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC)[j]?)
    (hw0 : 0 < w) (i : ℕ) (tail bs : List Bool)
    (hbs : bs = true :: BitCodec.encode i ++ tail) (htail : 0 < tail.length)
    (hFitLen : Fits w bs.length) (hFitW : Fits w w)
    (c0 : RAMCfg (r + 8)) (hCard : c0.touched.card ≤ S) (hMemOK : memOK c0.touched)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c0.touched)
    (hMem : ∀ j < wordsFor w bs.length, c0.data.mem (1 + j) = (packBits w bs).getD j 0) :
    ∀ (d k : ℕ) (c : RAMCfg (r + 8)),
      k + d = (natToBits i).length →
      c.pc = basePC + 30 →
      c.data.regs s0 = 1 + 2 * k →
      c.data.regs s1 = w →
      c.data.regs s2 = 1 →
      c.data.regs s3 = 2 →
      c.data.mem = c0.data.mem →
      c.touched = c0.touched →
      c.time + 8 * (d + 1) ≤ T →
      ∃ c' : RAMCfg (r + 8),
        PureExec w T S memOK p (8 * (d + 1)) c c' ∧
        c'.pc = basePC + 38 ∧
        c'.data.regs s0 = 3 + 2 * (natToBits i).length ∧
        c'.data.regs s1 = w ∧
        c'.data.regs s2 = 1 ∧
        c'.data.regs s7 = c.data.regs s7 ∧
        c'.data.mem = c0.data.mem ∧
        c'.touched = c0.touched ∧
        (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
        c'.time = c.time + 8 * (d + 1) ∧
        c'.queries = c.queries := by
  obtain ⟨hPair1, hPair0, hILen⟩ := natEncode_pair_bit i tail
  have hbsLen : bs.length = 1 + (2 * (natToBits i).length + 2) + tail.length := by
    rw [hbs]; simp [hILen]; omega
  intro d
  induction d with
  | zero =>
      intro k c hkd hpc hs0 hs1 hs2 hs3 hmem htch htime
      have hkEq : k = (natToBits i).length := by omega
      subst hkEq
      have hPos : 1 + 2 * (natToBits i).length < bs.length := by omega
      have hPosNext : 3 + 2 * (natToBits i).length < bs.length := by omega
      obtain ⟨c36, eRead, hpc36, hs0_36, hs1_36, hs2_36, hs3_36, hs5_36, hs7_36, hmem36, htch36, hemb36, htime36, hq36⟩ :=
        readBitAt_exec (T := T) (S := S) (memOK := memOK) p (basePC + 30) (hSlice 30 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 31 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 32 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 33 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 34 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 35 (by decide))
          hw0 bs (1 + 2 * (natToBits i).length) hPos hFitLen hFitW c hpc hs0 hs1 hs2
          (htch ▸ hCard) (htch ▸ hMemOK) (htch ▸ hInTch) (fun j hj => (congrFun hmem _).trans (hMem j hj))
          (by omega)
      have hBitF : bs.getD (1 + 2 * (natToBits i).length) false = false := by
        rw [hbs, List.getD_eq_getElem?_getD, Nat.add_comm 1]
        exact hPair0
      rw [hBitF] at hs5_36; simp only [Bool.false_eq_true, ↓reduceIte] at hs5_36
      have h36 : p[c36.pc]? = some (.bin .add s0 s0 s3) := by rw [hpc36]; exact hSlice 36 (by decide)
      have e36 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h36
        (by dsimp [RAMBinOp.eval]; rw [hs0_36, hs3_36, hs3]; exact lt_of_le_of_lt (by omega) (lt_trans hPosNext hFitLen))
        (by omega) (htch36 ▸ htch ▸ hCard) (htch36 ▸ htch ▸ hMemOK)
      set c37 := { c36 with
          pc := c36.pc + 1,
          data := c36.data.set s0 (RAMBinOp.add.eval (c36.data.regs s0) (c36.data.regs s3)),
          time := c36.time + 1 }
      have h37 : p[c37.pc]? = some (.branch (.eq s5 s2) (basePC + 30)) := by
        have : c37.pc = basePC + 37 := by dsimp [c37]; omega
        rw [this]; exact hSlice 37 (by decide)
      have e37 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) h37
        (by dsimp [c37]; omega) (htch36 ▸ htch ▸ hCard) (htch36 ▸ htch ▸ hMemOK)
      have hNe : c37.data.regs s5 ≠ c37.data.regs s2 := by
        simp [c37, RAMData.set, hs5_36, hs2_36]
      simp only [hNe, ↓reduceIte] at e37
      refine ⟨_, (eRead.trans e36).trans e37, by dsimp [c37]; omega,
        by simp [c37, RAMData.set, RAMBinOp.eval, hs0_36, hs3_36, hs3]; omega,
        by simp [c37, RAMData.set, hs1_36],
        by simp [c37, RAMData.set, hs2_36],
        by simp [c37, RAMData.set, hs7_36],
        hmem36.trans hmem, htch36.trans htch,
        fun j => by simp [c37, RAMData.set, hemb36 j],
        by dsimp [c37]; omega, hq36⟩
  | succ d ih =>
      intro k c hkd hpc hs0 hs1 hs2 hs3 hmem htch htime
      have hkL : k < (natToBits i).length := by omega
      have hPos : 1 + 2 * k < bs.length := by omega
      have hPosNext : 3 + 2 * k < bs.length := by omega
      obtain ⟨c36, eRead, hpc36, hs0_36, hs1_36, hs2_36, hs3_36, hs5_36, hs7_36, hmem36, htch36, hemb36, htime36, hq36⟩ :=
        readBitAt_exec (T := T) (S := S) (memOK := memOK) p (basePC + 30) (hSlice 30 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 31 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 32 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 33 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 34 (by decide))
          (by rw [Nat.add_assoc]; exact hSlice 35 (by decide))
          hw0 bs (1 + 2 * k) hPos hFitLen hFitW c hpc hs0 hs1 hs2
          (htch ▸ hCard) (htch ▸ hMemOK) (htch ▸ hInTch) (fun j hj => (congrFun hmem _).trans (hMem j hj))
          (by omega)
      have hBitT : bs.getD (1 + 2 * k) false = true := by
        rw [hbs, List.getD_eq_getElem?_getD, Nat.add_comm 1]
        exact hPair1 k hkL
      rw [hBitT] at hs5_36; simp only [↓reduceIte] at hs5_36
      have h36 : p[c36.pc]? = some (.bin .add s0 s0 s3) := by rw [hpc36]; exact hSlice 36 (by decide)
      have e36 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) h36
        (by dsimp [RAMBinOp.eval]; rw [hs0_36, hs3_36, hs3]; exact lt_of_le_of_lt (by omega) (lt_trans hPosNext hFitLen))
        (by omega) (htch36 ▸ htch ▸ hCard) (htch36 ▸ htch ▸ hMemOK)
      set c37 := { c36 with
          pc := c36.pc + 1,
          data := c36.data.set s0 (RAMBinOp.add.eval (c36.data.regs s0) (c36.data.regs s3)),
          time := c36.time + 1 }
      have h37 : p[c37.pc]? = some (.branch (.eq s5 s2) (basePC + 30)) := by
        have : c37.pc = basePC + 37 := by dsimp [c37]; omega
        rw [this]; exact hSlice 37 (by decide)
      have e37 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) h37
        (by dsimp [c37]; omega) (htch36 ▸ htch ▸ hCard) (htch36 ▸ htch ▸ hMemOK)
      have hEq : c37.data.regs s5 = c37.data.regs s2 := by simp [c37, RAMData.set, hs5_36, hs2_36]
      simp only [hEq, ↓reduceIte] at e37
      set cNext := { c37 with pc := basePC + 30, time := c37.time + 1 }
      have eIter : PureExec w T S memOK p 8 c cNext := (eRead.trans e36).trans e37
      obtain ⟨cEnd, eRest, hpcE, hs0E, hs1E, hs2E, hs7E, hmemE, htchE, hembE, htimeE, hqE⟩ :=
        ih (k + 1) cNext (by omega) rfl
          (by simp [cNext, c37, RAMData.set, RAMBinOp.eval, hs0_36, hs3_36, hs3]; omega)
          (by simp [cNext, c37, RAMData.set, hs1_36])
          (by simp [cNext, c37, RAMData.set, hs2_36])
          (by simp [cNext, c37, RAMData.set, hs3_36, hs3])
          (hmem36.trans hmem) (htch36.trans htch) (by dsimp [cNext, c37]; omega)
      have hStepAdd : 8 + 8 * (d + 1) = 8 * (d + 1 + 1) := by omega
      refine ⟨cEnd, hStepAdd ▸ (eIter.trans eRest), hpcE, hs0E, hs1E, hs2E,
        hs7E.trans (by simp [cNext, c37, RAMData.set, hs7_36]),
        hmemE, htchE, fun j => (hembE j).trans (by simp [cNext, c37, RAMData.set, hemb36 j]),
        by dsimp [cNext, c37] at htimeE; omega, hqE.trans hq36⟩

/-- Complete `PureExec` specification of `scanSmGuardCode`:
decodes `i` (up to `qStart < 2 ^ (w - 2)`) into `s7`, reads bit 0 of `tail` (`SM.corr` vs non-`corr`),
checks `mem[corrBase + i]` on non-`corr` queries with `i < qStart`, and dispatches to `refPC` or
`fallPC` in `≤ 4 * bs.length + 4500` read-only steps! -/
theorem scanSmGuardCode_exec {r w qStart corrBase basePC refPC fallPC T S : ℕ}
    {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 59, p[basePC + j]? = (scanSmGuardCode (r := r) w qStart corrBase basePC refPC fallPC)[j]?)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hQStartPow : qStart ≤ 2 ^ (w - 2))
    (hFitCorrEnd : Fits w (corrBase + qStart))
    (i : ℕ) (tail bs : List Bool)
    (hbs : bs = true :: BitCodec.encode i ++ tail) (htail : 0 < tail.length)
    (hFitLen : Fits w bs.length) (hFitW : Fits w w)
    (c : RAMCfg (r + 8)) (hpc : c.pc = basePC)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hSub : c.touched ⊆ touchedBase)
    (hInTch : Finset.range (wordsFor w bs.length + 1) ⊆ c.touched)
    (hCorrTch : i < qStart → corrBase + i ∈ touchedBase)
    (hMem : ∀ j < wordsFor w bs.length, c.data.mem (1 + j) = (packBits w bs).getD j 0)
    (hTime : c.time + 4 * bs.length + 4500 ≤ T) :
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ 4 * bs.length + 4500 ∧
      PureExec w T S memOK p steps c c' ∧
      c'.data.mem = c.data.mem ∧
      c'.touched ⊆ touchedBase ∧
      (∀ a < corrBase, a ∈ c'.touched ↔ a ∈ c.touched) ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + steps ∧
      c'.queries = c.queries ∧
      (if tail.headD false then
        c'.pc = fallPC ∧
        (i < qStart → c'.data.regs s7 = i) ∧
        (qStart ≤ i → qStart ≤ c'.data.regs s7)
      else if i < qStart ∧ c.data.mem (corrBase + i) ≠ 0 then
        c'.pc = refPC
      else
        c'.pc = fallPC ∧ qStart ≤ c'.data.regs s7) := by
  have hw0 : 0 < w := by omega
  have hw4 : 4 ≤ w := by omega
  have hILen := (natEncode_pair_bit i tail).2.2
  have hbsLen : bs.length = 1 + (2 * (natToBits i).length + 2) + tail.length := by
    rw [hbs]; simp [hILen]; omega
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit1 : Fits w 1 := lt_of_le_of_lt (by omega) hFitW
  have hFit2 : Fits w 2 := lt_of_le_of_lt (by omega) hFitW
  have hFit2W : Fits w (2 * w - 1) := by
    have : 2 * w - 1 < 2 ^ 10 := by omega
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  have hFitQStart : Fits w qStart := lt_of_le_of_lt (by omega) hFitCorrEnd
  have hFitCorrBase : Fits w corrBase := lt_of_le_of_lt (by omega) hFitCorrEnd
  have hCard0 : c.touched.card ≤ S := mem_card_of_subset_bound hSub hBaseCard
  have hMemOK0 : memOK c.touched := hMemMono _ _ hSub hBaseMem
  -- Steps 0..4: init `s0 := 1, s1 := w, s2 := 1, s3 := 1, s7 := 0`
  have e0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c)
    (by rw [hpc]; exact hSlice 0 (by decide)) hFit1 (by omega) hCard0 hMemOK0
  set c1 := { c with pc := c.pc + 1, data := c.data.set s0 1, time := c.time + 1 }
  have e1 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c1)
    (by rw [show c1.pc = basePC + 1 by dsimp [c1]; omega]; exact hSlice 1 (by decide))
    hFitW (by dsimp [c1]; omega) hCard0 hMemOK0
  set c2 := { c1 with pc := c1.pc + 1, data := c1.data.set s1 w, time := c1.time + 1 }
  have e2 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c2)
    (by rw [show c2.pc = basePC + 2 by dsimp [c2, c1]; omega]; exact hSlice 2 (by decide))
    hFit1 (by dsimp [c2, c1]; omega) hCard0 hMemOK0
  set c3 := { c2 with pc := c2.pc + 1, data := c2.data.set s2 1, time := c2.time + 1 }
  have e3 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c3)
    (by rw [show c3.pc = basePC + 3 by dsimp [c3, c2, c1]; omega]; exact hSlice 3 (by decide))
    hFit1 (by dsimp [c3, c2, c1]; omega) hCard0 hMemOK0
  set c4 := { c3 with pc := c3.pc + 1, data := c3.data.set s3 1, time := c3.time + 1 }
  have e4 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c4)
    (by rw [show c4.pc = basePC + 4 by dsimp [c4, c3, c2, c1]; omega]; exact hSlice 4 (by decide))
    hFit0 (by dsimp [c4, c3, c2, c1]; omega) hCard0 hMemOK0
  set c5 := { c4 with pc := c4.pc + 1, data := c4.data.set s7 0, time := c4.time + 1 }
  have eInit : PureExec w T S memOK p 5 c c5 := (((e0.trans e1).trans e2).trans e3).trans e4
  -- Decode loop (offsets 5..27)
  obtain ⟨stepsD, cD, hStepsD, eDec, hCondD, hs1D, hs2D, hmemD, htchD, hembD, htimeD, hqD⟩ :=
    scanSmGuardDecodeLoop_exec (T := T) (S := S) (memOK := memOK) p hSlice hw4 i tail bs hbs htail hFitLen hFitW hFit2W
      c hCard0 hMemOK0 hInTch hMem (min (natToBits i).length (w - 1)) 0 c5
      (by omega) (by omega) (by dsimp [c5, c4, c3, c2, c1]; omega)
      (by simp [c5, c4, c3, c2, c1, RAMData.set])
      (by simp [c5, c4, c3, c2, RAMData.set])
      (by simp [c5, c4, c3, RAMData.set])
      (by simp [c5, c4, RAMData.set])
      (by simp [c5, RAMData.set, bitsToNat])
      rfl rfl (by dsimp [c5, c4, c3, c2, c1]; omega)
  -- Merge both exit paths at `basePC + 41` with `s0 = 3 + 2 * L`!
  have hTo41 : ∃ (steps41 : ℕ) (c41 : RAMCfg (r + 8)),
      steps41 ≤ 4 * bs.length + 4450 ∧
      PureExec w T S memOK p steps41 c c41 ∧
      c41.pc = basePC + 41 ∧
      c41.data.regs s0 = 3 + 2 * (natToBits i).length ∧
      c41.data.regs s1 = w ∧
      c41.data.regs s2 = 1 ∧
      (i < qStart → c41.data.regs s7 = i) ∧
      (qStart ≤ i → qStart ≤ c41.data.regs s7) ∧
      c41.data.mem = c.data.mem ∧
      c41.touched = c.touched ∧
      (∀ j : Fin r, c41.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c41.time = c.time + steps41 ∧
      c41.queries = c.queries := by
    by_cases hLtW : (natToBits i).length < w - 1
    · simp only [hLtW, ↓reduceIte] at hCondD
      obtain ⟨hpcD, hs0D, hs7D⟩ := hCondD
      have h39 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := cD)
        (by rw [hpcD]; exact hSlice 39 (by decide)) hFit2
        (by dsimp [c5, c4, c3, c2, c1] at htimeD; omega) (htchD ▸ hCard0) (htchD ▸ hMemOK0)
      set c40 := { cD with pc := cD.pc + 1, data := cD.data.set s3 2, time := cD.time + 1 }
      have h40 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) (c := c40)
        (by rw [show c40.pc = basePC + 40 by dsimp [c40]; omega]; exact hSlice 40 (by decide))
        (by dsimp [c40, RAMBinOp.eval]; simp [RAMData.set, hs0D]; exact lt_of_le_of_lt (by omega) hFitLen)
        (by dsimp [c40, c5, c4, c3, c2, c1] at htimeD ⊢; omega) (htchD ▸ hCard0) (htchD ▸ hMemOK0)
      refine ⟨5 + stepsD + 2, _, by omega, ((eInit.trans eDec).trans h39).trans h40,
        by dsimp [c40]; omega,
        by simp [c40, RAMData.set, RAMBinOp.eval, hs0D]; omega,
        by simp [c40, RAMData.set, hs1D],
        by simp [c40, RAMData.set, hs2D],
        fun _ => by simp [c40, RAMData.set, hs7D],
        fun h => by simp [c40, RAMData.set, hs7D]; exact h,
        hmemD, htchD, fun j => by simp [c40, RAMData.set]; exact (hembD j).trans (by simp [c5, c4, c3, c2, c1, RAMData.set]),
        by dsimp [c40, c5, c4, c3, c2, c1] at htimeD ⊢; omega, hqD⟩
    · simp only [hLtW, ↓reduceIte] at hCondD
      obtain ⟨hpcD, hs0D⟩ := hCondD
      have hGeW : w - 1 ≤ (natToBits i).length := by omega
      have hIGeQ : qStart ≤ i := by
        have hPow := two_pow_pred_le_of_natToBits_len i (by omega)
        have hMono : 2 ^ (w - 2) ≤ 2 ^ ((natToBits i).length - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have e28 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := cD)
        (by rw [hpcD]; exact hSlice 28 (by decide)) hFitQStart
        (by dsimp [c5, c4, c3, c2, c1] at htimeD; omega) (htchD ▸ hCard0) (htchD ▸ hMemOK0)
      set c29 := { cD with pc := cD.pc + 1, data := cD.data.set s7 qStart, time := cD.time + 1 }
      have e29 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c29)
        (by rw [show c29.pc = basePC + 29 by dsimp [c29]; omega]; exact hSlice 29 (by decide))
        hFit2 (by dsimp [c29, c5, c4, c3, c2, c1] at htimeD ⊢; omega) (htchD ▸ hCard0) (htchD ▸ hMemOK0)
      set c30 := { c29 with pc := c29.pc + 1, data := c29.data.set s3 2, time := c29.time + 1 }
      have hdSkip : (w - 1) + ((natToBits i).length - (w - 1)) = (natToBits i).length := by omega
      obtain ⟨c38, eSkip, hpc38, hs0_38, hs1_38, hs2_38, hs7_38, hmem38, htch38, hemb38, htime38, hq38⟩ :=
        scanSmGuardFastSkip_exec (T := T) (S := S) (memOK := memOK) p hSlice hw0 i tail bs hbs htail hFitLen hFitW
          c hCard0 hMemOK0 hInTch hMem ((natToBits i).length - (w - 1)) (w - 1) c30 hdSkip
          (by dsimp [c30, c29]; omega)
          (by simp [c30, c29, RAMData.set, hs0D]; omega)
          (by simp [c30, c29, RAMData.set, hs1D])
          (by simp [c30, c29, RAMData.set, hs2D])
          (by simp [c30, RAMData.set])
          hmemD htchD
          (by dsimp [c30, c29, c5, c4, c3, c2, c1] at htimeD ⊢; omega)
      have e38 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK)
        (by rw [hpc38]; exact hSlice 38 (by decide))
        (by dsimp [c30, c29, c5, c4, c3, c2, c1] at htimeD htime38; omega)
        (htch38 ▸ hCard0) (htch38 ▸ hMemOK0)
      have hs7Eq : c38.data.regs s7 = qStart := hs7_38.trans (by simp [c30, c29, RAMData.set])
      refine ⟨5 + stepsD + 2 + 8 * ((natToBits i).length - (w - 1) + 1) + 1, _,
        by omega, ((((eInit.trans eDec).trans e28).trans e29).trans eSkip).trans e38,
        rfl, hs0_38, hs1_38, hs2_38,
        fun hlt => by omega,
        fun _ => by rw [show ({ c38 with pc := basePC + 41, time := c38.time + 1 } : RAMCfg (r + 8)).data.regs s7 = qStart from hs7Eq],
        hmem38, htch38,
        fun j => (hemb38 j).trans (by simp [c30, c29, RAMData.set]; exact (hembD j).trans (by simp [c5, c4, c3, c2, c1, RAMData.set])),
        by dsimp only [c30, c29, c5, c4, c3, c2, c1] at htimeD htime38 ⊢; omega, hq38.trans hqD⟩
  obtain ⟨steps41, c41, hSteps41, e41, hpc41, hs0_41, hs1_41, hs2_41, hs7Lt, hs7Ge, hmem41, htch41, hemb41, htime41, hq41⟩ := hTo41
  -- Steps 41..46: read `bs[3 + 2 * L] = tail.headD false`
  have hPosTail : 3 + 2 * (natToBits i).length < bs.length := by omega
  obtain ⟨c47, eReadT, hpc47, _, _, hs2_47, _, hs5_47, hs7_47, hmem47, htch47, hemb47, htime47, hq47⟩ :=
    readBitAt_exec (T := T) (S := S) (memOK := memOK) p (basePC + 41) (hSlice 41 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 42 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 43 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 44 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 45 (by decide))
      (by rw [Nat.add_assoc]; exact hSlice 46 (by decide))
      hw0 bs (3 + 2 * (natToBits i).length) hPosTail hFitLen hFitW c41 hpc41 hs0_41 hs1_41 hs2_41
      (htch41 ▸ hCard0) (htch41 ▸ hMemOK0) (htch41 ▸ hInTch)
      (fun j hj => (congrFun hmem41 _).trans (hMem j hj)) (by omega)
  have hTailBit : bs.getD (3 + 2 * (natToBits i).length) false = tail.headD false := by
    rw [hbs]
    have hIdx : 3 + 2 * (natToBits i).length = (BitCodec.encode i).length + 1 := by omega
    rw [hIdx]
    cases tail with
    | nil => simp at htail
    | cons b bs' =>
        simp [List.getD_eq_getElem?_getD]
  rw [hTailBit] at hs5_47
  have htch47' : c47.touched = c.touched := htch47.trans htch41
  have hmem47' : c47.data.mem = c.data.mem := hmem47.trans hmem41
  -- Step 47: `branch (.eq s5 s2) fallPC`
  have h47 : p[c47.pc]? = some (.branch (.eq s5 s2) fallPC) := by rw [hpc47]; exact hSlice 47 (by decide)
  have e47 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) h47
    (by omega) (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
  cases hHead : tail.headD false with
  | true =>
      have hEq47 : c47.data.regs s5 = c47.data.regs s2 := by rw [hs5_47, hHead, hs2_47]; rfl
      simp only [hEq47, ↓reduceIte] at e47
      refine ⟨steps41 + 6 + 1, _, by omega, (e41.trans eReadT).trans e47,
        hmem47', htch47' ▸ hSub, fun a _ => by rw [htch47'],
        fun j => (hemb47 j).trans (hemb41 j), by dsimp only; omega, hq47.trans hq41, ?_⟩
      simp only [↓reduceIte]
      exact ⟨trivial, fun h => hs7_47.trans (hs7Lt h), fun h => hs7_47.symm ▸ hs7Ge h⟩
  | false =>
      have hNe47 : c47.data.regs s5 ≠ c47.data.regs s2 := by rw [hs5_47, hHead, hs2_47]; decide
      simp only [hNe47, ↓reduceIte] at e47
      set c48 := { c47 with pc := c47.pc + 1, time := c47.time + 1 }
      have e48 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c48)
        (by rw [show c48.pc = basePC + 48 by dsimp [c48]; omega]; exact hSlice 48 (by decide))
        hFitQStart (by dsimp [c48]; omega) (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
      set c49 := { c48 with pc := c48.pc + 1, data := c48.data.set s6 qStart, time := c48.time + 1 }
      have hs7_49 : c49.data.regs s7 = c41.data.regs s7 := by simp [c49, c48, RAMData.set, hs7_47]
      have hs6_49 : c49.data.regs s6 = qStart := by simp [c49, RAMData.set]
      have e49 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK) (c := c49)
        (by rw [show c49.pc = basePC + 49 by dsimp [c49, c48]; omega]; exact hSlice 49 (by decide))
        (by dsimp [c49, c48]; omega) (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
      by_cases hiLt : i < qStart
      · have hs7EqI : c49.data.regs s7 = i := hs7_49.trans (hs7Lt hiLt)
        have hLt49 : c49.data.regs s7 < c49.data.regs s6 := by rw [hs7EqI, hs6_49]; exact hiLt
        simp only [hLt49, ↓reduceIte] at e49
        set c51 := { c49 with pc := basePC + 51, time := c49.time + 1 }
        have e51 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c51)
          (hSlice 51 (by decide)) hFitCorrBase (by dsimp [c51, c49, c48]; omega)
          (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
        set c52 := { c51 with pc := c51.pc + 1, data := c51.data.set s4 corrBase, time := c51.time + 1 }
        have hs4_52 : c52.data.regs s4 = corrBase := by simp [c52, RAMData.set]
        have hs7_52 : c52.data.regs s7 = i := by simp [c52, c51, RAMData.set, hs7EqI]
        have e52 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) (c := c52)
          (hSlice 52 (by decide))
          (by dsimp [RAMBinOp.eval]; rw [hs4_52, hs7_52]; exact lt_of_le_of_lt (by omega) hFitCorrEnd)
          (by dsimp [c52, c51, c49, c48]; omega) (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
        set c53 := { c52 with
            pc := c52.pc + 1,
            data := c52.data.set s4 (RAMBinOp.add.eval (c52.data.regs s4) (c52.data.regs s7)),
            time := c52.time + 1 }
        have hs4_53 : c53.data.regs s4 = corrBase + i := by
          simp [c53, RAMData.set, RAMBinOp.eval, hs4_52, hs7_52]
        have e53 := pureExec_load (w := w) (T := T) (S := S) (memOK := memOK) (c := c53)
          (hSlice 53 (by decide))
          (by dsimp [c53, c52, c51, c49, c48]; omega) (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
        have htch54Sub : insert (c53.data.regs s4) c53.touched ⊆ touchedBase := by
          rw [hs4_53, show c53.touched = c.touched from htch47']
          exact Finset.insert_subset_iff.mpr ⟨hCorrTch hiLt, hSub⟩
        have htch54Lt : ∀ a < corrBase, a ∈ insert (c53.data.regs s4) c53.touched ↔ a ∈ c.touched := by
          intro a ha
          rw [hs4_53, show c53.touched = c.touched from htch47', Finset.mem_insert]
          exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
        set c54 := { c53 with
            pc := c53.pc + 1,
            data := c53.data.set s5 (c53.data.mem (c53.data.regs s4)),
            time := c53.time + 1, touched := insert (c53.data.regs s4) c53.touched }
        have hs5_54 : c54.data.regs s5 = c.data.mem (corrBase + i) := by
          simp only [c54, RAMData.set, Function.update_self, hs4_53]; exact congrFun hmem47' _
        have hCard54 : c54.touched.card ≤ S := mem_card_of_subset_bound htch54Sub hBaseCard
        have hMem54 : memOK c54.touched := hMemMono _ _ htch54Sub hBaseMem
        have e54 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c54)
          (hSlice 54 (by decide))
          hFit0 (by dsimp [c54, c53, c52, c51, c49, c48]; omega) hCard54 hMem54
        set c55 := { c54 with pc := c54.pc + 1, data := c54.data.set s6 0, time := c54.time + 1 }
        have hs5_55 : c55.data.regs s5 = c.data.mem (corrBase + i) := by simp [c55, RAMData.set, hs5_54]
        have hs6_55 : c55.data.regs s6 = 0 := by simp [c55, RAMData.set]
        have e55 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c55)
          (hSlice 55 (by decide))
          (by dsimp [c55, c54, c53, c52, c51, c49, c48]; omega) hCard54 hMem54
        have eTo55 := (((((((((e41.trans eReadT).trans e47).trans e48).trans e49).trans e51).trans e52).trans e53).trans e54).trans e55)
        by_cases hNZ : c.data.mem (corrBase + i) ≠ 0
        · have hNe55 : c55.data.regs s5 ≠ c55.data.regs s6 := by rw [hs5_55, hs6_55]; exact hNZ
          simp only [hNe55, ↓reduceIte] at eTo55
          set c56 := { c55 with pc := c55.pc + 1, time := c55.time + 1 }
          have e56 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c56)
            (hSlice 56 (by decide))
            (by dsimp [c56, c55, c54, c53, c52, c51, c49, c48]; omega) hCard54 hMem54
          refine ⟨steps41 + 6 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, _, by omega, eTo55.trans e56,
            hmem47', htch54Sub, htch54Lt,
            fun j => by simp [c56, c55, c54, c53, c52, c51, c49, c48, RAMData.set]; exact (hemb47 j).trans (hemb41 j),
            by dsimp [c56, c55, c54, c53, c52, c51, c49, c48]; omega, hq47.trans hq41, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs with hCond
          exact absurd ⟨hiLt, hNZ⟩ hCond
        · rw [not_ne_iff] at hNZ
          have hEq55 : c55.data.regs s5 = c55.data.regs s6 := by rw [hs5_55, hs6_55, hNZ]
          simp only [hEq55, ↓reduceIte] at eTo55
          set c57 := { c55 with pc := basePC + 57, time := c55.time + 1 }
          have e57 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c57)
            (hSlice 57 (by decide)) hFitQStart
            (by dsimp [c57, c55, c54, c53, c52, c51, c49, c48]; omega) hCard54 hMem54
          set c58 := { c57 with pc := c57.pc + 1, data := c57.data.set s7 qStart, time := c57.time + 1 }
          have e58 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c58)
            (hSlice 58 (by decide))
            (by dsimp [c58, c57, c55, c54, c53, c52, c51, c49, c48]; omega) hCard54 hMem54
          refine ⟨steps41 + 6 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, _, by omega,
            (eTo55.trans e57).trans e58, hmem47', htch54Sub, htch54Lt,
            fun j => by simp [c58, c57, c55, c54, c53, c52, c51, c49, c48, RAMData.set]; exact (hemb47 j).trans (hemb41 j),
            by dsimp [c58, c57, c55, c54, c53, c52, c51, c49, c48]; omega, hq47.trans hq41, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, hNZ, ne_eq, not_true_eq_false, and_false]
          exact ⟨trivial, by simp [c58, RAMData.set]⟩
      · have hiGe : qStart ≤ i := Nat.le_of_not_lt hiLt
        have hs7GeQ : qStart ≤ c49.data.regs s7 := hs7_49.symm ▸ hs7Ge hiGe
        have hNotLt : ¬ c49.data.regs s7 < c49.data.regs s6 := by rw [hs6_49]; omega
        simp only [hNotLt, ↓reduceIte] at e49
        set c50 := { c49 with pc := c49.pc + 1, time := c49.time + 1 }
        have e50 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c50)
          (by rw [show c50.pc = basePC + 50 by dsimp [c50, c49, c48]; omega]; exact hSlice 50 (by decide))
          (by dsimp [c50, c49, c48]; omega) (htch47' ▸ hCard0) (htch47' ▸ hMemOK0)
        refine ⟨steps41 + 6 + 1 + 1 + 1 + 1, _, by omega,
          ((((e41.trans eReadT).trans e47).trans e48).trans e49).trans e50,
          hmem47', htch47' ▸ hSub, fun a _ => by rw [htch47'],
          fun j => by simp [c50, c49, c48, RAMData.set]; exact (hemb47 j).trans (hemb41 j),
          by dsimp [c50, c49, c48]; omega, hq47.trans hq41, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hiLt, false_and]
        exact ⟨trivial, hs7GeQ⟩

/-- Deterministic post-epilogue register map (for `corrEpilogueCode`). -/
@[expose] def corrEpilogueRegs {r : ℕ} (B qStart s7Val : ℕ) (hiRegs : Fin (r + 8) → ℕ)
    (out : List Bool) (regs₀ : Fin r → ℕ) : Fin (r + 8) → ℕ :=
  fun j =>
    if h : j.val < r then regs₀ ⟨j.val, h⟩
    else if j = s0 then
      if s7Val < qStart then (if out.getD 0 false then B + s7Val else 0) else qStart
    else if j = s1 then
      if s7Val < qStart then 1 else hiRegs s1
    else hiRegs j

/-- Deterministic post-epilogue memory map (sets `mem[B + s7Val] := 1` iff `s7Val < qStart` and
`out.getD 0 false = true`). -/
@[expose] def corrEpilogueMem (B qStart s7Val : ℕ) (hiMem : ℕ → ℕ) (out : List Bool)
    (mem₀ : ℕ → ℕ) : ℕ → ℕ :=
  fun a =>
    if a < B then mem₀ a
    else if s7Val < qStart ∧ out.getD 0 false = true ∧ a = B + s7Val then 1
    else hiMem a

/-- Deterministic post-epilogue touched set (for `corrEpilogueCode`). -/
@[expose] def corrEpilogueTouched (B qStart s7Val : ℕ) (hiTch : Finset ℕ) (out : List Bool)
    (tch₀ : Finset ℕ) : Finset ℕ :=
  if s7Val < qStart ∧ out.getD 0 false = true then insert (B + s7Val) (tch₀ ∪ hiTch)
  else tch₀ ∪ hiTch

/-- Deterministic post-epilogue snapshot (for `corrEpilogueCode`). -/
@[expose] def corrEpilogueSnap {r : ℕ} (B qStart s7Val : ℕ) (hiRegs : Fin (r + 8) → ℕ)
    (hiMem : ℕ → ℕ) (hiTch : Finset ℕ) (out : List Bool) (s₀ : RAMSnapshot r) :
    RAMSnapshot (r + 8) :=
  ⟨⟨corrEpilogueRegs B qStart s7Val hiRegs out s₀.data.regs,
    corrEpilogueMem B qStart s7Val hiMem out s₀.data.mem⟩,
   corrEpilogueTouched B qStart s7Val hiTch out s₀.touched⟩

/-- Lift a `< B` inner snapshot back to `(r + 8)` registers preserving `hiRegs`, `hiMem`, `hiTch`. -/
@[expose] def unproj8Lt {r : ℕ} (B : ℕ) (hiRegs : Fin (r + 8) → ℕ) (hiMem : ℕ → ℕ)
    (hiTch : Finset ℕ) (s₀ : RAMSnapshot r) : RAMSnapshot (r + 8) :=
  ⟨⟨fun j => if h : j.val < r then s₀.data.regs ⟨j.val, h⟩ else hiRegs j,
    fun a => if a < B then s₀.data.mem a else hiMem a⟩,
   s₀.touched ∪ hiTch⟩

theorem proj8Lt_unproj8Lt {r : ℕ} {B : ℕ} (hiRegs : Fin (r + 8) → ℕ) (hiMem : ℕ → ℕ)
    (hiTch : Finset ℕ) (hHiTch : ∀ a ∈ hiTch, B ≤ a) (s₀ : RAMSnapshot r)
    (hMem0 : ∀ a, B ≤ a → s₀.data.mem a = 0) (hTch0 : ∀ a ∈ s₀.touched, a < B) :
    proj8Lt B (unproj8Lt B hiRegs hiMem hiTch s₀) = s₀ := by
  cases s₀ with
  | mk d tch =>
      cases d with
      | mk regs mem =>
          unfold proj8Lt proj8LtData unproj8Lt
          congr 1
          · congr 1
            · funext i; simp [emb8]
            · funext a; by_cases hlt : a < B
              · simp [hlt]
              · simp only [hlt, ↓reduceIte]; exact (hMem0 a (Nat.le_of_not_lt hlt)).symm
          · ext a
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨ha | ha, hlt⟩
              · exact ha
              · exact absurd hlt (Nat.not_lt.mpr (hHiTch a ha))
            · intro ha; exact ⟨Or.inl ha, hTch0 a ha⟩

theorem proj8Lt_corrEpilogueSnap {r : ℕ} {B qStart s7Val : ℕ} (hiRegs : Fin (r + 8) → ℕ)
    (hiMem : ℕ → ℕ) (hiTch : Finset ℕ) (hHiTch : ∀ a ∈ hiTch, B ≤ a) (out : List Bool)
    (s₀ : RAMSnapshot r) (hMem0 : ∀ a, B ≤ a → s₀.data.mem a = 0)
    (hTch0 : ∀ a ∈ s₀.touched, a < B) :
    proj8Lt B (corrEpilogueSnap B qStart s7Val hiRegs hiMem hiTch out s₀) = s₀ := by
  cases s₀ with
  | mk d tch =>
      cases d with
      | mk regs mem =>
          unfold proj8Lt proj8LtData corrEpilogueSnap corrEpilogueRegs corrEpilogueMem corrEpilogueTouched
          congr 1
          · congr 1
            · funext i; simp [emb8]
            · funext a; by_cases hlt : a < B
              · simp [hlt]
              · simp only [hlt, ↓reduceIte]; exact (hMem0 a (Nat.le_of_not_lt hlt)).symm
          · ext a
            dsimp only
            split_ifs
            · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨rfl | ha | ha, hlt⟩
                · omega
                · exact ha
                · exact absurd hlt (Nat.not_lt.mpr (hHiTch a ha))
              · intro ha; exact ⟨Or.inr (Or.inl ha), hTch0 a ha⟩
            · simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨ha | ha, hlt⟩
                · exact ha
                · exact absurd hlt (Nat.not_lt.mpr (hHiTch a ha))
              · intro ha; exact ⟨Or.inl ha, hTch0 a ha⟩

/-- Execution of `corrEpilogueCode qStart corrBase epPC ptr len` starting at `c.pc = epPC`:
runs in `≤ 11` pure steps + `.halt`, returning the exact `unpackWords` output `out` and snapshot
`corrEpilogueSnap corrBase qStart (c.data.regs s7) ... out s₀`. -/
theorem corrEpilogueCode_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w qStart corrBase epPC T Q S fuel : ℕ} {ptr len : Fin r}
    {ansW : W.Domain → ℕ} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot (r + 8) → Prop}
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 12, p[epPC + j]? = (corrEpilogueCode qStart corrBase epPC ptr len)[j]?)
    (hw0 : 0 < w)
    (hFit1 : Fits w 1) (hFitCorrEnd : Fits w (corrBase + qStart))
    (hS : corrBase + qStart ≤ S)
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    (hHiTch : ∀ a ∈ hiTch, corrBase ≤ a ∧ a < corrBase + qStart)
    (c : RAMCfg (r + 8)) (c₀ : RAMCfg r)
    (hpc : c.pc = epPC)
    (hRegsLo : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j)
    (hRegsHi : ∀ k : Fin (r + 8), r ≤ k.val → c.data.regs k = hiRegs k)
    (hMemLo : ∀ a < corrBase, c.data.mem a = c₀.data.mem a)
    (hMemHi : ∀ a, corrBase ≤ a → c.data.mem a = hiMem a)
    (hTch : c.touched = c₀.touched ∪ hiTch)
    (hTch0 : ∀ a ∈ c₀.touched, a < corrBase)
    (hq : c.queries ≤ Q)
    (hFitOut : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
    (hOutLt : ∀ a ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)),
      a < corrBase)
    (hNonEmpty : hiRegs s7 < qStart → 0 < c₀.data.regs len)
    (hTime : c.time + 12 + wordsFor w (c₀.data.regs len) ≤ T)
    (hFuel : 12 ≤ fuel)
    (hPost :
      let out := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
      let snap₀ : RAMSnapshot r :=
        ⟨c₀.data, c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))⟩
      post out (corrEpilogueSnap corrBase qStart (hiRegs s7) hiRegs hiMem hiTch out snap₀)) :
    let out := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
    let snap₀ : RAMSnapshot r :=
      ⟨c₀.data, c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))⟩
    ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < corrBase + qStart) post fuel c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel c ∧
    ∃ cEnd : RAMCfg (r + 8),
      (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (r + 8)) =
        corrEpilogueSnap corrBase qStart (hiRegs s7) hiRegs hiMem hiTch out snap₀ ∧
      ramRunWithin (spec := W) w RAMMacros.none p T fuel c = pure (some (out, cEnd)) := by
  intro out snap₀
  let memOK : Finset ℕ → Prop := fun t => ∀ a ∈ t, a < corrBase + qStart
  have hCardOfMem : ∀ t : Finset ℕ, memOK t → t.card ≤ S := fun t ht =>
    le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (ht x hx))
      (by rw [Finset.card_range]; exact hS)
  have hMemC : memOK c.touched := by
    intro a ha; rw [hTch, Finset.mem_union] at ha
    rcases ha with ha | ha
    · have := hTch0 a ha; omega
    · exact (hHiTch a ha).2
  have hCardC : c.touched.card ≤ S := hCardOfMem _ hMemC
  have hFitQStart : Fits w qStart := lt_of_le_of_lt (by omega) hFitCorrEnd
  have hFitCorrBase : Fits w corrBase := lt_of_le_of_lt (by omega) hFitCorrEnd
  have hs7Eq : c.data.regs s7 = hiRegs s7 := hRegsHi s7 (by dsimp [s7]; omega)
  have hUnpackEq : ∀ (mem' : ℕ → ℕ), (∀ a < corrBase, mem' a = c₀.data.mem a) →
      unpackWords w mem' (c₀.data.regs ptr) (c₀.data.regs len) = out := by
    intro mem' hEq
    unfold out unpackWords
    congr 1; apply List.flatMap_congr; intro j hj
    rw [List.mem_range] at hj
    have hjLt : c₀.data.regs ptr + j < corrBase := hOutLt _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [hEq _ hjLt]
  -- Helper: finish from `pc = epPC + 11` (`.halt (emb8 ptr) (emb8 len)`)
  have hFinishHalt : ∀ (k : ℕ) (cH : RAMCfg (r + 8)),
      k ≤ 11 →
      PureExec w T S memOK p k c cH →
      cH.pc = epPC + 11 →
      cH.time = c.time + k →
      cH.queries = c.queries →
      cH.data.regs = corrEpilogueRegs corrBase qStart (hiRegs s7) hiRegs out c₀.data.regs →
      cH.data.mem = corrEpilogueMem corrBase qStart (hiRegs s7) hiMem out c₀.data.mem →
      cH.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) =
        corrEpilogueTouched corrBase qStart (hiRegs s7) hiTch out snap₀.touched →
      memOK cH.touched →
      ramRunHaltsAt W w p T Q S ansW memOK post fuel c ∧
      ramCanonQueriesWhere W w qBufOK p T ansW fuel c ∧
      ∃ cEnd : RAMCfg (r + 8),
        (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (r + 8)) =
          corrEpilogueSnap corrBase qStart (hiRegs s7) hiRegs hiMem hiTch out snap₀ ∧
        ramRunWithin (spec := W) w RAMMacros.none p T fuel c = pure (some (out, cEnd)) := by
    intro k cH hk ePre hpcH htimeH hqH hRegsH hMemH hTchH hMemOKH
    have hHaltPC : p[cH.pc]? = some (.halt (emb8 ptr) (emb8 len)) := by rw [hpcH]; exact hSlice 11 (by decide)
    have hPtrH : cH.data.regs (emb8 ptr) = c₀.data.regs ptr := by rw [hRegsH]; simp [corrEpilogueRegs, emb8]
    have hLenH : cH.data.regs (emb8 len) = c₀.data.regs len := by rw [hRegsH]; simp [corrEpilogueRegs, emb8]
    set cEnd := { cH with
        time := cH.time + 1 + wordsFor w (c₀.data.regs len),
        touched := cH.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) }
    have hStepH : ramStepWithin (spec := W) w RAMMacros.none T p cH = pure (.halt out cEnd) := by
      have hT1 : cH.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T := by omega
      have hT2 : cH.time + 1 + wordsFor w (c₀.data.regs len) ≤ T := by omega
      have hUnpH' : unpackWords w cH.data.mem (c₀.data.regs ptr) (c₀.data.regs len) = out :=
        hUnpackEq cH.data.mem fun a ha => by rw [hMemH]; simp [corrEpilogueMem, ha]
      simp [ramStepWithin, ramInstrPreCost, hHaltPC, ramStep, hPtrH, hLenH, hT1, hT2, hFitOut,
        hUnpH', cEnd]
    have hSnapEq : (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (r + 8)) =
        corrEpilogueSnap corrBase qStart (hiRegs s7) hiRegs hiMem hiTch out snap₀ := by
      unfold corrEpilogueSnap
      have hData : cEnd.data =
          ⟨corrEpilogueRegs corrBase qStart (hiRegs s7) hiRegs out c₀.data.regs,
           corrEpilogueMem corrBase qStart (hiRegs s7) hiMem out c₀.data.mem⟩ := by
        change cH.data = _
        cases hD : cH.data with | mk regs mem =>
          have hREq : regs = corrEpilogueRegs corrBase qStart (hiRegs s7) hiRegs out c₀.data.regs := by
            rw [← hRegsH, hD]
          have hMEq : mem = corrEpilogueMem corrBase qStart (hiRegs s7) hiMem out c₀.data.mem := by
            rw [← hMemH, hD]
          rw [hREq, hMEq]
      exact congrArg₂ RAMSnapshot.mk hData hTchH
    have hMemEnd : memOK cEnd.touched := by
      intro a ha; dsimp [cEnd] at ha; rw [Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact hMemOKH a ha
      · have := hOutLt a ha; omega
    obtain ⟨fRem, rfl⟩ : ∃ fRem, fuel = k + (fRem + 1) := ⟨fuel - k - 1, by omega⟩
    refine ⟨ePre.ramRunHaltsAt hq ?_, ePre.ramCanonQueriesWhere ?_, cEnd, hSnapEq, ?_⟩
    · refine ⟨by omega, hqH.symm ▸ hq, hCardOfMem _ hMemOKH, hMemOKH,
        by unfold _root_.MainSecurity.ramQueryPreOK; rw [hHaltPC]; trivial, fun st hst => ?_⟩
      rw [hStepH, mem_supportAnsAt_pure] at hst; subst hst
      exact ⟨by dsimp [cEnd]; omega, hqH.symm ▸ hq, hCardOfMem _ hMemEnd, hMemEnd, hSnapEq ▸ hPost⟩
    · refine ⟨by rw [hHaltPC]; trivial, fun st hst => ?_⟩
      rw [hStepH, mem_supportAnsAt_pure] at hst; subst hst; trivial
    · rw [ePre.ramRunWithin, _root_.MainSecurity.ramRunWithin.eq_def]; dsimp only
      rw [hStepH, pure_bind]
  -- Step 0: `const s0 qStart`
  have e0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c)
    (by rw [hpc]; exact hSlice 0 (by decide)) hFitQStart (by omega) hCardC hMemC
  set c1 := { c with pc := c.pc + 1, data := c.data.set s0 qStart, time := c.time + 1 }
  -- Step 1: `branch (.lt s7 s0) (epPC + 3)`
  have e1 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK) (c := c1)
    (by rw [show c1.pc = epPC + 1 by dsimp [c1]; omega]; exact hSlice 1 (by decide))
    (by dsimp [c1]; omega) hCardC hMemC
  have hs0_1 : c1.data.regs s0 = qStart := by simp [c1, RAMData.set]
  have hs7_1 : c1.data.regs s7 = hiRegs s7 := by simp [c1, RAMData.set, hs7Eq]
  by_cases hLtQ : hiRegs s7 < qStart
  · have hCond1 : c1.data.regs s7 < c1.data.regs s0 := by rw [hs7_1, hs0_1]; exact hLtQ
    simp only [hCond1, ↓reduceIte] at e1
    set c3 := { c1 with pc := epPC + 3, time := c1.time + 1 }
    have hLenPos : 0 < c₀.data.regs len := hNonEmpty hLtQ
    have hWfPos : 0 < wordsFor w (c₀.data.regs len) := by
      unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      exact Nat.div_pos (by omega) hw0
    have hPtrInIco : c₀.data.regs ptr ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) :=
      Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hPtrLtB : c₀.data.regs ptr < corrBase := hOutLt _ hPtrInIco
    have hPtr3 : c3.data.regs (emb8 ptr) = c₀.data.regs ptr := by simp [c3, c1, RAMData.set, hRegsLo]
    -- Step 3: `load s0 (emb8 ptr)`
    have e3 := pureExec_load (w := w) (T := T) (S := S) (memOK := memOK) (c := c3)
      (hSlice 3 (by decide)) (by dsimp [c3, c1]; omega) hCardC hMemC
    have hMem4 : memOK (insert (c3.data.regs (emb8 ptr)) c3.touched) := by
      intro a ha; rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · rw [hPtr3]; omega
      · exact hMemC a ha
    have hCard4 : (insert (c3.data.regs (emb8 ptr)) c3.touched).card ≤ S := hCardOfMem _ hMem4
    set c4 := { c3 with
        pc := c3.pc + 1,
        data := c3.data.set s0 (c3.data.mem (c3.data.regs (emb8 ptr))),
        time := c3.time + 1, touched := insert (c3.data.regs (emb8 ptr)) c3.touched }
    have hs0_4 : c4.data.regs s0 = c₀.data.mem (c₀.data.regs ptr) := by
      simp only [c4, RAMData.set, Function.update_self]
      rw [hPtr3]
      exact hMemLo _ hPtrLtB
    -- Step 4: `const s1 1`
    have e4 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c4)
      (hSlice 4 (by decide))
      hFit1 (by dsimp [c4, c3, c1]; omega) hCard4 hMem4
    set c5 := { c4 with pc := c4.pc + 1, data := c4.data.set s1 1, time := c4.time + 1 }
    -- Step 5: `bin .and s0 s0 s1`
    have hBit0 : (c₀.data.mem (c₀.data.regs ptr) &&& 1) = if out.getD 0 false then 1 else 0 := by
      have h0 := RamGadgets.getD_unpackWords hw0 c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) 0 hLenPos
      have hAnd : ∀ n, (n &&& 1) = if n.testBit 0 then 1 else 0 := fun n => by
        rw [Nat.and_one_is_mod, Nat.testBit_zero]
        cases Nat.mod_two_eq_zero_or_one n with | inl h => simp [h] | inr h => simp [h]
      rw [hAnd]
      change (if (c₀.data.mem (c₀.data.regs ptr)).testBit 0 then 1 else 0) =
        if (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).getD 0 false then 1 else 0
      rw [h0]; simp
    have hs0_5 : c5.data.regs s0 = c₀.data.mem (c₀.data.regs ptr) := by simp [c5, RAMData.set, hs0_4]
    have hs1_5 : c5.data.regs s1 = 1 := by simp [c5, RAMData.set]
    have hFitBit0 : Fits w (c5.data.regs s0 &&& c5.data.regs s1) := by
      rw [hs0_5, hs1_5, hBit0]; split_ifs <;> [exact hFit1; exact Nat.two_pow_pos w]
    have e5 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) (c := c5)
      (hSlice 5 (by decide))
      hFitBit0 (by dsimp [c5, c4, c3, c1]; omega) hCard4 hMem4
    set c6 := { c5 with
        pc := c5.pc + 1,
        data := c5.data.set s0 (RAMBinOp.and.eval (c5.data.regs s0) (c5.data.regs s1)),
        time := c5.time + 1 }
    have hs0_6 : c6.data.regs s0 = if out.getD 0 false then 1 else 0 := by
      simp [c6, RAMData.set, RAMBinOp.eval, hs0_5, hs1_5, hBit0]
    have hs1_6 : c6.data.regs s1 = 1 := by simp [c6, RAMData.set, hs1_5]
    -- Step 6: `branch (.eq s0 s1) (epPC + 8)`
    have e6 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c6)
      (hSlice 6 (by decide))
      (by dsimp [c6, c5, c4, c3, c1]; omega) hCard4 hMem4
    have hTch4Union : c4.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) =
        snap₀.touched ∪ hiTch := by
      change insert (c3.data.regs (emb8 ptr)) c3.touched ∪
          Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) =
        snap₀.touched ∪ hiTch
      rw [hPtr3]; dsimp [c3, c1, snap₀]; rw [hTch]
      ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((rfl | hx | hx) | hx)
        · exact Or.inl (Or.inr hPtrInIco)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inr hx)
      · rintro ((hx | hx) | hx)
        · exact Or.inl (Or.inr (Or.inl hx))
        · exact Or.inr hx
        · exact Or.inl (Or.inr (Or.inr hx))
    cases hOutB : out.getD 0 false with
    | false =>
        have hNe6 : c6.data.regs s0 ≠ c6.data.regs s1 := by rw [hs0_6, hOutB, hs1_6]; decide
        simp only [hNe6, ↓reduceIte] at e6
        set c7 := { c6 with pc := c6.pc + 1, time := c6.time + 1 }
        have e7 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c7)
          (hSlice 7 (by decide))
          (by dsimp [c7, c6, c5, c4, c3, c1]; omega) hCard4 hMem4
        refine hFinishHalt 7 _ (by decide) (((((e0.trans e1).trans e3).trans e4).trans e5).trans e6 |>.trans e7)
          rfl rfl rfl ?_ ?_ ?_ hMem4
        · funext j
          unfold corrEpilogueRegs
          by_cases hj : j.val < r
          · simp only [hj, ↓reduceDIte]
            have hje : j = emb8 ⟨j.val, hj⟩ := Fin.ext rfl
            exact (congrArg c7.data.regs hje).trans
              (by simp [c7, c6, c5, c4, c3, c1, RAMData.set, hRegsLo])
          · simp only [hj, ↓reduceDIte, hLtQ, hOutB, Bool.false_eq_true, ↓reduceIte]
            by_cases hjs0 : j = s0
            · subst hjs0; simp only [↓reduceIte]; exact hs0_6.trans (by rw [hOutB]; rfl)
            · simp only [hjs0, ↓reduceIte]
              by_cases hjs1 : j = s1
              · subst hjs1; simp only [↓reduceIte]; exact hs1_6
              · simp only [hjs1, ↓reduceIte]
                have hne0 : j ≠ s0 := hjs0
                have hne1 : j ≠ s1 := hjs1
                simp [c7, c6, c5, c4, c3, c1, RAMData.set, hne0, hne1, hRegsHi j (Nat.le_of_not_lt hj)]
        · funext a
          unfold corrEpilogueMem
          simp only [hOutB, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
          by_cases ha : a < corrBase
          · simp only [ha, ↓reduceIte]; exact hMemLo a ha
          · simp only [ha, ↓reduceIte]; exact hMemHi a (Nat.le_of_not_lt ha)
        · unfold corrEpilogueTouched
          simp only [hOutB, Bool.false_eq_true, and_false, ↓reduceIte]
          exact hTch4Union
    | true =>
        have hEq6 : c6.data.regs s0 = c6.data.regs s1 := by rw [hs0_6, hOutB, hs1_6]; rfl
        simp only [hEq6, ↓reduceIte] at e6
        set c8 := { c6 with pc := epPC + 8, time := c6.time + 1 }
        -- Step 8: `const s0 corrBase`
        have e8 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c8)
          (hSlice 8 (by decide)) hFitCorrBase (by dsimp [c8, c6, c5, c4, c3, c1]; omega) hCard4 hMem4
        set c9 := { c8 with pc := c8.pc + 1, data := c8.data.set s0 corrBase, time := c8.time + 1 }
        -- Step 9: `bin .add s0 s0 s7`
        have hs0_9 : c9.data.regs s0 = corrBase := by simp [c9, RAMData.set]
        have hs7_9 : c9.data.regs s7 = hiRegs s7 := by simp [c9, c8, c6, c5, c4, c3, c1, RAMData.set, hs7Eq]
        have e9 := pureExec_bin (w := w) (T := T) (S := S) (memOK := memOK) (c := c9)
          (hSlice 9 (by decide))
          (by dsimp [RAMBinOp.eval]; rw [hs0_9, hs7_9]; exact lt_of_le_of_lt (by omega) hFitCorrEnd)
          (by dsimp [c9, c8, c6, c5, c4, c3, c1]; omega) hCard4 hMem4
        set c10 := { c9 with
            pc := c9.pc + 1,
            data := c9.data.set s0 (RAMBinOp.add.eval (c9.data.regs s0) (c9.data.regs s7)),
            time := c9.time + 1 }
        have hs0_10 : c10.data.regs s0 = corrBase + hiRegs s7 := by
          simp [c10, RAMData.set, RAMBinOp.eval, hs0_9, hs7_9]
        have hs1_10 : c10.data.regs s1 = 1 := by simp [c10, c9, c8, RAMData.set, hs1_6]
        -- Step 10: `store s0 s1`
        have e10 := pureExec_store (w := w) (T := T) (S := S) (memOK := memOK) (c := c10)
          (hSlice 10 (by decide))
          (by dsimp [c10, c9, c8, c6, c5, c4, c3, c1]; omega) hCard4 hMem4
        have hMem11 : memOK (insert (c10.data.regs s0) c10.touched) := by
          intro a ha; rw [Finset.mem_insert] at ha
          rcases ha with rfl | ha
          · rw [hs0_10]; omega
          · exact hMem4 a ha
        refine hFinishHalt 9 _ (by decide)
          ((((((((e0.trans e1).trans e3).trans e4).trans e5).trans e6).trans e8).trans e9).trans e10)
          rfl rfl rfl ?_ ?_ ?_ hMem11
        · funext j
          unfold corrEpilogueRegs
          by_cases hj : j.val < r
          · simp only [hj, ↓reduceDIte]
            have hje : j = emb8 ⟨j.val, hj⟩ := Fin.ext rfl
            exact (congrArg c10.data.regs hje).trans
              (by simp [c10, c9, c8, c6, c5, c4, c3, c1, RAMData.set, hRegsLo])
          · simp only [hj, ↓reduceDIte, hLtQ, hOutB, ↓reduceIte]
            by_cases hjs0 : j = s0
            · subst hjs0; simp only [↓reduceIte]; exact hs0_10
            · simp only [hjs0, ↓reduceIte]
              by_cases hjs1 : j = s1
              · subst hjs1; simp only [↓reduceIte]; exact hs1_10
              · simp only [hjs1, ↓reduceIte]
                simp [c10, c9, c8, c6, c5, c4, c3, c1, RAMData.set, hjs0, hjs1,
                  hRegsHi j (Nat.le_of_not_lt hj)]
        · funext a
          unfold corrEpilogueMem
          dsimp only; rw [hs0_10, hs1_10]
          by_cases ha : a < corrBase
          · simp only [ha, ↓reduceIte]
            rw [Function.update_of_ne (by omega)]; exact hMemLo a ha
          · simp only [ha, ↓reduceIte, hLtQ, hOutB, true_and]
            by_cases haEq : a = corrBase + hiRegs s7
            · subst haEq; simp
            · simp only [haEq, ↓reduceIte]
              rw [Function.update_of_ne haEq]; exact hMemHi a (Nat.le_of_not_lt ha)
        · unfold corrEpilogueTouched
          simp only [hLtQ, hOutB, and_self, ↓reduceIte]
          rw [hs0_10, Finset.insert_union]
          exact congrArg (insert (corrBase + hiRegs s7)) hTch4Union
  · have hNotLt : ¬ c1.data.regs s7 < c1.data.regs s0 := by rw [hs7_1, hs0_1]; exact hLtQ
    simp only [hNotLt, ↓reduceIte] at e1
    set c2 := { c1 with pc := c1.pc + 1, time := c1.time + 1 }
    have e2 := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c2)
      (by rw [show c2.pc = epPC + 2 by dsimp [c2, c1]; omega]; exact hSlice 2 (by decide))
      (by dsimp [c2, c1]; omega) hCardC hMemC
    refine hFinishHalt 3 _ (by decide) ((e0.trans e1).trans e2) rfl
      rfl rfl ?_ ?_ ?_ hMemC
    · funext j
      unfold corrEpilogueRegs
      by_cases hj : j.val < r
      · simp only [hj, ↓reduceDIte]
        have hje : j = emb8 ⟨j.val, hj⟩ := Fin.ext rfl
        exact (congrArg c2.data.regs hje).trans (by simp [c2, c1, RAMData.set, hRegsLo])
      · simp only [hj, ↓reduceDIte, hLtQ, ↓reduceIte]
        by_cases hjs0 : j = s0
        · subst hjs0; simp only [↓reduceIte]; exact hs0_1
        · simp only [hjs0, ↓reduceIte]
          by_cases hjs1 : j = s1
          · subst hjs1; simp only [↓reduceIte]; simp [c2, c1, RAMData.set, hRegsHi s1 (by dsimp [s1]; omega)]
          · simp only [hjs1, ↓reduceIte]
            simp [c2, c1, RAMData.set, hjs0, hRegsHi j (Nat.le_of_not_lt hj)]
    · funext a
      unfold corrEpilogueMem
      simp only [hLtQ, false_and, ↓reduceIte]
      by_cases ha : a < corrBase
      · simp only [ha, ↓reduceIte]; exact hMemLo a ha
      · simp only [ha, ↓reduceIte]; exact hMemHi a (Nat.le_of_not_lt ha)
    · unfold corrEpilogueTouched
      simp only [hLtQ, false_and, ↓reduceIte]
      dsimp [c2, c1, snap₀]; rw [hTch]
      ext x; simp only [Finset.mem_union]; tauto

private theorem unpackWords_congr_lt {w B : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    {a n : ℕ} (hLt : ∀ x ∈ Finset.Ico a (a + wordsFor w n), x < B)
    (hEq : ∀ x < B, mem₁ x = mem₂ x) :
    unpackWords w mem₁ a n = unpackWords w mem₂ a n := by
  unfold unpackWords
  congr 1; apply List.flatMap_congr; intro j hj
  rw [List.mem_range] at hj
  rw [hEq (a + j) (hLt (a + j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))]

private theorem writeWords_congr_lt {B : ℕ} {mem₁ mem₂ : ℕ → ℕ} {o : ℕ} {ws : List ℕ}
    (hLt : ∀ x ∈ Finset.Ico o (o + ws.length), x < B)
    (hEq : ∀ x < B, mem₁ x = mem₂ x) :
    (∀ x < B, writeWords mem₁ o ws x = writeWords mem₂ o ws x) ∧
    (∀ x, B ≤ x → writeWords mem₁ o ws x = mem₁ x) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · unfold writeWords
    split_ifs with h
    · rfl
    · exact hEq x hx
  · unfold writeWords
    split_ifs with h
    · exfalso; have := hLt x (Finset.mem_Ico.mpr ⟨h.1, by omega⟩); omega
    · rfl

/-- Exact `ramLoad` correspondence under `proj8Lt B` when `1 + wordsFor w bs.length ≤ B`. -/
theorem ramLoad_proj8Lt {r : ℕ} {w B : ℕ} (snap : RAMSnapshot (r + 8)) (bs : List Bool)
    (hInB : 1 + wordsFor w bs.length ≤ B) (hw0 : 0 < w)
    {c : RAMCfg (r + 8)} (hLoad : _root_.MainSecurity.ramLoad w snap bs = some c) :
    ∃ c₀ : RAMCfg r,
      _root_.MainSecurity.ramLoad w (proj8Lt B snap) bs = some c₀ ∧
      CfgLiftLtRel B 0 0 snap.data.regs snap.data.mem (snap.touched.filter (fun a => ¬ a < B)) c c₀ := by
  unfold _root_.MainSecurity.ramLoad at hLoad ⊢
  dsimp only at hLoad ⊢
  split_ifs at hLoad with hFit
  cases hLoad
  simp only [hFit]
  have hwsLen : (packBits w bs).length = wordsFor w bs.length := packBits_length hw0 bs
  refine ⟨_, rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_, rfl, rfl, ?_⟩
  · intro a ha
    dsimp only [proj8Lt, proj8LtData, writeWords]
    split_ifs <;> rfl
  · intro a ha
    dsimp only [writeWords]
    split_ifs with h
    · simp only [List.length_cons, hwsLen] at h; omega
    · rfl
  · dsimp only [proj8Lt]
    ext a
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    by_cases ha : a < B
    · simp [ha]
    · simp [ha, show ¬ a < (packBits w bs).length + 1 by omega]

private theorem supportAnsAt_ramRunWithin_next {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {c c' : RAMCfg r} {o : Option (List Bool × RAMCfg r)}
    (hStep : RAMStep.next c' ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c))
    (hRun : o ∈ supportAnsAt (spec := W) ansW (ramRunWithin (spec := W) w RAMMacros.none p T fuel c')) :
    o ∈ supportAnsAt (spec := W) ansW (ramRunWithin (spec := W) w RAMMacros.none p T (fuel + 1) c) := by
  rw [_root_.MainSecurity.ramRunWithin.eq_def]
  dsimp only
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hStep hRun ⊢
  exact ⟨.next c', hStep, hRun⟩

private theorem supportAnsAt_ramRunWithin_halt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {c c' : RAMCfg r} {out : List Bool}
    (hStep : RAMStep.halt out c' ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c)) :
    some (out, c') ∈ supportAnsAt (spec := W) ansW (ramRunWithin (spec := W) w RAMMacros.none p T (fuel + 1) c) := by
  rw [_root_.MainSecurity.ramRunWithin.eq_def]
  dsimp only
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hStep ⊢
  exact ⟨.halt out c', hStep, by simp⟩

private theorem ramRunHaltsAt_memOK {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (h : ramRunHaltsAt W w p T Q S ansW memOK post fuel c) : memOK c.touched := by
  cases fuel with
  | zero => exact False.elim h
  | succ _ => exact h.2.2.2.1

set_option maxHeartbeats 800000 in
/-- Unified halting, canonical-query, and exact `ramRunWithin` transfer across `shiftLift8`
under `CfgLiftLtRel B`, parameterized by the `halt` handler (`hHaltCase`) so it covers BOTH
direct `liftRegs8` (`initP`/`finishP`) and `shiftLift8 112 p₀.dropLast ++ corrEpilogueCode`
(`handleP`) without duplicating the instruction-level lockstep proof! -/
theorem ramRun_shiftLift8_lt_gen {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w B off Δt T₀ T Q S S_hi epFuel : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (_hw0 : 0 < w)
    (hSlice : ∀ k ins, p₀[k]? = some ins → (∀ ptr len, ins ≠ .halt ptr len) →
      p[k + off]? = some (shiftLiftInstr8 off ins))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt W ansW)
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    (hBS : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < B) → (t₀ ∪ hiTch).card ≤ S ∧ ∀ a ∈ t₀ ∪ hiTch, a < S_hi)
    {post₀ : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    {haltPc : ℕ → Prop}
    (snapFn : List Bool → RAMSnapshot r → RAMSnapshot (r + 8))
    (hHaltCase : ∀ (fuel' : ℕ) (c : RAMCfg (r + 8)) (c₀ : RAMCfg r) (ptr len : Fin r),
      epFuel + 1 ≤ fuel' →
      CfgLiftLtRel B off Δt hiRegs hiMem hiTch c c₀ →
      p₀[c₀.pc]? = some (.halt ptr len) →
      haltPc c₀.pc →
      c₀.queries ≤ Q →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      (∀ a ∈ c₀.touched, a < B) →
      (∀ a ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), a < B) →
      post₀ (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len))
        ⟨c₀.data, c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))⟩ →
      let out := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
      let snap₀ : RAMSnapshot r :=
        ⟨c₀.data, c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))⟩
      ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < S_hi)
        (fun out' snap' => ∃ s₀, post₀ out' s₀ ∧ (∀ a ∈ s₀.touched, a < B) ∧ snap' = snapFn out' s₀)
        fuel' c ∧
      ramCanonQueriesWhere W w qBufOK p T ansW fuel' c ∧
      ∃ cEnd : RAMCfg (r + 8),
        (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (r + 8)) = snapFn out snap₀ ∧
        ramRunWithin (spec := W) w RAMMacros.none p T fuel' c = pure (some (out, cEnd))) :
    ∀ (fuel fuel' : ℕ), fuel + epFuel ≤ fuel' →
      ∀ {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
        CfgLiftLtRel B off Δt hiRegs hiMem hiTch c c₀ →
        ramRunHaltsAt W w p₀ T₀ Q S ansW (fun t => ∀ a ∈ t, a < B) post₀ fuel c₀ →
        ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel c₀ →
        (∀ out c_end, some (out, c_end) ∈ supportAnsAt (spec := W) ansW
          (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀) → haltPc c_end.pc) →
        ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < S_hi)
          (fun out snap => ∃ snap₀, post₀ out snap₀ ∧
            (∀ a ∈ snap₀.touched, a < B) ∧ snap = snapFn out snap₀)
          fuel' c ∧
        ramCanonQueriesWhere W w qBufOK p T ansW fuel' c ∧
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
          simulateQ (restrictHonest (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p T fuel' c)) =
        ((fun o => o.map fun (out, c₀') => (out, snapFn out ⟨c₀'.data, c₀'.touched⟩)) <$>
          simulateQ (restrictHonest (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hH _ _; exact False.elim hH
  | succ fuel ih =>
      intro fuel' hle c c₀ hRel hH hCan hHaltAt
      obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
      have ⟨hpc, hRegsLo, hRegsHi, hMemLo, hMemHi, htime, hqEq, htchEq⟩ := hRel
      obtain ⟨ht₀, hq₀, _, hm₀, hPre₀, hNext₀⟩ := hH
      obtain ⟨hCan₀, hCanNext₀⟩ := hCan
      have hNotFault₀ : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNext₀ .fault hf
      have hBS_c := hBS c₀.touched hm₀
      have hCardC : c.touched.card ≤ S := htchEq ▸ hBS_c.1
      have hMemC : ∀ a ∈ c.touched, a < S_hi := htchEq ▸ hBS_c.2
      cases hIns : p₀[c₀.pc]? with
      | none =>
          exfalso; apply hNotFault₀; simp [ramStepWithin, hIns, supportAnsAt]
      | some ins =>
          have hPreT₀ : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
            by_contra hOver; apply hNotFault₀
            simp [ramStepWithin, hIns, hOver, supportAnsAt]
          cases ins with
          | halt ptr len =>
              have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
                by_contra hnf; apply hNotFault₀
                simp [ramStepWithin, hIns, hPreT₀, ramStep, hnf, supportAnsAt]
              have htH₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
                by_contra hOver; apply hNotFault₀
                simp [ramStepWithin, hIns, hPreT₀, ramStep, hfA, hOver, supportAnsAt]
              have hStep₀ : ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ =
                  pure (.halt (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len))
                    { c₀ with
                      time := c₀.time + 1 + wordsFor w (c₀.data.regs len),
                      touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) }) := by
                simp [ramStepWithin, hIns, hPreT₀, ramStep, hfA, htH₀]
              have hStepMem₀ : RAMStep.halt (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len))
                  { c₀ with
                    time := c₀.time + 1 + wordsFor w (c₀.data.regs len),
                    touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                rw [hStep₀, mem_supportAnsAt_pure]
              have hHalt₀ := hNext₀ _ hStepMem₀
              have hPcOK : haltPc c₀.pc :=
                hHaltAt _
                  { c₀ with
                    time := c₀.time + 1 + wordsFor w (c₀.data.regs len),
                    touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) }
                  (supportAnsAt_ramRunWithin_halt (fuel := fuel) hStepMem₀)
              have hOutLtB : ∀ x ∈ Finset.Ico (c₀.data.regs ptr)
                  (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < B :=
                fun x hx => hHalt₀.2.2.2.1 x (Finset.mem_union_right _ hx)
              obtain ⟨hRes1, hRes2, cEnd, hSnapEq, hRunEq⟩ :=
                hHaltCase (f' + 1) c c₀ ptr len (by omega) hRel hIns hPcOK hq₀ hfA htH₀ hm₀ hOutLtB hHalt₀.2.2.2.2
              refine ⟨hRes1, hRes2, ?_⟩
              rw [hRunEq, _root_.MainSecurity.ramRunWithin.eq_def]
              dsimp only; rw [hStep₀, pure_bind, simulateQ_pure, simulateQ_pure, map_pure, map_pure]
              simp only [Option.map_some]
              exact congrArg (fun s => pure (some (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len), s))) hSnapEq
          | _ =>
              have hNonHalt : ∀ (ins' : RAMInstr r), p₀[c₀.pc]? = some ins' →
                  (∀ ptr len, ins' ≠ .halt ptr len) →
                  ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < S_hi)
                    (fun out snap => ∃ snap₀, post₀ out snap₀ ∧
                      (∀ a ∈ snap₀.touched, a < B) ∧ snap = snapFn out snap₀)
                    (f' + 1) c ∧
                  ramCanonQueriesWhere W w qBufOK p T ansW (f' + 1) c ∧
                  ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
                    simulateQ (restrictHonest (spec := W) P)
                      (ramRunWithin (spec := W) w RAMMacros.none p T (f' + 1) c)) =
                  ((fun o => o.map fun (out, c₀') => (out, snapFn out ⟨c₀'.data, c₀'.touched⟩)) <$>
                    simulateQ (restrictHonest (spec := W) P)
                      (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ (fuel + 1) c₀)) := by
                intro ins' hIns' hNH'
                have hpc' : p[c.pc]? = some (shiftLiftInstr8 off ins') := by
                  rw [hpc]; exact hSlice c₀.pc ins' hIns' hNH'
                have hPreCost : ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins') c.data.regs =
                    ramInstrPreCost w RAMMacros.none ins' c₀.data.regs := by
                  cases ins' <;> simp [shiftLiftInstr8, ramInstrPreCost, hRegsLo]
                have hPreT₀' : c₀.time + ramInstrPreCost w RAMMacros.none ins' c₀.data.regs ≤ T₀ := by
                  by_contra hOver; apply hNotFault₀
                  simp [ramStepWithin, hIns', hOver, supportAnsAt]
                have hPreT : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins') c.data.regs ≤ T := by
                  rw [hPreCost, htime]; omega
                have hQPreC : _root_.MainSecurity.ramQueryPreOK w p Q S (fun t => ∀ a ∈ t, a < S_hi) c := by
                  unfold _root_.MainSecurity.ramQueryPreOK at hPre₀ ⊢
                  rw [hpc']; rw [hIns'] at hPre₀
                  cases ins' with
                  | query ptr len o ol =>
                      dsimp only [shiftLiftInstr8] at hPre₀ ⊢
                      have hUnion :
                          c.touched ∪ Finset.Ico (c.data.regs (emb8 ptr))
                            (c.data.regs (emb8 ptr) + wordsFor w (c.data.regs (emb8 len))) =
                          (c₀.touched ∪ Finset.Ico (c₀.data.regs ptr)
                            (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))) ∪ hiTch := by
                        rw [hRegsLo ptr, hRegsLo len, htchEq]
                        ext x; simp only [Finset.mem_union]; tauto
                      have hBSq := hBS _ hPre₀.2.2
                      exact ⟨hqEq ▸ hPre₀.1, hUnion ▸ hBSq.1, hUnion ▸ hBSq.2⟩
                  | _ => trivial
                have hDetNext : ∀ (c' : RAMCfg (r + 8)) (c₀' : RAMCfg r),
                    (∀ ptr len o ol, ins' ≠ .query ptr len o ol) →
                    ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') →
                    ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') →
                    CfgLiftLtRel B off Δt hiRegs hiMem hiTch c' c₀' →
                    ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < S_hi)
                      (fun out snap => ∃ snap₀, post₀ out snap₀ ∧
                        (∀ a ∈ snap₀.touched, a < B) ∧ snap = snapFn out snap₀)
                      (f' + 1) c ∧
                    ramCanonQueriesWhere W w qBufOK p T ansW (f' + 1) c ∧
                    ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
                      simulateQ (restrictHonest (spec := W) P)
                        (ramRunWithin (spec := W) w RAMMacros.none p T (f' + 1) c)) =
                    ((fun o => o.map fun (out, c₀') => (out, snapFn out ⟨c₀'.data, c₀'.touched⟩)) <$>
                      simulateQ (restrictHonest (spec := W) P)
                        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ (fuel + 1) c₀)) := by
                  intro c' c₀' hNQ hS hS₀ hRel'
                  have hMem₀ : RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
                      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by rw [hS₀, mem_supportAnsAt_pure]
                  obtain ⟨hIH1, hIH2, hIH3⟩ := ih f' (by omega) hRel' (hNext₀ _ hMem₀) (hCanNext₀ _ hMem₀)
                    (fun out c_end ho => hHaltAt out c_end (supportAnsAt_ramRunWithin_next hMem₀ ho))
                  refine ⟨⟨by omega, hqEq ▸ hq₀, hCardC, hMemC, hQPreC, fun st hst => ?_⟩,
                    ⟨by rw [hpc']; cases ins' with
                        | query ptr len o ol => exact absurd rfl (hNQ ptr len o ol)
                        | _ => trivial,
                     fun st hst => ?_⟩, ?_⟩
                  · rw [hS, mem_supportAnsAt_pure] at hst; subst hst; exact hIH1
                  · rw [hS, mem_supportAnsAt_pure] at hst; subst hst; exact hIH2
                  · rw [_root_.MainSecurity.ramRunWithin.eq_def, _root_.MainSecurity.ramRunWithin.eq_def]
                    dsimp only
                    rw [hS, hS₀, pure_bind, pure_bind]
                    exact hIH3
                cases ins' with
                | halt ptr len => exact absurd rfl (hNH' ptr len)
                | const d v =>
                    have hf : Fits w v := by by_contra hnf; apply hNotFault₀; simp [ramStepWithin, hIns', hPreT₀', ramStep, hnf, supportAnsAt]
                    have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀'; omega
                    have ht1 : c.time + 1 ≤ T := by omega
                    exact hDetNext
                      { c with pc := c.pc + 1, data := c.data.set (emb8 d) v, time := c.time + 1 }
                      { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v, time := c₀.time + 1 }
                      (fun _ _ _ _ h => by cases h)
                      (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, hf, ht1])
                      (by simp [ramStepWithin, ramInstrPreCost, hIns', ramStep, hf, ht1₀])
                      ⟨by dsimp; omega,
                       fun l => by by_cases hl : l = d <;> [subst hl; skip] <;> simp [RAMData.set, RamGadgets.emb8_injective.ne, hRegsLo, ‹_›],
                       fun k hk => by simp [RAMData.set, show k ≠ emb8 d from fun h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega, hRegsHi k hk],
                       hMemLo, hMemHi, by dsimp; omega, hqEq, htchEq⟩
                | copy d s =>
                    have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀'; omega
                    have ht1 : c.time + 1 ≤ T := by omega
                    exact hDetNext
                      { c with pc := c.pc + 1, data := c.data.set (emb8 d) (c.data.regs (emb8 s)), time := c.time + 1 }
                      { c₀ with pc := c₀.pc + 1, data := c₀.data.set d (c₀.data.regs s), time := c₀.time + 1 }
                      (fun _ _ _ _ h => by cases h)
                      (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, ht1])
                      (by simp [ramStepWithin, ramInstrPreCost, hIns', ramStep, ht1₀])
                      ⟨by dsimp; omega,
                       fun l => by by_cases hl : l = d <;> [subst hl; skip] <;> simp [RAMData.set, RamGadgets.emb8_injective.ne, hRegsLo, ‹_›],
                       fun k hk => by simp [RAMData.set, show k ≠ emb8 d from fun h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega, hRegsHi k hk],
                       hMemLo, hMemHi, by dsimp; omega, hqEq, htchEq⟩
                | bin f d i j =>
                    have hf : Fits w (f.eval (c₀.data.regs i) (c₀.data.regs j)) := by
                      by_contra hnf; apply hNotFault₀; simp [ramStepWithin, hIns', hPreT₀', ramStep, hnf, supportAnsAt]
                    have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀'; omega
                    have ht1 : c.time + 1 ≤ T := by omega
                    exact hDetNext
                      { c with pc := c.pc + 1, data := c.data.set (emb8 d) (f.eval (c₀.data.regs i) (c₀.data.regs j)), time := c.time + 1 }
                      { c₀ with pc := c₀.pc + 1, data := c₀.data.set d (f.eval (c₀.data.regs i) (c₀.data.regs j)), time := c₀.time + 1 }
                      (fun _ _ _ _ h => by cases h)
                      (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, hRegsLo, hf, ht1])
                      (by simp [ramStepWithin, ramInstrPreCost, hIns', ramStep, hf, ht1₀])
                      ⟨by dsimp; omega,
                       fun l => by by_cases hl : l = d <;> [subst hl; skip] <;> simp [RAMData.set, RamGadgets.emb8_injective.ne, hRegsLo, ‹_›],
                       fun k hk => by simp [RAMData.set, show k ≠ emb8 d from fun h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega, hRegsHi k hk],
                       hMemLo, hMemHi, by dsimp; omega, hqEq, htchEq⟩
                | load d a =>
                    have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀'; omega
                    have ht1 : c.time + 1 ≤ T := by omega
                    have hStep₀ : ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.next
                        { c₀ with
                          pc := c₀.pc + 1, data := c₀.data.set d (c₀.data.mem (c₀.data.regs a)),
                          time := c₀.time + 1, touched := insert (c₀.data.regs a) c₀.touched }) := by
                      simp [ramStepWithin, ramInstrPreCost, hIns', ramStep, ht1₀]
                    have hNextLoad := hNext₀ _ (by rw [hStep₀, mem_supportAnsAt_pure])
                    have haLtB : c₀.data.regs a < B := ramRunHaltsAt_memOK hNextLoad _ (Finset.mem_insert_self _ _)
                    exact hDetNext
                      { c with
                        pc := c.pc + 1, data := c.data.set (emb8 d) (c.data.mem (c.data.regs (emb8 a))),
                        time := c.time + 1, touched := insert (c.data.regs (emb8 a)) c.touched }
                      { c₀ with
                        pc := c₀.pc + 1, data := c₀.data.set d (c₀.data.mem (c₀.data.regs a)),
                        time := c₀.time + 1, touched := insert (c₀.data.regs a) c₀.touched }
                      (fun _ _ _ _ h => by cases h)
                      (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, ht1])
                      hStep₀
                      ⟨by dsimp; omega,
                       fun l => by
                         by_cases hl : l = d
                         · subst hl; simp [RAMData.set, hRegsLo a, hMemLo _ haLtB]
                         · simp [RAMData.set, hl, RamGadgets.emb8_injective.ne hl, hRegsLo],
                       fun k hk => by simp [RAMData.set, show k ≠ emb8 d from fun h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega, hRegsHi k hk],
                       hMemLo, hMemHi, by dsimp; omega, hqEq,
                       by dsimp; rw [hRegsLo a, htchEq, Finset.insert_union]⟩
                | store a s =>
                    have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀'; omega
                    have ht1 : c.time + 1 ≤ T := by omega
                    have hStep₀ : ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀ = pure (.next
                        { c₀ with
                          pc := c₀.pc + 1,
                          data := ⟨c₀.data.regs, Function.update c₀.data.mem (c₀.data.regs a) (c₀.data.regs s)⟩,
                          time := c₀.time + 1, touched := insert (c₀.data.regs a) c₀.touched }) := by
                      simp [ramStepWithin, ramInstrPreCost, hIns', ramStep, ht1₀]
                    have hNextSt := hNext₀ _ (by rw [hStep₀, mem_supportAnsAt_pure])
                    have haLtB : c₀.data.regs a < B := ramRunHaltsAt_memOK hNextSt _ (Finset.mem_insert_self _ _)
                    exact hDetNext
                      { c with
                        pc := c.pc + 1,
                        data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs (emb8 a)) (c.data.regs (emb8 s))⟩,
                        time := c.time + 1, touched := insert (c.data.regs (emb8 a)) c.touched }
                      { c₀ with
                        pc := c₀.pc + 1,
                        data := ⟨c₀.data.regs, Function.update c₀.data.mem (c₀.data.regs a) (c₀.data.regs s)⟩,
                        time := c₀.time + 1, touched := insert (c₀.data.regs a) c₀.touched }
                      (fun _ _ _ _ h => by cases h)
                      (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, ht1])
                      hStep₀
                      ⟨by dsimp; omega, hRegsLo, hRegsHi,
                       fun x hx => by
                         dsimp only; rw [hRegsLo a, hRegsLo s]
                         by_cases hxa : x = c₀.data.regs a
                         · subst hxa; simp
                         · simp [Function.update_of_ne hxa, hMemLo x hx],
                       fun x hx => by
                         dsimp only; rw [hRegsLo a]
                         rw [Function.update_of_ne (by omega)]; exact hMemHi x hx,
                       by dsimp; omega, hqEq, by dsimp; rw [hRegsLo a, htchEq, Finset.insert_union]⟩
                | jump t =>
                    have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀'; omega
                    have ht1 : c.time + 1 ≤ T := by omega
                    exact hDetNext
                      { c with pc := t + off, time := c.time + 1 }
                      { c₀ with pc := t, time := c₀.time + 1 }
                      (fun _ _ _ _ h => by cases h)
                      (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, ramStep, ht1])
                      (by simp [ramStepWithin, ramInstrPreCost, hIns', ramStep, ht1₀])
                      ⟨rfl, hRegsLo, hRegsHi, hMemLo, hMemHi, by dsimp; omega, hqEq, htchEq⟩
                | branch cnd t =>
                    have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀'; omega
                    have ht1 : c.time + 1 ≤ T := by omega
                    cases cnd with
                    | eq i j =>
                        exact hDetNext
                          { c with
                            pc := if c.data.regs (emb8 i) = c.data.regs (emb8 j) then t + off else c.pc + 1,
                            time := c.time + 1 }
                          { c₀ with
                            pc := if c₀.data.regs i = c₀.data.regs j then t else c₀.pc + 1,
                            time := c₀.time + 1 }
                          (fun _ _ _ _ h => by cases h)
                          (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, RamGadgets.liftCond8, ramStep, ht1])
                          (by simp [ramStepWithin, ramInstrPreCost, hIns', ramStep, ht1₀])
                          ⟨by dsimp; rw [hRegsLo i, hRegsLo j]; split_ifs <;> omega,
                           hRegsLo, hRegsHi, hMemLo, hMemHi, by dsimp; omega, hqEq, htchEq⟩
                    | lt i j =>
                        exact hDetNext
                          { c with
                            pc := if c.data.regs (emb8 i) < c.data.regs (emb8 j) then t + off else c.pc + 1,
                            time := c.time + 1 }
                          { c₀ with
                            pc := if c₀.data.regs i < c₀.data.regs j then t else c₀.pc + 1,
                            time := c₀.time + 1 }
                          (fun _ _ _ _ h => by cases h)
                          (by simp [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8, RamGadgets.liftCond8, ramStep, ht1])
                          (by simp [ramStepWithin, ramInstrPreCost, hIns', ramStep, ht1₀])
                          ⟨by dsimp; rw [hRegsLo i, hRegsLo j]; split_ifs <;> omega,
                           hRegsLo, hRegsHi, hMemLo, hMemHi, by dsimp; omega, hqEq, htchEq⟩
                | rand d hi =>
                    have ht1₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPreT₀'; omega
                    have ht1 : c.time + 1 ≤ T := by omega
                    have hStepRand : ∀ v : Fin (c₀.data.regs hi + 1),
                        Fits w v.val ∧
                        RAMStep.next { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 } ∈
                          supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                      intro v
                      have hfv : Fits w v.val := by
                        by_contra hnf; apply hNotFault₀
                        simp only [ramStepWithin, ramInstrPreCost, hIns', ht1₀, ↓reduceIte, ramStep, bind_assoc, pure_bind]
                        rw [mem_supportAnsAt_query_inl_bind]
                        exact ⟨v, by simp [hnf, mem_supportAnsAt_pure]⟩
                      refine ⟨hfv, ?_⟩
                      simp only [ramStepWithin, ramInstrPreCost, hIns', ht1₀, ↓reduceIte, ramStep, bind_assoc, pure_bind]
                      rw [mem_supportAnsAt_query_inl_bind]
                      exact ⟨v, by simp [hfv, ht1₀, mem_supportAnsAt_pure]⟩
                    have hSubRand : ∀ v : Fin (c₀.data.regs hi + 1),
                        let c' := { c with pc := c.pc + 1, data := c.data.set (emb8 d) v.val, time := c.time + 1 }
                        let c₀' := { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 }
                        CfgLiftLtRel B off Δt hiRegs hiMem hiTch c' c₀' := fun v =>
                      ⟨by dsimp; omega,
                       fun l => by by_cases hl : l = d <;> [subst hl; skip] <;> simp [RAMData.set, RamGadgets.emb8_injective.ne, hRegsLo, ‹_›],
                       fun k hk => by simp [RAMData.set, show k ≠ emb8 d from fun h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega, hRegsHi k hk],
                       hMemLo, hMemHi, by dsimp; omega, hqEq, htchEq⟩
                    refine ⟨⟨by omega, hqEq ▸ hq₀, hCardC, hMemC, hQPreC, fun st hst => ?_⟩,
                      ⟨by rw [hpc']; trivial, fun st hst => ?_⟩, ?_⟩
                    · simp only [ramStepWithin, ramInstrPreCost, hpc', ht1, ↓reduceIte, shiftLiftInstr8, ramStep,
                        bind_assoc, pure_bind] at hst
                      rw [mem_supportAnsAt_query_inl_bind] at hst
                      obtain ⟨v, hv⟩ := hst
                      have hv' : v.val < c₀.data.regs hi + 1 := by rw [← hRegsLo hi]; exact v.isLt
                      obtain ⟨hfv, hMem₀⟩ := hStepRand ⟨v.val, hv'⟩
                      simp only [hfv, ht1, ↓reduceIte, mem_supportAnsAt_pure] at hv; subst hv
                      exact (ih f' (by omega) (hSubRand ⟨v.val, hv'⟩) (hNext₀ _ hMem₀) (hCanNext₀ _ hMem₀)
                        (fun out c_end ho => hHaltAt out c_end (supportAnsAt_ramRunWithin_next hMem₀ ho))).1
                    · simp only [ramStepWithin, ramInstrPreCost, hpc', ht1, ↓reduceIte, shiftLiftInstr8, ramStep,
                        bind_assoc, pure_bind] at hst
                      rw [mem_supportAnsAt_query_inl_bind] at hst
                      obtain ⟨v, hv⟩ := hst
                      have hv' : v.val < c₀.data.regs hi + 1 := by rw [← hRegsLo hi]; exact v.isLt
                      obtain ⟨hfv, hMem₀⟩ := hStepRand ⟨v.val, hv'⟩
                      simp only [hfv, ht1, ↓reduceIte, mem_supportAnsAt_pure] at hv; subst hv
                      exact (ih f' (by omega) (hSubRand ⟨v.val, hv'⟩) (hNext₀ _ hMem₀) (hCanNext₀ _ hMem₀)
                        (fun out c_end ho => hHaltAt out c_end (supportAnsAt_ramRunWithin_next hMem₀ ho))).2.1
                    · rw [_root_.MainSecurity.ramRunWithin.eq_def, _root_.MainSecurity.ramRunWithin.eq_def]
                      dsimp only
                      simp only [ramStepWithin, ramInstrPreCost, hpc', hIns',
                        ht1, ht1₀, ↓reduceIte, shiftLiftInstr8, ramStep, bind_assoc,
                        pure_bind, simulateQ_bind, map_bind]
                      have hBindCongr : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
                          (k₁ : Fin (n₁ + 1) → OracleComp (unifSpec + specHonest W P)
                            (Option (List Bool × RAMSnapshot (r + 8))))
                          (k₂ : Fin (n₂ + 1) → OracleComp (unifSpec + specHonest W P)
                            (Option (List Bool × RAMSnapshot (r + 8)))),
                          (∀ (v : Fin (n₂ + 1)), k₁ ⟨v.val, hn ▸ v.isLt⟩ = k₂ v) →
                          (query (spec := unifSpec + specHonest W P) (.inl n₁) >>= k₁) =
                          (query (spec := unifSpec + specHonest W P) (.inl n₂) >>= k₂) := by
                        intro n₁ n₂ hn k₁ k₂ hk; subst hn; exact bind_congr hk
                      refine hBindCongr (hRegsLo hi) _ _ fun v => ?_
                      obtain ⟨hfv, hMem₀⟩ := hStepRand v
                      simp only [hfv, ht1, ht1₀, ↓reduceIte, simulateQ_pure, pure_bind]
                      exact (ih f' (by omega) (hSubRand v) (hNext₀ _ hMem₀) (hCanNext₀ _ hMem₀)
                        (fun out c_end ho => hHaltAt out c_end (supportAnsAt_ramRunWithin_next hMem₀ ho))).2.2
                | query ptr len out outLen =>
                    have hPreTQ₀ : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by
                      simpa [ramInstrPreCost] using hPreT₀'
                    have hPreTQ : c.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T := by omega
                    have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
                      by_contra hnf; apply hNotFault₀
                      simp [ramStepWithin, ramInstrPreCost, hIns', hPreTQ₀, ramStep, hnf, supportAnsAt]
                    cases hDec : BitCodec.decode (α := W.Domain)
                        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
                    | none =>
                        exfalso; apply hNotFault₀
                        simp [ramStepWithin, ramInstrPreCost, hIns', hPreTQ₀, ramStep, hfA, hDec, supportAnsAt]
                    | some qPair =>
                        rcases qPair with ⟨q0, rest⟩
                        obtain ⟨ans0, hSh0⟩ := hNE q0
                        have hAnsOK : ∀ ans : W.Range q0, ShortAnsAt W ansW q0 ans →
                            let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
                            let ws := packBits w bits
                            let c₀' : RAMCfg r :=
                              { c₀ with
                                pc := c₀.pc + 1,
                                data := (⟨c₀.data.regs, writeWords c₀.data.mem (c₀.data.regs out) ws⟩ : RAMData r).set outLen bits.length,
                                time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length,
                                queries := c₀.queries + 1,
                                touched := c₀.touched ∪
                                  Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                                  Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length) }
                            Fits w bits.length ∧ Fits w (c₀.data.regs out + ws.length) ∧
                            c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ ∧
                            RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
                              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                          intro ans hSh
                          let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
                          let ws := packBits w bits
                          have hfB : Fits w bits.length ∧ Fits w (c₀.data.regs out + ws.length) := by
                            by_contra hnf; apply hNotFault₀
                            simp only [ramStepWithin, ramInstrPreCost, hIns', hPreTQ₀, ↓reduceIte, ramStep, hfA, hDec, bind_assoc]
                            rw [mem_supportAnsAt_query_inr_bind]
                            exact ⟨ans, hSh, by simp [bits, ws, hnf, mem_supportAnsAt_pure]⟩
                          have htB : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ := by
                            by_contra hOver; apply hNotFault₀
                            simp only [ramStepWithin, ramInstrPreCost, hIns', hPreTQ₀, ↓reduceIte, ramStep, hfA, hDec, bind_assoc]
                            rw [mem_supportAnsAt_query_inr_bind]
                            exact ⟨ans, hSh, by simp [bits, ws, hfB, hOver, mem_supportAnsAt_pure]⟩
                          refine ⟨hfB.1, hfB.2, htB, ?_⟩
                          simp only [ramStepWithin, ramInstrPreCost, hIns', hPreTQ₀, ↓reduceIte, ramStep, hfA, hDec, bind_assoc]
                          rw [mem_supportAnsAt_query_inr_bind]
                          exact ⟨ans, hSh, by simp [bits, ws, hfB, htB, mem_supportAnsAt_pure, RAMData.set]⟩
                        have hInLtB : ∀ x ∈ Finset.Ico (c₀.data.regs ptr)
                            (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < B := by
                          intro x hx
                          have hNext0 := hNext₀ _ (hAnsOK ans0 hSh0).2.2.2
                          exact ramRunHaltsAt_memOK hNext0 x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
                        have hUnpQ : unpackWords w c.data.mem (c₀.data.regs ptr) (c₀.data.regs len) =
                            unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) :=
                          unpackWords_congr_lt hInLtB hMemLo
                        have hSubQ : ∀ ans : W.Range q0, ShortAnsAt W ansW q0 ans →
                            let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
                            let ws := packBits w bits
                            let c' : RAMCfg (r + 8) :=
                              { c with
                                pc := c.pc + 1,
                                data := ⟨Function.update c.data.regs (emb8 outLen) bits.length,
                                  writeWords c.data.mem (c₀.data.regs out) ws⟩,
                                time := c.time + 1 + wordsFor w (c₀.data.regs len) + ws.length,
                                queries := c.queries + 1,
                                touched := c.touched ∪
                                  Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                                  Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length) }
                            let c₀' : RAMCfg r :=
                              { c₀ with
                                pc := c₀.pc + 1,
                                data := (⟨c₀.data.regs, writeWords c₀.data.mem (c₀.data.regs out) ws⟩ : RAMData r).set outLen bits.length,
                                time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length,
                                queries := c₀.queries + 1,
                                touched := c₀.touched ∪
                                  Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                                  Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length) }
                            CfgLiftLtRel B off Δt hiRegs hiMem hiTch c' c₀' := by
                          intro ans hSh
                          have hNextA := hNext₀ _ (hAnsOK ans hSh).2.2.2
                          have hOutLtB : ∀ x ∈ Finset.Ico (c₀.data.regs out)
                              (c₀.data.regs out + (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length), x < B :=
                            fun x hx => ramRunHaltsAt_memOK hNextA x (Finset.mem_union_right _ hx)
                          obtain ⟨hWLo, hWHi⟩ := writeWords_congr_lt hOutLtB hMemLo
                          refine ⟨by dsimp; omega,
                            fun l => by
                              by_cases hl : l = outLen
                              · subst hl; simp [RAMData.set]
                              · simp [RAMData.set, hl, RamGadgets.emb8_injective.ne hl, hRegsLo],
                            fun k hk => by
                              dsimp only
                              rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega)]
                              exact hRegsHi k hk,
                            hWLo, fun x hx => (hWHi x hx).trans (hMemHi x hx),
                            by dsimp; omega, by dsimp; omega, ?_⟩
                          dsimp only; rw [htchEq]
                          exact by
                            rw [Finset.union_right_comm c₀.touched hiTch,
                              Finset.union_right_comm _ hiTch]
                        refine ⟨⟨by omega, hqEq ▸ hq₀, hCardC, hMemC, hQPreC, fun st hst => ?_⟩,
                          ⟨?_, fun st hst => ?_⟩, ?_⟩
                        · simp only [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8,
                            hRegsLo ptr, hRegsLo len, hRegsLo out, hPreTQ, ↓reduceIte, ramStep,
                            hfA, hUnpQ, hDec, bind_assoc,
                            mem_supportAnsAt_query_inr_bind] at hst
                          obtain ⟨ans, hSh, hst⟩ := hst
                          obtain ⟨hf1, hf2, htB, hMem₀⟩ := hAnsOK ans hSh
                          have htB' : c.time + 1 + wordsFor w (c₀.data.regs len) +
                              (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ T := by omega
                          simp only [hf1, hf2, and_self, htB', ↓reduceIte, pure_bind, mem_supportAnsAt_pure] at hst
                          subst hst
                          exact (ih f' (by omega) (hSubQ ans hSh) (hNext₀ _ hMem₀) (hCanNext₀ _ hMem₀)
                            (fun out c_end ho => hHaltAt out c_end (supportAnsAt_ramRunWithin_next hMem₀ ho))).1
                        · rw [hpc']; dsimp only [shiftLiftInstr8]
                          intro _
                          rw [hRegsLo ptr, hRegsLo len, hUnpQ]
                          rw [hIns'] at hCan₀
                          exact hCan₀ (by omega)
                        · simp only [ramStepWithin, ramInstrPreCost, hpc', shiftLiftInstr8,
                            hRegsLo ptr, hRegsLo len, hRegsLo out, hPreTQ, ↓reduceIte, ramStep,
                            hfA, hUnpQ, hDec, bind_assoc,
                            mem_supportAnsAt_query_inr_bind] at hst
                          obtain ⟨ans, hSh, hst⟩ := hst
                          obtain ⟨hf1, hf2, htB, hMem₀⟩ := hAnsOK ans hSh
                          have htB' : c.time + 1 + wordsFor w (c₀.data.regs len) +
                              (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ T := by omega
                          simp only [hf1, hf2, and_self, htB', ↓reduceIte, pure_bind, mem_supportAnsAt_pure] at hst
                          subst hst
                          exact (ih f' (by omega) (hSubQ ans hSh) (hNext₀ _ hMem₀) (hCanNext₀ _ hMem₀)
                            (fun out c_end ho => hHaltAt out c_end (supportAnsAt_ramRunWithin_next hMem₀ ho))).2.1
                        · rw [_root_.MainSecurity.ramRunWithin.eq_def, _root_.MainSecurity.ramRunWithin.eq_def]
                          dsimp only
                          simp only [ramStepWithin, ramInstrPreCost, hpc', hIns', shiftLiftInstr8,
                            hRegsLo ptr, hRegsLo len, hRegsLo out, hPreTQ, hPreTQ₀, ↓reduceIte, ramStep,
                            hfA, hUnpQ, hDec, bind_assoc, simulateQ_bind]
                          have hQEq : simulateQ (restrictHonest (spec := W) P)
                              (query (spec := unifSpec + W) (.inr q0)) =
                              restrictHonest (spec := W) P (.inr q0) := by simp [OracleSpec.query]
                          rw [hQEq]
                          simp only [restrictHonest, bind_map_left, map_bind]
                          congr 1; funext ⟨ans, hPans⟩
                          have hSh := hP q0 ans hPans
                          obtain ⟨hf1, hf2, htB, hMem₀⟩ := hAnsOK ans hSh
                          have htB' : c.time + 1 + wordsFor w (c₀.data.regs len) +
                              (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ T := by omega
                          simp only [hf1, hf2, and_self, htB, htB', ↓reduceIte, simulateQ_pure, pure_bind]
                          have hIH := (ih f' (by omega) (hSubQ ans hSh) (hNext₀ _ hMem₀) (hCanNext₀ _ hMem₀)
                            (fun out c_end ho => hHaltAt out c_end (supportAnsAt_ramRunWithin_next hMem₀ ho))).2.2
                          simpa only [RAMData.set] using hIH
                | «macro» _ _ _ _ _ =>
                    exfalso; apply hNotFault₀
                    simp [ramStepWithin, hIns', ramStep, RAMMacros.none, supportAnsAt]
              exact hNonHalt _ hIns (fun _ _ h => by cases h)

/-- Direct `liftRegs8` (`shiftLift8 0`) transfer under `CfgLiftLtRel B` (for `initP` and `finishP`). -/
theorem ramRun_shiftLift8_lt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w B off Δt T₀ T Q S S_hi : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hw0 : 0 < w)
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt W ansW)
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    (hBS : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < B) → (t₀ ∪ hiTch).card ≤ S ∧ ∀ a ∈ t₀ ∪ hiTch, a < S_hi)
    {post₀ : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    {fuel fuel' : ℕ} (hle : fuel ≤ fuel')
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hRel : CfgLiftLtRel B off Δt hiRegs hiMem hiTch c c₀)
    (hH : ramRunHaltsAt W w p₀ T₀ Q S ansW (fun t => ∀ a ∈ t, a < B) post₀ fuel c₀)
    (hCan : ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel c₀) :
    ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < S_hi)
      (fun out snap => ∃ snap₀, post₀ out snap₀ ∧
        (∀ a ∈ snap₀.touched, a < B) ∧ snap = unproj8Lt B hiRegs hiMem hiTch snap₀)
      fuel' c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel' c ∧
    ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
      simulateQ (restrictHonest (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p T fuel' c)) =
    ((fun o => o.map fun (out, c₀') => (out, unproj8Lt B hiRegs hiMem hiTch ⟨c₀'.data, c₀'.touched⟩)) <$>
      simulateQ (restrictHonest (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)) := by
  refine ramRun_shiftLift8_lt_gen (epFuel := 0) (haltPc := fun _ => True) hw0
    (fun k ins hIns _ => by rw [hSlice k, hIns]; rfl) hT hNE hP hBS
    (fun _ => unproj8Lt B hiRegs hiMem hiTch) ?_ fuel fuel' (by omega) hRel hH hCan (fun _ _ _ => trivial)
  intro fuelH cH c₀H ptr len hFuelH hRelH hInsH _ hqH hfA htH₀ hm₀ hOutLtB hPost₀
  obtain ⟨hpcH, hRegsLo, hRegsHi, hMemLo, hMemHi, htimeH, hqEq, htchEq⟩ := hRelH
  have hpc' : p[cH.pc]? = some (.halt (emb8 ptr) (emb8 len)) := by
    rw [hpcH, hSlice c₀H.pc, hInsH]; rfl
  have hUnpEq := unpackWords_congr_lt hOutLtB hMemLo
  have htH : cH.time + 1 + wordsFor w (c₀H.data.regs len) ≤ T := by omega
  set cEnd := { cH with
      time := cH.time + 1 + wordsFor w (c₀H.data.regs len),
      touched := cH.touched ∪ Finset.Ico (c₀H.data.regs ptr) (c₀H.data.regs ptr + wordsFor w (c₀H.data.regs len)) }
  have hStepC : ramStepWithin (spec := W) w RAMMacros.none T p cH =
      pure (.halt (unpackWords w c₀H.data.mem (c₀H.data.regs ptr) (c₀H.data.regs len)) cEnd) := by
    simp [ramStepWithin, ramInstrPreCost, hpc', ramStep, hRegsLo ptr, hRegsLo len, hfA, htH,
      show cH.time + (1 + wordsFor w (c₀H.data.regs len)) ≤ T by omega, hUnpEq, cEnd]
  have hTchEnd : cEnd.touched =
      (c₀H.touched ∪ Finset.Ico (c₀H.data.regs ptr) (c₀H.data.regs ptr + wordsFor w (c₀H.data.regs len))) ∪ hiTch := by
    dsimp [cEnd]; rw [htchEq]; ext x; simp only [Finset.mem_union]; tauto
  have hOutTchLt : ∀ a ∈ c₀H.touched ∪ Finset.Ico (c₀H.data.regs ptr) (c₀H.data.regs ptr + wordsFor w (c₀H.data.regs len)),
      a < B := fun a ha => by
    rw [Finset.mem_union] at ha; rcases ha with ha | ha; exact hm₀ a ha; exact hOutLtB a ha
  have hSnapEq : (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (r + 8)) =
      unproj8Lt B hiRegs hiMem hiTch ⟨c₀H.data, c₀H.touched ∪ Finset.Ico (c₀H.data.regs ptr) (c₀H.data.regs ptr + wordsFor w (c₀H.data.regs len))⟩ := by
    unfold unproj8Lt
    refine congrArg₂ RAMSnapshot.mk ?_ hTchEnd
    cases hD : cH.data with | mk regs mem =>
      have hDR : regs = cH.data.regs := by rw [hD]
      have hDM : mem = cH.data.mem := by rw [hD]
      refine congrArg₂ RAMData.mk ?_ ?_
      · funext j; split_ifs with hj
        · have hje : j = emb8 ⟨j.val, hj⟩ := Fin.ext rfl
          exact (congrArg regs hje).trans (by rw [hDR]; exact hRegsLo ⟨j.val, hj⟩)
        · rw [hDR]; exact hRegsHi j (Nat.le_of_not_lt hj)
      · funext a; split_ifs with ha
        · rw [hDM]; exact hMemLo a ha
        · rw [hDM]; exact hMemHi a (Nat.le_of_not_lt ha)
  have hBS0 := hBS c₀H.touched hm₀
  have hBSEnd := hBS _ hOutTchLt
  obtain ⟨fR, rfl⟩ : ∃ fR, fuelH = fR + 1 := ⟨fuelH - 1, by omega⟩
  refine ⟨⟨by omega, hqEq ▸ hqH, htchEq ▸ hBS0.1, htchEq ▸ hBS0.2,
    by unfold _root_.MainSecurity.ramQueryPreOK; rw [hpc']; trivial, fun st hst => ?_⟩,
    ⟨by rw [hpc']; trivial, fun st hst => ?_⟩, cEnd, hSnapEq, ?_⟩
  · rw [hStepC, mem_supportAnsAt_pure] at hst; subst hst
    exact ⟨by dsimp [cEnd]; omega, hqEq ▸ hqH, hTchEnd ▸ hBSEnd.1, hTchEnd ▸ hBSEnd.2,
      ⟨_, hPost₀, hOutTchLt, hSnapEq⟩⟩
  · rw [hStepC, mem_supportAnsAt_pure] at hst; subst hst; trivial
  · rw [_root_.MainSecurity.ramRunWithin.eq_def]; dsimp only; rw [hStepC, pure_bind]

/-- Transfer across `pre ++ shiftLift8 off p₀.dropLast ++ corrEpilogueCode ...` (for `handleP`)! -/
theorem ramRun_dropLast_epilogue_lt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w B qStart off Δt T₀ T Q S : ℕ} {ptr len : Fin r}
    {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hw0 : 0 < w) (hFit1 : Fits w 1) (hFitCorrEnd : Fits w (B + qStart)) (hS : B + qStart ≤ S)
    (hLast : 0 < p₀.length ∧ p₀[p₀.length - 1]? = some (.halt ptr len))
    (hSliceBody : ∀ k < p₀.length - 1, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hSliceEp : ∀ j < 12, p[(p₀.length - 1 + off) + j]? =
      (corrEpilogueCode qStart B (p₀.length - 1 + off) ptr len)[j]?)
    (hT : T₀ + Δt + 11 ≤ T) {ansW : W.Domain → ℕ}
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt W ansW)
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {hiRegs : Fin (r + 8) → ℕ} {hiMem : ℕ → ℕ} {hiTch : Finset ℕ}
    (hHiTch : ∀ a ∈ hiTch, B ≤ a ∧ a < B + qStart)
    {post₀ : List Bool → RAMSnapshot r → Prop}
    (hNonEmpty : hiRegs s7 < qStart → ∀ out snap₀, post₀ out snap₀ → 0 < out.length)
    {qBufOK : ℕ → List Bool → Prop}
    {fuel fuel' : ℕ} (hle : fuel + 11 ≤ fuel')
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r}
    (hRel : CfgLiftLtRel B off Δt hiRegs hiMem hiTch c c₀)
    (hH : ramRunHaltsAt W w p₀ T₀ Q S ansW (fun t => ∀ a ∈ t, a < B) post₀ fuel c₀)
    (hCan : ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel c₀)
    (hHaltLast : ∀ out c_end, some (out, c_end) ∈ supportAnsAt (spec := W) ansW
      (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀) → c_end.pc = p₀.length - 1) :
    ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < B + qStart)
      (fun out snap => ∃ snap₀, post₀ out snap₀ ∧
        (∀ a ∈ snap₀.touched, a < B) ∧
        snap = corrEpilogueSnap B qStart (hiRegs s7) hiRegs hiMem hiTch out snap₀)
      fuel' c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel' c ∧
    ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
      simulateQ (restrictHonest (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p T fuel' c)) =
    ((fun o => o.map fun (out, c₀') => (out, corrEpilogueSnap B qStart (hiRegs s7) hiRegs hiMem hiTch out ⟨c₀'.data, c₀'.touched⟩)) <$>
      simulateQ (restrictHonest (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)) := by
  have hBS : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < B) →
      (t₀ ∪ hiTch).card ≤ S ∧ ∀ a ∈ t₀ ∪ hiTch, a < B + qStart := by
    intro t₀ ht₀
    have hAll : ∀ a ∈ t₀ ∪ hiTch, a < B + qStart := fun a ha => by
      rw [Finset.mem_union] at ha; rcases ha with ha | ha
      · have := ht₀ a ha; omega
      · exact (hHiTch a ha).2
    exact ⟨le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hAll x hx))
      (by rw [Finset.card_range]; exact hS), hAll⟩
  have hSliceNonHalt : ∀ k ins, p₀[k]? = some ins → (∀ p' l', ins ≠ .halt p' l') →
      p[k + off]? = some (shiftLiftInstr8 off ins) := by
    intro k ins hIns hNH
    have hkLt : k < p₀.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hIns; cases hIns
    have hkNe : k ≠ p₀.length - 1 := by
      intro heq; subst heq; rw [hLast.2] at hIns; cases hIns; exact hNH ptr len rfl
    rw [hSliceBody k (by omega), hIns]; rfl
  refine ramRun_shiftLift8_lt_gen (epFuel := 11) (haltPc := fun pc => pc = p₀.length - 1) hw0
    hSliceNonHalt (by omega) hNE hP hBS
    (corrEpilogueSnap B qStart (hiRegs s7) hiRegs hiMem hiTch) ?_ fuel fuel' hle hRel hH hCan hHaltLast
  intro fuelH cH c₀H ptr' len' hFuelH hRelH hInsH hPcEq hqH hfA htH₀ hm₀ hOutLtB hPost₀
  obtain ⟨hpcH, hRegsLo, hRegsHi, hMemLo, hMemHi, htimeH, hqEq, htchEq⟩ := hRelH
  have hEqPL : ptr = ptr' ∧ len = len' := by
    rw [hPcEq, hLast.2] at hInsH; cases hInsH; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hEqPL
  have hNE_len : hiRegs s7 < qStart → 0 < c₀H.data.regs len := by
    intro hlt
    have hPos := hNonEmpty hlt _ _ hPost₀
    rwa [unpackWords_length hw0] at hPos
  have hOutTchLt : ∀ a ∈ c₀H.touched ∪ Finset.Ico (c₀H.data.regs ptr) (c₀H.data.regs ptr + wordsFor w (c₀H.data.regs len)),
      a < B := fun a ha => by
    rw [Finset.mem_union] at ha; rcases ha with ha | ha; exact hm₀ a ha; exact hOutLtB a ha
  exact corrEpilogueCode_exec (W := W) (ansW := ansW) (qBufOK := qBufOK) p hSliceEp hw0
    hFit1 hFitCorrEnd hS hHiTch cH c₀H (by rw [hpcH, hPcEq]) hRegsLo hRegsHi hMemLo hMemHi
    htchEq hm₀ (hqEq ▸ hqH) hfA hOutLtB hNE_len (by omega) hFuelH
    ⟨_, hPost₀, hOutTchLt, rfl⟩

/-- `evalRAMPhase` transfer from `ramRunWithin` equality + `ramRunHaltsAt` (works for BOTH
`liftRegs8` and `pre ++ shiftLift8 off p₀.dropLast ++ corrEpilogueCode`!). -/
theorem evalRAMPhase_of_ramRunWithin_lt_restrictHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w B T₀ T Q S steps : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    {ansW : W.Domain → ℕ} {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post₀ : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    {c₀ c : RAMCfg (r + 8)} {c₁ : RAMCfg r}
    (hLoad : _root_.MainSecurity.ramLoad w snap bs = some c₀)
    (hLoad₁ : _root_.MainSecurity.ramLoad w (proj8Lt B snap) bs = some c₁)
    (hStepsLe : steps ≤ T)
    (hProl : PureExec w T S memOK p steps c₀ c)
    (hHalt : ramRunHaltsAt W w p₀ T₀ Q S ansW (fun t => ∀ a ∈ t, a < B) post₀ T₀ c₁)
    (snapFn : List Bool → RAMSnapshot r → RAMSnapshot (r + 8))
    (hRunEq :
      ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
        simulateQ (restrictHonest (spec := W) P)
          (ramRunWithin (spec := W) w RAMMacros.none p T (T - steps) c)) =
      ((fun o => o.map fun (out, c₀') => (out, snapFn out ⟨c₀'.data, c₀'.touched⟩)) <$>
        simulateQ (restrictHonest (spec := W) P)
          (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₁))) :
    simulateQ (restrictHonest (spec := W) P)
        (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      (fun (out, s₀) => (out, snapFn out s₀)) <$>
        simulateQ (restrictHonest (spec := W) P)
          (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8Lt B snap) bs) := by
  have hFuelEq : steps + (T - steps) = T := Nat.add_sub_cancel' hStepsLe
  have hLHS : simulateQ (restrictHonest (spec := W) P)
        (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      (fun o => match o with | some p' => p' | none => ([], RAMSnapshot.empty (r + 8))) <$>
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
          simulateQ (restrictHonest (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p T (T - steps) c)) := by
    unfold _root_.MainSecurity.evalRAMPhase _root_.MainSecurity.ramRunPhase
    rw [hLoad]; dsimp only
    have hR := hProl.ramRunWithin (W := W) (fuel := T - steps)
    rw [hFuelEq] at hR; rw [hR]
    simp only [simulateQ_bind, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun o => ?_
    cases o <;> simp
  have hRHS : (fun (out, s₀) => (out, snapFn out s₀)) <$>
        simulateQ (restrictHonest (spec := W) P)
          (_root_.MainSecurity.evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8Lt B snap) bs) =
      (fun o => match o with
        | some p' => p'
        | none => ([], snapFn [] (RAMSnapshot.empty r))) <$>
        ((fun o => o.map fun (out, c') => (out, snapFn out ⟨c'.data, c'.touched⟩)) <$>
          simulateQ (restrictHonest (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₁)) := by
    unfold _root_.MainSecurity.evalRAMPhase _root_.MainSecurity.ramRunPhase
    rw [hLoad₁]; dsimp only
    simp only [simulateQ_bind, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun o => ?_
    cases o <;> simp
  have hNoNone : ∀ (o : Option (List Bool × RAMCfg r)),
      o ∈ support (simulateQ (restrictHonest (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ T₀ c₁)) →
      o ≠ none := by
    intro o ho
    have hAux : ∀ (fuel : ℕ) {c' : RAMCfg r},
        ramRunHaltsAt W w p₀ T₀ Q S ansW (fun t => ∀ a ∈ t, a < B) post₀ fuel c' →
        none ∉ support (simulateQ (restrictHonest (spec := W) P)
          (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c')) := by
      intro fuel
      induction fuel with
      | zero => intro _ h; exact False.elim h
      | succ fuel ih =>
          intro c' hH
          have hNext := hH.2.2.2.2.2
          have hNF : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c') := fun hf => hNext .fault hf
          rw [_root_.MainSecurity.ramRunWithin.eq_def, simulateQ_bind, mem_support_bind_iff]
          rintro ⟨st, hst, hnone⟩
          have hInSupp : st ∈ supportAnsAt (spec := W) ansW
              (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c') := by
            have hSub : ∀ {α : Type} (oa : OracleComp (unifSpec + W) α) (x : α),
                x ∈ support (simulateQ (restrictHonest (spec := W) P) oa) →
                x ∈ supportAnsAt (spec := W) ansW oa := by
              intro α oa
              induction oa using OracleComp.inductionOn with
              | pure a => intro x hx; simpa [supportAnsAt] using hx
              | query_bind q mx ihq =>
                  intro x hx
                  rcases q with u | q'
                  · simp only [simulateQ_query_bind, restrictHonest, mem_support_bind_iff] at hx
                    obtain ⟨a, _, hx⟩ := hx
                    change x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inl u) >>= mx)
                    rw [mem_supportAnsAt_query_inl_bind]
                    exact ⟨a, ihq a x hx⟩
                  · simp only [simulateQ_query_bind, restrictHonest, mem_support_bind_iff] at hx
                    obtain ⟨a, haMem, hx⟩ := hx
                    simp at haMem
                    change x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inr q') >>= mx)
                    rw [mem_supportAnsAt_query_inr_bind]
                    exact ⟨a, hP q' a haMem, ihq a x hx⟩
            exact hSub _ st hst
          cases st with
          | fault => exact hNF hInSupp
          | halt _ _ => simp at hnone
          | next c'' => exact ih (hNext (.next c'') hInSupp) hnone
    intro hEq; subst hEq; exact hAux T₀ hHalt ho
  rw [hLHS, hRHS, hRunEq, Functor.map_map, Functor.map_map]
  simp only [map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun o ho => ?_
  cases o with
  | none => exact absurd rfl (hNoNone none ho)
  | some p' => rfl

end FsGuardExec

end Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec
