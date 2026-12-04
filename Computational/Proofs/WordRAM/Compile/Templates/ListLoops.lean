/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAM.Compile.Templates.Lists
public import Computational.Proofs.WordRAM.Compile.Templates.Loop  -- proof-setup: allow-public-import

/-!
# Templates.ListLoops: bounded list loops with an expression body

Untrusted. The loop templates `findB`, `anyB`, `mapB`, `foldrB` of the DSL → word-RAM compiler.

* `dw_det`: a deterministic **do-while** loop over a list of items: the body block (length `lb`,
  per-item time `tB y`) at `o`, then `branch cnd o` at `o + lb`. One iteration costs `tB y + 1`.
  The items are ghost data (the loop state at each iteration); the model `dwFn` and the time
  `dwTime` follow them.
* `blockSpec_pointwise`: a block spec may be proved separately for each entry configuration.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ListLoops

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond RAMBinOp Fits)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_data condHolds spec_branch)

/-! ## 1. Do-while loops over ghost items -/

section DoWhile

variable {r : Nat} {α : Type}

/-- Model of a do-while loop entered at the body `o` with current item `y` and remaining items
`ys`: the body `G y`, then (more items) back to `o`, or (last item) out to `e`. -/
@[expose] def dwFn (o e : Nat) (G : α → RAMCfg r → RAMCfg r) : α → List α → RAMCfg r → RAMCfg r
  | y, [], c => goto (G y c) e
  | y, z :: zs, c => dwFn o e G z zs (goto (G y c) o)

/-- Time of a do-while loop: per item, the body time plus the branch. -/
@[expose] def dwTime (tB : α → Nat) : α → List α → Nat
  | y, [] => tB y + 1
  | y, z :: zs => tB y + 1 + dwTime tB z zs

theorem dwTime_eq (tB : α → Nat) :
    ∀ (ys : List α) (y : α), dwTime tB y ys = ((y :: ys).map tB).sum + (ys.length + 1)
  | [], y => by simp [dwTime]
  | z :: zs, y => by
      rw [dwTime, dwTime_eq tB zs z]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- **Pointwise block specs.** A block spec can be proved for each entry configuration
separately (e.g. with an invariant that mentions the entry). -/
theorem blockSpec_pointwise {o len t : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (h : ∀ c₀, c₀.pc = o → Pre c₀ →
      BlockSpec (spec := spec) w M p o len (fun c => c = c₀) Post t f) :
    BlockSpec (spec := spec) w M p o len Pre Post t f where
  run c hc T hT := (h c hc.1 hc.2).run c ⟨hc.1, rfl⟩ T hT
  post c hc c' hc' := (h c hc.1 hc.2).post c ⟨hc.1, rfl⟩ c' hc'

/-- **Deterministic do-while loop.** `Inv y ys` holds at the body entry with current item `y`
and remaining items `ys`; the body establishes `J y ys`; the back-branch `cnd` is false after the
last item and true otherwise (then `Inv` of the next item holds). -/
theorem dw_det {o lb : Nat} (cnd : RAMCond r) (G : α → RAMCfg r → RAMCfg r) (tB : α → Nat)
    (Inv J : α → List α → RAMCfg r → Prop) (Fin : RAMCfg r → Prop)
    (hbr : p[o + lb]? = some (.branch cnd o)) (hlb : 0 < lb)
    (hB : ∀ y ys, BlockSpec (spec := spec) w M p o lb (Inv y ys)
      (fun c c' => c' = G y c ∧ J y ys c') (tB y) (fun c => pure (some (G y c))))
    (hJ0 : ∀ y c, J y [] c → condHolds c cnd = false ∧ Fin (goto c (o + (lb + 1))))
    (hJS : ∀ y z zs c, J y (z :: zs) c → condHolds c cnd = true ∧ Inv z zs (goto c o)) :
    ∀ ys y, BlockSpec (spec := spec) w M p o (lb + 1) (Inv y ys)
      (fun c c' => c' = dwFn o (o + (lb + 1)) G y ys c ∧ Fin c') (dwTime tB y ys)
      (fun c => pure (some (dwFn o (o + (lb + 1)) G y ys c))) := by
  have he : o + lb + 1 = o + (lb + 1) := by omega
  have hbrS := spec_branch (spec := spec) (w := w) (M := M) (o := o + lb) cnd o hbr (by omega)
  intro ys
  induction ys with
  | nil =>
    intro y
    have h2 : BlockSpec (spec := spec) w M p (o + lb) 1 (J y [])
        (fun c c' => c' = goto c (o + (lb + 1)) ∧ Fin c') 1
        (fun c => pure (some (goto c (o + (lb + 1))))) := by
      refine (hbrS.mono (Pre' := fun c => c.pc = o + lb ∧ J y [] c) (fun _ h => h.1) ?_
        le_rfl).congr_f ?_
      · rintro c c' ⟨-, hJ⟩ rfl
        obtain ⟨h0, hF⟩ := hJ0 y c hJ
        simp only [h0, Bool.false_eq_true, ite_false, goto_pc, he]
        exact ⟨trivial, trivial, hF⟩
      · rintro c ⟨-, hJ⟩
        simp only [(hJ0 y c hJ).1, Bool.false_eq_true, ite_false, he]
    refine ((Computational.Proofs.WordRAM.RamLib.Spec.BlockSpec.seq (hB y []) h2
      (fun c c' _ _ _ h => h.2)).congr_f ?_).mono (fun _ h => h) ?_ ?_
    · intro c _; simp only [obind_pure_some, dwFn]
    · rintro c c'' _ ⟨hpc, c', ⟨rfl, -⟩, rfl, hF⟩
      exact ⟨hpc, rfl, hF⟩
    · simp [dwTime]
  | cons z zs ih =>
    intro y
    have hBr : CodeSpec (spec := spec) w M p (o + lb) (o + lb + 1)
        (fun c => c.pc = o + lb ∧ J y (z :: zs) c)
        (fun c c' => c'.pc = o ∧ c' = goto c o ∧ Inv z zs c') 1
        (fun c => pure (some (goto c o))) := by
      refine (hbrS.mono (fun _ h => h.1) ?_ le_rfl).congr_f ?_
      · rintro c c' ⟨-, hJ⟩ rfl
        obtain ⟨h1, hI⟩ := hJS y z zs c hJ
        simp only [h1, ite_true, goto_pc]
        exact ⟨trivial, trivial, hI⟩
      · rintro c ⟨-, hJ⟩
        simp only [(hJS y z zs c hJ).1, ite_true]
    have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 1)) ⟨by omega, by omega⟩ hBr (ih z)
      (fun c c' _ h => ⟨h.1, h.2.2⟩)
    refine ((CodeSpec.seq' (lo := o) (hi := o + (lb + 1)) ⟨le_rfl, by omega⟩ (hB y (z :: zs)) hC
      (fun c c' _ h => ⟨h.1, h.2.2⟩)).congr_f ?_).mono (fun _ h => h) ?_ ?_
    · intro c _; simp only [obind_pure_some, dwFn]
    · rintro c c'' _ ⟨c', ⟨-, rfl, -⟩, c₁, ⟨-, rfl, -⟩, hpc, rfl, hF⟩
      exact ⟨hpc, rfl, hF⟩
    · simp only [dwTime]; omega

end DoWhile

end Computational.Proofs.WordRAM.Compile.Templates.ListLoops
