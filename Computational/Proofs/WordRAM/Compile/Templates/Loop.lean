/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Common  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Control  -- proof-setup: allow-public-import

/-! # Templates.Loop: deterministic counted loops -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Loop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond)
open RamLib.Run (obind obind_pure_some)
open RamLib.Spec (CodeSpec BlockSpec BlockAt)
open RamLib.Instr (goto goto_pc goto_time goto_data goto_queries condHolds)
open RamLib.Control (loopModel loopModel_zero loopModel_succ loop_spec)
open Prims (exec execs SafeAll straight_spec execs_queries)
open Compose (seq_det straight_det)
open Interface (numRegs)
open Templates.Common (TchB OptTB IsTchB execs_tchB)

variable {r : Nat}
local notation "Cfg" => RAMCfg r
local notation "Instr" => RAMInstr r

@[expose] def loopCode (rD rZ : Fin r) (o : Nat) (B : List Instr) : List Instr :=
  [.branch (.eq rD rZ) (o + B.length + 2)] ++ B ++ [.jump o]

theorem loopCode_length (rD rZ : Fin r) (o : Nat) (B : List Instr) :
    (loopCode rD rZ o B).length = B.length + 2 := by simp [loopCode]

@[expose] def loopFn (o e : Nat) (B : List Instr) : Nat → Cfg → Cfg
  | 0, c => goto c e
  | k + 1, c => loopFn o e B k (goto (execs B (goto c (o + 1))) o)

theorem loopFn_queries (o e : Nat) (B : List Instr) : ∀ k (c : Cfg), (loopFn o e B k c).queries = c.queries
  | 0, _ => rfl
  | k + 1, c => by rw [loopFn, loopFn_queries o e B k]; simp [goto_queries, execs_queries]

private theorem loopFn_inv_tchB (o e : Nat) (B : List Instr) (Inv : Nat → RAMData r → Prop) (ceil : Nat)
    (hstep : ∀ k (c : Cfg), Inv (k + 1) c.data → Inv k (execs B c).data ∧ IsTchB ceil B c) :
    ∀ (k : Nat) (c : Cfg), Inv k c.data → Inv 0 (loopFn o e B k c).data ∧ TchB ceil c (loopFn o e B k c)
  | 0, c, hI => ⟨by simpa [loopFn] using hI, OptTB.of_eq (tr := true) rfl⟩
  | k + 1, c, hI => by
    simp only [loopFn]
    obtain ⟨hI', hT⟩ := hstep k (goto c (o + 1)) (by simpa using hI)
    obtain ⟨hI0, hRest⟩ := loopFn_inv_tchB o e B Inv ceil hstep k (goto (execs B (goto c (o + 1))) o) (by simpa using hI')
    exact ⟨hI0, OptTB.trans (tr := true) (c₁ := goto (execs B (goto c (o + 1))) o) (execs_tchB hT) hRest⟩

section LoopSec

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
theorem loopModel_det (o e : Nat) (B : List Instr) :
    ∀ k (c : Cfg), loopModel (spec := spec) o e (fun c => pure (some (execs B c))) k c = pure (some (loopFn o e B k c))
  | 0, _ => rfl
  | k + 1, c => by rw [loopModel_succ, obind_pure_some, loopModel_det o e B k, loopFn]

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

theorem loop_det {o : Nat} (rD rZ : Fin r) (B : List Instr) (Kmax : Nat)
    (K : Cfg → Nat) (Pre : Cfg → Prop) (I : Cfg → Nat → RAMData r → Prop)
    (hp : BlockAt p o (loopCode rD rZ o B)) (hK : ∀ c, Pre c → K c ≤ Kmax) (hent : ∀ c, Pre c → I c (K c) c.data)
    (hcnt : ∀ c k d, I c k d → d.regs rD = k ∧ d.regs rZ = 0)
    (hstep : ∀ c₀ k c, I c₀ (k + 1) c.data → SafeAll w B c ∧ I c₀ k (execs B c).data) :
    BlockSpec (spec := spec) w M p o (B.length + 2) Pre
      (fun c c' => c' = loopFn o (o + B.length + 2) B (K c) c ∧ I c 0 c'.data)
      (Kmax * (B.length + 2) + 1) (fun c => pure (some (loopFn o (o + B.length + 2) B (K c) c))) := by
  have hbr : p[o]? = some (.branch (.eq rD rZ) (o + B.length + 2)) := by simpa using hp.left.left 0 (by simp)
  have hj : p[o + 1 + B.length]? = some (.jump o) := by
    have h := hp.right 0 (by simp); simp only [List.length_append, List.length_singleton, Nat.add_zero] at h
    simpa [show o + 1 + B.length = o + (1 + B.length) by omega] using h
  have hS := straight_spec (spec := spec) w M p B (o + 1) (by simpa using hp.left.right)
  refine ⟨fun c₀ hc₀ T hT => ?_, fun c₀ hc₀ c' hc' => ?_⟩ <;>
  · have hL := (loop_spec (spec := spec) (w := w) (M := M) (p := p) (o := o) (lb := B.length) (tB := B.length)
      (.eq rD rZ) (fun k c => I c₀ k c.data) (fB := fun c => pure (some (execs B c))) hbr hj (fun _ _ _ h => h)
      (fun c _ h => let ⟨h1, h2⟩ := hcnt c₀ 0 c.data h; by simp [condHolds, h1, h2])
      (fun k c _ h => let ⟨h1, h2⟩ := hcnt c₀ (k + 1) c.data h; by simp [condHolds, h1, h2])
      (fun k => hS.mono (fun c h => ⟨h.1, (hstep c₀ k c h.2).1⟩) (fun c _ h h' => ⟨h'.1, by rw [h'.2]; exact (hstep c₀ k c h.2).2⟩) le_rfl)
      (K c₀)).congr_f (fun c _ => loopModel_det (spec := spec) o (o + B.length + 2) B (K c₀) c)
    have hmul := Nat.mul_le_mul_right (B.length + 2) (hK c₀ hc₀.2)
    first | exact hL.run c₀ ⟨hc₀.1, hent c₀ hc₀.2⟩ T (by omega)
          | obtain ⟨⟨h1, h2⟩, h3⟩ := hL.post c₀ ⟨hc₀.1, hent c₀ hc₀.2⟩ c' hc'; exact ⟨⟨by rw [h1], by simpa using hc', h2⟩, by omega⟩

theorem slf_pipe {tr : Bool} {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o ls lb lf Kmax : Nat} (rD rZ : Fin numRegs)
    (setup body fin : List (RAMInstr numRegs)) (K : RAMCfg numRegs → Nat) (Pre : RAMCfg numRegs → Prop)
    (Inv : RAMCfg numRegs → Nat → RAMData numRegs → Prop) (ceil : RAMCfg numRegs → Nat)
    (hsl : setup.length = ls) (hbl : body.length = lb) (hfl : fin.length = lf)
    (hp : BlockAt p o (setup ++ loopCode rD rZ (o + ls) body ++ fin)) (hsS : ∀ c, Pre c → SafeAll w setup c)
    (hK : ∀ c, Pre c → K (execs setup c) ≤ Kmax) (hinit : ∀ c, Pre c → Inv (execs setup c) (K (execs setup c)) (execs setup c).data)
    (hreg : ∀ c₀ k d, Inv c₀ k d → d.regs rD = k ∧ d.regs rZ = 0)
    (hstep : ∀ c₀ k c, Inv c₀ (k + 1) c.data → SafeAll w body c ∧ Inv c₀ k (execs body c).data)
    (hsF : ∀ c, Pre c → Inv (execs setup c) 0 (loopFn (o + ls) (o + ls + lb + 2) body (K (execs setup c)) (execs setup c)).data →
      SafeAll w fin (loopFn (o + ls) (o + ls + lb + 2) body (K (execs setup c)) (execs setup c)))
    (hT : tr = true → ∀ c, Pre c → IsTchB (ceil c) setup c ∧
      (∀ k cL, Inv (execs setup c) (k + 1) cL.data → IsTchB (ceil c) body cL) ∧
      (Inv (execs setup c) 0 (loopFn (o + ls) (o + ls + lb + 2) body (K (execs setup c)) (execs setup c)).data →
        IsTchB (ceil c) fin (loopFn (o + ls) (o + ls + lb + 2) body (K (execs setup c)) (execs setup c)))) :
    let g c := execs fin (loopFn (o + ls) (o + ls + lb + 2) body (K (execs setup c)) (execs setup c))
    BlockSpec (spec := spec) w M p o (ls + (lb + 2) + lf) Pre
      (fun c c' => c' = g c ∧ c'.queries = c.queries ∧
        Inv (execs setup c) 0 (loopFn (o + ls) (o + ls + lb + 2) body (K (execs setup c)) (execs setup c)).data ∧
        OptTB tr (ceil c) c c')
      (ls + (Kmax * (lb + 2) + 1) + lf) (fun c => pure (some (g c))) := by
  have hS0 := hp.left.left; have hL0 := hp.left.right; have hF0 := hp.right; rw [hsl] at hL0; rw [List.length_append, hsl, loopCode_length, hbl] at hF0
  have hS := (straight_det (spec := spec) (w := w) (M := M) setup hS0).mono (Pre' := fun c => c.pc = o ∧ Pre c) (fun c h => ⟨h.1, hsS c h.2⟩) (fun _ _ _ h => h) le_rfl
  rw [hsl] at hS
  have hL := loop_det (spec := spec) (w := w) (M := M) (p := p) (o := o + ls) rD rZ body Kmax K
    (fun c => ∃ c₀, Pre c₀ ∧ c = execs setup c₀) Inv hL0 (fun _ ⟨c₀, hp₀, hc⟩ => hc ▸ hK c₀ hp₀)
    (fun _ ⟨c₀, hp₀, hc⟩ => hc ▸ hinit c₀ hp₀) hreg hstep
  rw [hbl] at hL; have hF := straight_det (spec := spec) (w := w) (M := M) fin hF0; rw [hfl] at hF
  exact (seq_det (seq_det hS hL fun c _ h _ => ⟨c, h, rfl⟩) hF fun c _ h ⟨_, hI⟩ => hsF c h hI).mono (fun _ h => h)
    (by rintro c _ ⟨-, hP⟩ ⟨hpc, rfl, ⟨-, hI⟩, -⟩
        refine ⟨hpc, rfl, by simp [execs_queries, loopFn_queries], hI, .of_true fun ht => ?_⟩
        obtain ⟨tS, tB, tF⟩ := hT ht c hP
        obtain ⟨hIL, hT2⟩ := loopFn_inv_tchB _ _ body (Inv (execs setup c)) (ceil c) (fun k cL hIk => ⟨(hstep _ k cL hIk).2, tB k cL hIk⟩) _ _ (hinit c hP)
        exact OptTB.trans (tr := true) (OptTB.trans (tr := true) (execs_tchB tS) hT2) (execs_tchB (tF hIL))) (by omega)

end LoopSec
end Computational.Proofs.WordRAM.Compile.Templates.Loop
