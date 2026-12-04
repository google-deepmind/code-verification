/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import

/-!
# Counted loops with per-iteration time (op-call templates, H12)

**Not trusted.**

`loop_specV` is `Control.loop_spec` with a body time `tB k` that depends on the iteration (`k` =
iterations left after it), total `loopT tB K = Σ_{k<K} (tB k + 2) + 1`. `det_loopV` is the
deterministic form (as `Det.det_loop`). List (de)serializers need it: element `k` costs time
linear in its own size, and the sum is linear in the whole list.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroWord.LoopV

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMCond)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter loopModel loopModel_succ)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of loopG loopModel_det)

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- Total time of a loop whose iteration with `k` iterations left after it costs `tB k`. -/
@[expose] def loopT (tB : Nat → Nat) (K : Nat) : Nat := ((List.range K).map fun k => tB k + 2).sum + 1

theorem loopT_zero (tB : Nat → Nat) : loopT tB 0 = 1 := by simp [loopT]

theorem loopT_succ (tB : Nat → Nat) (K : Nat) : loopT tB (K + 1) = loopT tB K + tB K + 2 := by
  simp [loopT, List.range_succ]; omega

/-- **Counted loop, per-iteration time** (layout as `Control.loop_spec`). -/
theorem loop_specV {o lb : Nat} (tB : Nat → Nat) (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    {fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, BlockSpec w M p (o + 1) lb (Inv (k + 1)) (fun _ c' => Inv k c') (tB k) fB)
    (K : Nat) :
    BlockSpec w M p o (lb + 2) (Inv K) (fun _ c' => Inv 0 c') (loopT tB K)
      (loopModel o (o + lb + 2) fB K) := by
  induction K with
  | zero =>
    have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv 0 c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    have h1 := CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ h0
      (fun c c' ⟨hc, h0⟩ h => by
        rw [h, hcnd0 c hc h0]; simp only [ite_true, goto_pc, InR]; omega)
    refine (h1.mono (fun _ h => h) ?_ (by simp [loopT_zero])).congr_f ?_
    · rintro c c' ⟨hc, h0⟩ rfl
      rw [hcnd0 c hc h0]
      exact ⟨by simp; omega, hInv 0 c _ h0⟩
    · rintro c ⟨hc, h0⟩
      simp [hcnd0 c hc h0]
  | succ K ih =>
    have hBJ := jumpAfter (hB K) hj (by simp only [InR]; omega)
    have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩ hBJ ih
      (fun c c' _ h => by
        obtain ⟨h1, c'', h2, rfl⟩ := h
        exact ⟨h1, hInv K c'' o h2⟩)
    have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv (K + 1) c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC ?_).congr_f ?_).mono (fun _ h => h) ?_ ?_
    · rintro c c' ⟨hc, hK⟩ rfl
      rw [hcndS K c hc hK]
      exact ⟨by simp, hInv _ c _ hK⟩
    · rintro c ⟨hc, hK⟩
      simp only [hcndS K c hc hK, Bool.false_eq_true, ite_false, obind_pure_some, loopModel_succ]
      rw [Computational.Proofs.WordRAM.RamLib.Run.obind_assoc]
      refine Computational.Proofs.WordRAM.RamLib.Run.obind_congr _ (fun c' _ => ?_)
      simp
    · rintro c c'' _ ⟨_, -, _, -, h⟩
      exact h
    · rw [loopT_succ]; omega

/-- **Deterministic counted loop, per-iteration time.** -/
theorem det_loopV {o lb : Nat} (tB : Nat → Nat) (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    {gB : RAMCfg r → RAMCfg r}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB (fun _ c' => Inv k c') (tB k))
    (K : Nat) :
    DetB (spec := spec) w M p o (lb + 2) (Inv K) (loopG o (o + lb + 2) gB K)
      (fun _ c' => Inv 0 c') (loopT tB K) := by
  have h := loop_specV (spec := spec) (w := w) (M := M) (p := p) tB cnd Inv hbr hj hInv hcnd0
    hcndS (fun k => (hB k).mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl) K
  exact det_of (h.congr_f (fun c _ => loopModel_det o _ gB K c))

/-- **Deterministic counted loop, iteration-dependent body.** Each iteration has its own
deterministic body; the iteration count `k + 1` is read off the configuration by `κ`. -/
theorem det_loopK {o lb : Nat} (tB : Nat → Nat) (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    (κ : RAMCfg r → Nat)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hκ : ∀ k c, Inv (k + 1) c → κ c = k + 1)
    (hB : ∀ k, ∃ g, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) g
      (fun _ c' => Inv k c') (tB k))
    (K : Nat) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2) (Inv K) g (fun _ c' => Inv 0 c') (loopT tB K) := by
  classical
  choose G hG using hB
  refine ⟨_, det_loopV (spec := spec) (gB := fun c => G (κ c - 1) c) tB cnd Inv hbr hj hInv
    hcnd0 hcndS (fun k => (hG k).congr_g (fun c _ hc => ?_)) K⟩
  rw [hκ k c hc]; rfl

end Computational.Proofs.WordRAM.Compile.MacroWord.LoopV
