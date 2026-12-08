/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.AdversaryClass

/-!
# Lemmas for Abstract Adversary Classes and Native Word-RAM Realizations (`AdversaryClassLemmas`)

**Checked by Lean.** Companion proof lemmas moved out of
`Computational/Specifications/Complexity/AdversaryClass.lean` so the trusted specification module
contains definitions only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SpecLemmas.Complexity.AdversaryClassLemmas

open MainSecurity (BitCodec GameAdvRAMWithin GameAdvRAMWithinAns GameAdvRAMWithinAt
  GameAdvRAMWithinBudget)
open MainSecurity.Complexity (AddressBankCap AdmissibleBudget AdversaryModel MachineReq
  OracleAugmented OracleAugmentedRel OracleGame WordRAMGameRealizes WordRAMGameRealizesBudget)

universe u v

/-- Admissibility in `AdversaryModel.ofPred` reduces definitionally to the predicate `P`. -/
@[simp] theorem ofPred_admissible (G : OracleGame.{u})
    (P : G.Adv → Prop) (A : G.Adv) :
    AdversaryModel.ofPred.Admissible G P A ↔ P A :=
  Iff.rfl

/-- Admissibility in `M.restrict` conjoins `M.Admissible` with the extra predicate. -/
@[simp] theorem restrict_admissible (M : AdversaryModel.{u, v})
    (G : OracleGame.{u}) (b : M.Budget G) (extra : G.Adv → Prop) (A : G.Adv) :
    M.restrict.Admissible G (b, extra) A ↔ M.Admissible G b A ∧ extra A :=
  Iff.rfl

/-- Unfolds `WordRAMGameRealizes` to `GameAdvRAMWithinAt` with a uniform answer-bit cap. -/
theorem wordRAMGameRealizes_eq_at {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (cap : AddressBankCap) (w n nAns T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizes G ⟨cap, w, n, nAns, T, Q, D⟩ oa =
      GameAdvRAMWithinAt G (cap.toNat w) w n (fun _ => nAns) T Q D oa :=
  rfl

/-- Unfolds `WordRAMGameRealizesBudget` to `GameAdvRAMWithinAt` with per-query answer caps. -/
theorem wordRAMGameRealizesBudget_eq_at {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (cap : AddressBankCap) (w n : ℕ) (ansBudget : G.Domain → ℕ) (T Q D : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizesBudget G cap w n ansBudget T Q D oa =
      GameAdvRAMWithinAt G (cap.toNat w) w n ansBudget T Q D oa :=
  rfl

/-- Specializes `WordRAMGameRealizesBudget` on the `.single` bank to `GameAdvRAMWithinBudget`. -/
theorem wordRAMGameRealizesBudget_single_eq {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n : ℕ) (ansBudget : G.Domain → ℕ) (T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizesBudget G .single w n ansBudget T Q D oa =
      GameAdvRAMWithinBudget G w n ansBudget T Q D oa :=
  rfl

/-- Specializes `WordRAMGameRealizes` on the `.single` bank to `GameAdvRAMWithinAns`. -/
theorem wordRAMGameRealizes_single_eq_ans {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n nAns T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizes G ⟨.single, w, n, nAns, T, Q, D⟩ oa =
      GameAdvRAMWithinAns G w n nAns T Q D oa :=
  rfl

/-- Specializes `WordRAMGameRealizes` on `.single` with `nAns = n` to `GameAdvRAMWithin`. -/
theorem wordRAMGameRealizes_single_uniform_eq {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizes G ⟨.single, w, n, n, T, Q, D⟩ oa =
      GameAdvRAMWithin G w n T Q D oa :=
  rfl

/-- Unfolds `WordRAMGameRealizes` on the `.double` bank (`2 * 2 ^ (w - 4)`). -/
theorem wordRAMGameRealizes_double_eq {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n nAns T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizes G ⟨.double, w, n, nAns, T, Q, D⟩ oa =
      GameAdvRAMWithinAt G (2 * 2 ^ (w - 4)) w n (fun _ => nAns) T Q D oa :=
  rfl

/-- Unfolds `WordRAMGameRealizes` on the `.quad` bank (`4 * 2 ^ (w - 4)`). -/
theorem wordRAMGameRealizes_quad_eq {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n nAns T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizes G ⟨.quad, w, n, nAns, T, Q, D⟩ oa =
      GameAdvRAMWithinAt G (4 * 2 ^ (w - 4)) w n (fun _ => nAns) T Q D oa :=
  rfl

/-- Unfolds `b.Realizes` to `GameAdvRAMWithinAt` at `b`'s machine parameters. -/
theorem admissibleBudget_realizes_eq_at {req : MachineReq} {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (b : AdmissibleBudget req) (nAns queries : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    b.Realizes G nAns queries oa =
      GameAdvRAMWithinAt G (req.bankCap.toNat b.w) b.w b.n (fun _ => nAns) b.steps queries b.advice oa :=
  rfl

/-- Unfolds `b.RealizesBudget` to `GameAdvRAMWithinAt` with per-query `ansBudget`. -/
theorem admissibleBudget_realizesBudget_eq_at {req : MachineReq} {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (b : AdmissibleBudget req) (ansBudget : G.Domain → ℕ) (queries : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) :
    b.RealizesBudget G ansBudget queries oa =
      GameAdvRAMWithinAt G (req.bankCap.toNat b.w) b.w b.n ansBudget b.steps queries b.advice oa :=
  rfl

/-- Every `aug.progAdmissible` pre-simulation program simulates to an `aug.Admissible` adversary. -/
theorem admissible_sim {ProgAdv : Type u} {TargetAdv : Type v}
    (aug : OracleAugmented ProgAdv TargetAdv) {g : ProgAdv} (hg : aug.progAdmissible g) :
    aug.Admissible (aug.sim g) :=
  ⟨g, hg, rfl⟩

/-- `OracleAugmented.Admissible` is the equality-relation special case of `OracleAugmentedRel`. -/
theorem admissible_eq_rel {ProgAdv : Type u} {TargetAdv : Type v}
    (aug : OracleAugmented ProgAdv TargetAdv) (B : TargetAdv) :
    aug.Admissible B = OracleAugmentedRel aug.progAdmissible (fun g B' => B' = aug.sim g) B :=
  rfl

end Computational.Proofs.SpecLemmas.Complexity.AdversaryClassLemmas
