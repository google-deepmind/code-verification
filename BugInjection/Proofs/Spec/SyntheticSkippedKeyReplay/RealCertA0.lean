/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA1

/-!
# Kernel Certificates A0: Kyber-1024 Matrix Rows 2–3 and Full `sampleMatrixBounded` Certificate
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (forcePolyList forcePolyList_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberATLit compKyberPk)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (defaultKyberFuel sampleListBounded sampleMatRowsBounded sampleMatrixBounded sampleNttBounded)

theorem cert_kyber_mat_row2 :
    sampleMatRowsBounded defaultKyberFuel 4 lit_kyberRho false [2] =
      some [compKyberATLit.getD 2 (Array.mk [])] := by decide +kernel

theorem cert_kyber_mat_row3 :
    sampleMatRowsBounded defaultKyberFuel 4 lit_kyberRho false [3] =
      some [compKyberATLit.getD 3 (Array.mk [])] := by decide +kernel

private theorem sampleMatRowsBounded_append (maxExtra k : Nat) (rho32 : List (BitVec 8))
    (transpose : Bool) :
    ∀ (rs1 rs2 : List Nat) {rows1 rows2 : List (Array CryptoGames.MLKEM.Poly)},
      sampleMatRowsBounded maxExtra k rho32 transpose rs1 = some rows1 →
      sampleMatRowsBounded maxExtra k rho32 transpose rs2 = some rows2 →
      sampleMatRowsBounded maxExtra k rho32 transpose (rs1 ++ rs2) = some (rows1 ++ rows2)
  | [], _, _, _, h1, h2 => by
    injection h1 with hr1; subst hr1; simpa using h2
  | r :: rs1, rs2, _, rows2, h1, h2 => by
    simp only [List.cons_append]
    unfold sampleMatRowsBounded at h1 ⊢
    let f : Nat → Option CryptoGames.MLKEM.Poly := fun c =>
      let (i, j) := if transpose then (c, r) else (r, c)
      sampleNttBounded maxExtra (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])
    change (match sampleListBounded (List.range k) f,
        sampleMatRowsBounded maxExtra k rho32 transpose rs1 with
      | some ps, some rows => forcePolyList ps fun ps' => some (Array.mk ps' :: rows)
      | _, _ => none) = _ at h1
    change (match sampleListBounded (List.range k) f,
        sampleMatRowsBounded maxExtra k rho32 transpose (rs1 ++ rs2) with
      | some ps, some rows => forcePolyList ps fun ps' => some (Array.mk ps' :: rows)
      | _, _ => none) = _
    rcases hrow : sampleListBounded (List.range k) f with _ | ps <;> rw [hrow] at h1
    · cases h1
    · rcases htl : sampleMatRowsBounded maxExtra k rho32 transpose rs1 with _ | tl <;> rw [htl] at h1
      · cases h1
      · dsimp only at h1
        rw [forcePolyList_eq] at h1
        injection h1 with hr1; subst hr1
        rw [sampleMatRowsBounded_append maxExtra k rho32 transpose rs1 rs2 htl h2]
        dsimp only
        rw [forcePolyList_eq, List.cons_append]

theorem sampleMatrix_compKyberPk_eq :
    sampleMatrixBounded defaultKyberFuel 4 ((compKyberPk.drop 1536).take 32) false =
      some compKyberATLit := by
  rw [compKyberPk_rho_eq]
  unfold sampleMatrixBounded
  rw [forceListBV8_eq]
  have hrho32 : lit_kyberRho.take 32 = lit_kyberRho := rfl
  have hrng : List.range 4 = ([0] ++ [1]) ++ ([2] ++ [3]) := rfl
  rw [hrho32, hrng]
  have h01 := sampleMatRowsBounded_append defaultKyberFuel 4 lit_kyberRho false [0] [1]
    cert_kyber_mat_row0 cert_kyber_mat_row1
  have h23 := sampleMatRowsBounded_append defaultKyberFuel 4 lit_kyberRho false [2] [3]
    cert_kyber_mat_row2 cert_kyber_mat_row3
  have h0123 := sampleMatRowsBounded_append defaultKyberFuel 4 lit_kyberRho false
    ([0] ++ [1]) ([2] ++ [3]) h01 h23
  rw [h0123]
  rfl

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
