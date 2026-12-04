/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.KyberEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Seed-7003 Kyber-1024 Matrix `Aᵀ` Rows 2–3 (`SignalMsgCanonicalMacCli`)

Certifies individual `SampleNTT` polynomials for rows 2 and 3 via per-declaration `rfl_kernel`
so kernel WHNF caches reset between polynomials (`< 2.5 GiB` peak RSS).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberMat23

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (forcePoly_eq)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (
  defaultKyberFuel sampleListBounded sampleNttBounded
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits (
  kyber7003RhoLit kyberP_2_0 kyberP_2_1 kyberP_2_2 kyberP_2_3 kyberP_3_0 kyberP_3_1 kyberP_3_2 kyberP_3_3
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

private theorem p_2_0_beq :
    (sampleNttBounded defaultKyberFuel
      (kyber7003RhoLit ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 0]) ==
      some kyberP_2_0) = true := by
  rfl_kernel
private theorem p_2_1_beq :
    (sampleNttBounded defaultKyberFuel
      (kyber7003RhoLit ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 1]) ==
      some kyberP_2_1) = true := by
  rfl_kernel
private theorem p_2_2_beq :
    (sampleNttBounded defaultKyberFuel
      (kyber7003RhoLit ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 2]) ==
      some kyberP_2_2) = true := by
  rfl_kernel
private theorem p_2_3_beq :
    (sampleNttBounded defaultKyberFuel
      (kyber7003RhoLit ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 3]) ==
      some kyberP_2_3) = true := by
  rfl_kernel
private theorem p_3_0_beq :
    (sampleNttBounded defaultKyberFuel
      (kyber7003RhoLit ++ [BitVec.ofNat 8 3, BitVec.ofNat 8 0]) ==
      some kyberP_3_0) = true := by
  rfl_kernel
private theorem p_3_1_beq :
    (sampleNttBounded defaultKyberFuel
      (kyber7003RhoLit ++ [BitVec.ofNat 8 3, BitVec.ofNat 8 1]) ==
      some kyberP_3_1) = true := by
  rfl_kernel
private theorem p_3_2_beq :
    (sampleNttBounded defaultKyberFuel
      (kyber7003RhoLit ++ [BitVec.ofNat 8 3, BitVec.ofNat 8 2]) ==
      some kyberP_3_2) = true := by
  rfl_kernel
private theorem p_3_3_beq :
    (sampleNttBounded defaultKyberFuel
      (kyber7003RhoLit ++ [BitVec.ofNat 8 3, BitVec.ofNat 8 3]) ==
      some kyberP_3_3) = true := by
  rfl_kernel

theorem row2_eval :
    (sampleListBounded (List.range 4) fun c =>
      let (i, j) := if false then (c, 2) else (2, c)
      sampleNttBounded defaultKyberFuel
        (kyber7003RhoLit ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])) =
      some [kyberP_2_0, kyberP_2_1, kyberP_2_2, kyberP_2_3] := by
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr4]
  simp only [sampleListBounded, Bool.false_eq_true, ↓reduceIte]
  rw [beq_iff_eq.mp p_2_0_beq, beq_iff_eq.mp p_2_1_beq,
      beq_iff_eq.mp p_2_2_beq, beq_iff_eq.mp p_2_3_beq]
  simp only [forcePoly_eq]
theorem row3_eval :
    (sampleListBounded (List.range 4) fun c =>
      let (i, j) := if false then (c, 3) else (3, c)
      sampleNttBounded defaultKyberFuel
        (kyber7003RhoLit ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])) =
      some [kyberP_3_0, kyberP_3_1, kyberP_3_2, kyberP_3_3] := by
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr4]
  simp only [sampleListBounded, Bool.false_eq_true, ↓reduceIte]
  rw [beq_iff_eq.mp p_3_0_beq, beq_iff_eq.mp p_3_1_beq,
      beq_iff_eq.mp p_3_2_beq, beq_iff_eq.mp p_3_3_beq]
  simp only [forcePoly_eq]

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberMat23
