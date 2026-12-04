/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.OpIface  -- proof-setup: allow-public-import

/-!
# The flat word-codec blocks are small (`CodeSizeMacroWord`)

Untrusted. `sp_serCode` / `sp_desCode`: the flat serializer and deserializer of `MacroWord`
contain no `.const`, use registers `≤ 12`, and jump inside `[o, o + len]`, so they are `SmallP N`
once `o + len ≤ N`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord

open _root_.MainSecurity (RAMInstr RAMCond RAMProgram ramProgramBits)
open _root_.ReductionDsl (Sig Ty bits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navSteps navStep copyLoop
  copyLoop_length copyBody)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (serCode iteC iteC_length basePre)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode dstCode dstCode_length)

section Small

variable {S : Sig}

theorem sp_navSteps (N : Nat) : ∀ π : List Bool, SmallP N (navSteps π)
  | [] => trivial
  | b :: π => by
      have ih := sp_navSteps N π
      simp only [navSteps, List.flatMap_cons] at ih ⊢
      rw [smallP_append]
      refine ⟨?_, ih⟩
      cases b <;> simp [navStep, SmallP, SmallF]

theorem sp_navCode (N : Nat) (π : List Bool) : SmallP N (navCode π) :=
  ⟨trivial, sp_navSteps N π⟩

theorem sp_basePre (N : Nat) : SmallP N basePre := by
  simp [basePre, SmallP, SmallF]

theorem sp_copyLoop {N o : Nat} (h : o + 7 ≤ N) : SmallP N (copyLoop o) := by
  simp only [copyLoop, copyBody, SmallP, SmallF, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil, true_and, and_true]
  omega

theorem sp_iteC {N o : Nat} {cnd : RAMCond numRegs} {E T : Nat → List (RAMInstr numRegs)}
    (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + (E (o + 1)).length + 2)))
    (h : o + (iteC cnd o E T).length ≤ N) : SmallP N (iteC cnd o E T) := by
  rw [iteC_length] at h
  simp only [iteC]
  refine ⟨by simp only [SmallF]; omega, ?_⟩
  exact smallP_append.mpr ⟨hE, by simp only [SmallP, SmallF]; exact ⟨by omega, hT⟩⟩

theorem sp_dstCode (N : Nat) (ρ : List Bool) (b : Bool) : SmallP N (dstCode ρ b) := by
  simp only [dstCode]
  rw [smallP_append]
  refine ⟨sp_navCode N ρ, ?_⟩
  cases b <;> simp [SmallP, SmallF]

/-- **The flat serializer is small** at offset `o` once its end `o + len` is `≤ N`. -/
theorem sp_serCode (N : Nat) : ∀ (t : Ty S) (o : Nat) (π : List Bool),
    o + (serCode t o π).length ≤ N → SmallP N (serCode t o π)
  | .unit, _, _, _ => trivial
  | .bool, _, π, _ => by
      simp only [serCode]; rw [smallP_append]
      exact ⟨sp_navCode N π, by simp [SmallP, SmallF]⟩
  | .nat, _, π, _ => by
      simp only [serCode]; rw [smallP_append]
      exact ⟨sp_navCode N π, by simp [SmallP, SmallF]⟩
  | .base _, o, π, h => by
      simp only [serCode, List.length_append, copyLoop_length] at h ⊢
      rw [smallP_append, smallP_append]
      exact ⟨⟨sp_navCode N π, sp_basePre N⟩, sp_copyLoop (by omega)⟩
  | .opt t, o, π, h => by
      simp only [serCode, List.length_append] at h ⊢
      rw [smallP_append]
      refine ⟨sp_navCode N π, sp_iteC ?_ (by simp [SmallP, SmallF]) (by omega)⟩
      rw [smallP_append]
      refine ⟨by simp [SmallP, SmallF], sp_serCode N t _ _ ?_⟩
      rw [iteC_length] at h
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
  | .sum t u, o, π, h => by
      simp only [serCode, List.length_append, List.length_cons] at h ⊢
      rw [smallP_append]
      refine ⟨sp_navCode N π, ⟨trivial, sp_iteC ?_ ?_ (by omega)⟩⟩
      · rw [smallP_append]
        refine ⟨by simp [SmallP, SmallF], sp_serCode N u _ _ ?_⟩
        rw [iteC_length] at h
        simp only [List.length_append, List.length_cons, List.length_nil] at h
        omega
      · rw [smallP_append]
        refine ⟨by simp [SmallP, SmallF], sp_serCode N t _ _ ?_⟩
        rw [iteC_length] at h
        simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega
  | .prod t u, o, π, h => by
      simp only [serCode, List.length_append] at h ⊢
      rw [smallP_append]
      exact ⟨sp_serCode N t _ _ (by omega), sp_serCode N u _ _ (by omega)⟩
  | .list _, _, _, _ => trivial
  | .tbl _, _, _, _ => trivial

/-- **The flat deserializer is small** at offset `o` once its end `o + len` is `≤ N`. -/
theorem sp_desCode (N : Nat) : ∀ (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool),
    o + (desCode t o ρ b).length ≤ N → SmallP N (desCode t o ρ b)
  | .unit, _, ρ, b, _ => by
      simp only [desCode]; rw [smallP_append]
      exact ⟨sp_dstCode N ρ b, by simp [SmallP, SmallF]⟩
  | .bool, _, ρ, b, _ => by
      simp only [desCode]; rw [smallP_append]
      exact ⟨sp_dstCode N ρ b, by simp [SmallP, SmallF]⟩
  | .nat, _, ρ, b, _ => by
      simp only [desCode]; rw [smallP_append]
      exact ⟨sp_dstCode N ρ b, by simp [SmallP, SmallF]⟩
  | .base _, o, ρ, b, h => by
      simp only [desCode, List.length_append, List.length_cons, List.length_nil,
        copyLoop_length] at h ⊢
      rw [smallP_append, smallP_append, smallP_append, smallP_append]
      exact ⟨sp_dstCode N ρ b, ⟨⟨⟨by simp [SmallP, SmallF], sp_basePre N⟩,
        sp_copyLoop (by omega)⟩, by simp [SmallP, SmallF]⟩⟩
  | .opt t, o, ρ, b, h => by
      simp only [desCode, List.length_append, List.length_cons, List.length_nil] at h ⊢
      rw [smallP_append, smallP_append]
      refine ⟨sp_dstCode N ρ b, by simp [SmallP, SmallF], sp_iteC ?_ (by simp [SmallP, SmallF])
        (by omega)⟩
      rw [smallP_append]
      refine ⟨by simp [SmallP, SmallF], sp_desCode N t _ _ _ ?_⟩
      rw [iteC_length] at h
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
  | .sum t u, o, ρ, b, h => by
      simp only [desCode, List.length_append, List.length_cons, List.length_nil] at h ⊢
      rw [smallP_append, smallP_append]
      refine ⟨sp_dstCode N ρ b, by simp [SmallP, SmallF], sp_iteC ?_ ?_ (by omega)⟩
      · refine sp_desCode N u _ _ _ ?_
        rw [iteC_length] at h
        omega
      · refine sp_desCode N t _ _ _ ?_
        rw [iteC_length] at h
        omega
  | .prod t u, o, ρ, b, h => by
      simp only [desCode, List.length_append, List.length_cons, List.length_nil] at h ⊢
      rw [smallP_append, smallP_append, smallP_append]
      exact ⟨sp_dstCode N ρ b, by simp [SmallP, SmallF],
        sp_desCode N t _ _ _ (by omega), sp_desCode N u _ _ _ (by omega)⟩
  | .list _, _, _, _, _ => trivial
  | .tbl _, _, _, _, _ => trivial

open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (serFlat desFlat
  serFlat_len_le desFlat_len_le) in
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes) in
/-- H7's `serFlat` / `desFlat` instances are small, and their glued size is quadratic in
`tyNodes`: `|des| + |ser| + 18 ≤ nd (2 nd + 20) + ns (2 ns + 20) + 18`. -/
theorem flat_small_and_size [ReductionDsl.SigCodec S] (N w : Nat) (hw : 0 < w) (t u : Ty S)
    (ht : tyFlat t) (hu : tyFlat u) (o o' : Nat)
    (hd : o + (desFlat w hw t ht).len ≤ N) (hs : o' + (serFlat w hw u hu).len ≤ N) :
    SmallP N ((desFlat w hw t ht).code o) ∧ SmallP N ((serFlat w hw u hu).code o') ∧
      (desFlat w hw t ht).len + (serFlat w hw u hu).len + 18 ≤
        tyNodes t * (2 * tyNodes t + 20) +
          tyNodes u * (2 * tyNodes u + 20) + 18 := by
  refine ⟨sp_desCode N t o [] false ?_, sp_serCode N u o' [] ?_, ?_⟩
  · have e : (desCode t o [] false).length = (desFlat w hw t ht).len :=
      (desFlat w hw t ht).code_length o
    omega
  · have e : (serCode u o' []).length = (serFlat w hw u hu).len :=
      (serFlat w hw u hu).code_length o'
    omega
  · have := desFlat_len_le w hw t ht
    have := serFlat_len_le w hw u hu
    omega

end Small

end Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord
