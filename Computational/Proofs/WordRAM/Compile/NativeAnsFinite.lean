/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqAnsBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSingleStage  -- proof-setup: allow-public-import

/-!
# Finiteness of native answer caps (`NativeAnsFinite`)

Untrusted, proofs only (`Computational/Proofs/`). Bounded native layout encodings have finitely
many values, so `PqIfaceAnsBridge.nativeAnsA cap` has finitely many accepted answers per query.

* `layEnc_finite`: for a `layNoNat` layout with injective base encoders, every bit-length bound
  admits finitely many values.
* `sEnc_injective`: lawful sort codecs give injective `sEnc`.
* `nativeAnsA_finite`: `{y | B.nativeAnsA cap g x y}` is finite for every PQ answer bridge `B`
  (no hypotheses: `pqLawful` and `B.noNat` discharge everything).
* `gsuppFiniteAll_of_le_nativeAnsA`: any guard implying `B.nativeAnsA cap` has finite guarded
  supports.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NativeAnsFinite

open _root_.ReductionDsl (Sig Ty Iface SigCodec pqAtomicSig)
open _root_.MainSecurity (BitCodec)
open OracleSpec
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (layNoNat PqIfaceAnsBridge)

/-- **Bounded `layNoNat` layout encodings are finitely many** when every base encoder is
injective. -/
theorem layEnc_finite {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (hinj : ∀ b, Function.Injective (enc b)) :
    ∀ {t : Ty S} (L : Lay t), layNoNat L = true →
      ∀ N : Nat, {v : t.denote | (layEnc enc L v).length ≤ N}.Finite
  | _, .unit, _, _ => Set.toFinite _
  | _, .bool, _, _ => Set.toFinite _
  | _, .base b _, _, N => by
    refine ((List.finite_length_le Bool N).preimage (hinj b).injOn).subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq, layEnc] at hv
    exact hv
  | _, .opt L, h, N => by
    refine ((Set.finite_singleton none).union
      ((layEnc_finite enc hinj L h N).image some)).subset ?_
    rintro (_ | a) ha
    · exact Or.inl rfl
    · refine Or.inr ⟨a, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, layEnc, List.length_cons] at ha ⊢
      omega
  | _, .prod L M, h, N => by
    simp only [layNoNat, Bool.and_eq_true] at h
    refine ((layEnc_finite enc hinj L h.1 N).prod (layEnc_finite enc hinj M h.2 N)).subset ?_
    rintro ⟨a, b⟩ hab
    simp only [Set.mem_ofPred_eq, layEnc, List.length_append] at hab
    exact ⟨by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega⟩
  | _, .sum L M, h, N => by
    simp only [layNoNat, Bool.and_eq_true] at h
    refine (((layEnc_finite enc hinj L h.1 N).image Sum.inl).union
      ((layEnc_finite enc hinj M h.2 N).image Sum.inr)).subset ?_
    rintro (a | b) hab
    · refine Or.inl ⟨a, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, layEnc, List.length_cons] at hab ⊢
      omega
    · refine Or.inr ⟨b, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, layEnc, List.length_cons] at hab ⊢
      omega
  | _, .nat, h, _ => absurd h (by simp only [layNoNat]; decide)
  | _, .natFix _, h, _ => absurd h (by simp only [layNoNat]; decide)
  | _, .list _, h, _ => absurd h (by simp only [layNoNat]; decide)
  | _, .tag _, h, _ => absurd h (by simp only [layNoNat]; decide)

/-- **Lawful sort codecs give injective `sEnc`.** -/
theorem sEnc_injective {S : Sig} [SigCodec S]
    (hS : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S) (b : S.Base) :
    Function.Injective (sEnc (S := S) b) := by
  intro x y hxy
  have hx := hS b x []
  have hy := hS b y []
  change (SigCodec.codec b).encode x = (SigCodec.codec b).encode y at hxy
  rw [hxy, hy] at hx
  exact (Prod.mk.inj (Option.some.inj hx)).1.symm

section Bridge

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- **`nativeAnsA cap` accepts finitely many answers** per query, for every PQ answer bridge. -/
theorem nativeAnsA_finite (B : PqIfaceAnsBridge I W) (cap : Nat) (g : I.Tag)
    (x : (I.dom g).denote) : {y | B.nativeAnsA cap g x y}.Finite :=
  layEnc_finite sEnc (sEnc_injective Computational.Proofs.WordRAM.Compile.PqSingleStage.pqLawful)
    (B.codLay g) (B.noNat g) cap

/-- **Guards below `nativeAnsA cap` have finite guarded supports.** -/
theorem gsuppFiniteAll_of_le_nativeAnsA (B : PqIfaceAnsBridge I W) (cap : Nat) (A : AnsPred I)
    (hA : ∀ g x y, A g x y → B.nativeAnsA cap g x y) : GsuppFiniteAll I A :=
  gsupp_finite_of_ansFinite A fun g x =>
    (nativeAnsA_finite B cap g x).subset fun y hy => hA g x y hy

end Bridge

end Computational.Proofs.WordRAM.Compile.NativeAnsFinite
