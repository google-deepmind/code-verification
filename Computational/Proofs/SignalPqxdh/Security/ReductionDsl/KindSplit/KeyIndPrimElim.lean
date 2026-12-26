/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import
public import Computational.Specifications.Assumptions.Assumptions -- proof-setup: allow-public-import

/-!
# Pure Elimination of Primitive-Oracle Queries (E8 lane A1)

`primElimL X P` interprets the primitive queries of `PrimBaseSpec + X` purely through `P`
(`primVal P`), and forwards uniform-sampling and `X` (challenger) queries unchanged. `primElim0 P`
does the same on `PrimBaseSpec`.

Every assumption experiment answers primitive queries with `primBaseImpl P`, which is stateless
and deterministic, so its challenger implementation absorbs `primElimL` / `primElim0`
(`absorb_primElimL`, `absorb_primElim0`). Combined with `StepSimUnder`, this means two reductions
that agree after `simulateQ (primElimL X P)` have the same `GapSigEufCma` / `GapDhWithSign`
experiments (`gapSigEufCmaExp_congr_primElim`, `gapDhWithSignExp_congr_primElim`).
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open SignalPqxdh (Primitives Bytes PrimQuery primSpec primImpl PrimBaseSpec primBaseImpl
  sigAndDdhSpec GapSigEufCmaAdv GapDhWithSignAdv gapSigEufCmaExp gapDhWithSignExp GapSigEufCma
  GapDhWithSign)
open Computational.Proofs.ReductionDsl.StepSimUnder (simulateQ_simulateQ_of_absorb)

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim

/-- The value `primImpl P` returns for a primitive query. -/
@[expose] def primVal (P : Primitives) : (q : PrimQuery) → primSpec q
  | .x25519 sk pk          => P.x25519 sk pk
  | .x25519Base sk         => P.x25519Base sk
  | .isCanonical pk        => P.isCanonical pk
  | .pow8 pk               => P.pow8 pk
  | .sigPkGen sk           => P.sigPkGen sk
  | .sigSign sk m r        => P.sigSign sk m r
  | .sigVerify pk m sg     => P.sigVerify pk m sg
  | .kemKeyGen seed        => P.kemKeyGen seed
  | .kemEncaps pk r        => P.kemEncaps pk r
  | .kemDecaps sk ct       => P.kemDecaps sk ct
  | .hkdfDerive96 ikm      => P.hkdfDerive96 ikm
  | .rootCreateChain rk dh => P.rootCreateChain rk dh
  | .chainKdfSeed ck       => P.chainKdfSeed ck
  | .chainKdfNext ck       => P.chainKdfNext ck
  | .spqrInitSend p r      => P.spqrInitSend p r
  | .spqrInitRecv p m      => P.spqrInitRecv p m
  | .deriveMsgKeys m s     => P.deriveMsgKeys m s
  | .aeadEnc mk ad pt      => P.aeadEnc mk ad pt
  | .aeadDec mk ad ct      => P.aeadDec mk ad ct

theorem primImpl_eq_pure (P : Primitives) (q : PrimQuery) :
    primImpl P q = pure (primVal P q) := by
  cases q <;> rfl

@[simp] theorem primVal_pow8 (P : Primitives) (pk : Bytes) :
    primVal P (.pow8 pk) = P.pow8 pk := rfl

/-- Pure primitive elimination on `PrimBaseSpec + X`. -/
@[expose] def primElimL {ι : Type} (X : OracleSpec.{0, 0} ι) (P : Primitives) :
    QueryImpl (PrimBaseSpec + X) (OracleComp (PrimBaseSpec + X)) := QueryImpl.mk fun
  | .inl (.inl n) => query (spec := PrimBaseSpec + X) (.inl (.inl n))
  | .inl (.inr q) => pure (primVal P q)
  | .inr y => query (spec := PrimBaseSpec + X) (.inr y)

/-- Pure primitive elimination on `PrimBaseSpec`. -/
@[expose] def primElim0 (P : Primitives) : QueryImpl PrimBaseSpec (OracleComp PrimBaseSpec) :=
  QueryImpl.mk fun
  | .inl n => query (spec := PrimBaseSpec) (.inl n)
  | .inr q => pure (primVal P q)

/-- Any implementation answering primitive queries by `primVal P` absorbs `primElimL X P`. -/
theorem absorb_primElimL {ι : Type} {X : OracleSpec.{0, 0} ι} {P : Primitives}
    {m : Type → Type*} [Monad m] [LawfulMonad m] (impl : QueryImpl (PrimBaseSpec + X) m)
    (h : ∀ q : PrimQuery, impl (.inl (.inr q)) = pure (primVal P q)) :
    ∀ t, simulateQ impl (primElimL X P t) = impl t := by
  rintro ((n | q) | y)
  · exact simulateQ_spec_query _ _
  · simp only [primElimL, QueryImpl.mk_apply, simulateQ_pure, h]
  · exact simulateQ_spec_query _ _

/-- Any implementation answering primitive queries by `primVal P` absorbs `primElim0 P`. -/
theorem absorb_primElim0 {P : Primitives}
    {m : Type → Type*} [Monad m] [LawfulMonad m] (impl : QueryImpl PrimBaseSpec m)
    (h : ∀ q : PrimQuery, impl (.inr q) = pure (primVal P q)) :
    ∀ t, simulateQ impl (primElim0 P t) = impl t := by
  rintro (n | q)
  · exact simulateQ_spec_query _ _
  · simp only [primElim0, QueryImpl.mk_apply, simulateQ_pure, h]

theorem primBaseImpl_inr (P : Primitives) (q : PrimQuery) :
    primBaseImpl P (.inr q) = pure (primVal P q) :=
  primImpl_eq_pure P q

/-- `primBaseImpl P` absorbs `primElim0 P`. -/
theorem absorb_primBaseImpl (P : Primitives) :
    ∀ t, simulateQ (primBaseImpl P) (primElim0 P t) = primBaseImpl P t :=
  absorb_primElim0 _ (primBaseImpl_inr P)

/-- `primBaseImpl P + Y` absorbs `primElimL X P`. -/
theorem absorb_primBaseImpl_add {ι : Type} {X : OracleSpec.{0, 0} ι} (P : Primitives)
    (Y : QueryImpl X ProbComp) :
    ∀ t, simulateQ (primBaseImpl P + Y) (primElimL X P t) = (primBaseImpl P + Y) t :=
  absorb_primElimL _ fun q => by
    rw [QueryImpl.add_apply_inl]; exact primBaseImpl_inr P q

/-- `(primBaseImpl P).liftTarget n + Y` absorbs `primElimL X P` for a lawful lift. -/
theorem absorb_primBaseImpl_liftTarget_add {ι : Type} {X : OracleSpec.{0, 0} ι} (P : Primitives)
    {n : Type → Type} [Monad n] [LawfulMonad n] [MonadLiftT ProbComp n] [LawfulMonadLiftT ProbComp n]
    (Y : QueryImpl X n) :
    ∀ t, simulateQ ((primBaseImpl P).liftTarget n + Y) (primElimL X P t) =
      ((primBaseImpl P).liftTarget n + Y) t :=
  absorb_primElimL _ fun q => by
    rw [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, primBaseImpl_inr, liftM,
      monadLift_pure]

/-- `GapSigEufCma` experiments agree when the adversaries agree after pure primitive elimination. -/
theorem gapSigEufCmaExp_congr_primElim (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (A₁ A₂ : GapSigEufCmaAdv)
    (h : ∀ pk, simulateQ (primElimL sigAndDdhSpec P) (A₁.run pk) =
      simulateQ (primElimL sigAndDdhSpec P) (A₂.run pk)) :
    gapSigEufCmaExp P isValidDhTriple A₁ = gapSigEufCmaExp P isValidDhTriple A₂ := by
  unfold gapSigEufCmaExp
  refine bind_congr fun sk => ?_
  dsimp only
  rw [← simulateQ_simulateQ_of_absorb (primElimL sigAndDdhSpec P) _
      (absorb_primBaseImpl_liftTarget_add P _) (A₁.run _), h,
    simulateQ_simulateQ_of_absorb (primElimL sigAndDdhSpec P) _
      (absorb_primBaseImpl_liftTarget_add P _)]

theorem gapSigEufCma_congr_primElim (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (A₁ A₂ : GapSigEufCmaAdv)
    (h : ∀ pk, simulateQ (primElimL sigAndDdhSpec P) (A₁.run pk) =
      simulateQ (primElimL sigAndDdhSpec P) (A₂.run pk)) :
    GapSigEufCma P isValidDhTriple A₁ = GapSigEufCma P isValidDhTriple A₂ := by
  unfold GapSigEufCma
  rw [gapSigEufCmaExp_congr_primElim P isValidDhTriple A₁ A₂ h]

/-- `GapDhWithSign` experiments agree when the adversaries agree after pure primitive
elimination. -/
theorem gapDhWithSignExp_congr_primElim (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (A₁ A₂ : GapDhWithSignAdv)
    (h : ∀ U V, simulateQ (primElimL sigAndDdhSpec P) (A₁.run U V) =
      simulateQ (primElimL sigAndDdhSpec P) (A₂.run U V)) :
    gapDhWithSignExp P isValidDhTriple pow8 A₁ = gapDhWithSignExp P isValidDhTriple pow8 A₂ := by
  unfold gapDhWithSignExp
  refine bind_congr fun u => bind_congr fun v => ?_
  dsimp only
  rw [← simulateQ_simulateQ_of_absorb (primElimL sigAndDdhSpec P) _
      (absorb_primBaseImpl_add P _) (A₁.run _ _), h,
    simulateQ_simulateQ_of_absorb (primElimL sigAndDdhSpec P) _ (absorb_primBaseImpl_add P _)]

theorem gapDhWithSign_congr_primElim (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (A₁ A₂ : GapDhWithSignAdv)
    (h : ∀ U V, simulateQ (primElimL sigAndDdhSpec P) (A₁.run U V) =
      simulateQ (primElimL sigAndDdhSpec P) (A₂.run U V)) :
    GapDhWithSign P isValidDhTriple pow8 A₁ = GapDhWithSign P isValidDhTriple pow8 A₂ := by
  unfold GapDhWithSign
  rw [gapDhWithSignExp_congr_primElim P isValidDhTriple pow8 A₁ A₂ h]

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
