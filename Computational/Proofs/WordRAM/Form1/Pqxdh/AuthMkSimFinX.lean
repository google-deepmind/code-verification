/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinTop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import

/-!
# Cap-free dynamic `exactX` of the `canonAuMkR` finish (`AuthMkSimFinX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

`mkX c ρ` is the exact extra time of `reSampC f (mapComp tlPrfMk (liftPrimComp c))` under
`(auMkAns w, pqAuthEMF w, pqECNatPrfMkG w authAnsCap)`. Step combinators, per-query bounds and
answer-length bounds (`≤ 14563` bytes for `.pow8` / `.x25519Base` under `auMkAns`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface B)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedCtx embedTy mapExpr mapComp tlPrfMk)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatPrfMkG auPrfMkCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns auMkBitsQ
  pqECNatPrfMkG_queryX_le pqECNatPrfMkG_sampX_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exactX_bind_le exactX_bind_ret
  exactX_mapM_le)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (liftPrimComp queryPrim)

/-! ## §1. Shorthand -/

/-- The lifted, re-sampled `pqPrfMkIface` computation of a primitive-only `Comp`. -/
@[reducible, expose] def mkC (w : ℕ) (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    Comp pqAtomicOps (reSampI _root_.SignalPqxdh.Costed.pqPrfMkIface (pqBaseSampFn w hw))
      (embedCtx Γ) (embedTy t) :=
  reSampC (I := _root_.SignalPqxdh.Costed.pqPrfMkIface) (pqBaseSampFn w hw)
    (mapComp tlPrfMk (liftPrimComp c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
      Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqPrfMkIface (embedCtx Γ) (embedTy t))

/-- Exact extra time of `mkC`. -/
@[reducible, expose] noncomputable def mkX {w : ℕ} (hw6 : 6 ≤ w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) : ℕ :=
  exactX (I := reSampI _root_.SignalPqxdh.Costed.pqPrfMkIface (pqBaseSampFn w (by omega)))
    (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) (mkC w (by omega) c) ρ

/-- Guarded support of `mkC`. -/
@[reducible, expose] def mkSupp (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) : Set (embedTy t).denote :=
  gsupp (reSampI _root_.SignalPqxdh.Costed.pqPrfMkIface (pqBaseSampFn w hw)) (auMkAns w hw)
    (wireEval (mkC w hw c) ρ)

variable {w : ℕ} (hw6 : 6 ≤ w)

/-! ## §2. Step combinators -/

theorem mkX_ret {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (e : Expr pqxdhOps Γ t) (ρ : Env (embedCtx Γ)) :
    mkX hw6 (.ret e) ρ = exprExtra (pqAuthEMF w) (mapExpr e) ρ :=
  rfl

theorem mkX_bind_le {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t u : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (k : Comp pqxdhOps pqPrimIface (t :: Γ) u)
    (ρ : Env (embedCtx Γ)) {B₁ B₂ : ℕ} (hc : mkX hw6 c ρ ≤ B₁)
    (hk : ∀ x ∈ mkSupp w (by omega) c ρ, mkX hw6 k (.cons x ρ) ≤ B₂) :
    mkX hw6 (.bind c k) ρ ≤ B₁ + B₂ :=
  exactX_bind_le _ _ _ (mkC w (by omega) c) (mkC w (by omega) k) ρ hc hk

theorem mkX_bind_ret {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t u : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr pqxdhOps Γ t) (k : Comp pqxdhOps pqPrimIface (t :: Γ) u) (ρ : Env (embedCtx Γ)) :
    mkX hw6 (.bind (.ret e) k) ρ =
      exprExtra (pqAuthEMF w) (mapExpr e) ρ + mkX hw6 k (.cons ((mapExpr e).eval ρ) ρ) :=
  exactX_bind_ret _ _ _ (mapExpr e) (mkC w (by omega) k) ρ

theorem mkX_mapM_le {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {α β : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (K : ℕ) (l : Expr pqxdhOps Γ (.list α))
    (f : Comp pqxdhOps pqPrimIface (α :: Γ) β) (ρ : Env (embedCtx Γ)) {Bf : ℕ}
    (hf : ∀ x ∈ ((mapExpr l).eval ρ).take K, mkX hw6 f (.cons x ρ) ≤ Bf) :
    mkX hw6 (.mapM K l f) ρ ≤ exprExtra (pqAuthEMF w) (mapExpr l) ρ + K * Bf :=
  exactX_mapM_le _ _ _ K (mapExpr l) (mkC w (by omega) f) ρ hf

theorem mkX_ite {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (b : Expr pqxdhOps Γ .bool)
    (c d : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) :
    mkX hw6 (.ite b c d) ρ =
      exprExtra (pqAuthEMF w) (mapExpr b) ρ +
        (if (mapExpr b).eval ρ then mkX hw6 c ρ else mkX hw6 d ρ) :=
  rfl

theorem mkX_sampleBool {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (ρ : Env (embedCtx Γ)) :
    mkX hw6 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim .bool) ρ = 6 := by
  change 0 + (pqECNatPrfMkG w hw6 authAnsCap).sampX _ _ = 6
  exact (Nat.zero_add _).trans (pqECNatPrfMkG_sampX_eq hw6 _ _)

/-! ## §3. Queries -/

private theorem nat_enc_len_le_12' {k : ℕ} (hk : k ≤ 10) :
    (BitCodec.encode k).length ≤ 12 := by
  refine (Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le k).trans ?_
  interval_cases k <;> decide

theorem mkX_pow8_le {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (hw192 : w ≤ 192) (e : Expr pqxdhOps Γ (B 32)) (ρ : Env (embedCtx Γ)) {L : ℕ}
    (he : ((mapExpr e).eval ρ : Bytes).length ≤ L) :
    mkX hw6 (queryPrim .pow8 e) ρ ≤
      exprExtra (pqAuthEMF w) (mapExpr e) ρ + (441 * L + 8937000) := by
  change exprExtra (pqAuthEMF w) (mapExpr e) ρ +
    (pqECNatPrfMkG w hw6 authAnsCap).queryX (.inl (.inl .pow8)) ((mapExpr e).eval ρ) ≤ _
  refine Nat.add_le_add_left ((pqECNatPrfMkG_queryX_le hw6 _ _).trans ?_) _
  have ht := nat_enc_len_le_12' (k := 3) (by decide)
  have hq : (BitCodec.encode (pqPrfMkAnsBridge.toQ (.inl (.inl .pow8))
      ((mapExpr e).eval ρ))).length ≤ 14 + 9 * L := by
    change (false :: (BitCodec.encode (3 : ℕ) ++ BitCodec.encode ((mapExpr e).eval ρ : Bytes))).length ≤ _
    rw [List.length_cons, List.length_append,
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight.bytes_encode_length]
    omega
  have hc : auPrfMkCapG authAnsCap (.inl (.inl .pow8)) = 131072 := by
    simp [auPrfMkCapG, Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG]
  unfold auMkBitsQ
  rw [hc]
  omega

theorem mkX_x25519Base_le {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (hw192 : w ≤ 192) (e : Expr pqxdhOps Γ (B 32)) (ρ : Env (embedCtx Γ)) {L : ℕ}
    (he : ((mapExpr e).eval ρ : Bytes).length ≤ L) :
    mkX hw6 (queryPrim .x25519Base e) ρ ≤
      exprExtra (pqAuthEMF w) (mapExpr e) ρ + (441 * L + 8937000) := by
  change exprExtra (pqAuthEMF w) (mapExpr e) ρ +
    (pqECNatPrfMkG w hw6 authAnsCap).queryX (.inl (.inl .x25519Base)) ((mapExpr e).eval ρ) ≤ _
  refine Nat.add_le_add_left ((pqECNatPrfMkG_queryX_le hw6 _ _).trans ?_) _
  have ht := nat_enc_len_le_12' (k := 1) (by decide)
  have hq : (BitCodec.encode (pqPrfMkAnsBridge.toQ (.inl (.inl .x25519Base))
      ((mapExpr e).eval ρ))).length ≤ 14 + 9 * L := by
    change (false :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode ((mapExpr e).eval ρ : Bytes))).length ≤ _
    rw [List.length_cons, List.length_append,
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight.bytes_encode_length]
    omega
  have hc : auPrfMkCapG authAnsCap (.inl (.inl .x25519Base)) = 131072 := by
    simp [auPrfMkCapG, Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG]
  unfold auMkBitsQ
  rw [hc]
  omega

/-! ## §4. Answer lengths -/

theorem mkSupp_pow8_len {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (hw : 0 < w) (e : Expr pqxdhOps Γ (B 32)) (ρ : Env (embedCtx Γ))
    (y : Bytes) (hy : y ∈ mkSupp w hw (queryPrim .pow8 e) ρ) : y.length ≤ 14563 := by
  have hA := gsupp_query_inr_subset (auMkAns w hw) (.inl (.inl .pow8)) _ hy
  have h1 := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach.sEnc_pbytes_len 32 y
  change (layEnc (S := pqAtomicSig) sEnc (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32) y).length ≤
    auPrfMkCapG authAnsCap (.inl (.inl .pow8)) at hA
  simp only [Computational.Proofs.WordRAM.Native.PqLay.pbLay, layEnc, auPrfMkCapG,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG] at hA
  omega

theorem mkSupp_x25519Base_len {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (hw : 0 < w) (e : Expr pqxdhOps Γ (B 32)) (ρ : Env (embedCtx Γ))
    (y : Bytes) (hy : y ∈ mkSupp w hw (queryPrim .x25519Base e) ρ) : y.length ≤ 14563 := by
  have hA := gsupp_query_inr_subset (auMkAns w hw) (.inl (.inl .x25519Base)) _ hy
  have h1 := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach.sEnc_pbytes_len 32 y
  change (layEnc (S := pqAtomicSig) sEnc (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32) y).length ≤
    auPrfMkCapG authAnsCap (.inl (.inl .x25519Base)) at hA
  simp only [Computational.Proofs.WordRAM.Native.PqLay.pbLay, layEnc, auPrfMkCapG,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG] at hA
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinX
