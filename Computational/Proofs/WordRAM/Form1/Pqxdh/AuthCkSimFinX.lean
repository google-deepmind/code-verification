/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinClose  -- proof-setup: allow-public-import

/-!
# Cap-free dynamic `exactX` of `canonAuCkR` phases (`AuthCkSimFinX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

`ckX c ρ` is the exact extra time of `reSampC f (mapComp tlAuthPrim c)` under
`(auCkAns w, pqAuthEMF w, pqECNatAuthPrimG w authAnsCap)`. Step combinators, per-query bounds and
answer-length bounds (`≤ 14563` bytes for `.pow8` / `.x25519Base` under `auCkAns`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface B)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedCtx embedTy mapExpr mapComp tlAuthPrim)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG auAuthPrimCapG
  nativeAnsAG pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exactX_bind_le exactX_bind_ret
  exactX_mapM_le)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (queryPrim)

/-! ## §1. Shorthand -/

/-- Per-tag native answer guard on `reSampI pqAuthPrimIface (pqBaseSampFn w hw)`. -/
@[expose] def auCkAns (w : ℕ) (hw : 0 < w) : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) :=
  nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw)) (auAuthPrimCapG authAnsCap)

/-- The lifted, re-sampled `pqAuthPrimIface` computation of a primitive-only `Comp`. -/
@[reducible, expose] def ckC (w : ℕ) (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (embedCtx Γ) (embedTy t) :=
  reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw)
    (mapComp tlAuthPrim c : Comp pqAtomicOps pqAuthPrimIface (embedCtx Γ) (embedTy t))

/-- Exact extra time of `ckC`. -/
@[reducible, expose] noncomputable def ckX {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) : ℕ :=
  exactX (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw))
    (auCkAns w hw) (pqAuthEMF w) (pqECNatAuthPrimG w hw authAnsCap) (ckC w hw c) ρ

/-- Guarded support of `ckC`. -/
@[reducible, expose] def ckSupp (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (c : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) : Set (embedTy t).denote :=
  gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (auCkAns w hw)
    (wireEval (ckC w hw c) ρ)

variable {w : ℕ} (hw : 0 < w)

/-! ## §2. Step combinators -/

theorem ckX_ret {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (e : Expr pqxdhOps Γ t) (ρ : Env (embedCtx Γ)) :
    ckX hw (.ret e) ρ = exprExtra (pqAuthEMF w) (mapExpr e) ρ :=
  rfl

theorem ckX_bind_le {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t u : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (k : Comp pqxdhOps pqPrimIface (t :: Γ) u)
    (ρ : Env (embedCtx Γ)) {B₁ B₂ : ℕ} (hc : ckX hw c ρ ≤ B₁)
    (hk : ∀ x ∈ ckSupp w hw c ρ, ckX hw k (.cons x ρ) ≤ B₂) :
    ckX hw (.bind c k) ρ ≤ B₁ + B₂ :=
  exactX_bind_le _ _ _ (ckC w hw c) (ckC w hw k) ρ hc hk

theorem ckX_bind_ret {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t u : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr pqxdhOps Γ t) (k : Comp pqxdhOps pqPrimIface (t :: Γ) u) (ρ : Env (embedCtx Γ)) :
    ckX hw (.bind (.ret e) k) ρ =
      exprExtra (pqAuthEMF w) (mapExpr e) ρ + ckX hw k (.cons ((mapExpr e).eval ρ) ρ) :=
  exactX_bind_ret _ _ _ (mapExpr e) (ckC w hw k) ρ

theorem ckX_bind_ret_le {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t u : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr pqxdhOps Γ t) (k : Comp pqxdhOps pqPrimIface (t :: Γ) u) (ρ : Env (embedCtx Γ))
    (h0 : exprExtra (pqAuthEMF w) (mapExpr e) ρ = 0) {B : ℕ}
    (hk : ckX hw k (.cons ((mapExpr e).eval ρ) ρ) ≤ B) :
    ckX hw (.bind (.ret e) k) ρ ≤ B := by
  rw [ckX_bind_ret hw, h0, Nat.zero_add]
  exact hk

theorem ckX_mapM_le {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {α β : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (K : ℕ) (l : Expr pqxdhOps Γ (.list α))
    (f : Comp pqxdhOps pqPrimIface (α :: Γ) β) (ρ : Env (embedCtx Γ)) {Bf : ℕ}
    (hf : ∀ x ∈ ((mapExpr l).eval ρ).take K, ckX hw f (.cons x ρ) ≤ Bf) :
    ckX hw (.mapM K l f) ρ ≤ exprExtra (pqAuthEMF w) (mapExpr l) ρ + K * Bf :=
  exactX_mapM_le _ _ _ K (mapExpr l) (ckC w hw f) ρ hf

theorem ckX_ite {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (b : Expr pqxdhOps Γ .bool)
    (c d : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) :
    ckX hw (.ite b c d) ρ =
      exprExtra (pqAuthEMF w) (mapExpr b) ρ +
        (if (mapExpr b).eval ρ then ckX hw c ρ else ckX hw d ρ) :=
  rfl

theorem ckX_sampleBool {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (ρ : Env (embedCtx Γ)) :
    ckX hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim .bool) ρ = 6 := by
  change 0 + (pqECNatAuthPrimG w hw authAnsCap).sampX _ _ = 6
  exact (Nat.zero_add _).trans (pqECNatReSampG_sampX _ _ _ rfl _ _ _ _)

theorem ckX_sampleIndex {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (N : ℕ)
    (ρ : Env (embedCtx Γ)) :
    ckX hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim (.index N)) ρ = 6 := by
  change 0 + (pqECNatAuthPrimG w hw authAnsCap).sampX _ _ = 6
  exact (Nat.zero_add _).trans (pqECNatReSampG_sampX _ _ _ rfl _ _ _ _)

theorem ckSupp_bind {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t u : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (k : Comp pqxdhOps pqPrimIface (t :: Γ) u)
    (ρ : Env (embedCtx Γ)) {y : (embedTy u).denote} (hy : y ∈ ckSupp w hw (.bind c k) ρ) :
    ∃ x ∈ ckSupp w hw c ρ, y ∈ ckSupp w hw k (.cons x ρ) :=
  mem_gsupp_bind hy

theorem ckSupp_ret {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (e : Expr pqxdhOps Γ t)
    (ρ : Env (embedCtx Γ)) {y : (embedTy t).denote} (hy : y ∈ ckSupp w hw (.ret e) ρ) :
    y = (mapExpr e).eval ρ :=
  mem_gsupp_pure hy

private theorem gsupp_mapML_forall' {Sg : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface Sg T}
    {A : AnsPred I} {α β : Type}
    (P : α → Prop) (Q : β → Prop)
    (f : α → OracleComp (unifSpec + Computational.Proofs.WordRAM.Compile.Interface.wireSpec I) β)
    (hf : ∀ x, P x → ∀ y ∈ gsupp I A (f x), Q y) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) →
      ∀ ys ∈ gsupp I A (_root_.ReductionDsl.mapML f xs), ∀ y ∈ ys, Q y
  | [], _, ys, hys, y, hy => by
      simp only [_root_.ReductionDsl.mapML] at hys
      rw [mem_gsupp_pure hys] at hy
      cases hy
  | x :: xs, hxs, ys, hys, y, hy => by
      simp only [_root_.ReductionDsl.mapML] at hys
      obtain ⟨hd, hhd, h1⟩ := mem_gsupp_bind hys
      obtain ⟨tl, htl, h2⟩ := mem_gsupp_bind h1
      rw [mem_gsupp_pure h2] at hy
      rcases List.mem_cons.mp hy with hyeq | hy'
      · subst hyeq
        exact hf x (hxs x List.mem_cons_self) y hhd
      · exact gsupp_mapML_forall' P Q f hf xs (fun z hz => hxs z (List.mem_cons_of_mem x hz))
          tl htl y hy'

theorem ckSupp_mapM_forall {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {α β : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (K : ℕ)
    (l : Expr pqxdhOps Γ (.list α)) (f : Comp pqxdhOps pqPrimIface (α :: Γ) β)
    (ρ : Env (embedCtx Γ)) (Q : (embedTy β).denote → Prop)
    (hf : ∀ x, ∀ y ∈ ckSupp w hw f (.cons x ρ), Q y)
    {ys : List (embedTy β).denote} (hys : ys ∈ ckSupp w hw (.mapM K l f) ρ) :
    ∀ y ∈ ys, Q y :=
  gsupp_mapML_forall' (fun _ => True) Q (fun x => wireEval (ckC w hw f) (.cons x ρ))
    (fun x _ => hf x) (((mapExpr l).eval ρ).take K) (fun _ _ => trivial) ys hys

/-! ## §3. Queries -/

theorem ckX_pow8_le {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (hw192 : w ≤ 192) (e : Expr pqxdhOps Γ (B 32)) (ρ : Env (embedCtx Γ)) {L : ℕ}
    (he : ((mapExpr e).eval ρ : Bytes).length ≤ L) :
    ckX hw (queryPrim .pow8 e) ρ ≤
      exprExtra (pqAuthEMF w) (mapExpr e) ρ + (441 * L + 8937000) := by
  change exprExtra (pqAuthEMF w) (mapExpr e) ρ +
    (pqECNatAuthPrimG w hw authAnsCap).queryX (.inl .pow8) ((mapExpr e).eval ρ) ≤ _
  refine Nat.add_le_add_left ?_ _
  have hq := pqECNatReSampG_queryX_bits_le w hw (pqBaseSampFn w hw) rfl
    (Computational.Proofs.WordRAM.Native.PqQuerySer.pqAuthPrimQuerySer hw)
    (auAuthPrimCapG authAnsCap) (.inl .pow8) ((mapExpr e).eval ρ)
  have hcap : auAuthPrimCapG authAnsCap (.inl .pow8) = 2 ^ 17 := rfl
  have henc : (BitCodec.encode (pqAuthPrimAnsBridge.toQ (.inl .pow8) ((mapExpr e).eval ρ))).length ≤
      10 + (9 * L + 1) := by
    change (BitCodec.encode (3 : Nat) ++ BitCodec.encode ((mapExpr e).eval ρ : Bytes)).length ≤ _
    rw [List.length_append, Computational.Proofs.WordRAM.Native.PqLay.bytes_encode_length]
    have h3 : (BitCodec.encode (3 : Nat)).length ≤ 10 :=
      Computational.Proofs.WordRAM.Native.PqQuerySer.ptagIdx_encode_len_le .pow8
    omega
  refine le_trans hq ?_
  rw [hcap]
  omega

theorem ckX_x25519Base_le {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (hw192 : w ≤ 192) (e : Expr pqxdhOps Γ (B 32)) (ρ : Env (embedCtx Γ)) {L : ℕ}
    (he : ((mapExpr e).eval ρ : Bytes).length ≤ L) :
    ckX hw (queryPrim .x25519Base e) ρ ≤
      exprExtra (pqAuthEMF w) (mapExpr e) ρ + (441 * L + 8937000) := by
  change exprExtra (pqAuthEMF w) (mapExpr e) ρ +
    (pqECNatAuthPrimG w hw authAnsCap).queryX (.inl .x25519Base) ((mapExpr e).eval ρ) ≤ _
  refine Nat.add_le_add_left ?_ _
  have hq := pqECNatReSampG_queryX_bits_le w hw (pqBaseSampFn w hw) rfl
    (Computational.Proofs.WordRAM.Native.PqQuerySer.pqAuthPrimQuerySer hw)
    (auAuthPrimCapG authAnsCap) (.inl .x25519Base) ((mapExpr e).eval ρ)
  have hcap : auAuthPrimCapG authAnsCap (.inl .x25519Base) = 2 ^ 17 := rfl
  have henc : (BitCodec.encode (pqAuthPrimAnsBridge.toQ (.inl .x25519Base) ((mapExpr e).eval ρ))).length ≤
      10 + (9 * L + 1) := by
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode ((mapExpr e).eval ρ : Bytes)).length ≤ _
    rw [List.length_append, Computational.Proofs.WordRAM.Native.PqLay.bytes_encode_length]
    have h3 : (BitCodec.encode (1 : Nat)).length ≤ 10 :=
      Computational.Proofs.WordRAM.Native.PqQuerySer.ptagIdx_encode_len_le .x25519Base
    omega
  refine le_trans hq ?_
  rw [hcap]
  omega

/-! ## §4. Answer lengths -/

theorem ckSupp_pow8_len {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr pqxdhOps Γ (B 32)) (ρ : Env (embedCtx Γ))
    (y : Bytes) (hy : y ∈ ckSupp w hw (queryPrim .pow8 e) ρ) : y.length ≤ 14563 := by
  have hA := gsupp_query_inr_subset (auCkAns w hw) (.inl .pow8) _ hy
  have h1 := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach.sEnc_pbytes_len 32 y
  change (layEnc (S := pqAtomicSig) sEnc (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32) y).length ≤
    auAuthPrimCapG authAnsCap (.inl .pow8) at hA
  simp only [Computational.Proofs.WordRAM.Native.PqLay.pbLay, layEnc, auAuthPrimCapG,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG] at hA
  omega

theorem ckSupp_x25519Base_len {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr pqxdhOps Γ (B 32)) (ρ : Env (embedCtx Γ))
    (y : Bytes) (hy : y ∈ ckSupp w hw (queryPrim .x25519Base e) ρ) : y.length ≤ 14563 := by
  have hA := gsupp_query_inr_subset (auCkAns w hw) (.inl .x25519Base) _ hy
  have h1 := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach.sEnc_pbytes_len 32 y
  change (layEnc (S := pqAtomicSig) sEnc (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32) y).length ≤
    auAuthPrimCapG authAnsCap (.inl .x25519Base) at hA
  simp only [Computational.Proofs.WordRAM.Native.PqLay.pbLay, layEnc, auAuthPrimCapG,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG] at hA
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX
