/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge

/-!
# `Auth.gdh` T-arm DynX infrastructure on `canonAuTGdhR` (`AuthGdhDynXArms`)

Untrusted, proof-side only.

This file targets `CanonAuFuelsT.canonAuTGdhR`, which is
`reSampR (pqBaseSampFn w hw) (canonKiTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))`.

§1 defines the answer predicates `auTGdhAns` and `auTGdhShortAns` that the L1 consumer uses.

§2 proves the generic `compFitsW` transfer through `reSampC f (canonKiTruncC W c)` for **native
`pqAuthSigAndDdhIface`** computations `c`. It covers all four tag classes, including the
`FirstMsgPTag` tags that `canonKiTruncC` leaves untouched. This complements
`CanonKiTruncFitsW.compFitsW_canonKiTruncReSamp_gen`, which only covers `pqSigDdhToAuthC`
images (non-root tags).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthPTagQuery_fitsW_raw
  canonAuthPTagQuery_gsupp_raw canonAuthSigDdhTag nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonWidths
  canonAuthPTag canonAuthSigDdhQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (compFitsW_reSampC gsupp_coins_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (KiTruncTag truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (exprFitsW_truncE
  kiTruncLeafHyp_nativeAnsAG_decl layEnc_truncVal_le_of_layNoNat truncE_eval_eq_truncVal truncVal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthSigDdhArgLen CompSim.fitsW_args
  WidenRoom compSim_mapQueryComp_inL exprFitsW_widenPBE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)

/-! ## 1. Answer predicates and side conditions used by the L1 consumer -/

section Defs

open _root_.MainSecurity (RAMWidthOK RAMWordWindow ShortAnsAt)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Security.RAM (authWireMin)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO pqChalAnsBudget
  pqxdhRAMTimeMin)

/-- `UnboundedAuthSide` without the `n ≤ ramWireMax` conjunct. -/
@[expose] def AuthGdhSideNoWireMax (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop :=
  RAMWordWindow w ∧ authWireMin ≤ n ∧ SetupFits32 S ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)

/-- Per-tag capped answer predicate on the re-sampled `Auth.gdh` T-arm interface `kiSdJ`. -/
@[expose] def auTGdhAns (w : ℕ) (hw0 : 0 < w) : AnsPred (kiSdJ w hw0) :=
  nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0))
    (auAuthSigDdhCapG authAnsCap)

/-- `auTGdhAns` conjoined with the challenger answer-bit budget `pqChalAnsBudget`. -/
@[expose] def auTGdhShortAns (w : ℕ) (hw0 : 0 < w) : AnsPred (kiSdJ w hw0) :=
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  fun g x y =>
    ShortAnsAt (wireSpec (kiSdJ w hw0))
      (pqChalAnsBudget ∘ (kiSdWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      auTGdhAns w hw0 g x y

end Defs

/-! ## 2. `compFitsW` transfer through `reSampC f (canonKiTruncC W c)` for native auth comps -/

section AuthTruncTransfer

variable (W : CanonWidths) (capG : pqAuthSigAndDdhIface.Tag → ℕ)

/-- `canonAuthSigDdhQuery` gsupp transfer under per-tag `nativeAnsAG` (re-proved here because the
`CanonAuthLeafOK` copy is private). -/
theorem canonAuthSigDdhQuery_gsupp_leafG
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) :
    gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
        (wireEval (canonAuthSigDdhQuery W g e) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
        (wireEval (.query g e) ρ) := by
  rcases g with t0 | (m | ⟨⟩)
  · exact canonAuthPTagQuery_gsupp_raw pqAuthSigDdhAnsBridge W capG Sum.inl
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
      (fun t' e' ρ'' y hy =>
        gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
          (nativeAnsAG pqAuthSigDdhAnsBridge capG) (Sum.inl t') (e'.eval ρ'') hy)
      (fun t' e' ρ'' y hy =>
        mem_gsupp_query (I := pqAuthSigAndDdhIface)
          (nativeAnsAG pqAuthSigDdhAnsBridge capG) (Sum.inl t') (e'.eval ρ'') y hy)
      (fun t' => hCap (Sum.inl t')) t0 hg e ρ
  · intro y hy
    exact mem_gsupp_query (I := pqAuthSigAndDdhIface)
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) (Sum.inr (Sum.inl m)) (e.eval ρ) y
      (le_trans (gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
        (nativeAnsAG pqAuthSigDdhAnsBridge capG) (Sum.inr (Sum.inl W.sig)) _ hy)
        (hCap (Sum.inr (Sum.inl m))))
  · intro y hy; exact hy

/-- `canonAuthSigDdhQuery` `compFitsW` transfer under per-tag `nativeAnsAG`. -/
theorem canonAuthSigDdhQuery_fitsW_leafG
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {w N : ℕ} (hN : WidenRoom w N)
    (hCapRoom : ∀ t : AuthPTag, WidenRoom w (capG (.inl (canonAuthPTag W t)) / 9))
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ)
    (hqg : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuthSigDdhArgLen N)
      (.query g e) ρ)
    (hf : compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) (.query g e) ρ) :
    compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) (canonAuthSigDdhQuery W g e) ρ := by
  rcases g with t0 | (m | ⟨⟩)
  · exact canonAuthPTagQuery_fitsW_raw pqAuthSigDdhAnsBridge W capG Sum.inl hN
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
      (fun t' e' ρ'' he' hy => ⟨he', hy⟩)
      (fun t' e' ρ'' hf' => hf')
      (fun t' e' ρ'' y hy =>
        gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
          (nativeAnsAG pqAuthSigDdhAnsBridge capG) (Sum.inl t') (e'.eval ρ'') hy)
      (fun t' => hCap (Sum.inl t')) hCapRoom t0 hg e ρ hqg hf
  · exact ⟨exprFitsW_widenPBE hN hg e ρ hf.1 hqg, fun y hy =>
      hf.2 y (le_trans hy (hCap (Sum.inr (Sum.inl m))))⟩
  · exact hf

/-- `AuthSigDdhArgLen B` extended with byte-length caps `≤ B` on `.isCanonical` (`pk`) and
`.ddh` (`(u, v, z)`), matching the 32B input-length guards in `canonAuTruncQuery`. -/
@[expose] def AuTruncArgLen (B : ℕ) :
    (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop
  | .inl (.inl .isCanonical), x => x.length ≤ B
  | .inr (.inr ()), (u, (v, z)) => u.length ≤ B ∧ v.length ≤ B ∧ z.length ≤ B
  | g, x => AuthSigDdhArgLen B g x

theorem auTruncArgLen_to_authSigDdhArgLen {B : ℕ} (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (h : AuTruncArgLen B g x) :
    AuthSigDdhArgLen B g x := by
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt <;> first | exact h | exact trivial
  · exact h
  · exact h
  · exact trivial

private theorem boolLay_len :
    ∀ (L : Computational.Proofs.WordRAM.Native.Layout.Lay (S := pqAtomicSig) .bool)
      (b1 b2 : Bool),
      (Computational.Proofs.WordRAM.Native.Layout.layEnc (sEnc (S := pqAtomicSig)) L b1).length =
      (Computational.Proofs.WordRAM.Native.Layout.layEnc (sEnc (S := pqAtomicSig)) L b2).length
  | .bool, _, _ => by simp [Computational.Proofs.WordRAM.Native.Layout.layEnc]
  | .tag (.one L'), b1, b2 => by
      simp [Computational.Proofs.WordRAM.Native.Layout.layEnc,
        Computational.Proofs.WordRAM.Native.Layout.TagLay.idx,
        Computational.Proofs.WordRAM.Native.Layout.tagPay, boolLay_len L' b1 b2]

/-- `canonAuTruncQuery` gsupp transfer under per-tag `nativeAnsAG` (all four tag classes). -/
theorem canonKiTruncQuery_gsupp_leafG
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) :
    gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
        (wireEval (canonAuTruncQuery W g e) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
        (wireEval (.query g e) ρ) := by
  have trunc_sub : ∀ (hk : KiTruncTag g),
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
          (wireEval (truncQ (canonAuthSigDdhQuery W g e)) ρ) ⊆
        gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
          (wireEval (.query g e) ρ) := by
    intro _ z hz
    obtain ⟨y, hy, hz'⟩ := mem_gsupp_bind hz
    have hzeq : z = truncVal (pqAuthSigAndDdhIface.cod g) y := by
      have hp := mem_gsupp_pure hz'
      rw [truncE_eval_eq_truncVal] at hp
      exact hp
    subst hzeq
    have hy' := canonAuthSigDdhQuery_gsupp_leafG W capG hCap g hg e ρ hy
    have hA := gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) g (e.eval ρ) hy'
    exact mem_gsupp_query (I := pqAuthSigAndDdhIface)
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) g (e.eval ρ) _
      (le_trans (layEnc_truncVal_le_of_layNoNat _ (pqAuthSigDdhAnsBridge.noNat g) y) hA)
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt with
    | isCanonical =>
      intro z hz
      dsimp only [canonAuTruncQuery, wireEval] at hz
      obtain ⟨x, hx, hz1⟩ := mem_gsupp_bind hz
      obtain rfl := mem_gsupp_pure hx
      obtain ⟨ok, hok, hz2⟩ := mem_gsupp_bind hz1
      obtain rfl := mem_gsupp_pure hok
      obtain ⟨y0, hy0, hz3⟩ := mem_gsupp_bind hz2
      obtain rfl := mem_gsupp_pure hz3
      let gCan : pqAuthSigAndDdhIface.Tag := Sum.inl (Sum.inl .isCanonical)
      have hA := gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
        (nativeAnsAG pqAuthSigDdhAnsBridge capG) gCan _ hy0
      exact mem_gsupp_query (I := pqAuthSigAndDdhIface)
        (nativeAnsAG pqAuthSigDdhAnsBridge capG) gCan (e.eval ρ) _
        (le_of_eq_of_le (boolLay_len (pqAuthSigDdhAnsBridge.codLay gCan) _ y0) hA)
    | _ => exact trunc_sub trivial
  · exact canonAuthSigDdhQuery_gsupp_leafG W capG hCap _ hg e ρ
  · exact trunc_sub trivial
  · intro z hz
    dsimp only [canonAuTruncQuery, wireEval] at hz
    obtain ⟨x, hx, hz1⟩ := mem_gsupp_bind hz
    obtain rfl := mem_gsupp_pure hx
    obtain ⟨ok, hok, hz2⟩ := mem_gsupp_bind hz1
    obtain rfl := mem_gsupp_pure hok
    obtain ⟨y0, hy0, hz3⟩ := mem_gsupp_bind hz2
    obtain rfl := mem_gsupp_pure hz3
    let gDdh : pqAuthSigAndDdhIface.Tag := Sum.inr (Sum.inr ())
    have hA := gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) gDdh _ hy0
    exact mem_gsupp_query (I := pqAuthSigAndDdhIface)
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) gDdh (e.eval ρ) _
      (le_of_eq_of_le (boolLay_len (pqAuthSigDdhAnsBridge.codLay gDdh) _ y0) hA)

/-- `canonAuTruncQuery` `compFitsW` transfer under per-tag `nativeAnsAG` (all four tag classes). -/
theorem canonKiTruncQuery_fitsW_leafG
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {w N : ℕ} (hN4 : 4 ≤ N) (hN : WidenRoom w N)
    (hCapRoom : ∀ t : AuthPTag, WidenRoom w (capG (.inl (canonAuthPTag W t)) / 9))
    (hCapF : ∀ g, KiTruncTag g → Fits w (capG g))
    (hCapR : ∀ g, KiTruncTag g → WidenRoom w (capG g / 9))
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ)
    (hqg : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuTruncArgLen N)
      (.query g e) ρ)
    (hf : compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) (.query g e) ρ) :
    compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) (canonAuTruncQuery W g e) ρ := by
  have hqg0 : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuthSigDdhArgLen N)
      (.query g e) ρ := auTruncArgLen_to_authSigDdhArgLen g (e.eval ρ) hqg
  have H := kiTruncLeafHyp_nativeAnsAG_decl W (w := w) capG (fun g _ => hCap g) hCapF hCapR
  have hC := canonAuthSigDdhQuery_fitsW_leafG W capG hCap hN hCapRoom g hg e ρ hqg0 hf
  have pbFits : ∀ {bs : _root_.SignalPqxdh.Bytes}, bs.length ≤ N →
      Computational.Proofs.WordRAM.Compile.Interface.ValFitsW (S := pqAtomicSig) w sEnc
        (_root_.SignalPqxdh.Costed.PB 32) bs := by
    intro bs hl
    show Fits w (sEnc (S := pqAtomicSig) (.pbytes 32) bs).length
    rw [Computational.Proofs.WordRAM.Form1.ByteRange.sEnc_pbytes_length]
    exact lt_of_le_of_lt (by omega) hN.2
  have pbLenFits : ∀ {Γ' : List (Ty pqAtomicSig)}
      (a : Expr pqAtomicOps Γ' (_root_.SignalPqxdh.Costed.PB 32)) (ρ' : Env Γ'),
      Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w sEnc a ρ' →
      (a.eval ρ').length ≤ N →
      Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w sEnc
        (Expr.op (O := pqAtomicOps) (.pbytesLen 32) a) ρ' := by
    intro Γ' a ρ' ha hl
    refine ⟨ha, ?_, lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hN.1⟩
    · change Fits w (a.eval ρ').length
      exact lt_of_le_of_lt (by omega) hN.2
    · change ((a.eval ρ').length + 31) / 32 + 1 +
          (_root_.ReductionDsl.bits (a.eval ρ').length / 256 + 1) + 1 ≤
        2 * ((N + 31) / 32 + 1) + 1
      have hbits : _root_.ReductionDsl.bits (a.eval ρ').length ≤ (a.eval ρ').length + 1 :=
        Nat.add_le_add_right (Nat.log_le_self 2 _) 1
      omega
  have z0Fits : ∀ {Γ' : List (Ty pqAtomicSig)} (ρ' : Env Γ'),
      Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w sEnc
        (Expr.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit) ρ' := by
    intro Γ' ρ'
    refine ⟨trivial, pbFits (Nat.zero_le _), lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hN.1⟩
    have hio0 : pqAtomicOps.ioW (.pbytesLit 32 []) () ≤ 2 := by decide
    exact (Nat.add_le_add_right hio0 1).trans (by omega)
  have fits32 : Fits w 32 := lt_of_le_of_lt (by omega) hN.2
  have trunc_step : ∀ (hk : KiTruncTag g),
      compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG)
        (truncQ (canonAuthSigDdhQuery W g e)) ρ := by
    intro hk
    obtain ⟨B, hB, hM⟩ := H.leaf_room g hk
    refine ⟨hC, fun y hy => ?_⟩
    have hyA : nativeAnsAG pqAuthSigDdhAnsBridge capG g (e.eval ρ) y :=
      gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
        (nativeAnsAG pqAuthSigDdhAnsBridge capG) g (e.eval ρ)
        (canonAuthSigDdhQuery_gsupp_leafG W capG hCap g hg e ρ hy)
    exact ⟨H.val_fits g hk _ y hyA,
      exprFitsW_truncE hB _ (.var .zero) (.cons y ρ) trivial (hM _ y hyA)⟩
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt with
    | isCanonical =>
      dsimp only [canonAuTruncQuery]
      refine ⟨hf.1, fun x hx => ?_⟩
      obtain rfl := mem_gsupp_pure hx
      refine ⟨pbFits hqg, ⟨pbLenFits .v0 (.cons (e.eval ρ) ρ) trivial hqg, fits32⟩, fun ok hok => ?_⟩
      obtain rfl := mem_gsupp_pure hok
      refine ⟨trivial, ⟨⟨trivial, ?_⟩, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩
      split_ifs
      · exact trivial
      · exact z0Fits _
    | _ => exact trunc_step trivial
  · exact hC
  · exact trunc_step trivial
  · dsimp only [canonAuTruncQuery]
    refine ⟨hf.1, fun t ht => ?_⟩
    obtain rfl := mem_gsupp_pure ht
    refine ⟨⟨pbFits hqg.1, pbFits hqg.2.1, pbFits hqg.2.2⟩,
      ⟨⟨pbLenFits (.fst .v0) (.cons (e.eval ρ) ρ) trivial hqg.1, fits32⟩,
       ⟨pbLenFits (.fst (.snd .v0)) (.cons (e.eval ρ) ρ) trivial hqg.2.1, fits32⟩⟩,
      fun ok hok => ?_⟩
    obtain rfl := mem_gsupp_pure hok
    refine ⟨trivial, ⟨⟨trivial, ?_⟩, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩
    split_ifs
    · exact trivial
    · exact ⟨z0Fits _, z0Fits _, trivial⟩

/-- **Generic `compFitsW` transfer through `reSampC f (canonAuTruncC W c)`** for a native
`pqAuthSigAndDdhIface` computation `c` under per-tag `nativeAnsAG pqAuthSigDdhAnsBridge capG`. -/
theorem compFitsW_canonKiTruncReSamp_authG (f : SampFn pqAuthSigAndDdhIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {w N : ℕ} (hN4 : 4 ≤ N) (hN : WidenRoom w N)
    (hCapRoom : ∀ t : AuthPTag, WidenRoom w (capG (.inl (canonAuthPTag W t)) / 9))
    (hCapF : ∀ g, KiTruncTag g → Fits w (capG g))
    (hCapR : ∀ g, KiTruncTag g → WidenRoom w (capG g / 9))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hR : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuTruncArgLen N) c ρ)
    (hc : compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c ρ) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface f) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG)
      (reSampC f (canonAuTruncC W c)) ρ := by
  rw [nativeAnsAG_reSamp_eq]
  refine compFitsW_reSampC f hfs w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) _ ρ ?_
  exact CompSim.fitsW_args
    (L := fun {Γ} {t} (c c' : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) =>
      (∀ ρ : Env Γ, gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
          (wireEval c' ρ) ⊆
        gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ)) ∧
      (∀ ρ : Env Γ, compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuTruncArgLen N) c ρ →
        compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c ρ →
        compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c' ρ))
    w sEnc _ _ (AuTruncArgLen N) (fun _ _ hl => hl.1) (fun _ _ hl => hl.2)
    (compSim_mapQueryComp_inL (fun g e => canonAuTruncQuery W g e) _
      (fun s e => ⟨fun ρ' y hy => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset hy),
        fun _ _ hf => hf⟩)
      (fun g hg e =>
        ⟨fun ρ' => canonKiTruncQuery_gsupp_leafG W capG hCap g hg e ρ',
         fun ρ' hqg hf =>
          canonKiTruncQuery_fitsW_leafG W capG hCap hN4 hN hCapRoom hCapF hCapR g hg e ρ' hqg hf⟩)
      c hR) ρ hq hc

end AuthTruncTransfer

/-! ## 3. `TyLev` shapes on `a1g2ShadowStTy` and `CheckPostGen` certificates -/

section GdhCerts

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen CheckPostGen EnvLevShp TyLev
  auSigQShp auSigRespShp auSigSimShp auSigStShp checkCompPost tyLevConst)

/-- Explicit O(1) post-fixed-point `TyLev` shape on `a1g2ShadowStTy`: the `a1g2StTy` component is
`((params, fgSim), ctr)` with `params` at `32` bytes, `fgSim` and the shadow aux reusing the
`Auth.sig` shapes `auSigSimShp` / `auSigStShp.2`. -/
@[expose] def auGdhStShp : TyLev a1g2ShadowStTy :=
  (((tyLevConst (BLen.const 32) _, auSigSimShp), tyLevConst (BLen.const 0) _), auSigStShp.2)

/-- `handle` output shape `(resp, st)`. -/
@[expose] def auGdhHdlPostShp :
    TyLev (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
      a1g2ShadowStTy) :=
  (auSigRespShp, auGdhStShp)

/-- `init` input shape on the clamped `(u, v)` pair. -/
@[expose] def auGdhInShp : EnvLevShp [.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)] :=
  .cons (⟨200000, 0, 0, 0, 1⟩, ⟨200000, 0, 0, 0, 1⟩) .nil

/-- `finish` output shape (`PB 32`). -/
@[expose] def auGdhFinShp : TyLev (_root_.ReductionDsl.PB 32) := ⟨100000, 0, 0, 0, 1⟩

theorem auGdh_cert_finish (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auGdhStShp (.cons () .nil))
      (clampIn1 (a1g2KindProgH S b)).finish auGdhFinShp = true := by
  kernel_rfl

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1gArm_initPrin
  a1gArm_corrupt a1gArm_genOPK a1gArm_recv a1gArm_roQuery a1gArm_revealDh a1gArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_sendH
  a1gArm_genSPKH a1gArm_roRootQueryH)
theorem auGdh_cert_arm1 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_initPrin (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm2 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_corrupt (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm3 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_genSPKH (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm4 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_genOPK (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm5 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) true) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm6 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) false) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm7 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) true) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm8 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) false) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm9 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_roQuery (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm10 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm11 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_revealDh (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

theorem auGdh_cert_arm12 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auGdhStShp (.cons auSigQShp .nil)))
      (a1gArm_registerKey (AuthKindFuels.ofBudget S b)) auGdhHdlPostShp = true := by
  kernel_rfl

/-- `CheckPostGen` across `dispatchAuthQ` on `a1g2ShadowStTy` (the `Auth.gdh` analogue of
`AuthSigValLev.checkPostGen_dispatchAuthQ`). -/
theorem checkPostGen_dispatchAuthQ_gdh {spqrSendCap : ℕ} {tight : Bool}
    {out : Ty pqAtomicSig} {stShp : TyLev a1g2ShadowStTy}
    {qShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy}
    {post : TyLev out}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (h1 : CheckPostGen spqrSendCap tight (.cons qShp.1 (.cons stShp (.cons qShp .nil))) a1 post)
    (h2 : CheckPostGen spqrSendCap tight (.cons qShp.2.1 (.cons stShp (.cons qShp .nil))) a2 post)
    (h3 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.1 (.cons stShp (.cons qShp .nil))) a3 post)
    (h4 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.1 (.cons stShp (.cons qShp .nil))) a4 post)
    (h5 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a5 post)
    (h6 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a6 post)
    (h7 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a7 post)
    (h8 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a8 post)
    (h9 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a9 post)
    (h10 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a10 post)
    (h11 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a11 post)
    (h12 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.2.2.2 (.cons stShp (.cons qShp .nil))) a12 post) :
    CheckPostGen spqrSendCap tight (.cons stShp (.cons qShp .nil))
      (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) post := by
  dsimp only [dispatchAuthQ]
  refine .caseSum rfl h1 (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ ?_))))))))))
  · exact h2.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h3.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h4.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h5.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h6.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h7.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h8.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h9.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h10.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h11.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h12.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)

/-- `CheckPostGen` for the whole `a1g2KindProgH` `handle` at `auGdhStShp` / `auSigQShp`. -/
theorem auGdh_checkPostGen_handle (S : Setup) (b : QueryBudget) :
    CheckPostGen 932068 false (.cons auGdhStShp (.cons auSigQShp .nil))
      (clampIn1 (a1g2KindProgH S b)).handle auGdhHdlPostShp :=
  checkPostGen_dispatchAuthQ_gdh
    (.leaf (auGdh_cert_arm1 S b)) (.leaf (auGdh_cert_arm2 S b)) (.leaf (auGdh_cert_arm3 S b))
    (.leaf (auGdh_cert_arm4 S b)) (.leaf (auGdh_cert_arm5 S b)) (.leaf (auGdh_cert_arm6 S b))
    (.leaf (auGdh_cert_arm7 S b)) (.leaf (auGdh_cert_arm8 S b)) (.leaf (auGdh_cert_arm9 S b))
    (.leaf (auGdh_cert_arm10 S b)) (.leaf (auGdh_cert_arm11 S b)) (.leaf (auGdh_cert_arm12 S b))

end GdhCerts

/-! ## 4. Indexed reachable-state invariant

`AuTGdhStOK S b q_cap N s`: the state has the O(1) `auGdhStShp` byte shape (at wire level
`q_cap / 9`) and every `.nat` / list length is at most `N`. `init` lands at `auTGdhN0`, each `handle`
step raises the index by `auTGdhD`. Both are literal program measures; their linear bounds in the
budget are proved separately (`auTGdh_fits_of_side`). -/

section StInv

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (NatLN ValLev compDelta sumCapsComp)

/-- Sum of all `Setup` index ranges (bounds every `Fin` index carried by an `AuthQuery`). -/
@[expose] def auTGdhSetupSum (S : Setup) : ℕ :=
  S.N_id + S.N_recv + S.N_opk + S.N_no_opk + S.N_send_opk + S.N_send_no_opk

/-- Per-`handle` growth of the `.nat` / list-length level. -/
@[expose] def auTGdhD (S : Setup) (b : QueryBudget) : ℕ :=
  compDelta (clampIn1 (a1g2KindProgH S b)).handle

/-- Base `.nat` / list-length level: `CheckPostGen.sound` slack plus all program caps. -/
@[expose] def auTGdhN0 (S : Setup) (b : QueryBudget) (q_cap : ℕ) : ℕ :=
  9000000000 + 10 * (q_cap / 9) + q_cap + auTGdhSetupSum S +
    sumCapsComp (clampIn1 (a1g2KindProgH S b)).init +
    compDelta (clampIn1 (a1g2KindProgH S b)).init +
    sumCapsComp (clampIn1 (a1g2KindProgH S b)).handle +
    sumCapsComp (clampIn1 (a1g2KindProgH S b)).finish

/-- Indexed reachable-state invariant. -/
@[expose] def AuTGdhStOK (S : Setup) (b : QueryBudget) (q_cap N : ℕ)
    (s : (a1g2KindProgH S b).σ.denote) : Prop :=
  ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhStShp s ∧ NatLN N a1g2ShadowStTy s

/-- `AuTGdhStOK` after `k` handle steps. -/
@[expose] def AuTGdhStOKAt (S : Setup) (b : QueryBudget) (q_cap k : ℕ)
    (s : (a1g2KindProgH S b).σ.denote) : Prop :=
  AuTGdhStOK S b q_cap (auTGdhN0 S b q_cap + k * auTGdhD S b) s

end StInv

/-! ## 5. Generic plumbing: `ValLev` monotonicity, gsupp transfer, auxiliary wide words -/

section Plumbing

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen TyLev ValLev)

/-- `ValLev` is monotone in all four levels. -/
theorem valLev_mono {L1 L2 L3 L4 L1' L2' L3' L4' : ℕ}
    (h1 : L1 ≤ L1') (h2 : L2 ≤ L2') (h3 : L3 ≤ L3') (h4 : L4 ≤ L4') :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) {v : t.denote},
      ValLev L1 L2 L3 L4 t sh v → ValLev L1' L2' L3' L4' t sh v
  | .base s, b, v, hv => by
      have hb : ∀ b : BLen, b.eval L1 L2 L3 L4 ≤ b.eval L1' L2' L3' L4' := fun b => by
        unfold BLen.eval
        have := Nat.mul_le_mul_left b.k1 h1
        have := Nat.mul_le_mul_left b.k2 h2
        have := Nat.mul_le_mul_left b.k3 h3
        have := Nat.mul_le_mul_left b.k4 h4
        omega
      cases s <;> simp only [ValLev] at hv ⊢ <;> first | exact hv | exact le_trans hv (hb _)
  | .unit, _, _, h => h
  | .bool, _, _, h => h
  | .nat, _, _, h => h
  | .opt _, _, none, _ => trivial
  | .opt t, sh, some _, h => valLev_mono h1 h2 h3 h4 t sh h
  | .prod t u, sh, _, h => ⟨valLev_mono h1 h2 h3 h4 t sh.1 h.1, valLev_mono h1 h2 h3 h4 u sh.2 h.2⟩
  | .sum t _, sh, .inl _, h => valLev_mono h1 h2 h3 h4 t sh.1 h
  | .sum _ u, sh, .inr _, h => valLev_mono h1 h2 h3 h4 u sh.2 h
  | .list t, sh, _, h => fun x hx => valLev_mono h1 h2 h3 h4 t sh (h x hx)
  | .tbl t, sh, _, h => fun i => valLev_mono h1 h2 h3 h4 t sh (h i)

/-- An auxiliary word width large enough for every `Fits` premise of `CheckPostGen.sound` whose
quantities are bounded by `M` (used only to extract the width-independent `ValLev` / `NatLN` /
`compQFit` conclusions). -/
theorem exists_bigW (M : ℕ) :
    ∃ w : ℕ, M < 2 ^ w ∧
      Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * (16 * (w + M) + 1) < 2 ^ w := by
  refine ⟨4 * (M + 100), ?_, ?_⟩
  · have h1 : M + 100 < 2 ^ (M + 100) := Nat.lt_two_pow_self
    have h2 : 2 ^ (M + 100) ≤ 2 ^ (4 * (M + 100)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hm : M + 100 < 2 ^ (M + 100) := Nat.lt_two_pow_self
    have h4 : (M + 100) ^ 4 < (2 ^ (M + 100)) ^ 4 := Nat.pow_lt_pow_left hm (by decide)
    rw [← pow_mul, mul_comm (M + 100) 4] at h4
    refine lt_of_le_of_lt ?_ h4
    unfold Computational.Proofs.WordRAM.Compile.Interface.opFitsK
    set m := M + 100 with hmdef
    have hMm : M ≤ m := by omega
    have h100 : 100 ≤ m := by omega
    have hA : 16 * (4 * m) * (16 * (4 * m + M) + 1) ≤ 5184 * (m * m) := by nlinarith
    have hB : 5184 * (m * m) ≤ m ^ 4 := by
      have : 10000 ≤ m * m := by nlinarith
      have : m ^ 4 = (m * m) * (m * m) := by ring
      nlinarith
    exact hA.trans hB

variable (W : CanonWidths) (capG : pqAuthSigAndDdhIface.Tag → ℕ)

/-- **gsupp transfer through `reSampC f (canonAuTruncC W c)`** for a native
`pqAuthSigAndDdhIface` computation `c` under per-tag `nativeAnsAG pqAuthSigDdhAnsBridge capG`. -/
theorem gsupp_canonKiTruncReSamp_authG (f : SampFn pqAuthSigAndDdhIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hR : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) :
    gsupp (reSampI pqAuthSigAndDdhIface f)
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG)
        (wireEval (reSampC f (canonAuTruncC W c)) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ) := by
  rw [nativeAnsAG_reSamp_eq]
  refine (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer.gsupp_reSampC_subset f hfs
    _ (canonAuTruncC W c) ρ).trans ?_
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp.gsupp_mapQueryComp_subset_in
    (fun g e => canonAuTruncQuery W g e) (AuthSigDdhTagInRange W)
    (nativeAnsAG pqAuthSigDdhAnsBridge capG) (nativeAnsAG pqAuthSigDdhAnsBridge capG)
    (fun g hg e ρ' => canonKiTruncQuery_gsupp_leafG W capG hCap g hg e ρ') c hR ρ

end Plumbing

/-! ## 5b. `AuTruncArgLen` from `CheckPostGen` + `envLevCapOk` -/

section TruncArgLen

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigQArgInv BLen CheckPostGen EnvLev
  EnvLev_cons EnvLevShp TyLev ValLev checkCompPost checkCompPostAux envLevCapOk envLevCapOk_cons
  evalCompLev evalCompLev_capOk evalCompLev_sound evalExprLev evalExprLev_capOk evalExprLev_sound
  qArgLevChk qArgLevChk_sound tyLevCapOk tyLevJoin tyLevLeB tyLevNormL4 valLev_mono_L123
  valLev_normL4 valLev_of_leB valLev_zero_of_normL4)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG)

private theorem bLen_eval_le_of_okCap {L1 L2 L3 L4 L : ℕ}
    (_h1 : L1 ≤ L) (_h2 : L2 ≤ L) (_h3 : L3 ≤ L) (h4 : L4 ≤ L) (hsum : L1 + L2 + L3 ≤ L4)
    {b : BLen} (hb : b.okCap = true) {n : ℕ} (hn : n ≤ b.eval L1 L2 L3 L4) :
    n ≤ 4000000 + 10 * L := by
  have hle := BLen.eval_le_of_leB (BLen.okCap_to_leB hb) L1 L2 L3 L4
  simp only [BLen.eval] at hle hn
  omega

private theorem authSigDdhArgLen_mono {B B' : ℕ} (hB : B ≤ B')
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (h : AuthSigDdhArgLen B g x) : AuthSigDdhArgLen B' g x := by
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt <;> first | exact le_trans h hB | exact trivial
  · cases ft with
    | spqrInitRecv _ _ => exact le_trans h hB
    | deriveMsgKeys _ => exact fun bs hbs => le_trans (h bs hbs) hB
    | aeadEnc _ _ _ | aeadDec _ _ _ => exact ⟨le_trans h.1 hB, le_trans h.2 hB⟩
    | _ => exact trivial
  · exact le_trans h hB
  · exact trivial

private theorem qArg_auTruncArgLen {L1 L2 L3 L4 L : ℕ}
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L) (hsum : L1 + L2 + L3 ≤ L4)
    (tight : Bool) (g : pqAuthSigAndDdhIface.Tag) (se : TyLev (pqAuthSigAndDdhIface.dom g))
    (x : (pqAuthSigAndDdhIface.dom g).denote)
    (hq : qArgLevChk tight g se = true) (hce : tyLevCapOk _ se = true)
    (hv : ValLev L1 L2 L3 L4 _ se x) :
    AuTruncArgLen (4000000 + 10 * L) g x := by
  have h0 := (qArgLevChk_sound hsum tight g se x hq hv).1
  have h0' := authSigDdhArgLen_mono (B' := 4000000 + 10 * L) (by omega) g x h0
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt with
    | isCanonical => exact bLen_eval_le_of_okCap h1 h2 h3 h4 hsum hce hv
    | _ => exact h0'
  · exact h0'
  · exact h0'
  · change (se.1.okCap && (se.2.1.okCap && se.2.2.okCap)) = true at hce
    simp only [Bool.and_eq_true] at hce
    exact ⟨bLen_eval_le_of_okCap h1 h2 h3 h4 hsum hce.1 hv.1,
      bLen_eval_le_of_okCap h1 h2 h3 h4 hsum hce.2.1 hv.2.1,
      bLen_eval_le_of_okCap h1 h2 h3 h4 hsum hce.2.2 hv.2.2⟩

theorem evalCompLev_truncArgLen {L1 L2 L3 L4 L spqrSendCap : ℕ}
    (hsCap : spqrSendCap ≤ 4000000) (hL : L ≤ 2 ^ 192)
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (hsum : L1 + L2 + L3 ≤ L4) (tight : Bool) {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) {sc : TyLev t} (ρ : Env Γ),
      evalCompLev spqrSendCap tight sh c = some sc →
      envLevCapOk sh = true →
      EnvLev L1 L2 L3 L4 sh ρ →
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuTruncArgLen (4000000 + 10 * L)) c ρ := by
  have hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194 := by omega
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intros; trivial
  | query g e =>
      intro sh sc ρ hc hcap hlev
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hq : qArgLevChk tight g se with _ | _
        · rw [hq] at hc; cases hc
        · exact qArg_auTruncArgLen h1 h2 h3 h4 hsum tight g se (e.eval ρ) hq
            (evalExprLev_capOk e sh hcap he) (evalExprLev_sound hL200 hsum e sh ρ he hlev)
  | bind c k ihc ihk =>
      intro sh sc ρ hc hcap hlev
      dsimp only [evalCompLev] at hc
      rcases hc0 : evalCompLev spqrSendCap tight sh c with _ | s0
      · rw [hc0] at hc; cases hc
      · rw [hc0] at hc; dsimp only at hc
        have hvc := (evalCompLev_sound hL200 hsum tight hSend hAll c sh ρ hc0 hlev).1
        have hcs0 := evalCompLev_capOk hsCap tight c sh hcap hc0
        exact ⟨ihc sh ρ hc0 hcap hlev,
          fun x hx => ihk (.cons s0 sh) (.cons x ρ) hc
            (envLevCapOk_cons hcs0 hcap) (EnvLev_cons (hvc x hx) hlev)⟩
  | ite b c d ihc ihd =>
      intro sh sc ρ hc hcap hlev
      dsimp only [evalCompLev] at hc
      rcases hb : evalExprLev sh b with _ | sb
      · rw [hb] at hc; cases hc
      · rcases hc1 : evalCompLev spqrSendCap tight sh c with _ | s1
        · rw [hb, hc1] at hc; cases hc
        · rcases hd1 : evalCompLev spqrSendCap tight sh d with _ | s2
          · rw [hb, hc1, hd1] at hc; cases hc
          · simp only [compQFit]
            cases hbv : b.eval ρ
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihd sh ρ hd1 hcap hlev
            · simp only [↓reduceIte]; exact ihc sh ρ hc1 hcap hlev
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro sh sc ρ hc hcap hlev
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hn : evalCompLev spqrSendCap tight sh n with _ | sn
        · rw [hn] at hc; cases hc
        · rcases hs0 : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) se sh) s0 with _ | ss
          · rw [hn, hs0] at hc; cases hc
          · have hve := evalExprLev_sound hL200 hsum e sh ρ he hlev
            have hce : tyLevCapOk t0 se = true := evalExprLev_capOk e sh hcap he
            simp only [compQFit]
            rcases hex : e.eval ρ with _ | x
            · exact ihn sh ρ hn hcap hlev
            · rw [hex] at hve
              exact ihs (EnvLevShp.cons (t := t0) se sh) (.cons x ρ) hs0
                (envLevCapOk_cons hce hcap) (EnvLev_cons hve hlev)
  | caseSum e l r ihl ihr =>
      intro sh sc ρ hc hcap hlev
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hl : evalCompLev spqrSendCap tight (.cons se.1 sh) l with _ | sl
        · rw [hl] at hc; cases hc
        · rcases hr : evalCompLev spqrSendCap tight (.cons se.2 sh) r with _ | sr
          · rw [hl, hr] at hc; cases hc
          · have hve := evalExprLev_sound hL200 hsum e sh ρ he hlev
            obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk e sh hcap he)
            simp only [compQFit]
            rcases hex : e.eval ρ with x | y
            · rw [hex] at hve
              exact ihl (.cons se.1 sh) (.cons x ρ) hl (envLevCapOk_cons hc1 hcap)
                (EnvLev_cons hve hlev)
            · rw [hex] at hve
              exact ihr (.cons se.2 sh) (.cons y ρ) hr (envLevCapOk_cons hc2 hcap)
                (EnvLev_cons hve hlev)
  | iter n e body ihb =>
      intro sh sc ρ hc hcap hlev j _ a ha
      have hcinv := evalCompLev_capOk hsCap tight (.iter n e body) sh hcap hc
      have hva : ValLev L1 L2 L3 L4 _ sc a :=
        (evalCompLev_sound hL200 hsum tight hSend hAll (.iter j e body) sh ρ hc hlev).1 a ha
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hb1 : evalCompLev spqrSendCap tight (.cons se sh) body with _ | s1
        · rw [hb1] at hc; cases hc
        · rw [hb1] at hc; dsimp only at hc
          set inv := tyLevJoin _ se s1
          rcases hb2 : evalCompLev spqrSendCap tight (.cons inv sh) body with _ | s2
          · rw [hb2] at hc; cases hc
          · rw [hb2] at hc; dsimp only at hc
            rcases hle : tyLevLeB _ s2 inv with _ | _
            · rw [hle] at hc; cases hc
            · rw [hle] at hc; injection hc with hc; subst hc
              exact ihb (.cons inv sh) (.cons a ρ) hb2 (envLevCapOk_cons hcinv hcap)
                (EnvLev_cons hva hlev)
  | @findM _ t0 K l p ihp =>
      intro sh sc ρ hc hcap hlev x hx
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
          have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
          exact ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hp (envLevCapOk_cons hcl hcap)
            (EnvLev_cons (hvl x (List.mem_of_mem_take hx)) hlev)
  | @anyM _ t0 K l p ihp =>
      intro sh sc ρ hc hcap hlev x hx
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
          have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
          exact ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hp (envLevCapOk_cons hcl hcap)
            (EnvLev_cons (hvl x (List.mem_of_mem_take hx)) hlev)
  | @mapM _ t0 _ K l f ihf =>
      intro sh sc ρ hc hcap hlev x hx
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hf : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) f with _ | sf
        · rw [hf] at hc; cases hc
        · have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
          have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
          exact ihf (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hf (envLevCapOk_cons hcl hcap)
            (EnvLev_cons (hvl x (List.mem_of_mem_take hx)) hlev)
  | @consumeFirstM _ t0 K l p mk ihp =>
      intro sh sc ρ hc hcap hlev x hx
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · rcases hm : evalExprLev (EnvLevShp.cons (t := t0) sl sh) mk with _ | sm
          · rw [hp, hm] at hc; cases hc
          · have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
            have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
            exact ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hp (envLevCapOk_cons hcl hcap)
              (EnvLev_cons (hvl x (List.mem_of_mem_take hx)) hlev)
  | @foldM _ t0 b0 K l z f ihf =>
      intro sh sc ρ hc hcap hlev j _ x hjx acc hacc
      have hcinv := evalCompLev_capOk hsCap tight (.foldM K l z f) sh hcap hc
      have hvacc : ValLev L1 L2 L3 L4 b0 sc acc :=
        (evalCompLev_sound hL200 hsum tight hSend hAll (.foldM j l z f) sh ρ hc hlev).1 acc hacc
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rcases hz : evalExprLev sh z with _ | sz
        · rw [hl, hz] at hc; cases hc
        · rw [hl, hz] at hc; dsimp only at hc
          rcases hf1 : evalCompLev spqrSendCap tight
              (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with _ | s1
          · rw [hf1] at hc; cases hc
          · rw [hf1] at hc; dsimp only at hc
            set inv := tyLevJoin b0 sz s1
            rcases hf2 : evalCompLev spqrSendCap tight
                (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with _ | s2
            · rw [hf2] at hc; cases hc
            · rw [hf2] at hc; dsimp only at hc
              rcases hle : tyLevLeB b0 s2 inv with _ | _
              · rw [hle] at hc; cases hc
              · rw [hle] at hc; injection hc with hc; subst hc
                have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
                have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
                exact ihf (EnvLevShp.cons (t := t0) sl (.cons inv sh)) (.cons x (.cons acc ρ)) hf2
                  (envLevCapOk_cons hcl (envLevCapOk_cons hcinv hcap))
                  (EnvLev_cons (hvl x (List.mem_of_getElem? hjx)) (EnvLev_cons hvacc hlev))

theorem checkCompPost_truncArgLen {L1 L2 L3 L4 L spqrSendCap : ℕ}
    (hsCap : spqrSendCap ≤ 4000000) (hL : L ≤ 2 ^ 192)
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (hsum : L1 + L2 + L3 ≤ L4) (tight : Bool) {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) (post : TyLev t) (ρ : Env Γ),
      envLevCapOk sh = true →
      EnvLev L1 L2 L3 L4 sh ρ →
      checkCompPost spqrSendCap tight sh c post = true →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ),
        ValLev 0 0 0 L4 t post v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuTruncArgLen (4000000 + 10 * L)) c ρ := by
  have hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194 := by omega
  have leaf_eval : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig}
      (c' : Comp pqAtomicOps pqAuthSigAndDdhIface Γ' t')
      (sh' : EnvLevShp Γ') (post' : TyLev t') (ρ' : Env Γ') (sc : TyLev t'),
      evalCompLev spqrSendCap tight sh' c' = some sc →
      envLevCapOk sh' = true →
      EnvLev L1 L2 L3 L4 sh' ρ' →
      tyLevLeB t' (tyLevNormL4 t' sc) post' = true →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c' ρ'),
        ValLev 0 0 0 L4 t' post' v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuTruncArgLen (4000000 + 10 * L)) c' ρ' :=
    fun c' sh' post' ρ' sc hc hcap hlev hchk =>
      ⟨fun v hv => valLev_of_leB _ _ post' hchk
          (valLev_zero_of_normL4 _ sc (valLev_normL4 hsum _ sc
            ((evalCompLev_sound hL200 hsum tight hSend hAll c' sh' ρ' hc hlev).1 v hv))),
       evalCompLev_truncArgLen hsCap hL h1 h2 h3 h4 hsum tight hSend hAll c' sh' ρ' hc hcap hlev⟩
  intro Γ t c
  induction c with
  | ret e =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases he : evalExprLev sh e with
      | none => rw [he] at hchk; cases hchk
      | some se =>
        rw [he] at hchk; dsimp only at hchk
        have hve := evalExprLev_sound hL200 hsum e sh ρ he hlev
        refine ⟨fun v hv => ?_, trivial⟩
        rw [mem_gsupp_pure hv]
        exact valLev_of_leB _ _ post hchk (valLev_zero_of_normL4 _ se (valLev_normL4 hsum _ se hve))
  | bind c k _ ihk =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh c with
      | none => rw [hc] at hchk; cases hchk
      | some sc =>
        rw [hc] at hchk; dsimp only at hchk
        have hvc := (evalCompLev_sound hL200 hsum tight hSend hAll c sh ρ hc hlev).1
        have hcs0 := evalCompLev_capOk hsCap tight c sh hcap hc
        have hqc := evalCompLev_truncArgLen hsCap hL h1 h2 h3 h4 hsum tight hSend hAll c sh ρ
          hc hcap hlev
        have step := fun x hx => ihk (.cons sc sh) post (.cons x ρ)
          (envLevCapOk_cons hcs0 hcap) (EnvLev_cons (hvc x hx) hlev) hchk
        refine ⟨fun v hv => ?_, ⟨hqc, fun x hx => (step x hx).2⟩⟩
        obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
        exact (step x hx).1 v hv'
  | ite b c d ihc ihd =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases hb : evalExprLev sh b with
      | none => rw [hb] at hchk; cases hchk
      | some _ =>
        rw [hb] at hchk; simp only [Bool.and_eq_true] at hchk
        simp only [wireEval, compQFit]
        cases hbv : b.eval ρ
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihd sh post ρ hcap hlev hchk.2
        · simp only [↓reduceIte]; exact ihc sh post ρ hcap hlev hchk.1
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases he : evalExprLev sh e with
      | none => rw [he] at hchk; cases hchk
      | some se =>
        rw [he] at hchk; simp only [Bool.and_eq_true] at hchk
        have hve := evalExprLev_sound hL200 hsum e sh ρ he hlev
        have hce : tyLevCapOk t0 se = true := evalExprLev_capOk e sh hcap he
        simp only [wireEval, compQFit]
        rcases hex : e.eval ρ with _ | x
        · exact ihn sh post ρ hcap hlev hchk.1
        · rw [hex] at hve
          exact ihs (EnvLevShp.cons (t := t0) se sh) post (.cons x ρ)
            (envLevCapOk_cons hce hcap) (EnvLev_cons hve hlev) hchk.2
  | caseSum e l r ihl ihr =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases he : evalExprLev sh e with
      | none => rw [he] at hchk; cases hchk
      | some se =>
        rw [he] at hchk; simp only [Bool.and_eq_true] at hchk
        have hve := evalExprLev_sound hL200 hsum e sh ρ he hlev
        obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk e sh hcap he)
        simp only [wireEval, compQFit]
        rcases hex : e.eval ρ with x | y
        · rw [hex] at hve
          exact ihl (.cons se.1 sh) post (.cons x ρ) (envLevCapOk_cons hc1 hcap)
            (EnvLev_cons hve hlev) hchk.1
        · rw [hex] at hve
          exact ihr (.cons se.2 sh) post (.cons y ρ) (envLevCapOk_cons hc2 hcap)
            (EnvLev_cons hve hlev) hchk.2
  | sample s e =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.sample s e) with
      | none => rw [hc] at hchk; cases hchk
      | some sc => rw [hc] at hchk; exact leaf_eval _ sh post ρ sc hc hcap hlev hchk
  | query g e =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.query g e) with
      | none => rw [hc] at hchk; cases hchk
      | some sc => rw [hc] at hchk; exact leaf_eval _ sh post ρ sc hc hcap hlev hchk
  | iter n e body _ =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.iter n e body) with
      | none => rw [hc] at hchk; cases hchk
      | some sc => rw [hc] at hchk; exact leaf_eval _ sh post ρ sc hc hcap hlev hchk
  | findM K l p _ =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.findM K l p) with
      | none => rw [hc] at hchk; cases hchk
      | some sc => rw [hc] at hchk; exact leaf_eval _ sh post ρ sc hc hcap hlev hchk
  | anyM K l p _ =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.anyM K l p) with
      | none => rw [hc] at hchk; cases hchk
      | some sc => rw [hc] at hchk; exact leaf_eval _ sh post ρ sc hc hcap hlev hchk
  | mapM K l f _ =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.mapM K l f) with
      | none => rw [hc] at hchk; cases hchk
      | some sc => rw [hc] at hchk; exact leaf_eval _ sh post ρ sc hc hcap hlev hchk
  | consumeFirstM K l p mk _ =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.consumeFirstM K l p mk) with
      | none => rw [hc] at hchk; cases hchk
      | some sc => rw [hc] at hchk; exact leaf_eval _ sh post ρ sc hc hcap hlev hchk
  | foldM K l z f _ =>
      intro sh post ρ hcap hlev hchk
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.foldM K l z f) with
      | none => rw [hc] at hchk; cases hchk
      | some sc => rw [hc] at hchk; exact leaf_eval _ sh post ρ sc hc hcap hlev hchk

theorem checkPostGen_truncArgLen {L1 L2 L3 L4 L spqrSendCap : ℕ}
    (hsCap : spqrSendCap ≤ 4000000) (hL : L ≤ 2 ^ 192)
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (hsum : L1 + L2 + L3 ≤ L4) (tight : Bool) {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {sh : EnvLevShp Γ} {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
    (hchk : CheckPostGen spqrSendCap tight sh c post) :
    ∀ (ρ : Env Γ),
      envLevCapOk sh = true →
      EnvLev L1 L2 L3 L4 sh ρ →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ),
        ValLev 0 0 0 L4 t post v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuTruncArgLen (4000000 + 10 * L)) c ρ := by
  have hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194 := by omega
  induction hchk with
  | leaf h =>
      intro ρ hcap hlev
      exact checkCompPost_truncArgLen hsCap hL h1 h2 h3 h4 hsum tight hSend hAll _ _ _ ρ hcap hlev h
  | @bind _ t0 _ _ c k mid _ hcap_mid _ _ ihc ihk =>
      intro ρ hcap hlev
      obtain ⟨hrc, hqc⟩ := ihc ρ hcap hlev
      have step := fun x hx =>
        ihk (.cons x ρ) (envLevCapOk_cons hcap_mid hcap)
          (EnvLev_cons (valLev_mono_L123 L1 L2 L3 L4 t0 mid (hrc x hx)) hlev)
      refine ⟨fun v hv => ?_, ⟨hqc, fun x hx => (step x hx).2⟩⟩
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      exact (step x hx).1 v hv'
  | letExpr he _ ihk =>
      intro ρ hcap hlev
      have hve := evalExprLev_sound hL200 hsum _ _ ρ he hlev
      have hce := evalExprLev_capOk _ _ hcap he
      obtain ⟨hrk, hqk⟩ := ihk (.cons (Expr.eval _ ρ) ρ)
        (envLevCapOk_cons hce hcap) (EnvLev_cons hve hlev)
      refine ⟨fun v hv => ?_, ⟨trivial, fun x hx => ?_⟩⟩
      · obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
        rw [mem_gsupp_pure hx] at hv'
        exact hrk v hv'
      · rw [mem_gsupp_pure hx]; exact hqk
  | ite _ _ _ ihc ihd =>
      intro ρ hcap hlev
      simp only [wireEval, compQFit]
      cases hbv : Expr.eval _ ρ
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihd ρ hcap hlev
      · simp only [↓reduceIte]; exact ihc ρ hcap hlev
  | caseSum he _ _ ihl ihr =>
      intro ρ hcap hlev
      have hve := evalExprLev_sound hL200 hsum _ _ ρ he hlev
      obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk _ _ hcap he)
      simp only [wireEval, compQFit]
      rcases hex : Expr.eval _ ρ with x | y
      · rw [hex] at hve
        exact ihl (.cons x ρ) (envLevCapOk_cons hc1 hcap) (EnvLev_cons hve hlev)
      · rw [hex] at hve
        exact ihr (.cons y ρ) (envLevCapOk_cons hc2 hcap) (EnvLev_cons hve hlev)

end TruncArgLen

/-! ## 6. `CheckPostGen.sound` on the raw `handle` -/

section HandleSound

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigQArgInv CheckPostGen EnvLevShp
  NatLN ValLev auSigQShp compDelta compLNOk envLevCapOk sumCapsComp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auPTagCapG)

theorem auGdh_envLevCapOk_handle :
    envLevCapOk (EnvLevShp.cons auGdhStShp (EnvLevShp.cons (t := authQueryAtomicTy) auSigQShp
      .nil)) = true := by
  kernel_rfl

theorem auGdh_compLNOk_handle (S : Setup) (b : QueryBudget) :
    compLNOk (clampIn1 (a1g2KindProgH S b)).handle = true := by
  kernel_rfl

theorem auGdh_capSend (p c) :
    auAuthSigDdhCapG authAnsCap (.inl (.inr (.spqrInitSend p c))) ≤ 932068 * 9 := by
  simp only [auAuthSigDdhCapG, auPTagCapG, authAnsCap]; norm_num

/-- `CheckPostGen.sound` instantiated on the raw `a1g2KindProgH` `handle` at wire level
`L4 = q_cap / 9` and query recv levels `L1 L2 L3`. -/
theorem auGdh_handle_sound (S : Setup) (b : QueryBudget) {L1 L2 L3 q_cap N w : ℕ}
    (hsum : L1 + L2 + L3 ≤ q_cap / 9) (hL : q_cap / 9 ≤ 2 ^ 192)
    {s : a1g2ShadowStTy.denote} {x : authQueryAtomicTy.denote}
    (hsV : ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhStShp s)
    (hxV : ValLev L1 L2 L3 (q_cap / 9) authQueryAtomicTy auSigQShp x)
    (hN : 9000000000 + 10 * (q_cap / 9) + sumCapsComp (clampIn1 (a1g2KindProgH S b)).handle ≤ N)
    (hsN : NatLN N a1g2ShadowStTy s) (hxN : NatLN N authQueryAtomicTy x)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    (hNF : Fits w (N + auTGdhD S b + 1)) :
    (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons x .nil))),
        ValLev 0 0 0 (q_cap / 9) _ auGdhHdlPostShp v ∧ NatLN (N + auTGdhD S b) _ v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (AuSigQArgInv (q_cap / 9) false) (clampIn1 (a1g2KindProgH S b)).handle
        (.cons s (.cons x .nil)) ∧
      compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons x .nil)) :=
  CheckPostGen.sound (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num) hL (by omega) (by omega)
    (by omega) le_rfl hsum hbFits hioFits false auGdh_capSend (fun _ => le_rfl)
    (auGdh_checkPostGen_handle S b) _ N hN hNF auGdh_envLevCapOk_handle
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hsV, hxV, trivial⟩
    ⟨hsN, hxN, trivial⟩ (auGdh_compLNOk_handle S b)

theorem auGdh_handle_truncArgLen (S : Setup) (b : QueryBudget) {L1 L2 L3 q_cap : ℕ}
    (hsum : L1 + L2 + L3 ≤ q_cap / 9) (hL : q_cap / 9 ≤ 2 ^ 192)
    {s : a1g2ShadowStTy.denote} {x : authQueryAtomicTy.denote}
    (hsV : ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhStShp s)
    (hxV : ValLev L1 L2 L3 (q_cap / 9) authQueryAtomicTy auSigQShp x) :
    compQFit (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuTruncArgLen (4000000 + 10 * (q_cap / 9))) (clampIn1 (a1g2KindProgH S b)).handle
      (.cons s (.cons x .nil)) :=
  (checkPostGen_truncArgLen (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num) hL (by omega)
    (by omega) (by omega) le_rfl hsum false auGdh_capSend (fun _ => le_rfl)
    (auGdh_checkPostGen_handle S b) (.cons s (.cons x .nil)) auGdh_envLevCapOk_handle
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hsV, hxV, trivial⟩).2

/-- Width-free half of `auGdh_handle_sound` (post-state levels and query-argument invariant),
obtained by instantiating `CheckPostGen.sound` at an auxiliary wide word. -/
theorem auGdh_handle_post (S : Setup) (b : QueryBudget) {L1 L2 L3 q_cap N : ℕ}
    (hsum : L1 + L2 + L3 ≤ q_cap / 9) (hL : q_cap / 9 ≤ 2 ^ 192)
    {s : a1g2ShadowStTy.denote} {x : authQueryAtomicTy.denote}
    (hsV : ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhStShp s)
    (hxV : ValLev L1 L2 L3 (q_cap / 9) authQueryAtomicTy auSigQShp x)
    (hN : 9000000000 + 10 * (q_cap / 9) + sumCapsComp (clampIn1 (a1g2KindProgH S b)).handle ≤ N)
    (hsN : NatLN N a1g2ShadowStTy s) (hxN : NatLN N authQueryAtomicTy x) :
    (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons x .nil))),
        ValLev 0 0 0 (q_cap / 9) _ auGdhHdlPostShp v ∧ NatLN (N + auTGdhD S b) _ v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (AuSigQArgInv (q_cap / 9) false) (clampIn1 (a1g2KindProgH S b)).handle
        (.cons s (.cons x .nil)) := by
  obtain ⟨w, hM, hio⟩ := exists_bigW
    (9 * (4000000 + 10 * (q_cap / 9)) + 512 + (N + auTGdhD S b + 1) +
      (4000000 + 10 * (q_cap / 9) + 16))
  have hio' : Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1) <  2 ^ w := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hio
    omega
  have H := auGdh_handle_sound S b (w := w) hsum hL hsV hxV hN hsN hxN
    (show _ < 2 ^ w by omega) hio' (show _ < 2 ^ w by omega)
  exact ⟨H.1, H.2.1⟩

end HandleSound

/-! ## 7. Transfer to `canonAuTGdhR` and the state step -/

section StepT

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (NatLN ValLev auSigQShp
  auAuthSigDdhCapG_canon_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange)

theorem pqBaseSampFn_support_subsetG (w : ℕ) (hw : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x) :=
  fun s x => (support_eq_of_evalDistEq (pqBaseSampFn_deq w hw s x)).subset

/-- `canonAuTGdhR` `handle` guarded support lands in the raw `handle` guarded support. -/
theorem auTGdh_handle_gsupp_raw (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (a1g2KindProgH S b).σ.denote) (x : authQueryAtomicTy.denote) :
    gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons x .nil))) ⊆
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons x .nil))) :=
  gsupp_canonKiTruncReSamp_authG tightWidths _ (pqBaseSampFn w hw0)
    (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) _
    (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)).handle _

/-- State step from explicit query levels (`L1 L2 L3` recv lengths, `NatLN` of the query). -/
theorem auTGdh_stStep_of (S : Setup) (b : QueryBudget) {w q_cap N L1 L2 L3 : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) {s : (a1g2KindProgH S b).σ.denote} {x : authQueryAtomicTy.denote}
    (hsum : L1 + L2 + L3 ≤ q_cap / 9)
    (hxV : ValLev L1 L2 L3 (q_cap / 9) authQueryAtomicTy auSigQShp x)
    (hxN : NatLN N authQueryAtomicTy x)
    (hN0 : auTGdhN0 S b q_cap ≤ N) (hs : AuTGdhStOK S b q_cap N s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons x .nil))),
      AuTGdhStOK S b q_cap (N + auTGdhD S b) v.2 := by
  intro v hv
  have hN : 9000000000 + 10 * (q_cap / 9) +
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sumCapsComp
        (clampIn1 (a1g2KindProgH S b)).handle ≤ N := by
    unfold auTGdhN0 at hN0; omega
  have H := (auGdh_handle_post S b hsum hL hs.1 hxV hN hs.2 hxN).1 v
    (auTGdh_handle_gsupp_raw S b hw0 s x hv)
  exact ⟨H.1.2, H.2.2⟩

end StepT

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms
