/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore
import Computational.Proofs.WordRAM.Compile.QueryG

/-!
# Canonical `Auth.ck` Shared Predicates & Static Helpers (`AuthCkSimCore`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWidthOK)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty foldML iterM pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (InOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit gsupp_bind_elim
  run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay boolLay pbPairLay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK
  pqCanonFB pqCanonHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuCkShortDom0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (auCkAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0 (gsupp_mem_bind gsupp_mem_pure
  wordsFor_mono_len)

/-! ## §1. Public Answer/Domain Predicates -/

/-- Per-tag native answer guard on `kiPrJ w hw0` (verbatim `AuthCkSimFinX.auCkAns`). -/
abbrev auCkAns (w : ℕ) (hw0 : 0 < w) : AnsPred (kiPrJ w hw0) :=
  AuthCkSimFinX.auCkAns w hw0

/-- Domain predicate on `pqAuthPrimIface` (verbatim `AuthCkSimBase1.AuCkShortDom0`). -/
abbrev AuCkShortDom : (t : AuthPTag) → t.dom.denote → Prop := AuCkShortDom0


/-! ## §2. Static `compQFit`, `GsuppFiniteAll`, Layout, `InOK`, Deserializer/Serializer, & Fuel Lemmas -/

section StaticHelpers

/-- Monotonicity of `gsupp` in the answer predicate `A`. -/
theorem gsupp_mono_ans {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    gsupp I A₁ oa ⊆ gsupp I A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro v hv
      have hveq := gsupp_pure_subset A₁ a hv
      rw [hveq]
      exact gsupp_mem_pure A₂ a
  | query_bind t mx ih =>
      intro v hv
      rcases t with n | ⟨g, x⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
          mem_support_bind_iff] at hv ⊢
        obtain ⟨u, h1, h2⟩ := hv
        exact ⟨u, h1, ih u h2⟩
      · obtain ⟨u, hu, hvu⟩ := gsupp_bind_elim hv
        exact gsupp_mem_bind A₂ _ _ u
          (mem_gsupp_query A₂ g x u (hImp g x u (gsupp_query_inr_subset A₁ g x hu)))
          (ih u hvu)

private theorem iterM_gsupp_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (step : α → OracleComp (unifSpec + wireSpec I) α) :
    ∀ (j : ℕ) (a₀ : α), gsupp I A₁ (iterM step j a₀) ⊆ gsupp I A₂ (iterM step j a₀)
  | 0, a₀ => gsupp_mono_ans hImp (pure a₀)
  | j + 1, a₀ => by
      intro v hv
      change v ∈ gsupp I A₁ (step a₀ >>= fun a₁ => iterM step j a₁) at hv
      obtain ⟨a₁, ha₁, hv₁⟩ := gsupp_bind_elim hv
      exact gsupp_mem_bind A₂ _ _ a₁ (gsupp_mono_ans hImp _ ha₁)
        (iterM_gsupp_mono hImp step j a₁ hv₁)

private theorem foldML_gsupp_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α β : Type} (step : α → β → OracleComp (unifSpec + wireSpec I) β) :
    ∀ (xs : List α) (z₀ : β), gsupp I A₁ (foldML step z₀ xs) ⊆ gsupp I A₂ (foldML step z₀ xs)
  | [], z₀ => gsupp_mono_ans hImp (pure z₀)
  | x :: xs, z₀ => by
      intro v hv
      change v ∈ gsupp I A₁ (step x z₀ >>= fun z₁ => foldML step z₁ xs) at hv
      obtain ⟨z₁, hz₁, hv₁⟩ := gsupp_bind_elim hv
      exact gsupp_mem_bind A₂ _ _ z₁ (gsupp_mono_ans hImp _ hz₁)
        (foldML_gsupp_mono hImp step xs z₁ hv₁)

/-- **`compQFit` is antitone in `A` (`A₁ ⊆ A₂`) and monotone in `Q` (`Q₁ ⊆ Q₂`)!** -/
theorem compQFit_mono_ans_dom {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A₁ A₂ : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hA : ∀ g x y, A₁ g x y → A₂ g x y) (hQ : ∀ g x, Q₁ g x → Q₂ g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), compQFit A₂ Q₁ cm ρ → compQFit A₁ Q₂ cm ρ := by
  induction cm with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ h; exact hQ g (e.eval ρ) h
  | bind c k ihc ihk =>
      intro ρ ⟨hc, hk⟩
      exact ⟨ihc ρ hc, fun x hx => ihk (.cons x ρ) (hk x (gsupp_mono_ans hA _ hx))⟩
  | ite b c d ihc ihd =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢
      · exact ihc ρ h
      · exact ihd ρ h
  | caseOpt e n s ihn ihs =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h
      · exact ihn ρ h
      · exact ihs _ h
  | caseSum e l r ihl ihr =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h
      · exact ihl _ h
      · exact ihr _ h
  | iter m e body ihb =>
      intro ρ h j hj a ha
      exact ihb (.cons a ρ) (h j hj a (iterM_gsupp_mono hA _ j (e.eval ρ) ha))
  | findM K l p ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | anyM K l p ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | mapM K l fn ihf =>
      intro ρ h x hx; exact ihf (.cons x ρ) (h x hx)
  | consumeFirstM K l p _ ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | foldM K l z fn ihf =>
      intro ρ h j hj x hx acc hacc
      exact ihf (.cons x (.cons acc ρ))
        (h j hj x hx acc (foldML_gsupp_mono hA _ ((l.eval ρ).take j) (z.eval ρ) hacc))


/-- `CompXB` for `exactX` on any `kiPrJ w hw0` computation under `auCkAns w hw0`. -/
theorem auCk_compXB_exactX (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t) :
    CompXB (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cm
      (exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cm) :=
  compXB_exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
    (auCkAns_gsuppFiniteAll w hw0) cm


/-- `InOK w (pqCanonHB w nIO) bs` for any bitstring `bs` with `bs.length ≤ nIO` under `RAMWidthOK`. -/
theorem inOK_pqCanonHB_of_len_le {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w) (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO) :
    InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hw
  have hn_lt : bs.length < 2 ^ w := by
    unfold canonSpace at hsp
    omega
  refine ⟨hn_lt, ?_⟩
  rw [packBits_length hw0]
  have hwf := wordsFor_mono_len hw0 hbs
  dsimp only [pqCanonHB, pqCanonFB]
  omega

/-- Deserializer `ndesSlopeTD` bounds for `pbPairLay 32 32`, `boolLay`, and `authQLay`
(`w ≤ 192`). -/
theorem pbPairLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192) (hlen : len ≤ nIO) :
    ndesSlopeTD (pbPairLay 32 32) w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope (pbPairLay 32 32) + 2 ≤ 70 := by decide
  have hc : layConst (pbPairLay 32 32) ≤ 29000 := by decide
  have hm : (laySlope (pbPairLay 32 32) + 2) * len ≤ 70 * nIO :=
    Nat.mul_le_mul hs hlen
  simp only [ndesSlopeTD]
  omega

theorem boolLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) (bv : Bool) :
    ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ 70 * (nIO + 1) + 30000 := by
  have hlen : (BitCodec.encode bv).length = 1 := by cases bv <;> rfl
  rw [hlen]
  simp only [boolLay, ndesSlopeTD, laySlope, layConst]
  omega

theorem authQLay_ndesSlopeTD_le {S : Setup} {w n : ℕ} (hw192 : w ≤ 192) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) :
    ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 := by
  have h0 : (BitCodec.encode t).length ≤ n := ht
  have h1 := authQ_ndesSlopeTD_le (w := w) t h0
  change ndesSlopeTD authQLay w (BitCodec.encode t).length ≤ 70 * (n + 1) + 30000
  omega

/-- `(authGame S).kind t` is `0` or `1`, matching `(authQueryKind t).val`. -/
theorem authGame_kind_Zero_or_One (S : Setup) (t : AuthQuery S) :
    ((authGame S).kind t = 0 ↔ authQueryKind t = 0) ∧
    ((authGame S).kind t ≠ 0 ↔ (authGame S).kind t = 1 ∧ authQueryKind t = 1) := by
  have hlt : (authQueryKind t).val < 2 := (authQueryKind t).isLt
  have hkeq : (authGame S).kind t = (authQueryKind t).val := rfl
  rcases h : authQueryKind t with ⟨_ | _ | k, hk⟩
  · simp [hkeq, h]
  · simp [hkeq, h]
  · omega

end StaticHelpers

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore
