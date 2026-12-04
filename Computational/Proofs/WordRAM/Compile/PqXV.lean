/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqSingleStage  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.BlobAIQ
public import Computational.Proofs.WordRAM.Compile.PqBlobOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqHqc  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSitesBudget  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWordSpecSum
import Computational.Proofs.WordRAM.Compile.PqOpCode

/-!
# Compiled fuel budgets at the per-sort-width PQ weights (`PqXV`)

Untrusted, proof-side only. For the concrete PQ components (`pqE w hw`, `pqEC I hI tc w B_A`) on a
`PqShape` interface, `exactX` is a `CompXB` bound, and at every environment where the reach guard
`PqR` holds at every charged site (`SitesOK`) it is at most the static site sum at
`SiteW.honestV kappa54 (B_A + w + 66) w 0`.

`PqR w Kb e ρ`: every op call charged in `e` at `ρ` satisfies `pqQ 2 w` (the `opBlobB 2` filter
and the `pbVarint` bit side condition) and has nat leaves of at most `w` bits on argument and
result, and the environment is `BaseFits Kb`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqXV

section PqHqcV
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (SiteW.honestV)
open _root_.ReductionDsl (Ty Ops Iface pqAtomicSig)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode concreteTagExtCodeC QueryCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqQueryTagCode pqQueryCode_XQ_le)
open Computational.Proofs.WordRAM.Compile.MacroE2E (kappa54)
open Computational.Proofs.WordRAM.Compile.PqHqc (pbTy hasPB wordEnc_le_ioCap le_ioCap_of_hasPB
  concreteTagExtCodeC_queryX)
open OracleSpec

theorem ioCapV_of_pbTy (Wb Wn Wl : Nat) :
    ∀ t : Ty pqAtomicSig, pbTy t = true →
      Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.Ty.ioCapV Wb Wn Wl t = t.ioCap Wb
  | .base _, _ | .unit, _ | .bool, _ => rfl
  | .opt t, h => by simp only [Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.Ty.ioCapV, Ty.ioCap, ioCapV_of_pbTy Wb Wn Wl t h]
  | .prod t u, h => by
    simp only [pbTy, Bool.and_eq_true] at h
    simp only [Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.Ty.ioCapV, Ty.ioCap, ioCapV_of_pbTy Wb Wn Wl t h.1, ioCapV_of_pbTy Wb Wn Wl u h.2]
  | .nat, h | .sum _ _, h | .list _, h | .tbl _, h => by simp [pbTy] at h

theorem pqQueryXQ_le_honestV {ι : Type} {T : OracleSpec ι} (O : Ops pqAtomicSig) (I : Iface pqAtomicSig T)
    {w : Nat} (hw0 : 0 < w) (hw : w ≤ 192) (B : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (hpb : pbTy (I.dom g) = true) (hhas : hasPB (I.dom g) = true)
    (hdomFlat : Computational.Proofs.WordRAM.DslBitCodecProofs.tyFlat (I.dom g))
    (hdomNo : Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl (I.dom g))
    (hnd : tyNodes (I.dom g) ≤ 9) (hnc : tyNodes (I.cod g) ≤ 9)
    (x : (I.dom g).denote) (hx : (I.dom g).Fits (B + w + 66) x) :
    (QueryCode.ofTagCode (pqQueryTagCode I w B tagEnc)).XQ g x + 6 ≤
      (SiteW.honestV (O := O) (I := I) kappa54 (B + w + 66) w 0).q g := by
  have h := pqQueryCode_XQ_le I hw0 B tagEnc g hdomFlat hdomNo x
  have hE := wordEnc_le_ioCap hw0 (B + w + 66) (I.dom g) hpb x hx
  have hP := le_ioCap_of_hasPB (B + w + 66) (I.dom g) hhas
  have hq : (SiteW.honestV (O := O) (I := I) kappa54 (B + w + 66) w 0).q g =
      31162 * (I.qCost g + (Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.Ty.ioCapV (B + w + 66) w 0 (I.dom g) +
        Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.Ty.ioCapV (B + w + 66) w 0 (I.cod g))) := rfl
  rw [hq, ioCapV_of_pbTy _ _ _ _ hpb]
  generalize (I.dom g).ioCap (B + w + 66) = D at *
  generalize Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.Ty.ioCapV (B + w + 66) w 0 (I.cod g) = C at *
  generalize ((I.dom g).wordEnc w x).length = E at *
  have h1 : tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) ≤ 9 * (2 * 9 + 8) := Nat.mul_le_mul hnd (by omega)
  have h2 : tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) ≤ 9 * (2 * 9 + 28) := Nat.mul_le_mul hnc (by omega)
  have h3 : (2 * w + 288) * D ≤ 672 * D := Nat.mul_le_mul_right _ (by omega)
  have h4 : 24 * (1 + E) * w = 24 * w + 24 * (w * E) := by ring
  have h5 : 2 * tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) = 2 * (tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8)) := by ring
  rw [h4, h5] at h; omega

theorem pq_hqcV {ι : Type} {T : OracleSpec ι} (O : Ops pqAtomicSig) (I : Iface pqAtomicSig T)
    {w : Nat} (hw0 : 0 < w) (hw : w ≤ 192) (B : Nat) (tagEnc : I.Tag → Nat) (sc : SampCode I)
    (hpb : ∀ g, pbTy (I.dom g) = true) (hhas : ∀ g, hasPB (I.dom g) = true)
    (hdomFlat : ∀ g, Computational.Proofs.WordRAM.DslBitCodecProofs.tyFlat (I.dom g))
    (hdomNo : ∀ g, Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl (I.dom g))
    (hnd : ∀ g, tyNodes (I.dom g) ≤ 9) (hnc : ∀ g, tyNodes (I.cod g) ≤ 9) :
    ∀ g x, (I.dom g).Fits (B + w + 66) x →
      (concreteTagExtCodeC (O := O) sc (pqQueryTagCode I w B tagEnc)).queryX g x ≤
        (SiteW.honestV (O := O) (I := I) kappa54 (B + w + 66) w 0).q g :=
  fun g x hx => (concreteTagExtCodeC_queryX (O := O) sc _ g x).trans_le <|
    pqQueryXQ_le_honestV O I hw0 hw B tagEnc g (hpb g) (hhas g) (hdomFlat g) (hdomNo g) (hnd g) (hnc g) x hx

theorem fits_of_baseFits_pbTy (W : Nat) :
    ∀ t : Ty pqAtomicSig, pbTy t = true → ∀ x : t.denote, t.BaseFits W x → t.Fits W x
  | .base _, _, _, h => h
  | .unit, _, _, _ | .bool, _, _, _ | .opt _, _, none, _ => trivial
  | .opt t, h, some a, hx => fits_of_baseFits_pbTy W t h a hx
  | .prod t u, h, x, hx => by
    simp only [pbTy, Bool.and_eq_true] at h
    exact ⟨fits_of_baseFits_pbTy W t h.1 x.1 hx.1, fits_of_baseFits_pbTy W u h.2 x.2 hx.2⟩
  | .nat, h, _, _ | .sum _ _, h, _, _ | .list _, h, _, _ | .tbl _, h, _, _ => by simp [pbTy] at h

theorem pq_hqcV_base {ι : Type} {T : OracleSpec ι} (O : Ops pqAtomicSig) (I : Iface pqAtomicSig T)
    {w : Nat} (hw0 : 0 < w) (hw : w ≤ 192) (B : Nat) (tagEnc : I.Tag → Nat) (sc : SampCode I)
    (hpb : ∀ g, pbTy (I.dom g) = true) (hhas : ∀ g, hasPB (I.dom g) = true)
    (hdomFlat : ∀ g, Computational.Proofs.WordRAM.DslBitCodecProofs.tyFlat (I.dom g))
    (hdomNo : ∀ g, Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl (I.dom g))
    (hnd : ∀ g, tyNodes (I.dom g) ≤ 9) (hnc : ∀ g, tyNodes (I.cod g) ≤ 9) :
    ∀ g x, (I.dom g).BaseFits (B + w + 66) x →
      (concreteTagExtCodeC (O := O) sc (pqQueryTagCode I w B tagEnc)).queryX g x ≤
        (SiteW.honestV (O := O) (I := I) kappa54 (B + w + 66) w 0).q g :=
  fun g x hx => pq_hqcV O I hw0 hw B tagEnc sc hpb hhas hdomFlat hdomNo hnd hnc g x
    (fits_of_baseFits_pbTy _ _ (hpb g) x hx)
end PqHqcV

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (CallFitsV SiteW.honestV SiteW.honestV_s)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)

open OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface pqAtomicSig pqAtomicOps
  atomicBaseSamplers)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX SitesOK compXB_exactX exprOps_true)
open Computational.Proofs.WordRAM.Compile.CompXBExactV (exactX_le_honest_sites)
open Computational.Proofs.WordRAM.Compile.BlobAI (callFitsV_of_baseFits)
open Computational.Proofs.WordRAM.Compile.BlobAIQ (Expr.calls_baseFits_q Expr.baseFits_eval_q)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (pqQ pq_opsBaseBoundedQ wop_le_Kb)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqE pqEC pqLawful)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode PqShape tyFlat_of_pbTy
  noNatTbl_of_pbTy)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA wfin_of_wfit)
open Computational.Proofs.WordRAM.Compile.MacroE2E (kappa54)

/-- `foldrAll` of a pointwise conjunction. -/
theorem foldrAll_and {α β : Type} {F : α → β → β} {P₁ P₂ P : α → β → Prop}
    (hP : ∀ x acc, P₁ x acc → P₂ x acc → P x acc) :
    ∀ (xs : List α) (z : β), Computational.Proofs.ReductionDsl.CostAlg.IoWork.foldrAll F P₁ xs z →
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.foldrAll F P₂ xs z →
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.foldrAll F P xs z
  | [], _, _, _ => trivial
  | _ :: xs, z, h₁, h₂ => ⟨hP _ _ h₁.1 h₂.1, foldrAll_and hP xs z h₁.2 h₂.2⟩

/-- Conjunction of two call predicates. -/
theorem exprCalls_and {S : Sig} {O : Ops S} {Q R : (o : O.Op) → (O.dom o).denote → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      ExprCalls Q e ρ → ExprCalls R e ρ → ExprCalls (fun o x => Q o x ∧ R o x) e ρ
  | _, _, .var _, _, _, _ | _, _, .unit, _, _, _ | _, _, .bool _, _, _, _
  | _, _, .nat _, _, _, _ | _, _, .none, _, _, _ | _, _, .nil, _, _, _ => trivial
  | _, _, .op _ a, ρ, h₁, h₂ => ⟨exprCalls_and a ρ h₁.1 h₂.1, h₁.2, h₂.2⟩
  | _, _, .mulK _ a, ρ, h₁, h₂ | _, _, .divK _ a, ρ, h₁, h₂ | _, _, .modK _ a, ρ, h₁, h₂
  | _, _, .not a, ρ, h₁, h₂ | _, _, .fst a, ρ, h₁, h₂ | _, _, .snd a, ρ, h₁, h₂
  | _, _, .inl a, ρ, h₁, h₂ | _, _, .inr a, ρ, h₁, h₂ | _, _, .some a, ρ, h₁, h₂
  | _, _, .len a, ρ, h₁, h₂ | _, _, .tconst a, ρ, h₁, h₂ => exprCalls_and a ρ h₁ h₂
  | _, _, .add a b, ρ, h₁, h₂ | _, _, .sub a b, ρ, h₁, h₂ | _, _, .lt a b, ρ, h₁, h₂
  | _, _, .eqN a b, ρ, h₁, h₂ | _, _, .and a b, ρ, h₁, h₂ | _, _, .pair a b, ρ, h₁, h₂
  | _, _, .cons a b, ρ, h₁, h₂ | _, _, .take a b, ρ, h₁, h₂ | _, _, .appendL _ a b, ρ, h₁, h₂
  | _, _, .tget a b, ρ, h₁, h₂ =>
      ⟨exprCalls_and a ρ h₁.1 h₂.1, exprCalls_and b ρ h₁.2 h₂.2⟩
  | _, _, .letE a b, ρ, h₁, h₂ => ⟨exprCalls_and a ρ h₁.1 h₂.1, exprCalls_and b _ h₁.2 h₂.2⟩
  | _, _, .ite c a b, ρ, h₁, h₂ | _, _, .tset c a b, ρ, h₁, h₂ =>
      ⟨exprCalls_and c ρ h₁.1 h₂.1, exprCalls_and a ρ h₁.2.1 h₂.2.1,
        exprCalls_and b ρ h₁.2.2 h₂.2.2⟩
  | _, _, .caseOpt e n s, ρ, h₁, h₂ => by
      refine ⟨exprCalls_and e ρ h₁.1 h₂.1, ?_⟩
      have a₁ := h₁.2
      have a₂ := h₂.2
      revert a₁ a₂
      cases e.eval ρ with
      | none => exact fun a₁ a₂ => exprCalls_and n ρ a₁ a₂
      | some v => exact fun a₁ a₂ => exprCalls_and s _ a₁ a₂
  | _, _, .caseSum e l r, ρ, h₁, h₂ => by
      refine ⟨exprCalls_and e ρ h₁.1 h₂.1, ?_⟩
      have a₁ := h₁.2
      have a₂ := h₂.2
      revert a₁ a₂
      cases e.eval ρ with
      | inl a => exact fun a₁ a₂ => exprCalls_and l _ a₁ a₂
      | inr b => exact fun a₁ a₂ => exprCalls_and r _ a₁ a₂
  | _, _, .findB _ l q, ρ, h₁, h₂ | _, _, .anyB _ l q, ρ, h₁, h₂
  | _, _, .mapB _ l q, ρ, h₁, h₂ =>
      ⟨exprCalls_and l ρ h₁.1 h₂.1, fun x hx => exprCalls_and q _ (h₁.2 x hx) (h₂.2 x hx)⟩
  | _, _, .foldrB K l z f, ρ, h₁, h₂ =>
      ⟨exprCalls_and l ρ h₁.1 h₂.1, exprCalls_and z ρ h₁.2.1 h₂.2.1,
        foldrAll_and (fun _ _ a b => exprCalls_and f _ a b) _ _ h₁.2.2 h₂.2.2⟩

/-! ## The per-sort-width fuel bound -/

section Main

open Computational.Proofs.WordRAM.Compile.BlobAI (Ty.NatsLe)

variable {ι : Type} {T : OracleSpec ι}

/-- Nat leaves of an op call's argument and result have at most `Wn` bits. -/
@[expose] def NatsCall (Wn : Nat) (o : pqAtomicOps.Op) (x : (pqAtomicOps.dom o).denote) : Prop :=
  Ty.NatsLe Wn 0 (pqAtomicOps.dom o) x ∧ Ty.NatsLe Wn 0 (pqAtomicOps.cod o) (pqAtomicOps.eval o x)

/-- **The PQ reach guard** at an expression site (`Kb := B_A + w + 66`). -/
@[expose] def PqR (B_A w : Nat) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) : Prop :=
  ExprCalls (pqQ 2 w) e ρ ∧ ExprCalls (NatsCall w) e ρ ∧ Env.BaseFits (B_A + w + 66) ρ

/-- Every guarded call is `CallFitsV (B_A + w + 66) w 0`. -/
theorem pqR_callFits {B_A w : Nat} (hw : 64 ≤ w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) (h : PqR B_A w e ρ) :
    ExprCalls (CallFitsV (O := pqAtomicOps) (B_A + w + 66) w 0) e ρ := by
  have hW : max 2 (max 84 (w + 1)) ≤ B_A + w + 66 := wop_le_Kb (by omega) hw le_rfl
  have h1 := Expr.calls_baseFits_q (pq_opsBaseBoundedQ 2 w) hW e ρ h.1 h.2.2
  refine ExprCalls.imp (fun o x hx => ?_) e ρ (exprCalls_and e ρ h1 h.2.1)
  obtain ⟨⟨hq, hb⟩, hn1, hn2⟩ := hx
  have hr := pq_opsBaseBoundedQ 2 w o x (B_A + w + 66) hq hb
  rw [Nat.max_eq_left hW] at hr
  exact callFitsV_of_baseFits (_root_.ReductionDsl.atomicSig_ioCapSound 0 Empty) o x hb hr hn1 hn2

/-- **Per-sort-width fuel bound for the concrete PQ components.** `exactX` is a `CompXB` bound,
and at every environment whose charged sites satisfy `PqR` it is at most the `pqSw` site sum. -/
theorem pq_xV {I : Iface pqAtomicSig T} (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (w : Nat) (hw : 64 ≤ w) (hw' : w ≤ 192) (B_A : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    ∃ X', CompXB (fsWordA w B_A I) (pqE w hw) (pqEC I hI tc w B_A) cm X' ∧
      ∀ ρ, SitesOK (fsWordA w B_A I) (fun e ρ => PqR B_A w e ρ) cm ρ →
        X' ρ ≤ compSum (SiteW.honestV (O := pqAtomicOps) (I := I) kappa54 (B_A + w + 66) w 0)
          cm := by
  have hW : max 2 (max 84 (w + 1)) ≤ B_A + w + 66 := wop_le_Kb (by omega) hw le_rfl
  refine ⟨_, compXB_exactX _ _ _ (Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsuppFiniteAll_fsWordA
      pqLawful w B_A I (fun g => wfin_of_wfit _ (Computational.Proofs.WordRAM.Compile.PqSingleStage.wfit_of_pbTy _ (hS.cod g)))) cm,
    fun ρ hR => ?_⟩
  refine exactX_le_honest_sites _ _ _ (P := fun _ => True)
    (fun o _ x => Computational.Proofs.WordRAM.Compile.MacroWordSpecSum.opTableOKHonest_word54Sum
      (X := _root_.ReductionDsl.pqAtomicSamplers) _ _root_.Computational.Proofs.WordRAM.Compile.MacroWordAtomic.pqAtomicOps_shape w hw pqLawful
      (Computational.Proofs.WordRAM.Compile.MacroWordAtomic.atomicLeafIO_empty 0)
      Computational.Proofs.WordRAM.Compile.PqOpCode.pqOpEnc
      Computational.Proofs.WordRAM.Compile.PqOpCode.pqOpDec
      Computational.Proofs.WordRAM.Compile.PqOpCode.pqOpDec_enc' o trivial x)
    le_rfl (B_A + w + 66) w 0 (fun e ρ => PqR B_A w e ρ)
    (fun e ρ h => ⟨exprOps_true e, pqR_callFits hw e ρ h⟩) ?_ ?_ cm ρ hR
  · -- Sampler sites: `sampX = 6` (`atomicSampCode_XS`, UnifSamp.lean L628) and every atomic
    -- base sampler costs `≥ 1`, so `6 ≤ 54 * sCost ≤ honestV.s` (cf. `pq_hsc`, PqSingleStage L139).
    intro s Γ' e ρ' _
    have hX : (pqEC I hI tc w B_A).sampX s (e.eval ρ') = 6 := by
      show (Computational.Proofs.WordRAM.Compile.UnifSamp.atomicSampCode w
        Computational.Proofs.WordRAM.Compile.PqOpCode.pqSampId hI).XS s _ + 6 = 6
      rw [Computational.Proofs.WordRAM.Compile.UnifSamp.atomicSampCode_XS]
    have key : ∀ (X : _root_.ReductionDsl.Samplers pqAtomicSig), X = atomicBaseSamplers 0 Empty →
        ∀ s : X.Samp, 1 ≤ X.sCost s := by
      rintro X rfl s
      rcases s with _ | _ | b
      · exact le_rfl
      · exact Nat.le_add_left _ _
      · cases b <;> decide
    have hc := key _ hI s
    rw [hX, SiteW.honestV_s, kappa54]
    omega
  · intro g Γ' e ρ' h
    have hb := Expr.baseFits_eval_q (pq_opsBaseBoundedQ 2 w) hW e ρ' h.1 h.2.2
    exact pq_hqcV_base pqAtomicOps I (by omega) hw'
      B_A tc.enc _ hS.dom hS.has (fun g => tyFlat_of_pbTy _ (hS.dom g))
      (fun g => noNatTbl_of_pbTy _ (hS.dom g)) hS.nd hS.nc g _ hb

end Main

end Computational.Proofs.WordRAM.Compile.PqXV
