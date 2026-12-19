/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported RedOps theorems
public import Computational.Proofs.WordRAM.Session.SpkWidthCapOps  -- proof-setup: allow-public-import spkPureCapB appears in exported simCapOpB
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import sessSmallHmacOpB appears in exported implication lemma
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Session.AutoSessRestE2EOps
import Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.ReductionDsl.Fig8Atomic

/-!
# Width-Capped `RedOps` for `simFig8` / `simDeliverForge` (`SimLiftedCaps`, `#22`)

**Not trusted.** Proves width-capped `RedOps (fun o => simCapOpB o = true)` on
`(v1SessionRedsHaltedClamped …).simFig8` and `.simDeliverForge`, plus the
`sessSmallHmacOpB` implication bridge.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes toU8 v1SessionRedsHaltedClamped)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicPureOp AtomicSymOp Comp Expr Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (drReceiveAtomicC drSendAtomicC emptyE2EIface liftCompEmpty liftExpr
  renComp renExpr spqrRecvAtomicC spqrSendAtomicC wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (idKeyAtomLitE
  liftFig8Expr pkLitE sOpPure)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
  (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric
  (AstCostSpec astCompM astExprM badOpSpec compOps_of_badOp_zero exprOps_of_badOp_zero)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFOpB)
open Computational.Proofs.WordRAM.Session.AutoSessRestE2EOps
  (compOps_drReceiveC compOps_drSendC compOps_liftCompEmpty_of compOps_spqrRecvComp
  compOps_spqrSendComp compOps_wk1Comp e2eCapOpB exprOps_expectedAddrsE
  exprOps_liftExpr_of_spkPure exprOps_sendAddrsE)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (sessSmallHmacOpB)
open Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps (fig8CodeCapOpB
  pureCodeCapB)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_simDeliverForge_eq
  v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkPureCapB)

namespace Computational.Proofs.WordRAM.Session.SimLiftedCaps

/-! ## §1. `simSymCapB` / `simCapOpB` & Implication Bridge -/

/-- `AtomicSymOp` filter bounding `.hmacSha256Op w` to `w.1 < 2 ^ 32`. -/
@[expose] def simSymCapB : AtomicSymOp → Bool
  | .hmacSha256Op w => decide (w.1 < 2 ^ 32)
  | _ => true

/-- Width-capped operator predicate on `atomicSessionOps`: `spkPureCapB` on pure
operators, `simSymCapB` on symmetric operators, `true` elsewhere. -/
@[expose] def simCapOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | .inl (.inl (.inl (.inl p))) => spkPureCapB p
  | .inl (.inl (.inl (.inr (.inr s)))) => simSymCapB s
  | _ => true

theorem simCapOpB_imp_sessSmallHmacOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (h : simCapOpB o = true) : sessSmallHmacOpB o = true := by
  rcases o with ((((p | (_ | s)) | _) | _) | _)
  · rfl
  · rfl
  · cases s <;> first | rfl | exact h
  all_goals rfl

section SimHooks

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SimB" => simCapOpB (ℓ := ℓ) (Pt := Pt) (C := C)
  (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "Fig8B" => fig8CodeCapOpB (ℓ := ℓ) (Pt := Pt) (C := C)
  (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
local notation "SimP" => fun o => SimB o = true

private theorem pureCodeCapB_imp_spkPureCapB (p : AtomicPureOp)
    (h : pureCodeCapB p = true) : spkPureCapB p = true := by
  cases p <;> simp only [pureCodeCapB, spkPureCapB, decide_eq_true_eq] at h ⊢ <;>
    first | exact h | omega

private theorem badOp_zero_of_exprOps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps (fun o => p o = true) e → astExprM (badOpSpec I p) e ≤ 0 := by
  intro Γ t e
  induction e with
  | op o a ih =>
    intro ⟨ho, ha⟩
    have := ih ha
    simp only [astExprM]
    change (if p o = true then 0 else 1) + astExprM (badOpSpec I p) a ≤ 0
    rw [ho]; simp; omega
  | var _ | unit | bool _ | nat _ | none | nil =>
    intro _; exact Nat.le_refl 0
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    intro h; have := ih h; simp only [astExprM]; change 0 + _ ≤ 0; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
  | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩; have := ih1 h1; have := ih2 h2; simp only [astExprM]
    change 0 + _ + _ ≤ 0; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    intro ⟨h1, h2, h3⟩; have := ih1 h1; have := ih2 h2; have := ih3 h3; simp only [astExprM]
    change 0 + _ + _ + _ ≤ 0; omega

private theorem badOp_zero_of_compOps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => p o = true) c → astCompM (badOpSpec I p) c ≤ 0 := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e =>
    intro h
    have := badOp_zero_of_exprOps I p e h
    simp only [astCompM]; change 0 + _ ≤ 0; omega
  | bind _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩
    have := ih1 h1; have := ih2 h2
    simp only [astCompM]; change 0 + _ + _ ≤ 0; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    intro ⟨hb, h1, h2⟩
    have := badOp_zero_of_exprOps I p b hb; have := ih1 h1; have := ih2 h2
    simp only [astCompM]; change 0 + _ + _ + _ ≤ 0; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    intro ⟨he, hb⟩
    have := badOp_zero_of_exprOps I p e he; have := ih hb
    simp only [astCompM]; change 0 + _ + _ ≤ 0; omega
  | consumeFirstM _ l _ mk ih =>
    intro ⟨hl, hp, hm⟩
    have := badOp_zero_of_exprOps I p l hl; have := ih hp
    have := badOp_zero_of_exprOps I p mk hm
    simp only [astCompM]; change 0 + _ + _ + _ ≤ 0; omega
  | foldM _ l z _ ih =>
    intro ⟨hl, hz, hf⟩
    have := badOp_zero_of_exprOps I p l hl; have := badOp_zero_of_exprOps I p z hz
    have := ih hf
    simp only [astCompM]; change 0 + _ + _ + _ ≤ 0; omega

private theorem astExprM_renExpr {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I0 : Iface S0 T} (sp : AstCostSpec S0 O0 I0) :
    ∀ {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O0 Γ₁ t),
      astExprM sp (renExpr f e) = astExprM sp e := by
  intro Γ₁ Γ₂ t f e
  induction e generalizing Γ₂ <;> simp_all only [renExpr, astExprM]

private theorem astCompM_renComp {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I0 : Iface S0 T} (sp : AstCostSpec S0 O0 I0) :
    ∀ {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O0 I0 Γ₁ t),
      astCompM sp (renComp f c) = astCompM sp c := by
  intro Γ₁ Γ₂ t f c
  induction c generalizing Γ₂ <;> simp_all only [renComp, astCompM, astExprM_renExpr]

private theorem astExprM_wk1Expr {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I0 : Iface S0 T} (sp : AstCostSpec S0 O0 I0) {a b : Ty S0} {Γ : List (Ty S0)}
    (e : Expr O0 [a] b) :
    astExprM sp (wk1Expr (Γ := Γ) e) = astExprM sp e :=
  astExprM_renExpr sp _ e

private theorem astCompM_wk1Comp {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I0 : Iface S0 T} (sp : AstCostSpec S0 O0 I0) {a b : Ty S0} {Γ : List (Ty S0)}
    (c : Comp O0 I0 [a] b) :
    astCompM sp (wk1Comp (Γ := Γ) c) = astCompM sp c :=
  astCompM_renComp sp _ c

omit [SampleableType Pt] in
private theorem exprOps_liftExpr_sim {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    (he : ExprOps (fun o => e2eCapOpB o = true) e) :
    ExprOps SimP (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e) :=
  exprOps_liftExpr_of_spkPure SimP (fun _ h => h)
    (fun s hs => by cases s <;> first | rfl | exact decide_eq_true hs)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ e he

omit [SampleableType Pt] in
private theorem compOps_liftCompEmpty_sim {ι : Type} {T : OracleSpec ι}
    {I' : Iface ASig T} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') Γ t)
    (hc : CompOps (fun o => e2eCapOpB o = true) c) :
    CompOps SimP (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := I') c) :=
  compOps_liftCompEmpty_of SimP exprOps_liftExpr_sim c hc

omit [SampleableType Pt] in
private theorem ast_spqrSendAtomicC {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface ASig T) {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec I' SimB) (spqrSendAtomicC (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) ≤
      astExprM (badOpSpec I' SimB) inpE := by
  unfold spqrSendAtomicC; simp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (m := 0) ?_ _) ?_
  · exact badOp_zero_of_compOps I' SimB _
      (compOps_wk1Comp SimP _ (compOps_liftCompEmpty_sim _ (compOps_spqrSendComp _ _ trivial)))
  · change 0 + (0 + astExprM (badOpSpec I' SimB) inpE) + 0 ≤ _; omega

omit [SampleableType Pt] in
private theorem ast_spqrRecvAtomicC {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface ASig T) {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec I' SimB) (spqrRecvAtomicC (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) ≤
      astExprM (badOpSpec I' SimB) inpE := by
  unfold spqrRecvAtomicC; simp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (m := 0) ?_ _) ?_
  · exact badOp_zero_of_compOps I' SimB _
      (compOps_wk1Comp SimP _ (compOps_liftCompEmpty_sim _ (compOps_spqrRecvComp _ _ trivial)))
  · change 0 + (0 + astExprM (badOpSpec I' SimB) inpE) + 0 ≤ _; omega

omit [SampleableType Pt] in
private theorem ast_drSendAtomicC {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface ASig T) {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec I' SimB) (drSendAtomicC (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) ≤
      astExprM (badOpSpec I' SimB) inpE := by
  unfold drSendAtomicC; simp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (m := 0) ?_ _) ?_
  · exact badOp_zero_of_compOps I' SimB _
      (compOps_wk1Comp SimP _ (compOps_liftCompEmpty_sim _ (compOps_drSendC _ _ trivial)))
  · change 0 + (0 + astExprM (badOpSpec I' SimB) inpE) + 0 ≤ _; omega

omit [SampleableType Pt] in
private theorem ast_drReceiveAtomicC {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface ASig T) {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec I' SimB) (drReceiveAtomicC (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) ≤
      astExprM (badOpSpec I' SimB) inpE := by
  unfold drReceiveAtomicC; simp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (m := 0) ?_ _) ?_
  · exact badOp_zero_of_compOps I' SimB _
      (compOps_wk1Comp SimP _ (compOps_liftCompEmpty_sim _ (compOps_drReceiveC _ _ trivial)))
  · change 0 + (0 + astExprM (badOpSpec I' SimB) inpE) + 0 ≤ _; omega

omit [SampleableType Pt] in
private theorem ast_pkLitE {ι : Type} {T : OracleSpec.{0, 0} ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (pk : PublicKey) :
    astExprM (badOpSpec I' SimB) (pkLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ) pk) ≤ 0 := by
  apply badOp_zero_of_exprOps
  simp [pkLitE, ExprOps, sOpPure, simCapOpB, spkPureCapB, compMFOpB, compLitK, toU8]

omit [SampleableType Pt] in
private theorem ast_idKeyAtomLitE {ι : Type} {T : OracleSpec.{0, 0} ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (ik : IdentityKey) :
    astExprM (badOpSpec I' SimB) (idKeyAtomLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ) ik) ≤ 0 := by
  apply badOp_zero_of_exprOps
  simp [idKeyAtomLitE, ExprOps, sOpPure, simCapOpB, spkPureCapB, compMFOpB, compLitK, toU8]

omit [SampleableType Pt] in
private theorem ast_liftFig8Expr {ι : Type} {T : OracleSpec.{0, 0} ι} (I' : Iface ASig T) :
    ∀ {Γ : List (Ty ASig)} {a : Ty ASig} (e : Expr FOps Γ a),
      astExprM (badOpSpec I' SimB) (liftFig8Expr (K := K) (decT := decT) e) ≤
        astExprM (badOpSpec I' Fig8B) e := by
  intro Γ a e
  induction e with
  | op o arg ih =>
    rcases o with (p | (_ | s)) | _
    · simp only [liftFig8Expr, astExprM]
      change (if spkPureCapB p = true then 0 else 1) +
        astExprM (badOpSpec I' SimB) (liftFig8Expr (K := K) (decT := decT) arg) ≤
        (if pureCodeCapB p = true then 0 else 1) + astExprM (badOpSpec I' Fig8B) arg
      cases hp : pureCodeCapB p
      · cases spkPureCapB p <;> simp <;> omega
      · rw [pureCodeCapB_imp_spkPureCapB p hp]; simp; omega
    · simp only [liftFig8Expr, astExprM]
      change 0 + astExprM (badOpSpec I' SimB) (liftFig8Expr (K := K) (decT := decT) arg) ≤
        0 + astExprM (badOpSpec I' Fig8B) arg; omega
    · simp only [liftFig8Expr, astExprM]
      change (if simSymCapB s = true then 0 else 1) +
        astExprM (badOpSpec I' SimB) (liftFig8Expr (K := K) (decT := decT) arg) ≤
        (if fig8CodeCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam) (.inl (.inr (.inr s))) = true then 0 else 1) +
        astExprM (badOpSpec I' Fig8B) arg
      cases s <;> exact Nat.add_le_add_left ih _
    · simp only [liftFig8Expr, astExprM]
      change 0 + astExprM (badOpSpec I' SimB) (liftFig8Expr (K := K) (decT := decT) arg) ≤
        0 + astExprM (badOpSpec I' Fig8B) arg; omega
  | var _ | unit | bool _ | nat _ | none | nil => exact Nat.le_refl 0
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    simp only [liftFig8Expr, astExprM]; change 0 + _ ≤ 0 + _; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
  | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    simp only [liftFig8Expr, astExprM]; change 0 + _ + _ ≤ 0 + _ + _; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp only [liftFig8Expr, astExprM]; change 0 + _ + _ + _ ≤ 0 + _ + _ + _; omega

omit [SampleableType Pt] in
private theorem ast_fsRecvExpr {ι : Type} {T : OracleSpec.{0, 0} ι} (I' : Iface ASig T) (B0 B : ℕ) :
    astExprM (badOpSpec I' Fig8B)
      (Computational.Proofs.ReductionDsl.Fig8Atomic.fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B) ≤ 0 := by
  auto_ast

omit [SampleableType Pt] in
private theorem ast_fsSendExpr {ι : Type} {T : OracleSpec.{0, 0} ι} (I' : Iface ASig T) :
    astExprM (badOpSpec I' Fig8B)
      (Computational.Proofs.ReductionDsl.Fig8Atomic.fsSendExpr ℓ Pt C Dh encPt encT lam) ≤ 0 := by
  auto_ast

omit [SampleableType Pt] in
private theorem ast_optBytesLitE_addrAB {ι : Type} {T : OracleSpec.{0, 0} ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) :
    astExprM (badOpSpec I' SimB) (Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.optBytesLitE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)
      (CryptoVerification.E2E.paramsV1 C K idA idB).addrAB) ≤ 0 := by
  apply badOp_zero_of_exprOps
  have ha := Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.serializedPartyAddresses_len_le_36 .A .B
  cases h : (CryptoVerification.E2E.paramsV1 C K idA idB).addrAB with
  | none => trivial
  | some v => exact ⟨by have := ha v h; simp [simCapOpB, spkPureCapB, compLitK]; omega, trivial⟩

omit [SampleableType Pt] in
private theorem ast_optBytesLitE_addrBA {ι : Type} {T : OracleSpec.{0, 0} ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) :
    astExprM (badOpSpec I' SimB) (Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.optBytesLitE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)
      (CryptoVerification.E2E.paramsV1 C K idA idB).addrBA) ≤ 0 := by
  apply badOp_zero_of_exprOps
  have ha := Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.serializedPartyAddresses_len_le_36 .B .A
  cases h : (CryptoVerification.E2E.paramsV1 C K idA idB).addrBA with
  | none => trivial
  | some v => exact ⟨by have := ha v h; simp [simCapOpB, spkPureCapB, compLitK]; omega, trivial⟩

omit [SampleableType Pt] in
private theorem ast_wireSnap_optBytesLitE_addrAB {ι : Type} {T : OracleSpec.{0, 0} ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) :
    astExprM (badOpSpec I' SimB) (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)
      (CryptoVerification.E2E.paramsV1 C K idA idB).addrAB) ≤ 0 := by
  apply badOp_zero_of_exprOps
  have ha := Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.serializedPartyAddresses_len_le_36 .A .B
  cases h : (CryptoVerification.E2E.paramsV1 C K idA idB).addrAB with
  | none => trivial
  | some v => exact ⟨by have := ha v h; simp [simCapOpB, spkPureCapB, compLitK]; omega, trivial⟩

omit [SampleableType Pt] in
private theorem ast_wireSnap_optBytesLitE_addrBA {ι : Type} {T : OracleSpec.{0, 0} ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (idA idB : IdentityKey) :
    astExprM (badOpSpec I' SimB) (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)
      (CryptoVerification.E2E.paramsV1 C K idA idB).addrBA) ≤ 0 := by
  apply badOp_zero_of_exprOps
  have ha := Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.serializedPartyAddresses_len_le_36 .B .A
  cases h : (CryptoVerification.E2E.paramsV1 C K idA idB).addrBA with
  | none => trivial
  | some v => exact ⟨by have := ha v h; simp [simCapOpB, spkPureCapB, compLitK]; omega, trivial⟩

local macro "with_sim_ast_hyps" : tactic => `(tactic| (
  have _hRenE := @astExprM_renExpr
  have _hRenC := @astCompM_renComp
  have _hWkE := @astExprM_wk1Expr
  have _hWkC := @astCompM_wk1Comp
  have _hSpqrS := @ast_spqrSendAtomicC ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hSpqrR := @ast_spqrRecvAtomicC ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hDrS := @ast_drSendAtomicC ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hDrR := @ast_drReceiveAtomicC ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hPk := @ast_pkLitE ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hId := @ast_idKeyAtomLitE ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hLF := @ast_liftFig8Expr ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hFsR := @ast_fsRecvExpr ℓ Pt _ _ C Dh encPt encT lam
  have _hFsS := @ast_fsSendExpr ℓ Pt _ _ C Dh encPt encT lam
  have _hAB := @ast_optBytesLitE_addrAB ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hBA := @ast_optBytesLitE_addrBA ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hWAB := @ast_wireSnap_optBytesLitE_addrAB ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hWBA := @ast_wireSnap_optBytesLitE_addrBA ℓ Pt _ _ C K Dh encPt encT decT lam))

omit [SampleableType Pt] in
private theorem ast_keptSendAtomicE {ι : Type} {T : OracleSpec.{0, 0} ι} (I' : Iface ASig T)
    (idA idB : IdentityKey) {Γ : List (Ty ASig)} (kE) :
    astExprM (badOpSpec I' SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept.keptSendAtomicE
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB (Γ := Γ) kE) ≤
      astExprM (badOpSpec I' SimB) kE := by
  with_sim_ast_hyps; auto_ast

omit [SampleableType Pt] in
private theorem ast_parseRecvRawAtomicC {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface ASig T) (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec I' SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.parseRecvRawAtomicC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) I' idA idB Bc (Γ := Γ) inpE) ≤
      astExprM (badOpSpec I' SimB) inpE := by
  with_sim_ast_hyps; auto_ast

omit [SampleableType Pt] in
private theorem ast_wireSnap_parseRecvAtomicC {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface ASig T) (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec I' SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.parseRecvAtomicC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB Bc I' (Γ := Γ) inpE) ≤
      astExprM (badOpSpec I' SimB) inpE := by
  with_sim_ast_hyps; auto_ast

private theorem ast_onAcceptPureAtomicC (L qep : ℕ) {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.onAcceptPureAtomicC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) L qep (Γ := Γ) inpE) ≤
      astExprM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB) inpE := by
  with_sim_ast_hyps; auto_ast

private theorem ast_onAnswerPureAtomicC (L qep : ℕ) {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.onAnswerPureAtomicC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) L qep (Γ := Γ) inpE) ≤
      astExprM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB) inpE := by
  have _hAcc := @ast_onAcceptPureAtomicC ℓ Pt _ _ _ C K Dh encPt encT decT lam
  auto_ast

private theorem ast_evalCKSAtomicC (idA idB : IdentityKey) (L B_cap T Kc : ℕ)
    {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.evalCKSAtomicC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L B_cap T Kc (Γ := Γ) inpE) ≤
      astExprM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB) inpE := by
  with_sim_ast_hyps; auto_ast

private theorem ast_semResyncAtomicC (idA idB : IdentityKey) (L qep T : ℕ)
    {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.semResyncAtomicC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L qep T (Γ := Γ) inpE) ≤
      astExprM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB) inpE := by
  have _hAcc := @ast_onAcceptPureAtomicC ℓ Pt _ _ _ C K Dh encPt encT decT lam
  with_sim_ast_hyps; auto_ast

private theorem ast_semFwdAnswerAtomicC (idA idB : IdentityKey) (L qep T : ℕ)
    {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.semFwdAnswerAtomicC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L qep T (Γ := Γ) inpE) ≤
      astExprM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB) inpE := by
  have _hAns := @ast_onAnswerPureAtomicC ℓ Pt _ _ _ C K Dh encPt encT decT lam
  with_sim_ast_hyps; auto_ast

private theorem ast_semFwdHookAtomicC (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    {Γ : List (Ty ASig)} (inpE) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.semFwdHookAtomicC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L qep B_cap T Kc (Γ := Γ) inpE) ≤
      astExprM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB) inpE := by
  have _hAns := @ast_semFwdAnswerAtomicC ℓ Pt _ _ _ C K Dh encPt encT decT lam
  have _hEval := @ast_evalCKSAtomicC ℓ Pt _ _ _ C K Dh encPt encT decT lam
  have _hRes := @ast_semResyncAtomicC ℓ Pt _ _ _ C K Dh encPt encT decT lam
  auto_ast

private theorem ast_dfRecvHookC (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIfaceDF ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd.dfRecvHookC
        (ℓ := ℓ) (Pt := Pt) C K idA idB Dh encPt encT decT lam qep q) ≤ 0 := by
  have _hPR := @ast_parseRecvRawAtomicC ℓ Pt _ _ C K Dh encPt encT decT lam
  have _hWS := @ast_wireSnap_parseRecvAtomicC ℓ Pt _ _ C K Dh encPt encT decT lam
  with_sim_ast_hyps; auto_ast

private theorem ast_simFig8StepSend (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8HaltedStepSendC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) idA idB qep q) ≤ 0 := by
  have _hKS := @ast_keptSendAtomicE ℓ Pt _ _ C K Dh encPt encT decT lam
  with_sim_ast_hyps; auto_ast

private theorem ast_simFig8StepCorr (idA idB : IdentityKey) (q : ℕ) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr.simFig8StepCorrC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) idA idB q) ≤ 0 := by
  with_sim_ast_hyps; auto_ast

private theorem ast_simFig8FwdHook (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec
        (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp ≤ 0 :=
  (ast_semFwdHookAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0).trans
    (Nat.le_refl 0)

private theorem ast_simFig8RecvSame (idA idB : IdentityKey) (qep q : ℕ) :
    astCompM (badOpSpec (ReductionDsl.fig8SmIface ℓ Pt) SimB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec
        (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp ≤ 0 := by
  have _hFwd := @ast_semFwdHookAtomicC ℓ Pt _ _ _ C K Dh encPt encT decT lam
  auto_ast

end SimHooks

/-! ## §2. Top-level `RedOps simCapOpB` Closers -/

section TopClosers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local macro "with_sim_ast_hyps_top" C:ident K:ident Dh:ident encPt:ident encT:ident decT:ident lam:ident : tactic => `(tactic| (
  have _hRenE := @astExprM_renExpr
  have _hRenC := @astCompM_renComp
  have _hWkE := @astExprM_wk1Expr
  have _hWkC := @astCompM_wk1Comp
  have _hSpqrS := @ast_spqrSendAtomicC ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hSpqrR := @ast_spqrRecvAtomicC ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hDrS := @ast_drSendAtomicC ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hDrR := @ast_drReceiveAtomicC ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hPk := @ast_pkLitE ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hId := @ast_idKeyAtomLitE ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hLF := @ast_liftFig8Expr ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hFsR := @ast_fsRecvExpr ℓ Pt _ _ $C $Dh $encPt $encT $lam
  have _hFsS := @ast_fsSendExpr ℓ Pt _ _ $C $Dh $encPt $encT $lam
  have _hAB := @ast_optBytesLitE_addrAB ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hBA := @ast_optBytesLitE_addrBA ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hWAB := @ast_wireSnap_optBytesLitE_addrAB ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hWBA := @ast_wireSnap_optBytesLitE_addrBA ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam))

/-- **Unconditional width-capped `RedOps simCapOpB` on `R.simFig8`**. -/
theorem v1SessionRedsHaltedClamped_simFig8_redOps_simCap
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => simCapOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simFig8 := by
  rw [v1SessionRedsHaltedClamped_simFig8_eq]
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHalted,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHaltedReal]
  split_ifs
  · refine ⟨compOps_of_badOp_zero _ _ (by with_sim_ast_hyps_top C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (by
        have _hSS := @ast_simFig8StepSend ℓ Pt _ _ _ C K Dh encPt encT decT lam
        have _hSC := @ast_simFig8StepCorr ℓ Pt _ _ _ C K Dh encPt encT decT lam
        have _hFH := @ast_simFig8FwdHook ℓ Pt _ _ _ C K Dh encPt encT decT lam
        have _hRS := @ast_simFig8RecvSame ℓ Pt _ _ _ C K Dh encPt encT decT lam
        have _hSF := @ast_semFwdHookAtomicC ℓ Pt _ _ _ C K Dh encPt encT decT lam
        have _hPR := @ast_parseRecvRawAtomicC ℓ Pt _ _ C K Dh encPt encT decT lam
        have _hWS := @ast_wireSnap_parseRecvAtomicC ℓ Pt _ _ C K Dh encPt encT decT lam
        with_sim_ast_hyps_top C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (by with_sim_ast_hyps_top C K Dh encPt encT decT lam; auto_ast)⟩
  · exact ⟨compOps_of_badOp_zero _ _ (by auto_ast),
      compOps_of_badOp_zero _ _ (by auto_ast), compOps_of_badOp_zero _ _ (by auto_ast)⟩

/-- **Unconditional width-capped `RedOps simCapOpB` on `R.simDeliverForge`**. -/
theorem v1SessionRedsHaltedClamped_simDeliverForge_redOps_simCap
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => simCapOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge := by
  rw [v1SessionRedsHaltedClamped_simDeliverForge_eq]
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.simDeliverForgeRedProgHalted]
  split_ifs
  · refine ⟨compOps_of_badOp_zero _ _ (by with_sim_ast_hyps_top C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (by
        have _hDF := @ast_dfRecvHookC ℓ Pt _ _ _ C K Dh encPt encT decT lam
        have _hKS := @ast_keptSendAtomicE ℓ Pt _ _ C K Dh encPt encT decT lam
        with_sim_ast_hyps_top C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (by with_sim_ast_hyps_top C K Dh encPt encT decT lam; auto_ast)⟩
  · exact ⟨compOps_of_badOp_zero _ _ (by auto_ast),
      compOps_of_badOp_zero _ _ (by auto_ast), compOps_of_badOp_zero _ _ (by auto_ast)⟩

end TopClosers

end Computational.Proofs.WordRAM.Session.SimLiftedCaps
