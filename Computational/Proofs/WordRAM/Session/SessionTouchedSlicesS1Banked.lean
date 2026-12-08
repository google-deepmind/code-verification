/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainStages  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessionTouchedClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer  -- proof-setup: allow-public-import shared sibling definitions and theorems
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs  -- proof-setup: allow-public-import shared sibling definitions and theorems
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

/-!
# SessionTouchedSlicesS1Banked — banked coroutine target specs and Slice s1 dynamic closers

**Not trusted.** Split sub-module of `SessionTouchedSlices` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

open OracleSpec
open CryptoVerification.E2E.Abstract (sessionGameAnsBound)
open CryptoVerification.E2E.RAM (SessG gameOf)
open SessionPrim (SessOp)
open MainSecurity (BitCodec OracleRAMTransducer RAMCfg RAMMacros RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot ShortAnsAt TransducerWireSpec ansBudgetSum ramRunPhase stepFuel)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec GhostStT Iface Ops Sig Ty atomicSig
  recvResultT smRT)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (ramPhaseHaltsAt_of_phaseOKG_q_wireIso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift dynExtOps dynIdKeyE elimDynComp
  elimDynExpr liftStaticC liftStaticE noLIdsC noLIdsE)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynPatchInitOnlyRed elimDynInitOnlyRed
  mkInitOnlyDynRed noLIdsC_patchIdsInComp patchIdPairBound patchIdPairExpr patchIdsInComp
  patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (optRecv_noTbl smRBits smR_decR)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Banked

/-! ## §2. Banked Coroutine Target Specs (`Step1HaltStep`, `Coin1HaltStep`),
`prependConstIds` Lifters, & Dynamic Slice `s1` Closers (`#25`–`#29`) -/

section BankedSpecAndSliceS1Headline

/-! ### 2.1 Exact Banked Linker Target Bundles (`Step1HaltStep`, `Coin1HaltStep`) -/

/-- Exact `.1` (`RAMPhaseHaltsStepAt ... (bankSz w)`) bundle matching
`BankedChainStages.Step1Spec.{hInit, hStep, hFin}` character-for-character when instantiated at
`qInit := Q_init.qTotal`, `qStep := Q_step.qTotal`, `qFin := Q_fin.qTotal`. -/
structure Step1HaltStep {ιP ιG ιW ιT : Type}
    (Prim : OracleSpec ιP) (G_in : OracleSpec ιG) (G_out : OracleSpec ιW) (T : OracleSpec ιT)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {outIn In aIn : Type} [BitCodec aIn]
    (w : ℕ) (bPrim : Prim.Domain → ℕ)
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    (ansG_out : G_out.Domain → ℕ)
    (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (toIn : outIn → In)
    (paMode : PassAInMode)
    (qFuel qInit qStep qFin : ℕ)
    (Inv : ℕ → RAMSnapshot R.r → Prop) : Prop where
  hInit : ∀ x_out : outIn,
    RAMPhaseHaltsStepAt (Prim + G_out) w R.initP R.tInit qInit (bankSz w)
      (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
      (fun aBits snap₀ =>
        (match paMode with
          | .unitAIn => BitCodec.encode (ws.cAIn.decodeOut aBits) = []
          | .slotAIn aLen => aBits.length = aLen ∧ aBits = BitCodec.encode (ws.cAIn.decodeOut aBits)) ∧
        Inv qFuel snap₀)
      (RAMSnapshot.empty R.r) (ws.cIn.encode (toIn x_out))
  hStep : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r),
    Inv (fuel + 1) snap →
    ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in →
      let T_g := stepFuel w R.tStep R.tStepK ws.game gq
      RAMPhaseHaltsStepAt (Prim + G_out) w R.handleP T_g qStep (bankSz w)
        (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun outBits snap' =>
          outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq ++ outBits ∧
          Inv fuel snap')
        snap (ws.game.encQ gq)
  hFin : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r),
    Inv fuel snap →
    ∀ b : Bool,
      RAMPhaseHaltsStepAt (Prim + G_out) w R.finishP R.tFin qFin (bankSz w)
        (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ _ => True) snap (ws.cAOut.encode b)

/-! ### 2.2 Query-Budget Monotonicity & Black-Box `prependConstIds` Lifters -/

theorem smRBits_pair_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (q : (SessG ℓ).Domain) (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) :
    BitCodec.encode (⟨q, (gameOf (SessG ℓ)).decR q (smRBits q v)⟩ : Σ q', (SessG ℓ).Range q') =
      BitCodec.encode q ++ smRBits q v := by
  rw [smR_decR (ℓ := ℓ) (Pt := Pt) q v]
  have hrr : BitCodec.encode (v.2.1.map ReductionDsl.recvResultDec) =
      ((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec (optRecv_noTbl ℓ Pt)).encode v.2.1 := by
    rcases v.2.1 with _ | (⟨⟩ | ⟨_, _, m?⟩)
    · rfl
    · rfl
    · cases m? <;> rfl
  rcases q with ((((q0 | q1) | q2) | q3) | q4)
  · rfl
  · rfl
  · exact congrArg (BitCodec.encode (.inl (.inl (.inr q2)) : (SessG ℓ).Domain) ++ ·) hrr
  · exact congrArg (BitCodec.encode (.inl (.inr q3) : (SessG ℓ).Domain) ++ ·) hrr
  · change BitCodec.encode (.inr q4 : (SessG ℓ).Domain) ++ BitCodec.encode (v.2.2.map id) =
      BitCodec.encode (.inr q4 : (SessG ℓ).Domain) ++ smRBits (.inr q4) v
    congr 1; dsimp only [smRBits]; cases v.2.2 <;> rfl

theorem spkSessRespCap_le_sessionGameAnsBound {ℓ qep n : ℕ} (hℓ : ℓ < 10 ^ 6) :
    spkSessRespCap ℓ ≤ sessionGameAnsBound ℓ qep n := by
  unfold spkSessRespCap sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack
  omega

/-! ### 2.4 Syntactic `size` & `cost` Preservation for `dynPatchInitOnlyRed` -/

private theorem bits_pos_s1 (n : ℕ) : 1 ≤ ReductionDsl.bits n := by
  unfold ReductionDsl.bits; omega

private theorem expr_size_pos {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : 1 ≤ e.size := by
  induction e with
  | nat n => dsimp only [Expr.size]; exact bits_pos_s1 n
  | _ => simp only [Expr.size]; omega

private theorem liftStaticE_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      (liftStaticE e).size = e.size := by
  intro Γ t e; induction e <;> simp [liftStaticE, Expr.size, *]

private theorem liftStaticC_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      (liftStaticC c).size = c.size := by
  intro Γ t c; induction c <;> simp [liftStaticC, Comp.size, liftStaticE_size, *]

private theorem patchIdPairBound_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {v₁ v₂ r : Ty (atomicSig ℓ Pt)}
    (k₁ : Expr O Γ v₁) (k₂ : Expr O Γ v₂) (restE : Expr O Γ r) :
    ∀ a', patchIdPairBound k₁ k₂ restE = some a' →
      a'.size ≤ 18 * (.pair (.pair k₁ k₂) restE : Expr O Γ _).size := by
  cases v₁ with
  | base b₁ =>
    cases b₁ with
    | idKey =>
      cases v₂ with
      | base b₂ =>
        cases b₂ with
        | idKey =>
          intro a' ha'; cases ha'
          have hs1 := expr_size_pos k₁
          have hs2 := expr_size_pos k₂
          simp only [dynIdKeyE, Expr.size, liftStaticE_size, dynExtOps]; omega
        | _ => intro _ h; cases h
      | _ => intro _ h; cases h
    | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem patchIdPairExpr_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (a : Expr O Γ u) :
    ∀ a', patchIdPairExpr a = some a' → a'.size ≤ 18 * a.size := by
  cases a with
  | pair p restE =>
    cases p with
    | pair k₁ k₂ => exact patchIdPairBound_size k₁ k₂ restE
    | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem patchIdsInExpr_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      (patchIdsInExpr e).size ≤ 18 * e.size := by
  intro Γ t e
  induction e with
  | pair a b iha ihb | fst a iha =>
      simp only [patchIdsInExpr, Expr.size]; omega
  | letE a b iha ihb =>
      dsimp only [patchIdsInExpr]
      cases hp : patchIdPairExpr a with
      | some a' =>
          have hs := patchIdPairExpr_size a a' hp
          simp only [Expr.size, liftStaticE_size]; omega
      | none =>
          simp only [Expr.size]; omega
  | _ =>
      simp only [patchIdsInExpr, liftStaticE_size]; omega

private theorem patchIdsInComp_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      (patchIdsInComp c).size ≤ 18 * c.size := by
  intro Γ t c
  induction c with
  | ret e =>
      have hs := patchIdsInExpr_size e
      simp only [patchIdsInComp, Comp.size]; omega
  | bind c k ihc ihk =>
      simp only [patchIdsInComp, Comp.size]; omega
  | _ =>
      simp only [patchIdsInComp, liftStaticC_size]; omega

private theorem elimDynExpr_size_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (h : noLIdsE e = true) :
    (elimDynExpr L e).size ≤ e.size := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [elimDynExpr, Expr.size]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
      simp only [noLIdsE] at h; have := ih h; simp only [elimDynExpr, Expr.size]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      have := iha h.1; have := ihb h.2
      simp only [elimDynExpr, Expr.size]; omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      have := iha h.1.1; have := ihb h.1.2; have := ihc h.2
      simp only [elimDynExpr, Expr.size]; omega
  | op o a ih =>
      rcases o with o | (_ | _)
      · simp only [noLIdsE] at h; have := ih h; simp only [elimDynExpr, Expr.size]; omega
      · simp only [noLIdsE] at h; have := ih h
        cases ‹Bool› <;>
          simp only [elimDynExpr, ↓reduceIte, Bool.false_eq_true, Expr.size, dynExtOps] <;> omega
      · simp only [noLIdsE] at h; exact nomatch h

private theorem elimDynComp_size_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (L : PureOpLift ℓ Pt O) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (h : noLIdsC c = true) :
    (elimDynComp L c).size ≤ c.size := by
  induction c with
  | ret e | sample _ e | query _ e =>
      have := elimDynExpr_size_le_of_noLIds L e h
      simp only [elimDynComp, Comp.size]; omega
  | bind c k ihc ihk =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := ihc h.1; have := ihk h.2; simp only [elimDynComp, Comp.size]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L b h.1.1
      have := ihc h.1.2; have := ihd h.2; simp only [elimDynComp, Comp.size]; omega
  | iter n e body ih | findM n e body ih | anyM n e body ih | mapM n e body ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L e h.1; have := ih h.2
      simp only [elimDynComp, Comp.size]; omega
  | consumeFirstM n l p mk ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L l h.1.1; have := ih h.1.2
      have := elimDynExpr_size_le_of_noLIds L mk h.2; simp only [elimDynComp, Comp.size]; omega
  | foldM n l z f ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L l h.1.1
      have := elimDynExpr_size_le_of_noLIds L z h.1.2; have := ih h.2
      simp only [elimDynComp, Comp.size]; omega

private theorem comp_renameM_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
      {t : Ty S} (c : Comp O I Γ t), (c.renameM ξ).size = c.size := by
  intro Γ Δ ξ t c; induction c generalizing Δ <;> simp [Comp.renameM, Comp.size, *]

theorem dynPatchInitOnlyRed_size_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out) :
    (dynPatchInitOnlyRed L R₀).size ≤ R₀.size + 18 * R₀.init.size + 16 ∧
    (dynPatchInitOnlyRed L R₀).handle.cost = R₀.handle.cost ∧
    (dynPatchInitOnlyRed L R₀).finish.cost = R₀.finish.cost := by
  have hNo := noLIdsC_patchIdsInComp R₀.init
  have hPsz := patchIdsInComp_size R₀.init
  have hEsz := elimDynComp_size_le_of_noLIds L (patchIdsInComp R₀.init) hNo
  refine ⟨?_, rfl, rfl⟩
  simp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, CostedReduction.size,
    Comp.size, Expr.size, Expr.v0, Expr.v1, comp_renameM_size]
  omega

@[expose] def sessBankedPrimCap (ℓ : ℕ) : SessOp → ℕ
  | .spqr .spqrBraidSend => 2 ^ 20
  | o => sessOpAnsCap ℓ o

theorem sessBankedPrimCap_le_opCap (ℓ : ℕ) (o : SessOp) :
    sessBankedPrimCap ℓ o ≤ sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> dsimp only [sessBankedPrimCap, sessOpAnsCap] <;> omega
  · cases o <;> dsimp only [sessBankedPrimCap, sessOpAnsCap] <;> omega
  · cases o <;> dsimp only [sessBankedPrimCap, sessOpAnsCap] <;> omega
  all_goals dsimp only [sessBankedPrimCap, sessOpAnsCap]; omega

theorem ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso
    {S₀ : Sig} {O : Ops S₀} {ι ιW : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W)
    {w : ℕ} (hw : 0 < w) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q B bankSize : ℕ) (ansW : W.Domain → ℕ)
    (hNE : ShortAnsNonemptyAt W ansW) (hBank : B ≤ bankSize)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG
      w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hQfit : Computational.Proofs.WordRAM.Compile.CompileSim.compQFit Ans Q_dom cm ρ)
    (hPA : ∀ g x y, Q_dom g x →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hTouch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsStepAt W w p fuel Q bankSize ansW
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap' => post out snap' ∧ ∀ a ∈ snap'.touched, a < B) snap bs := by
  have hHalts : RAMPhaseHaltsAt W w RAMMacros.none p fuel Q bankSize ansW post snap bs :=
    ramPhaseHaltsAt_of_phaseOKG_q_wireIso e w RAMMacros.none enc Ans Q_dom p fuel Q bankSize
      ansW snap bs cm ρ m Rel post hOK hQfit hPA hQ
      (fun o ho out c hsome => by
        subst hsome
        exact fun a ha => lt_of_lt_of_le (hTouch ho a ha) hBank)
      (fun out s v _ hvW hvg hrel => hPost out s v hvW hvg hrel)
  refine Computational.Proofs.WordRAM.Compile.Touched.NativePhase.ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
    W hw hNE hBank hHalts (fun {out c_end} ho => ?_)
  rw [Computational.Proofs.WordRAM.Session.WireTransport.ramRunPhase_transport e] at ho
  exact hTouch (Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.supportWhere_wireIso_subset e
    (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (ShortAnsAt W ansW)
    (fun q a ha =>
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.shortAnsAt_wireIso_iff
        e ansW q a).mp ha)
    _ ho)

end BankedSpecAndSliceS1Headline

end Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Banked
