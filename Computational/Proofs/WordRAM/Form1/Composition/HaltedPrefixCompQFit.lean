/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (compQFit in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (adapterBaseMP / X25519Pt in witness statements)
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
-- proof-setup: allow-public-import (haltedPurePrefixRed2Guarded in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
-- proof-setup: allow-public-import (prefixNoSessQDom / prefixStage2QDom in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group

/-!
# Stage-1 & Stage-2 `compQFit` Closers for `#67` (`HaltedPrefixCompQFit`)

Untrusted, proofs only (`Computational/Proofs/`, standard Lean kernel foundations, zero option
raises). Establishes wire-query domain `compQFit` across all 6 phases of both
`Rp := haltedPurePrefixRed2Sat` and `Rp' := haltedPurePrefixRed2Guarded`:

1. **Stage-1 `compQFit` (`prefixNoSessQDom`)**: `haltedPrefix_stage1_compQFit` and
   `haltedPrefixGuarded_stage1_compQFit` on `init`, `handlePre`, and `chDone` (for all `A` and `k`).
2. **Stage-2 `compQFit` (`prefixStage2QDom`)**: `haltedPrefix_stage2_compQFit` and
   `haltedPrefixGuarded_stage2_compQFit` on `resume`, `handlePost` (under `|enc t| ≤ nIO`), and
   `finish` (for all `A` and `k`).
3. **Closed Certificate & Four Zero-Binder `X25519Pt` Witnesses** (Regime A & Regime B).
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open MainSecurity (BitCodec RAMWordWindow)
open SignalPqxdh (HandshakeHdr Primitives QueryBudget Setup)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (E2EPureOp boolToParty e2eOps e2ePartneredInnerBytes e2eSig
  partyToBool)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open ReductionDsl (Comp Env Expr Iface Ops Sig TwoStageCostedReduction Ty Var atomicE2EOps
  atomicPureOps atomicSig e2eSessionTargetIface liftRen prefixCtxT smQT smQenc)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftEnv liftTy
  liftTy_denote_eq liftVal liftVal_heq wk1Comp wk1Ren)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl TEmbed
  guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR2)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (compQFit_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (prefixNoSessQDom
  prefixStage2QDom)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (liftC_renameM
  queriesIn_isLeft_liftE reSampC_renameM renComp_eq_renameM wireEval_compUnInl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  liftPureRed2 prefixLiftIface prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl exprUnInl_eval)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionToQ)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castExpr lift1Comp liftE2EExpr
  liftE2EExpr_eval liftSessionComp liftSessionTag)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (HaltedPrefixSubprograms drvHaltedTy
  prefixHandlePostHalted prefixHandlePreHalted_queries prefixKiStepHaltedC_queries prefixRedHalted)

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit

section CompQFitStage2

private theorem env_liftRen {S₀ : Sig} {Γ Δ : List (Ty S₀)} {a : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

private theorem compQFit_compUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps IsInlOp c) (ρ : Env Γ),
      compQFit A Q (compUnInl c h) ρ ↔ compQFit A Q c ρ
  | _, _, .ret _, _, _ => Iff.rfl
  | _, _, .sample _ _, _, _ => Iff.rfl
  | _, _, .query _ e, h, ρ => by simp only [compUnInl, compQFit, exprUnInl_eval e h ρ]
  | _, _, .bind c k, h, ρ => by
      simp only [compUnInl, compQFit, wireEval_compUnInl c h.1 ρ, compQFit_compUnInl A Q c h.1 ρ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        compQFit_compUnInl A Q k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval b h.1 ρ]
      cases b.eval ρ <;>
        simp [compQFit_compUnInl A Q c h.2.1 ρ, compQFit_compUnInl A Q d h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval e h.1 ρ]
      cases e.eval ρ with
      | none => exact compQFit_compUnInl A Q n h.2.1 ρ
      | some x => exact compQFit_compUnInl A Q s h.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval e h.1 ρ]
      cases e.eval ρ with
      | inl x => exact compQFit_compUnInl A Q l h.2.1 (.cons x ρ)
      | inr y => exact compQFit_compUnInl A Q r h.2.2 (.cons y ρ)
  | _, _, .iter _ e body, h, ρ => by
      have hb : (fun a => wireEval (compUnInl body h.2) (.cons a ρ)) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_compUnInl body h.2 (.cons a ρ)
      simp only [compUnInl, compQFit, exprUnInl_eval e h.1 ρ, hb]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ =>
        compQFit_compUnInl A Q body h.2 (.cons a ρ)
  | _, _, .findM _ l p, h, ρ
  | _, _, .anyM _ l p, h, ρ
  | _, _, .mapM _ l p, h, ρ
  | _, _, .consumeFirstM _ l p _, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval l h.1 ρ]
      exact forall₂_congr fun x _ => compQFit_compUnInl A Q _ _ (.cons x ρ)
  | _, _, .foldM _ l z f, h, ρ => by
      have hf : (fun x acc => wireEval (compUnInl f h.2.2) (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc => wireEval_compUnInl f h.2.2 (.cons x (.cons acc ρ))
      simp only [compUnInl, compQFit, exprUnInl_eval l h.1 ρ, exprUnInl_eval z h.2.1 ρ, hf]
      exact forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
        forall₂_congr fun acc _ => compQFit_compUnInl A Q f h.2.2 (.cons x (.cons acc ρ))

private theorem compQFit_of_queriesIn {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {U : I.Tag → Prop} (hUQ : ∀ g, U g → ∀ x, Q g x) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      QueriesIn U c → ∀ ρ : Env Γ, compQFit A Q c ρ
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, hg, ρ => hUQ g hg (e.eval ρ)
  | _, _, .bind c k, h, ρ =>
      ⟨compQFit_of_queriesIn A Q hUQ c h.1 ρ,
       fun x _ => compQFit_of_queriesIn A Q hUQ k h.2 (.cons x ρ)⟩
  | _, _, .ite b c d, h, ρ => by
      dsimp only [compQFit]
      split_ifs
      · exact compQFit_of_queriesIn A Q hUQ c h.1 ρ
      · exact compQFit_of_queriesIn A Q hUQ d h.2 ρ
  | _, _, .caseOpt e n s, h, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | none => exact compQFit_of_queriesIn A Q hUQ n h.1 ρ
      | some x => exact compQFit_of_queriesIn A Q hUQ s h.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | inl x => exact compQFit_of_queriesIn A Q hUQ l h.1 (.cons x ρ)
      | inr y => exact compQFit_of_queriesIn A Q hUQ r h.2 (.cons y ρ)
  | _, _, .iter _ _ body, hb, ρ =>
      fun _ _ a _ => compQFit_of_queriesIn A Q hUQ body hb (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ =>
      fun x _ => compQFit_of_queriesIn A Q hUQ p hp (.cons x ρ)
  | _, _, .anyM _ _ p, hp, ρ =>
      fun x _ => compQFit_of_queriesIn A Q hUQ p hp (.cons x ρ)
  | _, _, .mapM _ _ f, hf, ρ =>
      fun x _ => compQFit_of_queriesIn A Q hUQ f hf (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, hp, ρ =>
      fun x _ => compQFit_of_queriesIn A Q hUQ p hp (.cons x ρ)
  | _, _, .foldM _ _ _ f, hf, ρ =>
      fun _ _ _ _ acc _ => compQFit_of_queriesIn A Q hUQ f hf (.cons _ (.cons acc ρ))

private theorem queriesIn_inlR {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S₀ T') (Rt : RestQ S₀ T') {U : I'.Tag → Prop} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I' Γ t),
      QueriesIn U c →
      QueriesIn (Sum.elim U (fun _ => False)) (Comp.inlR I' Rt c)
  | _, _, .ret _, _ => trivial
  | _, _, .sample _ _, _ => trivial
  | _, _, .query _ _, h => h
  | _, _, .bind c k, h => ⟨queriesIn_inlR I' Rt c h.1, queriesIn_inlR I' Rt k h.2⟩
  | _, _, .ite _ c d, h => ⟨queriesIn_inlR I' Rt c h.1, queriesIn_inlR I' Rt d h.2⟩
  | _, _, .caseOpt _ n s, h => ⟨queriesIn_inlR I' Rt n h.1, queriesIn_inlR I' Rt s h.2⟩
  | _, _, .caseSum _ l r, h => ⟨queriesIn_inlR I' Rt l h.1, queriesIn_inlR I' Rt r h.2⟩
  | _, _, .iter _ _ b, hb => queriesIn_inlR I' Rt b hb
  | _, _, .findM _ _ p, hp => queriesIn_inlR I' Rt p hp
  | _, _, .anyM _ _ p, hp => queriesIn_inlR I' Rt p hp
  | _, _, .mapM _ _ f, hf => queriesIn_inlR I' Rt f hf
  | _, _, .consumeFirstM _ _ p _, hp => queriesIn_inlR I' Rt p hp
  | _, _, .foldM _ _ _ f, hf => queriesIn_inlR I' Rt f hf

private theorem prefixStage2QDom_inl_inl {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (g : {o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op //
      (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true})
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inl g))).denote) :
    prefixStage2QDom ℓ Pt MP w nIO hw0 (.inl (.inl g)) x := by
  intro sq hEq
  have h1 : (prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl g)) x =
      .inl ((Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2ePrimBij ℓ Pt (SessG ℓ) MP
        (e2eSessionTargetIfaceR ℓ Pt w hw0)).toP (.inl g) x) := rfl
  rw [h1] at hEq
  exact nomatch hEq

private theorem prefixStage2QDom_inl_inr_inr {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (gS : (e2eSessionTargetIface ℓ Pt).Tag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom gS).denote)
    (hlen : (BitCodec.encode (e2eSessionToQ ℓ Pt gS x)).length ≤ nIO) :
    prefixStage2QDom ℓ Pt MP w nIO hw0 (.inl (.inr (.inr gS))) x := by
  intro sq hEq
  have h1 : (prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inr (.inr gS))) x =
      .inr (e2eSessionToQ ℓ Pt gS x) := rfl
  rw [h1] at hEq
  cases Sum.inr.inj hEq
  exact hlen

/-- Lifted op-as-query expression over `prefixLiftIface ℓ Pt MP w hw0` (prior to `compUnInl`),
encapsulating `Comp.inlR _ _ (liftE ...)` so `SessG` and `prefixLiftIface` stay unified. -/
@[expose] def liftPrefixE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (prefixLiftIface ℓ Pt MP w hw0) Γ t :=
  Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
    (liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e)

/-- Lifted op-as-query + resampled computation over `prefixLiftIface ℓ Pt MP w hw0` (prior to
`compUnInl`), encapsulating `Comp.inlR _ _ (liftC ... (reSampC ...))`. -/
@[expose] def liftPrefixC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (prefixLiftIface ℓ Pt MP w hw0) Γ t :=
  Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
    (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c))

private theorem inlR_renameM {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S₀ T') (Rt : RestQ S₀ T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I' Γ t)
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      Comp.inlR I' Rt (Comp.renameM ξ c) = Comp.renameM ξ (Comp.inlR I' Rt c)
  | _, _, _, .ret _, _ => rfl
  | _, _, _, .sample _ _, _ => rfl
  | _, _, _, .query _ _, _ => rfl
  | _, _, _, .bind c k, ξ => by
      simp only [Comp.renameM, Comp.inlR, inlR_renameM I' Rt c ξ, inlR_renameM I' Rt k (liftRen ξ)]
  | _, _, _, .ite _ c d, ξ => by
      simp only [Comp.renameM, Comp.inlR, inlR_renameM I' Rt c ξ, inlR_renameM I' Rt d ξ]
  | _, _, _, .caseOpt _ n s, ξ => by
      simp only [Comp.renameM, Comp.inlR, inlR_renameM I' Rt n ξ, inlR_renameM I' Rt s (liftRen ξ)]
  | _, _, _, .caseSum _ l r, ξ => by
      simp only [Comp.renameM, Comp.inlR, inlR_renameM I' Rt l (liftRen ξ),
        inlR_renameM I' Rt r (liftRen ξ)]
  | _, _, _, .iter _ _ b, ξ => by
      simp only [Comp.renameM, Comp.inlR, inlR_renameM I' Rt b (liftRen ξ)]
  | _, _, _, .findM _ _ p, ξ => by
      simp only [Comp.renameM, Comp.inlR, inlR_renameM I' Rt p (liftRen ξ)]
  | _, _, _, .anyM _ _ p, ξ => by
      simp only [Comp.renameM, Comp.inlR, inlR_renameM I' Rt p (liftRen ξ)]
  | _, _, _, .mapM _ _ f, ξ => by
      simp only [Comp.renameM, Comp.inlR, inlR_renameM I' Rt f (liftRen ξ)]
  | _, _, _, .consumeFirstM _ _ p _, ξ => by
      simp only [Comp.renameM, Comp.inlR, inlR_renameM I' Rt p (liftRen ξ)]
  | _, _, _, .foldM _ _ _ f, ξ => by
      simp only [Comp.renameM, Comp.inlR, inlR_renameM I' Rt f (liftRen (liftRen ξ))]

@[simp] private theorem liftPrefixC_ret {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    liftPrefixC MP w hw0 (.ret e) = liftPrefixE MP w hw0 e := rfl

@[simp] private theorem liftPrefixC_bind {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ a)
    (k : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (a :: Γ) b) :
    liftPrefixC MP w hw0 (.bind c k) =
      .bind (liftPrefixC MP w hw0 c) (liftPrefixC MP w hw0 k) := rfl

section LiftInlRC
variable {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
  (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T') (Rt : RestQ S₀ T')

private def liftInlRE {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) :
    Comp O (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt) Γ t :=
  Comp.inlR (withOpQ I₀ E₀ tbl stbl) Rt (liftE I₀ E₀ tbl stbl e)

private def liftInlRC {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I₀ Γ t) :
    Comp O (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt) Γ t :=
  Comp.inlR (withOpQ I₀ E₀ tbl stbl) Rt (liftC I₀ E₀ tbl stbl c)

local macro "liftInlRC_tac " q:term : tactic => `(tactic| (
  unfold liftInlRC liftInlRE; dsimp only [liftC, Comp.wk1]
  by_cases hqf : ($q) = true
  · simp only [hqf, ↓reduceIte]; rfl
  · simp only [hqf, Bool.false_eq_true, ↓reduceIte]; dsimp only [Comp.inlR]; repeat rw [inlR_renameM]))

private theorem liftInlRC_sample {Γ : List (Ty S₀)} (s : I₀.smp.Samp)
    (hs : (stbl s).isSome = false) (e : Expr O Γ (I₀.smp.sDom s)) :
    liftInlRC I₀ E₀ tbl stbl Rt (.sample s e) =
      if qFree tbl e then .sample (I := Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt) s e
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt e)
        (.sample (I := Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt) s (.var .zero)) := by
  unfold liftInlRC liftInlRE; dsimp only [liftC]; simp only [hs, Bool.false_eq_true, ↓reduceDIte]
  by_cases hqf : qFree tbl e = true <;> simp only [hqf, ↓reduceIte] <;> rfl

private theorem liftInlRC_query {Γ : List (Ty S₀)} (g : I₀.Tag) (e : Expr O Γ (I₀.dom g)) :
    liftInlRC I₀ E₀ tbl stbl Rt (.query g e) =
      if qFree tbl e then .query (I := Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt) (.inl (.inr (.inr g))) e
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt e)
        (.query (I := Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt) (.inl (.inr (.inr g))) (.var .zero)) := by
  unfold liftInlRC liftInlRE; dsimp only [liftC]
  by_cases hqf : qFree tbl e = true <;> simp only [hqf, ↓reduceIte] <;> rfl

private theorem liftInlRC_ite {Γ : List (Ty S₀)} {t : Ty S₀} (b : Expr O Γ .bool) (c d : Comp O I₀ Γ t) :
    liftInlRC I₀ E₀ tbl stbl Rt (.ite b c d) =
      if qFree tbl b then .ite b (liftInlRC I₀ E₀ tbl stbl Rt c) (liftInlRC I₀ E₀ tbl stbl Rt d)
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt b)
        (.ite (.var .zero) (Comp.renameM (fun ⦃_⦄ v => .succ v) (liftInlRC I₀ E₀ tbl stbl Rt c))
          (Comp.renameM (fun ⦃_⦄ v => .succ v) (liftInlRC I₀ E₀ tbl stbl Rt d))) := by
  liftInlRC_tac qFree tbl b

private theorem liftInlRC_caseOpt {Γ : List (Ty S₀)} {u t : Ty S₀}
    (e : Expr O Γ (.opt u)) (n : Comp O I₀ Γ t) (s : Comp O I₀ (u :: Γ) t) :
    liftInlRC I₀ E₀ tbl stbl Rt (.caseOpt e n s) =
      if qFree tbl e then .caseOpt e (liftInlRC I₀ E₀ tbl stbl Rt n) (liftInlRC I₀ E₀ tbl stbl Rt s)
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt e)
        (.caseOpt (.var .zero) (Comp.renameM (fun ⦃_⦄ v => .succ v) (liftInlRC I₀ E₀ tbl stbl Rt n))
          (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (liftInlRC I₀ E₀ tbl stbl Rt s))) := by
  liftInlRC_tac qFree tbl e

private theorem liftInlRC_caseSum {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (e : Expr O Γ (.sum a b)) (l : Comp O I₀ (a :: Γ) t) (r : Comp O I₀ (b :: Γ) t) :
    liftInlRC I₀ E₀ tbl stbl Rt (.caseSum e l r) =
      if qFree tbl e then .caseSum e (liftInlRC I₀ E₀ tbl stbl Rt l) (liftInlRC I₀ E₀ tbl stbl Rt r)
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt e)
        (.caseSum (.var .zero) (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (liftInlRC I₀ E₀ tbl stbl Rt l))
          (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (liftInlRC I₀ E₀ tbl stbl Rt r))) := by
  liftInlRC_tac qFree tbl e

private theorem liftInlRC_iter {Γ : List (Ty S₀)} {t : Ty S₀}
    (m : ℕ) (e : Expr O Γ t) (body : Comp O I₀ (t :: Γ) t) :
    liftInlRC I₀ E₀ tbl stbl Rt (.iter m e body) =
      if qFree tbl e then .iter m e (liftInlRC I₀ E₀ tbl stbl Rt body)
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt e)
        (.iter m (.var .zero) (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (liftInlRC I₀ E₀ tbl stbl Rt body))) := by
  liftInlRC_tac qFree tbl e

private theorem liftInlRC_findM {Γ : List (Ty S₀)} {u : Ty S₀}
    (K : ℕ) (l : Expr O Γ (.list u)) (p : Comp O I₀ (u :: Γ) .bool) :
    liftInlRC I₀ E₀ tbl stbl Rt (.findM K l p) =
      if qFree tbl l then .findM K l (liftInlRC I₀ E₀ tbl stbl Rt p)
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt l)
        (.findM K (.var .zero) (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (liftInlRC I₀ E₀ tbl stbl Rt p))) := by
  liftInlRC_tac qFree tbl l

private theorem liftInlRC_anyM {Γ : List (Ty S₀)} {u : Ty S₀}
    (K : ℕ) (l : Expr O Γ (.list u)) (p : Comp O I₀ (u :: Γ) .bool) :
    liftInlRC I₀ E₀ tbl stbl Rt (.anyM K l p) =
      if qFree tbl l then .anyM K l (liftInlRC I₀ E₀ tbl stbl Rt p)
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt l)
        (.anyM K (.var .zero) (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (liftInlRC I₀ E₀ tbl stbl Rt p))) := by
  liftInlRC_tac qFree tbl l

private theorem liftInlRC_mapM {Γ : List (Ty S₀)} {a b : Ty S₀}
    (K : ℕ) (l : Expr O Γ (.list a)) (f : Comp O I₀ (a :: Γ) b) :
    liftInlRC I₀ E₀ tbl stbl Rt (.mapM K l f) =
      if qFree tbl l then .mapM K l (liftInlRC I₀ E₀ tbl stbl Rt f)
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt l)
        (.mapM K (.var .zero) (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (liftInlRC I₀ E₀ tbl stbl Rt f))) := by
  liftInlRC_tac qFree tbl l

private theorem liftInlRC_consumeFirstM {Γ : List (Ty S₀)} {u : Ty S₀}
    (K : ℕ) (l : Expr O Γ (.list u)) (p : Comp O I₀ (u :: Γ) .bool) (mk : Expr O (u :: Γ) u) :
    liftInlRC I₀ E₀ tbl stbl Rt (.consumeFirstM K l p mk) =
      if qFree tbl l && qFree tbl mk then .consumeFirstM K l (liftInlRC I₀ E₀ tbl stbl Rt p) mk
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt l)
        (.bind (.mapM K (.var .zero)
            (.bind (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (liftInlRE I₀ E₀ tbl stbl Rt mk))
              (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
          (.bind (.consumeFirstM K (.var .zero)
              (.bind (.ret (.fst (.var .zero)))
                (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v)))) (liftInlRC I₀ E₀ tbl stbl Rt p)))
              (.pair (.snd (.var .zero)) (.snd (.var .zero))))
            (.ret (.pair (.fst (.var .zero)) (.mapB K (.snd (.var .zero)) (.fst (.var .zero))))))) := by
  liftInlRC_tac qFree tbl l && qFree tbl mk

private theorem liftInlRC_foldM {Γ : List (Ty S₀)} {a u : Ty S₀}
    (K : ℕ) (l : Expr O Γ (.list a)) (z : Expr O Γ u) (f : Comp O I₀ (a :: u :: Γ) u) :
    liftInlRC I₀ E₀ tbl stbl Rt (.foldM K l z f) =
      if qFree tbl l && qFree tbl z then .foldM K l z (liftInlRC I₀ E₀ tbl stbl Rt f)
      else .bind (liftInlRE I₀ E₀ tbl stbl Rt l)
        (.bind (Comp.renameM (fun ⦃_⦄ v => .succ v) (liftInlRE I₀ E₀ tbl stbl Rt z))
          (.foldM K (.var (.succ .zero)) (.var .zero)
            (Comp.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))) (liftInlRC I₀ E₀ tbl stbl Rt f)))) := by
  liftInlRC_tac qFree tbl l && qFree tbl z

private theorem liftInlRE_of_qFree {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
    (hqf : qFree tbl e = true) : liftInlRE I₀ E₀ tbl stbl Rt e = .ret e := by
  unfold liftInlRE
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
      have hno : (tbl o).isSome = false := by
        dsimp only [qFree] at hqf; simpa using (Bool.and_eq_true_iff.mp hqf).1
      dsimp only [liftE]; simp only [hno, Bool.false_eq_true, ↓reduceDIte, guardQ, hqf, ↓reduceIte]; rfl
  | _ => dsimp only [liftE]; simp only [guardQ, hqf, ↓reduceIte]; rfl

private theorem compQFit_liftInlRE
    (A : AnsPred (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt))
    (Q_dom : (g : (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).Tag) →
      ((Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).dom g).denote → Prop)
    (hInl : ∀ g₀ x, Q_dom (.inl (.inl g₀)) x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) :
    compQFit A Q_dom (liftInlRE I₀ E₀ tbl stbl Rt e) ρ := by
  unfold liftInlRE
  refine compQFit_of_queriesIn A Q_dom (fun g hg x => ?_) _
    (queriesIn_inlR _ _ _ (queriesIn_isLeft_liftE _ _ _ _ e)) ρ
  rcases g with (g₀ | g₁) | g₂
  · exact hInl g₀ x
  · exact Bool.noConfusion hg
  · exact False.elim hg

end LiftInlRC

private theorem liftPrefixE_of_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) :
    liftPrefixE MP w hw0 e = .ret e :=
  liftInlRE_of_qFree (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ)) e hqf

private theorem eval_var_zero_eq {S₀ : Sig} {O : Ops S₀} {a : Ty S₀} {Γ : List (Ty S₀)}
    (x : a.denote) (ρ : Env Γ) :
    (Expr.var (O := O) .zero).eval (.cons x ρ) = x := rfl

section CompQFitRen
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
  {I : Iface S₀ T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)

private theorem compQFit_wk1 {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I Γ t) (x : a.denote)
    (ρ : Env Γ) (hc : compQFit A Q c ρ) :
    compQFit A Q (Comp.renameM (fun ⦃_⦄ v => .succ v) c) (.cons x ρ) :=
  (compQFit_renameM A Q c (fun ⦃_⦄ v => .succ v) ρ (.cons x ρ) (fun _ _ => rfl)).mpr hc

private theorem compQFit_lift1 {Γ : List (Ty S₀)} {a b t : Ty S₀} (c : Comp O I (a :: Γ) t)
    (x : a.denote) (y : b.denote) (ρ : Env Γ) (hc : compQFit A Q c (.cons x ρ)) :
    compQFit A Q (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) c) (.cons x (.cons y ρ)) :=
  (compQFit_renameM A Q c (liftRen (fun ⦃_⦄ v => .succ v)) (.cons x ρ) (.cons x (.cons y ρ))
    (env_liftRen (ξ := fun ⦃_⦄ v => .succ v) (ρ := ρ) (ρ' := .cons y ρ) (fun _ _ => rfl) x)).mpr hc

private theorem compQFit_lift3 {Γ : List (Ty S₀)} {a b₁ b₂ b₃ t : Ty S₀} (c : Comp O I (a :: Γ) t)
    (x : a.denote) (y₁ : b₁.denote) (y₂ : b₂.denote) (y₃ : b₃.denote) (ρ : Env Γ)
    (hc : compQFit A Q c (.cons x ρ)) :
    compQFit A Q (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v)))) c)
      (.cons x (.cons y₁ (.cons y₂ (.cons y₃ ρ)))) :=
  (compQFit_renameM A Q c (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))
    (.cons x ρ) (.cons x (.cons y₁ (.cons y₂ (.cons y₃ ρ))))
    (env_liftRen (ξ := fun ⦃_⦄ v => .succ (.succ (.succ v)))
      (ρ := ρ) (ρ' := .cons y₁ (.cons y₂ (.cons y₃ ρ))) (fun _ _ => rfl) x)).mpr hc

private theorem compQFit_lift22 {Γ : List (Ty S₀)} {a₁ a₂ b₁ b₂ t : Ty S₀}
    (c : Comp O I (a₁ :: a₂ :: Γ) t) (x₁ : a₁.denote) (x₂ : a₂.denote) (y₁ : b₁.denote)
    (y₂ : b₂.denote) (ρ : Env Γ) (hc : compQFit A Q c (.cons x₁ (.cons x₂ ρ))) :
    compQFit A Q (Comp.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))) c)
      (.cons x₁ (.cons x₂ (.cons y₁ (.cons y₂ ρ)))) :=
  (compQFit_renameM A Q c (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v))))
    (.cons x₁ (.cons x₂ ρ)) (.cons x₁ (.cons x₂ (.cons y₁ (.cons y₂ ρ))))
    (env_liftRen (env_liftRen (ξ := fun ⦃_⦄ v => .succ (.succ v))
      (ρ := ρ) (ρ' := .cons y₁ (.cons y₂ ρ)) (fun _ _ => rfl) x₂) x₁)).mpr hc

private theorem compQFit_ite_var0 {Γ : List (Ty S₀)} {t : Ty S₀} (c d : Comp O I Γ t)
    (bv : Ty.bool.denote) (ρ : Env Γ) (hc : compQFit A Q c ρ) (hd : compQFit A Q d ρ) :
    compQFit A Q (.ite (.var .zero) (Comp.renameM (fun ⦃_⦄ v => .succ v) c)
      (Comp.renameM (fun ⦃_⦄ v => .succ v) d)) (.cons bv ρ) := by
  have hWkC := compQFit_wk1 A Q c bv ρ hc
  have hWkD := compQFit_wk1 A Q d bv ρ hd
  simp only [compQFit, eval_var_zero_eq]; cases bv
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hWkD
  · simp only [↓reduceIte]; exact hWkC

private theorem compQFit_caseOpt_var0 {Γ : List (Ty S₀)} {u t : Ty S₀}
    (n : Comp O I Γ t) (s : Comp O I (u :: Γ) t) (ev : (Ty.opt u).denote) (ρ : Env Γ)
    (hn : compQFit A Q n ρ) (hs : ∀ x : u.denote, compQFit A Q s (.cons x ρ)) :
    compQFit A Q (.caseOpt (.var .zero) (Comp.renameM (fun ⦃_⦄ v => .succ v) n)
      (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) s)) (.cons ev ρ) := by
  have hWkN := compQFit_wk1 A Q n ev ρ hn
  have hLiftS : ∀ x : u.denote,
      compQFit A Q (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) s) (.cons x (.cons ev ρ)) :=
    fun x => compQFit_lift1 A Q s x ev ρ (hs x)
  simp only [compQFit, eval_var_zero_eq]
  cases ev with
  | none => exact hWkN
  | some x => exact hLiftS x

private theorem compQFit_caseSum_var0 {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (l : Comp O I (a :: Γ) t) (r : Comp O I (b :: Γ) t) (ev : (Ty.sum a b).denote) (ρ : Env Γ)
    (hl : ∀ x : a.denote, compQFit A Q l (.cons x ρ))
    (hr : ∀ y : b.denote, compQFit A Q r (.cons y ρ)) :
    compQFit A Q (.caseSum (.var .zero) (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) l)
      (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) r)) (.cons ev ρ) := by
  have hLiftL : ∀ x : a.denote,
      compQFit A Q (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) l) (.cons x (.cons ev ρ)) :=
    fun x => compQFit_lift1 A Q l x ev ρ (hl x)
  have hLiftR : ∀ y : b.denote,
      compQFit A Q (Comp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) r) (.cons y (.cons ev ρ)) :=
    fun y => compQFit_lift1 A Q r y ev ρ (hr y)
  simp only [compQFit, eval_var_zero_eq]
  cases ev with
  | inl x => exact hLiftL x
  | inr y => exact hLiftR y

end CompQFitRen

private theorem compQFit_liftPrefixE {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (ρ : Env Γ) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixE MP w hw0 e) ρ :=
  compQFit_liftInlRE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ)) A
    (prefixStage2QDom ℓ Pt MP w nIO hw0) (prefixStage2QDom_inl_inl MP w nIO hw0) e ρ

private theorem compQFit_liftInlRC_of_queries_zero {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    (Rt : RestQ S₀ T') (hStbl : ∀ s, (stbl s).isSome = false)
    (A : AnsPred (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt))
    (Q_dom : (g : (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).Tag) →
      ((Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).dom g).denote → Prop)
    (hInl : ∀ g₀ x, Q_dom (.inl (.inl g₀)) x) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I₀ Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      ∀ ρ : Env Γ,
        compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt c) ρ
  | _, _, .ret e, _, ρ => compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl e ρ
  | _, _, .sample s e, _, ρ => by
      rw [liftInlRC_sample I₀ E₀ tbl stbl Rt s (hStbl s) e]
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte]; trivial
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl e ρ, fun _ _ => trivial⟩
  | _, _, .query _ _, hq, _ => by simp [Comp.queries] at hq
  | _, _, .bind c k, hq, ρ => by
      simp only [Comp.queries, Nat.add_eq_zero_iff] at hq
      exact ⟨compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl c hq.1 ρ,
        fun x _ =>
          compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl k hq.2 (.cons x
            ρ)⟩
  | _, _, .ite b c d, hq, ρ => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
      rw [liftInlRC_ite]
      by_cases hqf : qFree tbl b = true
      · simp only [hqf, ↓reduceIte]
        dsimp only [compQFit]
        split_ifs
        · exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl c hq.1 ρ
        · exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl d hq.2 ρ
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl b ρ, fun bv _ =>
          compQFit_ite_var0 A Q_dom _ _ bv ρ
            (compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl c hq.1 ρ)
            (compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl d hq.2 ρ)⟩
  | _, _, .caseOpt e n s, hq, ρ => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
      rw [liftInlRC_caseOpt]
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte]
        dsimp only [compQFit]
        cases e.eval ρ with
        | none =>
            exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl n hq.1 ρ
        | some x =>
            exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl s hq.2
              (.cons x ρ)
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl e ρ, fun ev _ =>
          compQFit_caseOpt_var0 A Q_dom _ _ ev ρ
            (compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl n hq.1 ρ)
            (fun x => compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl s
              hq.2 (.cons x ρ))⟩
  | _, _, .caseSum e l r, hq, ρ => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
      rw [liftInlRC_caseSum]
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte]
        dsimp only [compQFit]
        cases e.eval ρ with
        | inl x =>
            exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl l hq.1
              (.cons x ρ)
        | inr y =>
            exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl r hq.2
              (.cons y ρ)
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl e ρ, fun ev _ =>
          compQFit_caseSum_var0 A Q_dom _ _ ev ρ
            (fun x => compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl l
              hq.1 (.cons x ρ))
            (fun y => compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl r
              hq.2 (.cons y ρ))⟩
  | _, _, .iter m e body, hq, ρ => by
      dsimp only [Comp.queries] at hq
      rw [liftInlRC_iter]
      have hb : body.queries (fun _ => 1) (fun _ => 0) = 0 ∨ m = 0 := by
        rcases Nat.mul_eq_zero.mp hq with h0 | h0
        · exact Or.inr h0
        · exact Or.inl h0
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte]
        intro j hj a _
        exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl body
          (hb.resolve_right (by omega)) (.cons a ρ)
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl e ρ, fun ev _ j hj a _ => ?_⟩
        exact compQFit_lift1 A Q_dom _ a ev ρ
          (compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl body
            (hb.resolve_right (by omega)) (.cons a ρ))
  | _, _, .findM K l p, hq, ρ => by
      dsimp only [Comp.queries] at hq
      rw [liftInlRC_findM]
      by_cases hqf : qFree tbl l = true
      · simp only [hqf, ↓reduceIte]
        intro x hx
        have hK : K ≠ 0 := by intro h0; subst h0; simp at hx
        exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl p
          ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ)
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl l ρ, fun lv _ x hx => ?_⟩
        have hK : K ≠ 0 := by intro h0; subst h0; simp at hx
        exact compQFit_lift1 A Q_dom _ x lv ρ
          (compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl p
            ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ))
  | _, _, .anyM K l p, hq, ρ => by
      dsimp only [Comp.queries] at hq
      rw [liftInlRC_anyM]
      by_cases hqf : qFree tbl l = true
      · simp only [hqf, ↓reduceIte]
        intro x hx
        have hK : K ≠ 0 := by intro h0; subst h0; simp at hx
        exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl p
          ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ)
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl l ρ, fun lv _ x hx => ?_⟩
        have hK : K ≠ 0 := by intro h0; subst h0; simp at hx
        exact compQFit_lift1 A Q_dom _ x lv ρ
          (compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl p
            ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ))
  | _, _, .mapM K l f, hq, ρ => by
      dsimp only [Comp.queries] at hq
      rw [liftInlRC_mapM]
      by_cases hqf : qFree tbl l = true
      · simp only [hqf, ↓reduceIte]
        intro x hx
        have hK : K ≠ 0 := by intro h0; subst h0; simp at hx
        exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl f
          ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ)
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl l ρ, fun lv _ x hx => ?_⟩
        have hK : K ≠ 0 := by intro h0; subst h0; simp at hx
        exact compQFit_lift1 A Q_dom _ x lv ρ
          (compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl f
            ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ))
  | _, _, .consumeFirstM K l p mk, hq, ρ => by
      dsimp only [Comp.queries] at hq
      rw [liftInlRC_consumeFirstM]
      by_cases hqf : (qFree tbl l && qFree tbl mk) = true
      · simp only [hqf, ↓reduceIte]
        intro x hx
        have hK : K ≠ 0 := by intro h0; subst h0; simp at hx
        exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl p
          ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ)
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl l ρ,
          fun lv _ => ⟨?_, fun mps _ => ⟨?_, fun _ _ => trivial⟩⟩⟩
        · intro x _
          exact ⟨compQFit_lift1 A Q_dom _ x lv ρ
            (compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl mk (.cons x ρ)),
            fun _ _ => trivial⟩
        · intro xp hxp
          have hK : K ≠ 0 := by intro h0; subst h0; simp at hxp
          exact ⟨trivial, fun xv _ =>
            compQFit_lift3 A Q_dom _ xv xp mps lv ρ
              (compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl p
                ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons xv ρ))⟩
  | _, _, .foldM K l z f, hq, ρ => by
      dsimp only [Comp.queries] at hq
      rw [liftInlRC_foldM]
      have hf : f.queries (fun _ => 1) (fun _ => 0) = 0 ∨ K = 0 := by
        rcases Nat.mul_eq_zero.mp hq with h0 | h0
        · exact Or.inr h0
        · exact Or.inl h0
      by_cases hqf : (qFree tbl l && qFree tbl z) = true
      · simp only [hqf, ↓reduceIte]
        intro j hj x _ acc _
        exact compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl f
          (hf.resolve_right (by omega)) (.cons x (.cons acc ρ))
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl l ρ,
          fun lv _ => ⟨compQFit_wk1 A Q_dom _ lv ρ
            (compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl z ρ),
            fun zv _ j hj x _ acc _ =>
              compQFit_lift22 A Q_dom _ x acc zv lv ρ
                (compQFit_liftInlRC_of_queries_zero I₀ E₀ tbl stbl Rt hStbl A Q_dom hInl f
                  (hf.resolve_right (by omega)) (.cons x (.cons acc ρ)))⟩⟩

/-- Direct `compQFit` transfer for any `c` with `c.queries (fun _ => 1) (fun _ => 0) = 0`
(handles dead `iter 0` / `findM 0` / `foldM 0` loops directly via `compQFit`). -/
private theorem compQFit_liftPrefixC_of_queries_zero {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0)
    (ρ : Env Γ) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixC MP w hw0 c) ρ :=
  compQFit_liftInlRC_of_queries_zero (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ)) (fun _ => rfl) A
    (prefixStage2QDom ℓ Pt MP w nIO hw0) (prefixStage2QDom_inl_inl MP w nIO hw0)
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)
    ((Computational.Proofs.WordRAM.Compile.ReSamp.queries_reSampC
      (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c).trans hq) ρ

private theorem encode_bytes_len (bs : Bytes) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      have hb : (BitCodec.encode b).length = 8 := List.length_ofFn
      change (true :: (BitCodec.encode b ++ BitCodec.encode tl)).length = 9 * (tl.length + 1) + 1
      simp only [List.length_cons, List.length_append, hb, ih]
      omega

private theorem encode_party_len (p : Party) : (BitCodec.encode p).length = 1 := by
  cases p <;> rfl

private theorem encode_sess_dl_len {ℓ : ℕ} (p : Party) (c : Bytes) :
    (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (p, c))) : (SessG ℓ).Domain)).length =
      3 + 1 + (9 * c.length + 1) := by
  have hp := encode_party_len p
  have hc := encode_bytes_len c
  change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length = _
  simp only [List.length_cons, List.length_append, hp, hc]
  omega

private theorem encode_sess_ij_len {ℓ : ℕ} (p : Party) (c : Bytes) :
    (BitCodec.encode (Sum.inl (Sum.inr (p, c)) : (SessG ℓ).Domain)).length =
      2 + 1 + (9 * c.length + 1) := by
  have hp := encode_party_len p
  have hc := encode_bytes_len c
  change (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length = _
  simp only [List.length_cons, List.length_append, hp, hc]
  omega

private theorem encode_sess_le_bh {S : Setup} {ℓ : ℕ} (i : ℕ) (sq : (SessG ℓ).Domain) :
    (BitCodec.encode sq).length ≤
      (BitCodec.encode (Sum.inr (i, sq) : (BhG S ℓ).Domain)).length := by
  change (BitCodec.encode sq).length ≤
    (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length
  simp only [List.length_cons, List.length_append]
  omega

private theorem partneredInnerBytes_len_le {bobAcc : Bool} {regIdA : BitVec 32}
    {hdr : HandshakeHdr} {c inner : Bytes}
    (h : e2ePartneredInnerBytes bobAcc regIdA hdr c = some inner) :
    inner.length ≤ c.length := by
  unfold e2ePartneredInnerBytes at h
  by_cases hb : (!bobAcc) = true
  · simp only [hb, ↓reduceIte] at h
    rcases hdec :
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eDecodePreKeyMsg
          c with
      _ | m
    · rw [hdec] at h; cases h
    · rw [hdec] at h; dsimp only at h
      split_ifs at h
      cases h; exact List.length_take_le _ _
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    rcases hdec :
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eDecodePreKeyMsg
          c with
      _ | m
    · cases c with
      | nil => cases hdec; cases h
      | cons hd tl =>
        dsimp only at h
        split_ifs at h with hwh
        · rw [hdec] at h; cases h; exact Nat.le_succ _
        · rw [hdec] at h; dsimp only at h
          cases h
    · cases c with
      | nil =>
          rw [hdec] at h; dsimp only at h; split_ifs at h; cases h
          exact List.length_take_le _ _
      | cons hd tl =>
        dsimp only at h
        split_ifs at h with hwh
        · rw [hdec] at h; dsimp only at h
          split_ifs at h
          cases h; exact List.length_take_le _ _
        · rw [hdec] at h; dsimp only at h
          split_ifs at h
          cases h; exact List.length_take_le _ _

private theorem parsePreKeyWire_len_le (ℓ : ℕ) {c : Bytes} {parsed : _}
    (h : E2EPureOp.eval ℓ .parsePreKeyWire c = some parsed) :
    parsed.2.2.length ≤ c.length := by
  dsimp only [E2EPureOp.eval] at h
  rcases Option.map_eq_some_iff.mp h with ⟨m, _, rfl⟩
  exact List.length_take_le _ _

private theorem filterSmQueryE_some_len_le {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (dE : Expr (e2eOps ℓ P C K decT encT) Γ _)
    (imE : Expr (e2eOps ℓ P C K decT encT) Γ _)
    (sqE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.smQT)
    (ρ : Env Γ) {sq : (SessG ℓ).Domain}
    (hsq : sqE.eval ρ = CryptoVerification.E2E.Costed.smQenc sq)
    {qVal : CryptoVerification.E2E.Costed.smQT.denote}
    (hFilt : (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE
      (S := S) (Pt := Pt) dE imE sqE).eval ρ = some qVal) :
    ∃ sq' : (SessG ℓ).Domain,
      qVal = CryptoVerification.E2E.Costed.smQenc sq' ∧
      (BitCodec.encode sq').length ≤ (BitCodec.encode sq).length := by
  rcases sq with (((qTr | qCh) | ⟨pDl, cDl⟩) | ⟨pIj, cIj⟩) | qCr
  · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc, Option.some.injEq] at hFilt
    exact ⟨.inl (.inl (.inl (.inl qTr))), hFilt.symm, le_rfl⟩
  · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc, Option.some.injEq] at hFilt
    exact ⟨.inl (.inl (.inl (.inr qCh))), hFilt.symm, le_rfl⟩
  · have hDlHelper : ∀ (bOut : Bool) (cOut : Bytes),
        cOut.length ≤ cDl.length →
        ∃ sq' : (SessG ℓ).Domain,
          (Sum.inr (Sum.inr (Sum.inl (bOut, cOut))) : CryptoVerification.E2E.Costed.smQT.denote) =
            CryptoVerification.E2E.Costed.smQenc sq' ∧
          (BitCodec.encode sq').length ≤
            (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (pDl, cDl))) : (SessG ℓ).Domain)).length
              := by
      intro bOut cOut hle
      refine ⟨.inl (.inl (.inr (boolToParty bOut, cOut))),
        by cases bOut <;> rfl, ?_⟩
      rw [encode_sess_dl_len, encode_sess_dl_len]
      omega
    cases pDl
    · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.filterDeliverE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.mkDeliverSmQE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_isSomeE,
        Computational.Proofs.E2E.Dsl.TablesHonest.eval_e2ePureOp,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
        Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc,
        partyToBool, Bool.false_eq_true, ↓reduceIte] at hFilt
      split_ifs at hFilt
      simp only [Option.some.injEq] at hFilt
      exact hDlHelper false cDl le_rfl |> fun ⟨sq', h1, h2⟩ => ⟨sq', hFilt.symm.trans h1, h2⟩
    · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.filterDeliverE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.mkDeliverSmQE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_optMapE,
        Computational.Proofs.E2E.Dsl.TablesHonest.eval_e2ePureOp,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
        Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc,
        partyToBool, ↓reduceIte] at hFilt
      split_ifs at hFilt with hacc
      · dsimp only [E2EPureOp.eval] at hFilt
        rcases Option.map_eq_some_iff.mp hFilt with ⟨inner, hInner, hqEq⟩
        exact hDlHelper true inner (partneredInnerBytes_len_le hInner) |>
          fun ⟨sq', h1, h2⟩ => ⟨sq', hqEq.symm.trans h1, h2⟩
      · rcases hP : E2EPureOp.eval ℓ .parsePreKeyWire cDl with _ | parsed
        · rw [hP] at hFilt
          simp only [Option.some.injEq] at hFilt
          exact hDlHelper true cDl le_rfl |> fun ⟨sq', h1, h2⟩ => ⟨sq', hFilt.symm.trans h1, h2⟩
        · rw [hP] at hFilt
          dsimp only at hFilt
          split_ifs at hFilt
          simp only [Option.some.injEq] at hFilt
          exact hDlHelper true parsed.2.2 (parsePreKeyWire_len_le ℓ hP) |>
            fun ⟨sq', h1, h2⟩ => ⟨sq', hFilt.symm.trans h1, h2⟩
  · have hIjHelper : ∀ (bOut : Bool) (cOut : Bytes),
        cOut.length ≤ cIj.length →
        ∃ sq' : (SessG ℓ).Domain,
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl (bOut, cOut)))) :
            CryptoVerification.E2E.Costed.smQT.denote) =
            CryptoVerification.E2E.Costed.smQenc sq' ∧
          (BitCodec.encode sq').length ≤
            (BitCodec.encode (Sum.inl (Sum.inr (pIj, cIj)) : (SessG ℓ).Domain)).length := by
      intro bOut cOut hle
      refine ⟨.inl (.inr (boolToParty bOut, cOut)),
        by cases bOut <;> rfl, ?_⟩
      rw [encode_sess_ij_len, encode_sess_ij_len]
      omega
    cases pIj
    · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.filterInjectE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.mkInjectSmQE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_isSomeE,
        Computational.Proofs.E2E.Dsl.TablesHonest.eval_e2ePureOp,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
        Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc,
        partyToBool, Bool.false_eq_true, ↓reduceIte] at hFilt
      split_ifs at hFilt
      simp only [Option.some.injEq] at hFilt
      exact hIjHelper false cIj le_rfl |> fun ⟨sq', h1, h2⟩ => ⟨sq', hFilt.symm.trans h1, h2⟩
    · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.filterInjectE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.mkInjectSmQE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
        Computational.Proofs.E2E.Dsl.TablesHonest.eval_e2ePureOp,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
        Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc,
        partyToBool, ↓reduceIte] at hFilt
      split_ifs at hFilt with hacc
      rcases hP : E2EPureOp.eval ℓ .parsePreKeyWire cIj with _ | parsed
      · rw [hP] at hFilt
        simp only [Option.some.injEq] at hFilt
        exact hIjHelper true cIj le_rfl |> fun ⟨sq', h1, h2⟩ => ⟨sq', hFilt.symm.trans h1, h2⟩
      · rw [hP] at hFilt
        dsimp only at hFilt
        split_ifs at hFilt
        simp only [Option.some.injEq] at hFilt
        exact hIjHelper true parsed.2.2 (parsePreKeyWire_len_le ℓ hP) |>
          fun ⟨sq', h1, h2⟩ => ⟨sq', hFilt.symm.trans h1, h2⟩
  · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc, Option.some.injEq] at hFilt
    exact ⟨.inr qCr, hFilt.symm, le_rfl⟩

private theorem qFree_castExpr {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T' : OracleSpec ι}
    (tbl : OpQTbl O₀ T') {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O₀ Γ t₁) :
    qFree tbl (castExpr h e) = qFree tbl e := by
  cases h; rfl

/-- `qFree` holds for any pure `liftE2EExpr` expression containing no `E2ECryptoOp` / `E2ECurveCheckOp`
calls (all `E2EPureOp` ops lift to `.inl (.inl p)` where `modelRawTbl = none`). -/
private theorem qFree_modelRawTbl_liftE2EExpr_of_pure {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hp : ExprOps (fun o => Sum.isLeft o = true) e) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) e) = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      rcases o with p | _
      · dsimp only [liftE2EExpr]
        rw [qFree_castExpr]
        have hNone : (modelRawTbl ℓ Pt (SessG ℓ) MP
            (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp
              (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
              (.inl p))).isSome = false := rfl
        dsimp only [qFree]
        rw [hNone, Bool.not_false, Bool.true_and, qFree_castExpr]
        exact ih hp.2
      · exact Bool.noConfusion hp.1
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih
  | some a ih | len a ih | tconst a ih =>
      simp only [liftE2EExpr, qFree, ih hp]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
      simp only [liftE2EExpr, qFree, iha hp.1, ihb hp.2, Bool.and_self]
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      simp only [liftE2EExpr, qFree, iha hp.1, ihb hp.2.1, ihc hp.2.2, Bool.and_self]

private theorem compQFit_ite_liftInlRC {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    (Rt : RestQ S₀ T')
    (A : AnsPred (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt))
    (Q_dom : (g : (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).Tag) →
      ((Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).dom g).denote → Prop)
    (hInl : ∀ g₀ x, Q_dom (.inl (.inl g₀)) x)
    {Γ : List (Ty S₀)} {t : Ty S₀}
    (b : Expr O Γ .bool) (c d : Comp O I₀ Γ t) (ρ : Env Γ)
    (hc : compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt c) ρ)
    (hd : compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt d) ρ) :
    compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt (.ite b c d)) ρ := by
  rw [liftInlRC_ite]
  by_cases hqf : qFree tbl b = true
  · simp only [hqf, ↓reduceIte]
    dsimp only [compQFit]
    split_ifs <;> assumption
  · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl b ρ, fun bv _ =>
      compQFit_ite_var0 A Q_dom _ _ bv ρ hc hd⟩

private theorem compQFit_ite_liftPrefixC {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (c d : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (ρ : Env Γ)
    (hc : compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixC MP w hw0 c) ρ)
    (hd : compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixC MP w hw0 d) ρ) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixC MP w hw0 (.ite b c d)) ρ :=
  compQFit_ite_liftInlRC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ)) A
    (prefixStage2QDom ℓ Pt MP w nIO hw0) (prefixStage2QDom_inl_inl MP w nIO hw0) b
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c) (reSampC (e2eSessionReSampFn ℓ Pt w hw0) d) ρ hc hd

private theorem compQFit_caseSum_qFree_liftInlRC {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    (Rt : RestQ S₀ T')
    (A : AnsPred (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt))
    (Q_dom : (g : (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).Tag) →
      ((Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).dom g).denote → Prop)
    {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (e : Expr O Γ (.sum a b)) (hqf : qFree tbl e = true)
    (l : Comp O I₀ (a :: Γ) t) (r : Comp O I₀ (b :: Γ) t) (ρ : Env Γ)
    (hl : ∀ x : a.denote, e.eval ρ = .inl x →
      compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt l) (.cons x ρ))
    (hr : ∀ y : b.denote, e.eval ρ = .inr y →
      compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt r) (.cons y ρ)) :
    compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt (.caseSum e l r)) ρ := by
  rw [liftInlRC_caseSum]
  simp only [hqf, ↓reduceIte]
  dsimp only [compQFit]
  rcases hEv : e.eval ρ with x | y
  · exact hl x hEv
  · exact hr y hEv

private theorem compQFit_caseSum_qFree_liftPrefixC {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (l : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (a :: Γ) t)
    (r : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (b :: Γ) t)
    (ρ : Env Γ)
    (hl : ∀ x : a.denote, e.eval ρ = .inl x →
      compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixC MP w hw0 l) (.cons x ρ))
    (hr : ∀ y : b.denote, e.eval ρ = .inr y →
      compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixC MP w hw0 r) (.cons y ρ)) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 (.caseSum e l r)) ρ :=
  compQFit_caseSum_qFree_liftInlRC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ)) A
    (prefixStage2QDom ℓ Pt MP w nIO hw0) e hqf
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) l) (reSampC (e2eSessionReSampFn ℓ Pt w hw0) r) ρ hl hr

private theorem compQFit_query_qFree_liftInlRC {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    (Rt : RestQ S₀ T')
    (A : AnsPred (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt))
    (Q_dom : (g : (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).Tag) →
      ((Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).dom g).denote → Prop)
    {Γ : List (Ty S₀)} (g : I₀.Tag) (e : Expr O Γ (I₀.dom g))
    (hqf : qFree tbl e = true) (ρ : Env Γ)
    (hq : Q_dom (.inl (.inr (.inr g))) (e.eval ρ)) :
    compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt (.query g e)) ρ := by
  rw [liftInlRC_query]
  simp only [hqf, ↓reduceIte]
  exact hq

private theorem compQFit_query_qFree_liftPrefixC {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (g : (e2eSessionTargetIface ℓ Pt).Tag)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((e2eSessionTargetIface ℓ Pt).dom g))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) (ρ : Env Γ)
    (hq : prefixStage2QDom ℓ Pt MP w nIO hw0 (.inl (.inr (.inr g))) (e.eval ρ)) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 (.query g e)) ρ :=
  compQFit_query_qFree_liftInlRC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ)) A
    (prefixStage2QDom ℓ Pt MP w nIO hw0) g e hqf ρ hq

private theorem compQFit_forwardExtSmC {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (e2eSig ℓ))}
    (sqE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) sqE) = true)
    (ρ₀ : Env Γ) {sq' : (SessG ℓ).Domain}
    (hsq' : sqE.eval ρ₀ = CryptoVerification.E2E.Costed.smQenc sq')
    (hLen : (BitCodec.encode sq').length ≤ nIO) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0
        (liftSessionComp (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSm.forwardExtSmC sqE)))
      (liftEnv (Pt := Pt) ρ₀) := by
  have hEval : (liftE2EExpr (Pt := Pt) sqE).eval (liftEnv (Pt := Pt) ρ₀) =
      liftVal (Pt := Pt) (CryptoVerification.E2E.Costed.smQenc sq') :=
    (liftE2EExpr_eval sqE ρ₀).trans (congrArg _ hsq')
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSm.forwardExtSmC
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.caseSumV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, liftSessionComp, castComp, castExpr,
    liftSessionTag]
  rcases sq' with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · dsimp only [CryptoVerification.E2E.Costed.smQenc, liftVal] at hEval
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ hqf _ _ _
      (fun x hx => ?_) (fun _ hx => by rw [hEval] at hx; cases hx)
    rw [hEval] at hx; injection hx with hx; subst hx
    rw [liftPrefixC_bind, liftPrefixC_ret]
    refine ⟨compQFit_query_qFree_liftPrefixC MP w nIO hw0 A .tr _ rfl _
      (prefixStage2QDom_inl_inr_inr MP w nIO hw0 .tr _ ?_),
      fun _ _ => compQFit_liftPrefixE MP w nIO hw0 A _ _⟩
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
    cases p <;> cases r <;> exact hLen
  · dsimp only [CryptoVerification.E2E.Costed.smQenc, liftVal] at hEval
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ hqf _ _ _
      (fun _ hx => by rw [hEval] at hx; cases hx) (fun s1 hs1 => ?_)
    rw [hEval] at hs1; injection hs1 with hs1; subst hs1
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _
      (fun x hx => ?_)
      (fun _ hx => by
        dsimp only [liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          Env.get] at hx
        cases hx)
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get] at hx
    injection hx with hx; subst hx
    rw [liftPrefixC_bind, liftPrefixC_ret]
    refine ⟨compQFit_query_qFree_liftPrefixC MP w nIO hw0 A .ch _ rfl _
      (prefixStage2QDom_inl_inr_inr MP w nIO hw0 .ch _ ?_),
      fun _ _ => compQFit_liftPrefixE MP w nIO hw0 A _ _⟩
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
    cases p <;> cases r <;> exact hLen
  · dsimp only [CryptoVerification.E2E.Costed.smQenc, liftVal] at hEval
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ hqf _ _ _
      (fun _ hx => by rw [hEval] at hx; cases hx) (fun s1 hs1 => ?_)
    rw [hEval] at hs1; injection hs1 with hs1; subst hs1
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _
      (fun _ hx => by
        dsimp only [liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          Env.get] at hx
        cases hx)
      (fun s2 hs2 => ?_)
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get] at hs2
    injection hs2 with hs2; subst hs2
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _
      (fun x hx => ?_)
      (fun _ hx => by
        dsimp only [liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          Env.get] at hx
        cases hx)
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get] at hx
    injection hx with hx; subst hx
    rw [liftPrefixC_bind, liftPrefixC_ret]
    refine ⟨compQFit_query_qFree_liftPrefixC MP w nIO hw0 A .dl _ rfl _
      (prefixStage2QDom_inl_inr_inr MP w nIO hw0 .dl _ ?_),
      fun _ _ => compQFit_liftPrefixE MP w nIO hw0 A _ _⟩
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
    cases p <;> exact hLen
  · dsimp only [CryptoVerification.E2E.Costed.smQenc, liftVal] at hEval
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ hqf _ _ _
      (fun _ hx => by rw [hEval] at hx; cases hx) (fun s1 hs1 => ?_)
    rw [hEval] at hs1; injection hs1 with hs1; subst hs1
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _
      (fun _ hx => by
        dsimp only [liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          Env.get] at hx
        cases hx)
      (fun s2 hs2 => ?_)
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get] at hs2
    injection hs2 with hs2; subst hs2
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _
      (fun _ hx => by
        dsimp only [liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          Env.get] at hx
        cases hx)
      (fun s3 hs3 => ?_)
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get] at hs3
    injection hs3 with hs3; subst hs3
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _
      (fun x hx => ?_)
      (fun _ hx => by
        dsimp only [liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          Env.get] at hx
        cases hx)
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get] at hx
    injection hx with hx; subst hx
    rw [liftPrefixC_bind, liftPrefixC_ret]
    refine ⟨compQFit_query_qFree_liftPrefixC MP w nIO hw0 A .ij _ rfl _
      (prefixStage2QDom_inl_inr_inr MP w nIO hw0 .ij _ ?_),
      fun _ _ => compQFit_liftPrefixE MP w nIO hw0 A _ _⟩
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
    cases p <;> exact hLen
  · dsimp only [CryptoVerification.E2E.Costed.smQenc, liftVal] at hEval
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ hqf _ _ _
      (fun _ hx => by rw [hEval] at hx; cases hx) (fun s1 hs1 => ?_)
    rw [hEval] at hs1; injection hs1 with hs1; subst hs1
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _
      (fun _ hx => by
        dsimp only [liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          Env.get] at hx
        cases hx)
      (fun s2 hs2 => ?_)
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get] at hs2
    injection hs2 with hs2; subst hs2
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _
      (fun _ hx => by
        dsimp only [liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          Env.get] at hx
        cases hx)
      (fun s3 hs3 => ?_)
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get] at hs3
    injection hs3 with hs3; subst hs3
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _
      (fun _ hx => by
        dsimp only [liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          Env.get] at hx
        cases hx)
      (fun x hx => ?_)
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get] at hx
    injection hx with hx; subst hx
    rw [liftPrefixC_bind, liftPrefixC_ret]
    refine ⟨compQFit_query_qFree_liftPrefixC MP w nIO hw0 A .cr _ rfl _
      (prefixStage2QDom_inl_inr_inr MP w nIO hw0 .cr _ ?_),
      fun _ _ => compQFit_liftPrefixE MP w nIO hw0 A _ _⟩
    dsimp only [liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
    cases p <;> exact hLen

private theorem compQFit_caseOpt_any_liftInlRC {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    (Rt : RestQ S₀ T')
    (A : AnsPred (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt))
    (Q_dom : (g : (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).Tag) →
      ((Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).dom g).denote → Prop)
    (hInl : ∀ g₀ x, Q_dom (.inl (.inl g₀)) x)
    {Γ : List (Ty S₀)} {u t : Ty S₀}
    (e : Expr O Γ (.opt u)) (n : Comp O I₀ Γ t) (s : Comp O I₀ (u :: Γ) t) (ρ : Env Γ)
    (hn : compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt n) ρ)
    (hs : ∀ x : u.denote, compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt s) (.cons x ρ)) :
    compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt (.caseOpt e n s)) ρ := by
  rw [liftInlRC_caseOpt]
  by_cases hqf : qFree tbl e = true
  · simp only [hqf, ↓reduceIte]
    dsimp only [compQFit]
    cases e.eval ρ with
    | none => exact hn
    | some x => exact hs x
  · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨compQFit_liftInlRE I₀ E₀ tbl stbl Rt A Q_dom hInl e ρ, fun ev _ =>
      compQFit_caseOpt_var0 A Q_dom _ _ ev ρ hn hs⟩

private theorem compQFit_caseOpt_any_liftPrefixC {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {u t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt u))
    (n : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (s : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (u :: Γ) t)
    (ρ : Env Γ)
    (hn : compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixC MP w hw0 n) ρ)
    (hs : ∀ x : u.denote, compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 s) (.cons x ρ)) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 (.caseOpt e n s)) ρ :=
  compQFit_caseOpt_any_liftInlRC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ)) A
    (prefixStage2QDom ℓ Pt MP w nIO hw0) (prefixStage2QDom_inl_inl MP w nIO hw0) e
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) n) (reSampC (e2eSessionReSampFn ℓ Pt w hw0) s) ρ hn hs

private theorem compQFit_caseOpt_qFree_liftInlRC {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    (Rt : RestQ S₀ T')
    (A : AnsPred (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt))
    (Q_dom : (g : (Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).Tag) →
      ((Iface.addRest (withOpQ I₀ E₀ tbl stbl) Rt).dom g).denote → Prop)
    {Γ : List (Ty S₀)} {u t : Ty S₀}
    (e : Expr O Γ (.opt u)) (hqf : qFree tbl e = true)
    (n : Comp O I₀ Γ t) (s : Comp O I₀ (u :: Γ) t) (ρ : Env Γ)
    (hn : compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt n) ρ)
    (hs : ∀ x : u.denote, e.eval ρ = some x →
      compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt s) (.cons x ρ)) :
    compQFit A Q_dom (liftInlRC I₀ E₀ tbl stbl Rt (.caseOpt e n s)) ρ := by
  rw [liftInlRC_caseOpt]
  simp only [hqf, ↓reduceIte]
  dsimp only [compQFit]
  rcases hEv : e.eval ρ with _ | x
  · exact hn
  · exact hs x hEv

private theorem compQFit_caseOpt_qFree_liftPrefixC {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {u t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt u))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (n : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (s : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (u :: Γ) t)
    (ρ : Env Γ)
    (hn : compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixC MP w hw0 n) ρ)
    (hs : ∀ x : u.denote, e.eval ρ = some x →
      compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
        (liftPrefixC MP w hw0 s) (.cons x ρ)) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 (.caseOpt e n s)) ρ :=
  compQFit_caseOpt_qFree_liftInlRC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ)) A
    (prefixStage2QDom ℓ Pt MP w nIO hw0) e hqf
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) n) (reSampC (e2eSessionReSampFn ℓ Pt w hw0) s) ρ hn hs

private theorem liftInlRC_renameM {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    (Rt : RestQ S₀ T') {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I₀ Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    liftInlRC I₀ E₀ tbl stbl Rt (Comp.renameM ξ c) =
      Comp.renameM ξ (liftInlRC I₀ E₀ tbl stbl Rt c) := by
  unfold liftInlRC
  rw [liftC_renameM, inlR_renameM]

private theorem liftPrefixC_renameM {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    liftPrefixC MP w hw0 (Comp.renameM ξ c) =
      Comp.renameM ξ (liftPrefixC MP w hw0 c) := by
  have hRe : (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (Comp.renameM ξ c) :
      Comp _ (e2eSessionTargetIfaceR ℓ Pt w hw0) Δ t) =
      Comp.renameM ξ (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c) :=
    reSampC_renameM (e2eSessionReSampFn ℓ Pt w hw0) c ξ
  exact (congrArg
    (liftInlRC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ))) hRe).trans
    (liftInlRC_renameM (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ))
      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c) ξ)

set_option linter.unusedSimpArgs false in
private theorem exprOps_isLeft_hdrEqE {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (h1E h2E : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.hdrT)
    (hh1 : ExprOps (fun o => Sum.isLeft o = true) h1E)
    (hh2 : ExprOps (fun o => Sum.isLeft o = true) h2E) :
    ExprOps (fun o => Sum.isLeft o = true)
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.hdrEqE h1E h2E) := by
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.hdrEqE
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.optPu32EqE
  simp [Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrIkA,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrEkA,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrSpkId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrOpkId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrPqId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrKemCt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    ExprOps, hh1, hh2]

set_option linter.unusedSimpArgs false in
private theorem exprOps_isLeft_filterSmQueryE {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (dE : Expr (e2eOps ℓ P C K decT encT) Γ _)
    (imE : Expr (e2eOps ℓ P C K decT encT) Γ _)
    (sqE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.smQT)
    (hd : ExprOps (fun o => Sum.isLeft o = true) dE)
    (him : ExprOps (fun o => Sum.isLeft o = true) imE)
    (hsq : ExprOps (fun o => Sum.isLeft o = true) sqE) :
    ExprOps (fun o => Sum.isLeft o = true)
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE
        (S := S) (Pt := Pt) dE imE sqE) := by
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE
    Computational.Proofs.E2E.Dsl.StartAndExtSm.filterDeliverE
    Computational.Proofs.E2E.Dsl.StartAndExtSm.filterInjectE
  simp [Computational.Proofs.E2E.Dsl.StartAndExtSm.mkDeliverSmQE,
    Computational.Proofs.E2E.Dsl.StartAndExtSm.mkInjectSmQE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhInitRegIdE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, ExprOps, hd, him, hsq]
  exact ⟨exprOps_isLeft_hdrEqE _ _ trivial trivial, exprOps_isLeft_hdrEqE _ _ trivial trivial⟩

private theorem unlift_liftTy_val {ℓ : ℕ} {Pt : Type} {a : Ty (e2eSig ℓ)}
    (v : (liftTy (Pt := Pt) a).denote) :
    ∃ v0 : a.denote, v = liftVal (Pt := Pt) v0 :=
  ⟨cast (liftTy_denote_eq (Pt := Pt) a) v,
    eq_of_heq ((liftVal_heq _).trans (cast_heq _ v)).symm⟩

section SessQFitSec
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
  (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))

/-- Opaque `e2eSig ℓ`-level predicate wrapping `compQFit ... (liftPrefixC ... (liftSessionComp c))
(liftEnv ρ)` so stepping through `e2eSig ℓ` subprograms never normalizes `@[reducible] liftTy` on
`e2eDrvStateTy S ℓ`. -/
private def SessQFit {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t) (ρ : Env Γ) : Prop :=
  compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
    (liftPrefixC MP w hw0 (liftSessionComp (Pt := Pt) c)) (liftEnv (Pt := Pt) ρ)

private theorem sessQFit_ret {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t} {ρ : Env Γ} :
    SessQFit MP w nIO hw0 A (.ret e) ρ :=
  compQFit_liftPrefixE MP w nIO hw0 A (liftE2EExpr (Pt := Pt) e) (liftEnv (Pt := Pt) ρ)

private theorem sessQFit_bind_ret_pure {Γ : List (Ty (e2eSig ℓ))} {a t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {k : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ) t} {ρ : Env Γ}
    (hp : ExprOps (fun o => Sum.isLeft o = true) e)
    (hk : SessQFit MP w nIO hw0 A k (.cons (e.eval ρ) ρ)) :
    SessQFit MP w nIO hw0 A (.bind (.ret e) k) ρ := by
  unfold SessQFit at hk ⊢
  have hqf := qFree_modelRawTbl_liftE2EExpr_of_pure MP e hp
  change compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
    (liftPrefixC MP w hw0 (.bind (.ret (liftE2EExpr (Pt := Pt) e)) (liftSessionComp (Pt := Pt) k)))
    (liftEnv (Pt := Pt) ρ)
  rw [liftPrefixC_bind, liftPrefixC_ret, liftPrefixE_of_qFree MP w hw0 _ hqf]
  dsimp only [compQFit, wireEval, Comp.eval]
  refine ⟨trivial, fun v hv => ?_⟩; cases mem_gsupp_pure hv; rw [liftE2EExpr_eval]; exact hk

private theorem sessQFit_bind_ret_right {Γ : List (Ty (e2eSig ℓ))} {a t : Ty (e2eSig ℓ)}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ a}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) t} {ρ : Env Γ}
    (hc : SessQFit MP w nIO hw0 A c ρ) : SessQFit MP w nIO hw0 A (.bind c (.ret e)) ρ := by
  unfold SessQFit at hc ⊢
  change compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
    (liftPrefixC MP w hw0 (.bind (liftSessionComp (Pt := Pt) c) (.ret (liftE2EExpr (Pt := Pt) e))))
    (liftEnv (Pt := Pt) ρ)
  rw [liftPrefixC_bind, liftPrefixC_ret]
  exact ⟨hc, fun _ _ => compQFit_liftPrefixE MP w nIO hw0 A _ _⟩

private theorem sessQFit_ite {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {b : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
    {c d : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t} {ρ : Env Γ}
    (hc : SessQFit MP w nIO hw0 A c ρ) (hd : SessQFit MP w nIO hw0 A d ρ) :
    SessQFit MP w nIO hw0 A (.ite b c d) ρ :=
  compQFit_ite_liftPrefixC MP w nIO hw0 A (liftE2EExpr (Pt := Pt) b)
    (liftSessionComp (Pt := Pt) c) (liftSessionComp (Pt := Pt) d) (liftEnv (Pt := Pt) ρ) hc hd

private theorem sessQFit_caseOpt_any {Γ : List (Ty (e2eSig ℓ))} {u t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt u)}
    {n : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t}
    {s : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (u :: Γ) t} {ρ : Env Γ}
    (hn : SessQFit MP w nIO hw0 A n ρ)
    (hs : ∀ x : u.denote, SessQFit MP w nIO hw0 A s (.cons x ρ)) :
    SessQFit MP w nIO hw0 A (.caseOpt e n s) ρ := by
  unfold SessQFit at hn ⊢
  refine compQFit_caseOpt_any_liftPrefixC MP w nIO hw0 A (liftE2EExpr (Pt := Pt) e)
    (liftSessionComp (Pt := Pt) n) (liftSessionComp (Pt := Pt) s) (liftEnv (Pt := Pt) ρ) hn
    fun vL => ?_
  obtain ⟨v0, rfl⟩ := unlift_liftTy_val vL; exact hs v0

private theorem sessQFit_caseOpt_pure {Γ : List (Ty (e2eSig ℓ))} {u t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt u)}
    {n : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t}
    {s : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (u :: Γ) t} {ρ : Env Γ}
    (hp : ExprOps (fun o => Sum.isLeft o = true) e)
    (hn : SessQFit MP w nIO hw0 A n ρ)
    (hs : ∀ x : u.denote, e.eval ρ = some x → SessQFit MP w nIO hw0 A s (.cons x ρ)) :
    SessQFit MP w nIO hw0 A (.caseOpt e n s) ρ := by
  unfold SessQFit at hn ⊢
  refine compQFit_caseOpt_qFree_liftPrefixC MP w nIO hw0 A (liftE2EExpr (Pt := Pt) e)
    (qFree_modelRawTbl_liftE2EExpr_of_pure MP e hp)
    (liftSessionComp (Pt := Pt) n) (liftSessionComp (Pt := Pt) s) (liftEnv (Pt := Pt) ρ) hn
    fun vL hEvL => ?_
  rw [liftE2EExpr_eval] at hEvL
  rcases hEv0 : e.eval ρ with _ | x0
  · rw [hEv0] at hEvL; cases hEvL
  · rw [hEv0] at hEvL; dsimp only [liftVal, Option.map] at hEvL
    injection hEvL with hEvL; subst hEvL; exact hs x0 hEv0

private theorem compQFit_lift1Comp_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (e2eSig ℓ)}
    (xE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (liftTy (Pt := Pt) a))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) xE = true)
    (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) [a] b)
    (ρ : Env Γ) {x0 : a.denote} (hx0 : xE.eval ρ = liftVal (Pt := Pt) x0)
    (hc : SessQFit MP w nIO hw0 A c (.cons x0 .nil)) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 (lift1Comp (Pt := Pt) xE c)) ρ := by
  unfold SessQFit at hc; unfold lift1Comp
  rw [liftPrefixC_bind, liftPrefixC_ret, liftPrefixE_of_qFree MP w hw0 _ hqf]
  dsimp only [compQFit, wireEval, Comp.eval]
  refine ⟨trivial, fun v hv => ?_⟩; cases mem_gsupp_pure hv; rw [hx0]
  unfold Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp
  rw [renComp_eq_renameM wk1Ren, liftPrefixC_renameM]
  exact (compQFit_renameM A _ _ _ (liftEnv (Pt := Pt) (.cons x0 .nil))
    (.cons (liftVal (Pt := Pt) x0) ρ)
    (fun _ v => by cases v with | zero => rfl | succ w => nomatch w)).mpr hc

private theorem sessQFit_forwardExtSmC {Γ : List (Ty (e2eSig ℓ))}
    (sqE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (hp : ExprOps (fun o => Sum.isLeft o = true) sqE) (ρ : Env Γ) {sq : (SessG ℓ).Domain}
    (hsq : sqE.eval ρ = CryptoVerification.E2E.Costed.smQenc sq)
    (hLen : (BitCodec.encode sq).length ≤ nIO) :
    SessQFit MP w nIO hw0 A (Computational.Proofs.E2E.Dsl.StartAndExtSm.forwardExtSmC sqE) ρ :=
  compQFit_forwardExtSmC MP w nIO hw0 A sqE (qFree_modelRawTbl_liftE2EExpr_of_pure MP sqE hp) ρ hsq hLen

end SessQFitSec

attribute [local irreducible] SessQFit

private theorem sessQFit_extSmStepC {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qStart nCorr nPrins : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (kE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))
    (sqE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (hk : ExprOps (fun o => Sum.isLeft o = true) kE)
    (hσ : ExprOps (fun o => Sum.isLeft o = true) σE)
    (hsqp : ExprOps (fun o => Sum.isLeft o = true) sqE)
    (ρ : Env Γ) {sq : (SessG ℓ).Domain}
    (hsq : sqE.eval ρ = CryptoVerification.E2E.Costed.smQenc sq)
    (hLen : (BitCodec.encode sq).length ≤ nIO) :
    SessQFit MP w nIO hw0 A
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.extSmStepC
        qStart nCorr nPrins kE σE sqE) ρ := by
  apply sessQFit_bind_ret_pure MP w nIO hw0 A
  · exact ⟨hk, hσ, hsqp⟩
  · apply sessQFit_ite MP w nIO hw0 A
    · exact sessQFit_ret MP w nIO hw0 A
    · apply sessQFit_caseOpt_any MP w nIO hw0 A
      · exact sessQFit_ret MP w nIO hw0 A
      · intro d0
        apply sessQFit_caseOpt_any MP w nIO hw0 A
        · exact sessQFit_ret MP w nIO hw0 A
        · intro im0
          apply sessQFit_ite MP w nIO hw0 A
          · exact sessQFit_ret MP w nIO hw0 A
          · apply sessQFit_caseOpt_pure MP w nIO hw0 A
            · exact exprOps_isLeft_filterSmQueryE _ _ _ trivial trivial trivial
            · exact sessQFit_ret MP w nIO hw0 A
            · intro qVal0 hFilt0
              have hsq2 : (Expr.snd (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                  (.snd (.var (.succ (.succ .zero))))).eval
                  (.cons im0 (.cons d0 (.cons ((Expr.pair kE (.pair σE sqE)).eval ρ) ρ))) =
                  CryptoVerification.E2E.Costed.smQenc sq := hsq
              obtain ⟨sq', hsq'Eq, hsq'Len⟩ := filterSmQueryE_some_len_le
                (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))
                _ hsq2 hFilt0
              apply sessQFit_bind_ret_right MP w nIO hw0 A
              exact sessQFit_forwardExtSmC MP w nIO hw0 A (.var .zero) (by dsimp [ExprOps]) _ hsq'Eq
                (hsq'Len.trans hLen)

private theorem compQFit_extSmStepHaltedC {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b₀ : QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (sqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (smQT (ℓ := ℓ) (Pt := Pt)))
    (hqfArg : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair kE (.pair σE sqE)) = true)
    (ρ : Env Γ) {sq : (SessG ℓ).Domain}
    (hsq : sqE.eval ρ = smQenc (ℓ := ℓ) (Pt := Pt) sq)
    (hLen : (BitCodec.encode sq).length ≤ nIO) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 (extSmStepHaltedC b₀ qStart kE σE sqE)) ρ := by
  obtain ⟨σ0, hσ0⟩ := unlift_liftTy_val (a :=
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (σE.eval ρ)
  have hsqLift : liftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.smQT)
      (CryptoVerification.E2E.Costed.smQenc sq) = smQenc (ℓ := ℓ) (Pt := Pt) sq :=
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.liftVal_smQenc_eq sq
  have hvEq : (Expr.pair kE (.pair σE sqE)).eval ρ =
      liftVal (Pt := Pt) (t := .prod .nat
        (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
          CryptoVerification.E2E.Costed.smQT))
        (kE.eval ρ, (σ0, CryptoVerification.E2E.Costed.smQenc sq)) := by
    dsimp only [Expr.eval]
    rw [hσ0, hsq, ← hsqLift]
    rfl
  refine compQFit_lift1Comp_pure
    (a := .prod .nat
      (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        CryptoVerification.E2E.Costed.smQT))
    MP w nIO hw0 A (.pair kE (.pair σE sqE)) hqfArg _ ρ hvEq ?_
  exact sessQFit_extSmStepC MP w nIO hw0 A qStart b₀.q_total b₀.q_total
    (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
    (by dsimp [Expr.v0, ExprOps]) (by dsimp [Expr.v0, ExprOps]) (by dsimp [Expr.v0, ExprOps])
    _ rfl hLen

/-- Parametric `compQFit` transfer onto `(liftPureRed2 MP (withCodec2Sat w (reSampR2 _ R)))`'s
Stage-2 phases so `compUnInl` is discharged once on an opaque variable `R`. -/
private theorem compQFit_liftPureRed2_stage2 {S : Setup} {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (Q_dom : (g : (prefixLiftIface ℓ Pt MP w hw0).Tag) →
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop)
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out) :
    let Rp := liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R))
    (∀ ρ : Env [R.σ, R.π, rIn2],
      compQFit A Q_dom (liftPrefixC MP w hw0 R.resume) ρ → compQFit A Q_dom Rp.resume ρ) ∧
    (∀ ρ : Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q],
      compQFit A Q_dom (liftPrefixC MP w hw0 R.handlePost) ρ → compQFit A Q_dom Rp.handlePost ρ) ∧
    (∀ ρ : Env [R.σ, aOut, rIn2],
      compQFit A Q_dom (liftPrefixC MP w hw0 R.finish) ρ → compQFit A Q_dom Rp.finish ρ) := by
  intro Rp
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ h => ?_⟩
  · exact (compQFit_compUnInl A Q_dom _ _ ρ).mpr ((compQFit_compUnInl A Q_dom _ _ ρ).mpr h)
  · exact (compQFit_compUnInl A Q_dom _ _ ρ).mpr ((compQFit_compUnInl A Q_dom _ _ ρ).mpr h)
  · exact (compQFit_compUnInl A Q_dom _ _ ρ).mpr ((compQFit_compUnInl A Q_dom _ _ ρ).mpr h)

/-- Parametric Stage-2 `compQFit` proof over an opaque `subs : HaltedPrefixSubprograms ...` so
concrete subprogram ASTs (`kiStepC`, `localStartHaltedC`, `haltedStepLocalSmC`, `finishPrefixC`)
are never unfolded during reduction-level unification. -/
private theorem compQFit_prefixRedHalted_stage2 {S : Setup} {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {SessH : Type}
    (subs : Computational.Proofs.E2E.Dsl.PrefixRedHalted.HaltedPrefixSubprograms S (Pt := Pt) ℓ
      MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (b_on : QueryBudget) (qStart qInst qep k0 : ℕ)
    (hExt : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
      (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ subs.drvTy)
      (sqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
        (smQT (ℓ := ℓ) (Pt := Pt))),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair kE (.pair σE sqE)) = true →
      ∀ (ρ : Env Γ) (sq : (SessG ℓ).Domain),
      sqE.eval ρ = smQenc (ℓ := ℓ) (Pt := Pt) sq →
      (BitCodec.encode sq).length ≤ nIO →
      compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
        (liftPrefixC MP w hw0 (subs.extSmStepC b_on qStart kE σE sqE)) ρ) :
    let Rp := liftPureRed2 MP
      (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          (prefixRedHalted subs b_on qStart qInst qep k0)))
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_dom₂ := prefixStage2QDom ℓ Pt MP w nIO hw0
    (∀ (s : Rp.σ.denote) (pv : Rp.π.denote) (y : Bool),
      compQFit A Q_dom₂ Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      (BitCodec.encode t).length ≤ nIO →
      compQFit A Q_dom₂ Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ (s : Rp.σ.denote) (bOut y : Bool),
      compQFit A Q_dom₂ Rp.finish (.cons s (.cons bOut (.cons y .nil)))) := by
  intro Rp Cd Q_dom₂
  obtain ⟨hRes, hPost, hFin⟩ := compQFit_liftPureRed2_stage2 MP w hw0 A Q_dom₂
    (prefixRedHalted subs b_on qStart qInst qep k0)
  refine ⟨fun s pv y => hRes _ ?_, fun t s ht => hPost _ ?_, fun s bOut y => hFin _ ?_⟩
  · exact compQFit_liftPrefixC_of_queries_zero MP w nIO hw0 A _ rfl _
  · let s0 : (drvHaltedTy subs).denote := s
    change compQFit A Q_dom₂
      (liftPrefixC MP w hw0 (prefixHandlePostHalted subs b_on qStart qInst qep k0))
      (.cons s0 (.cons (Cd.qenc t) .nil))
    unfold prefixHandlePostHalted
    refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _ ?_ ?_
    · intro x _
      refine compQFit_caseSum_qFree_liftPrefixC MP w nIO hw0 A _ rfl _ _ _ ?_ ?_
      · intro _ _
        exact compQFit_liftPrefixC_of_queries_zero MP w nIO hw0 A _
          (Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC_queries subs b_on _ _
            (fun _ => 1)) _
      · intro _ _
        rw [liftPrefixC_bind, liftPrefixC_ret]
        exact ⟨compQFit_liftPrefixC_of_queries_zero MP w nIO hw0 A _
          (subs.localStartHaltedC_queries b_on qStart false _ _ (fun _ => 1)) _,
          fun _ _ => compQFit_liftPrefixE MP w nIO hw0 A _ _⟩
    · intro x hx
      rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
      · cases hx
      · cases hx
      · dsimp only [Cd, e2eTargetGameCodecSat, e2eTargetGameCodec, Expr.eval, Expr.v1,
          Env.get] at hx
        injection hx with hx; subst hx
        refine compQFit_ite_liftPrefixC MP w nIO hw0 A _ _ _ _ ?_ ?_
        · rw [liftPrefixC_bind, liftPrefixC_ret]
          exact ⟨hExt (.nat k0) (.fst .v1) (.snd .v0) rfl _ sq rfl
            ((encode_sess_le_bh i sq).trans ht),
            fun _ _ => compQFit_liftPrefixE MP w nIO hw0 A _ _⟩
        · rw [liftPrefixC_bind, liftPrefixC_ret]
          exact ⟨compQFit_liftPrefixC_of_queries_zero MP w nIO hw0 A _
            (subs.haltedStepLocalSmC_queries b_on qStart qInst qep _ _ _ (fun _ => 1)) _,
            fun _ _ => compQFit_liftPrefixE MP w nIO hw0 A _ _⟩
  · exact compQFit_liftPrefixC_of_queries_zero MP w nIO hw0 A _
      (subs.finishPrefixC_queries b_on qStart (.fst .v0) .v1 .v2 (fun _ => 1)) _

/-- Every Stage-2 phase (`Rp.resume`, `Rp.handlePost`, `Rp.finish`) of
`Rp = haltedPurePrefixRed2Sat` satisfies `compQFit A (prefixStage2QDom ...)` whenever
`(BitCodec.encode t).length ≤ nIO`. -/
theorem haltedPrefix_stage2_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) :
    let nIO := sessionIOBound ℓ qep n
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_dom₂ := prefixStage2QDom ℓ Pt MP w nIO (hwPos hWin)
    (∀ (s : Rp.σ.denote) (pv : Rp.π.denote) (y : Bool),
      compQFit A Q_dom₂ Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      (BitCodec.encode t).length ≤ nIO →
      compQFit A Q_dom₂ Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ (s : Rp.σ.denote) (bOut y : Bool),
      compQFit A Q_dom₂ Rp.finish (.cons s (.cons bOut (.cons y .nil)))) := by
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 :=
    prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  let subsP :=
    { subs0 with
      promoteSlotKC := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC nInst kE idxOptE σE
      promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
      promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
      promoteSlotKC_cost := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_cost nInst kE idxOptE σE
      promoteSlotKC_size := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_size nInst kE idxOptE σE
      promoteSlotKC_queries := fun _ {_} kE idxOptE σE w' =>
        subs0.promoteSlotKC_queries nInst kE idxOptE σE w' }
  exact compQFit_prefixRedHalted_stage2 MP w (sessionIOBound ℓ qep n) (hwPos hWin) A
    subsP b_on qStart qInst qep (min k nInst)
    (fun kE σE sqE hqfArg ρ sq hsq hLen =>
      compQFit_extSmStepHaltedC MP w (sessionIOBound ℓ qep n) (hwPos hWin) A b_on nInst
        kE σE sqE hqfArg ρ hsq hLen)

private theorem prefixNoSessQDom_inl_inl {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (g : {o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op //
      (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true})
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inl g))).denote) :
    prefixNoSessQDom ℓ Pt MP w hw0 (.inl (.inl g)) x := by
  intro sq hEq
  have h1 : (prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl g)) x =
      .inl ((Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2ePrimBij ℓ Pt (SessG ℓ) MP
        (e2eSessionTargetIfaceR ℓ Pt w hw0)).toP (.inl g) x) := rfl
  rw [h1] at hEq
  exact nomatch hEq

private theorem compQFit_liftPrefixC_noSess_of_queries_zero {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0)
    (ρ : Env Γ) :
    compQFit A (prefixNoSessQDom ℓ Pt MP w hw0) (liftPrefixC MP w hw0 c) ρ :=
  compQFit_liftInlRC_of_queries_zero (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ)) (fun _ => rfl) A
    (prefixNoSessQDom ℓ Pt MP w hw0) (prefixNoSessQDom_inl_inl MP w hw0)
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)
    ((Computational.Proofs.WordRAM.Compile.ReSamp.queries_reSampC
      (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c).trans hq) ρ

private theorem compQFit_liftPureRed2_stage1 {S : Setup} {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (Q_dom : (g : (prefixLiftIface ℓ Pt MP w hw0).Tag) →
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop)
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out) :
    let Rp := liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R))
    (∀ ρ : Env [rIn],
      compQFit A Q_dom (liftPrefixC MP w hw0 R.init) ρ → compQFit A Q_dom Rp.init ρ) ∧
    (∀ ρ : Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q],
      compQFit A Q_dom (liftPrefixC MP w hw0 R.handlePre) ρ → compQFit A Q_dom Rp.handlePre ρ) ∧
    (∀ ρ : Env [R.σ, aOut],
      compQFit A Q_dom (liftPrefixC MP w hw0 R.chDone) ρ → compQFit A Q_dom Rp.chDone ρ) := by
  intro Rp
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ h => ?_⟩
  · exact (compQFit_compUnInl A Q_dom _ _ ρ).mpr ((compQFit_compUnInl A Q_dom _ _ ρ).mpr h)
  · exact (compQFit_compUnInl A Q_dom _ _ ρ).mpr ((compQFit_compUnInl A Q_dom _ _ ρ).mpr h)
  · exact (compQFit_compUnInl A Q_dom _ _ ρ).mpr ((compQFit_compUnInl A Q_dom _ _ ρ).mpr h)

private theorem compQFit_prefixRedHalted_stage1 {S : Setup} {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {SessH : Type}
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (b_on : QueryBudget) (qStart qInst qep k0 : ℕ) :
    let Rp := liftPureRed2 MP
      (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          (prefixRedHalted subs b_on qStart qInst qep k0)))
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_dom₁ := prefixNoSessQDom ℓ Pt MP w hw0
    compQFit A Q_dom₁ Rp.init (.cons () .nil) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      compQFit A Q_dom₁ Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ (s : Rp.σ.denote) (bOut : Bool),
      compQFit A Q_dom₁ Rp.chDone (.cons s (.cons bOut .nil))) := by
  intro Rp Cd Q_dom₁
  obtain ⟨hInit, hPre, hCD⟩ := compQFit_liftPureRed2_stage1 MP w hw0 A Q_dom₁
    (prefixRedHalted subs b_on qStart qInst qep k0)
  refine ⟨hInit _ (compQFit_liftPrefixC_noSess_of_queries_zero MP w hw0 A _ rfl _),
    fun t s => hPre _
      (compQFit_liftPrefixC_noSess_of_queries_zero MP w hw0 A _
        (prefixHandlePreHalted_queries subs b_on qStart qInst qep k0 (fun _ => 1)) _),
    fun s bOut => hCD _ (compQFit_liftPrefixC_noSess_of_queries_zero MP w hw0 A _ rfl _)⟩

/-- Every Stage-1 phase (`Rp.init`, `Rp.handlePre`, `Rp.chDone`) of
`Rp = haltedPurePrefixRed2Sat` satisfies `compQFit A (prefixNoSessQDom ...)`. -/
theorem haltedPrefix_stage1_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) :
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_dom₁ := prefixNoSessQDom ℓ Pt MP w (hwPos hWin)
    compQFit A Q_dom₁ Rp.init (.cons () .nil) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      compQFit A Q_dom₁ Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ (s : Rp.σ.denote) (bOut : Bool),
      compQFit A Q_dom₁ Rp.chDone (.cons s (.cons bOut .nil))) := by
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 :=
    prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  let subsP :=
    { subs0 with
      promoteSlotKC := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC nInst kE idxOptE σE
      promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
      promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
      promoteSlotKC_cost := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_cost nInst kE idxOptE σE
      promoteSlotKC_size := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_size nInst kE idxOptE σE
      promoteSlotKC_queries := fun _ {_} kE idxOptE σE w' =>
        subs0.promoteSlotKC_queries nInst kE idxOptE σE w' }
  exact compQFit_prefixRedHalted_stage1 MP w (hwPos hWin) A subsP b_on qStart qInst qep
    (min k nInst)

/-- `For`-style Stage-1 `compQFit` predicate so `haltedPurePrefixRed2Guarded` never sits inside
`∀` binders during elaboration. -/
@[expose] def PrefixStage1CompQFitFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (R : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) : Prop :=
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let Q_dom₁ := prefixNoSessQDom ℓ Pt MP w hw0
  compQFit A Q_dom₁ R.init (.cons () .nil) ∧
  (∀ (t : (BhG S ℓ).Domain) (s : R.σ.denote),
    compQFit A Q_dom₁ R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ (s : R.σ.denote) (bOut : Bool),
    compQFit A Q_dom₁ R.chDone (.cons s (.cons bOut .nil)))

/-- `For`-style Stage-2 `compQFit` predicate so `haltedPurePrefixRed2Guarded` never sits inside
`∀` binders during elaboration. -/
@[expose] def PrefixStage2CompQFitFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (R : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) : Prop :=
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let Q_dom₂ := prefixStage2QDom ℓ Pt MP w nIO hw0
  (∀ (s : R.σ.denote) (pv : R.π.denote) (y : Bool),
    compQFit A Q_dom₂ R.resume (.cons s (.cons pv (.cons y .nil)))) ∧
  (∀ (t : (BhG S ℓ).Domain) (s : R.σ.denote),
    (BitCodec.encode t).length ≤ nIO →
    compQFit A Q_dom₂ R.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ (s : R.σ.denote) (bOut y : Bool),
    compQFit A Q_dom₂ R.finish (.cons s (.cons bOut (.cons y .nil))))

private theorem compQFit_guardPurePrefixRed2_stage1 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (h : PrefixStage1CompQFitFor S ℓ MP w hw0 A Rp) :
    PrefixStage1CompQFitFor S ℓ MP w hw0 A (guardPurePrefixRed2 S ℓ w Rp) := by
  refine ⟨h.1, fun t s => ?_, h.2.2⟩
  dsimp only [guardPurePrefixRed2, compQFit]
  split
  · exact h.2.1 t s
  · trivial

private theorem compQFit_guardPurePrefixRed2_stage2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (h : PrefixStage2CompQFitFor S ℓ MP w nIO hw0 A Rp) :
    PrefixStage2CompQFitFor S ℓ MP w nIO hw0 A (guardPurePrefixRed2 S ℓ w Rp) := by
  refine ⟨h.1, fun t s ht => ?_, h.2.2⟩
  dsimp only [guardPurePrefixRed2, compQFit]
  split
  · exact h.2.1 t s ht
  · trivial

/-- Every Stage-1 phase (`Rp'.init`, `Rp'.handlePre`, `Rp'.chDone`) of
`Rp' = haltedPurePrefixRed2Guarded` satisfies `compQFit A (prefixNoSessQDom ...)`. -/
theorem haltedPrefixGuarded_stage1_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) :
    PrefixStage1CompQFitFor S ℓ MP w (hwPos hWin) A
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) :=
  compQFit_guardPurePrefixRed2_stage1 S ℓ MP w (hwPos hWin) A
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
    (haltedPrefix_stage1_compQFit S ℓ MP qep w hWin b qStart qDR qInst k A)

/-- Every Stage-2 phase (`Rp'.resume`, `Rp'.handlePost`, `Rp'.finish`) of
`Rp' = haltedPurePrefixRed2Guarded` satisfies `compQFit A (prefixStage2QDom ...)` whenever
`(BitCodec.encode t).length ≤ nIO`. -/
theorem haltedPrefixGuarded_stage2_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) :
    PrefixStage2CompQFitFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin) A
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) :=
  compQFit_guardPurePrefixRed2_stage2 S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin) A
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
    (haltedPrefix_stage2_compQFit S ℓ MP qep w n hWin b qStart qDR qInst k A)

end CompQFitStage2

/-! ## §2. Bundled `PrefixCompQFitClosedCert` & Four Zero-Binder `X25519Pt` Witnesses -/

section RegimeWitnesses

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
