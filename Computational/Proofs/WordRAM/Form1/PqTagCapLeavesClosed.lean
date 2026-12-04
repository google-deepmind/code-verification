/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (re-exported for downstream Auth/KeyInd modules)
public import Computational.Proofs.WordRAM.Form1.PqTagCap2AuthCaps
-- proof-setup: allow-public-import (`a1s2KindProgH`, `a1g2KindProgH` in statements)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
-- proof-setup: allow-public-import (`sigKeyInd1KeyKindAtomicProgH`, `shcrKeyInd1KeyKindAtomicProgH` in statements)
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Syntactic `compNoDhB` proofs for single-stage Auth/KeyInd and `shcrKH` (`PqTagCapLeavesClosed`)

Untrusted, proof-side only. Extends `AuthNoDhSecrets.compNoDhB` across `ckH`, `mkH`, `hmH`,
`a1s2H`, `a1g2H`, `sigH`, `gdhH`, and `shcrKH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed

open _root_.ReductionDsl (Ty Var Env Expr Comp Iface pqAtomicSig pqAtomicOps PB pqPrimIface
  pqSigAndDdhIface pqKeyIndCodec)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface pqPrfHmacIface pqAuthSigAndDdhIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapOpExpr mapExpr mapComp exprRename
  compRename mapKeyIndPrimTag tlAuthPrim tlPrfMk tlPrfHmac tlAuthSigDdh tlPrimKeyInd tlSigDdhKeyInd)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (isPB32ListTy isDhSecretsTy exprNoDhB
  compNoDhB exprNoDhB_rename compNoDhB_rename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowBindC shadowBind2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (dispatchAuthQ authQueryAtomicTy syncRoBothC fixedRoCacheE fixedRootRoCacheE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfCk1KeyKindProgH prfCkKindHandleC ckBaseArmC
   prfMsgKeys1KeyKindProgH prfMkKindHandleC mkBaseArmC mkPostRunC
   prfHmac1KeyKindProgH prfHmacKindHandleC hmBaseArmC hmPostRunC
   liftAuthPrim1 liftPrfMk1 liftPrfHmac1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (liftCs1 liftGdh1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH a1s2KindHandleH a1g2KindHandleH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (dispatchKeyIndQ runAt2 runAt3 runAt4 runAt5 runAt6 shcrLiftLegArmK shcrRoArmK roShadowQueryC
   shcrRoListAtomicE wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrInitArmPostKH shcrInitArmPreKH shcrAccArmPostKH shcrKindHandlePreCH shcrKindHandlePostCH
   shcrKindResumeCH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (liftSigDdhNoFgArm liftSigDdhSessArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (sigKeyInd1KeyKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH fgKeyInd1KeyGapDhKindAtomicProgH
   sig1KeyKindHandleCH gdh1KeyKindHandleCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcr1KeyKindHandlePostCH)

/-! ## 1. Generic `legacyCompNoDhB` factoring across all `TagLift`s -/

private def isB32ListTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig → Bool
  | .list (.base (.bytes m)) => (m : Nat) == 32
  | _ => false

private def legacyIsDhSecretsTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig → Bool
  | .prod a (.prod b (.prod c d)) =>
    isB32ListTy a && isB32ListTy b && isB32ListTy c && isB32ListTy d
  | _ => false

private def legacyExprNoDhB {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} :
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} →
      Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t → Bool
  | _, .var _ | _, .unit | _, .bool _ | _, .nat _ | _, .none | _, .nil => true
  | _, .add a b => legacyExprNoDhB a && legacyExprNoDhB b
  | _, .sub a b => legacyExprNoDhB a && legacyExprNoDhB b
  | _, .mulK _ a => legacyExprNoDhB a
  | _, .divK _ a => legacyExprNoDhB a
  | _, .modK _ a => legacyExprNoDhB a
  | _, .lt a b => legacyExprNoDhB a && legacyExprNoDhB b
  | _, .eqN a b => legacyExprNoDhB a && legacyExprNoDhB b
  | _, .not a => legacyExprNoDhB a
  | _, .and a b => legacyExprNoDhB a && legacyExprNoDhB b
  | _, .ite c a b => legacyExprNoDhB c && legacyExprNoDhB a && legacyExprNoDhB b
  | .prod t u, .pair a b =>
    !legacyIsDhSecretsTy (.prod t u) && legacyExprNoDhB a && legacyExprNoDhB b
  | _, .fst a => legacyExprNoDhB a
  | _, .snd a => legacyExprNoDhB a
  | _, .inl a => legacyExprNoDhB a
  | _, .inr a => legacyExprNoDhB a
  | _, .some a => legacyExprNoDhB a
  | _, .caseOpt e n s => legacyExprNoDhB e && legacyExprNoDhB n && legacyExprNoDhB s
  | _, .caseSum e l r => legacyExprNoDhB e && legacyExprNoDhB l && legacyExprNoDhB r
  | _, .letE e b => legacyExprNoDhB e && legacyExprNoDhB b
  | _, .op _ a => legacyExprNoDhB a
  | _, .cons x l => legacyExprNoDhB x && legacyExprNoDhB l
  | _, .len l => legacyExprNoDhB l
  | _, .take n l => legacyExprNoDhB n && legacyExprNoDhB l
  | _, .appendL _ a b => legacyExprNoDhB a && legacyExprNoDhB b
  | _, .findB _ l p => legacyExprNoDhB l && legacyExprNoDhB p
  | _, .anyB _ l p => legacyExprNoDhB l && legacyExprNoDhB p
  | _, .mapB _ l f => legacyExprNoDhB l && legacyExprNoDhB f
  | _, .foldrB _ l z f => legacyExprNoDhB l && legacyExprNoDhB z && legacyExprNoDhB f
  | _, .tconst a => legacyExprNoDhB a
  | _, .tget m i => legacyExprNoDhB m && legacyExprNoDhB i
  | _, .tset m i a => legacyExprNoDhB m && legacyExprNoDhB i && legacyExprNoDhB a

private def legacyCompNoDhB {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface _root_.SignalPqxdh.LegacyCosted.pqSig T} :
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} →
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} →
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ t → Bool
  | _, _, .ret e => legacyExprNoDhB e
  | _, _, .bind c k => legacyCompNoDhB c && legacyCompNoDhB k
  | _, _, .ite b c d => legacyExprNoDhB b && legacyCompNoDhB c && legacyCompNoDhB d
  | _, _, .caseOpt e n s => legacyExprNoDhB e && legacyCompNoDhB n && legacyCompNoDhB s
  | _, _, .caseSum e l r => legacyExprNoDhB e && legacyCompNoDhB l && legacyCompNoDhB r
  | _, _, .sample _ e => legacyExprNoDhB e
  | _, _, .query _ e => legacyExprNoDhB e
  | _, _, .iter _ e body => legacyExprNoDhB e && legacyCompNoDhB body
  | _, _, .findM _ l p => legacyExprNoDhB l && legacyCompNoDhB p
  | _, _, .anyM _ l p => legacyExprNoDhB l && legacyCompNoDhB p
  | _, _, .mapM _ l f => legacyExprNoDhB l && legacyCompNoDhB f
  | _, _, .consumeFirstM _ l p mk => legacyExprNoDhB l && legacyCompNoDhB p && legacyExprNoDhB mk
  | _, _, .foldM _ l z f => legacyExprNoDhB l && legacyExprNoDhB z && legacyCompNoDhB f

private theorem isPB32ListTy_embedTy :
    ∀ t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig, isPB32ListTy (embedTy t) = isB32ListTy t
  | .list (.base (.bytes _)) => rfl
  | .list (.base .u32) => rfl
  | .list .unit | .list .bool | .list .nat | .list (.opt _) | .list (.prod _ _)
  | .list (.sum _ _) | .list (.list _) | .list (.tbl _) => rfl
  | .base (.bytes _) | .base .u32 | .unit | .bool | .nat | .opt _ | .prod _ _
  | .sum _ _ | .tbl _ => rfl

private theorem isDhSecretsTy_embedTy_prod (t u : Ty _root_.SignalPqxdh.LegacyCosted.pqSig) :
    isDhSecretsTy (.prod (embedTy t) (embedTy u)) = legacyIsDhSecretsTy (.prod t u) := by
  rcases u with b | _ | _ | _ | _ | ⟨u1, u2⟩ | _ | _ | _
  · cases b <;> rfl
  all_goals try rfl
  rcases u2 with b | _ | _ | _ | _ | ⟨u3, u4⟩ | _ | _ | _
  · cases b <;> rfl
  all_goals try rfl
  simp [isDhSecretsTy, legacyIsDhSecretsTy, isPB32ListTy_embedTy]

private theorem exprNoDhB_mapOpExpr (o : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op)
    {Γ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqxdhOps.dom o))) :
    exprNoDhB (mapOpExpr o a) = exprNoDhB a := by
  rcases o with o | o <;> cases o <;> rfl

private theorem exprNoDhB_mapExpr
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) :
    exprNoDhB (mapExpr e) = legacyExprNoDhB e := by
  induction e <;>
    simp [mapExpr, exprNoDhB, legacyExprNoDhB, exprNoDhB_mapOpExpr, isDhSecretsTy_embedTy_prod, *]

private theorem compNoDhB_mapComp_tlAuthPrim :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
      (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      legacyCompNoDhB c = true →
      compNoDhB (mapComp tlAuthPrim c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; cases s <;> rfl
  | query g e =>
    intro h
    have hq : compNoDhB (tlAuthPrim.mapQuery g (mapExpr e)) = exprNoDhB (mapExpr e) := by
      cases g <;> rfl
    exact hq.trans ((exprNoDhB_mapExpr e).trans h)
  | _ => simp_all [mapComp, compNoDhB, legacyCompNoDhB, exprNoDhB_mapExpr]

private theorem compNoDhB_mapComp_tlPrfMk :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
      (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t),
      legacyCompNoDhB c = true →
      compNoDhB (mapComp tlPrfMk c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; cases s <;> rfl
  | query g e =>
    intro h
    have hq : compNoDhB (tlPrfMk.mapQuery g (mapExpr e)) = exprNoDhB (mapExpr e) := by
      rcases g with t | _
      · cases t <;> rfl
      · rfl
    exact hq.trans ((exprNoDhB_mapExpr e).trans h)
  | _ => simp_all [mapComp, compNoDhB, legacyCompNoDhB, exprNoDhB_mapExpr]

private theorem compNoDhB_mapComp_tlPrfHmac :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
      (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t),
      legacyCompNoDhB c = true →
      compNoDhB (mapComp tlPrfHmac c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; cases s <;> rfl
  | query g e =>
    intro h
    have hq : compNoDhB (tlPrfHmac.mapQuery g (mapExpr e)) = exprNoDhB (mapExpr e) := by
      rcases g with t | _
      · cases t <;> rfl
      · rfl
    exact hq.trans ((exprNoDhB_mapExpr e).trans h)
  | _ => simp_all [mapComp, compNoDhB, legacyCompNoDhB, exprNoDhB_mapExpr]

private theorem compNoDhB_mapComp_tlAuthSigDdh :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
      (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t),
      legacyCompNoDhB c = true →
      compNoDhB (mapComp tlAuthSigDdh c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; cases s <;> rfl
  | query g e =>
    intro h
    have hq : compNoDhB (tlAuthSigDdh.mapQuery g (mapExpr e)) = exprNoDhB (mapExpr e) := by
      rcases g with t | (m | _)
      · cases t <;> rfl
      · rfl
      · rfl
    exact hq.trans ((exprNoDhB_mapExpr e).trans h)
  | _ => simp_all [mapComp, compNoDhB, legacyCompNoDhB, exprNoDhB_mapExpr]

private theorem compNoDhB_tlPrimKeyInd_mapQuery {Γ : List (Ty pqAtomicSig)}
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrimIface.dom g)))
    (he : exprNoDhB e = true) :
    compNoDhB (tlPrimKeyInd.mapQuery (Γ := Γ) g e) = true := by
  cases g <;>
    first
    | exact he
    | simp [tlPrimKeyInd, mapKeyIndPrimTag, compNoDhB, exprNoDhB, isDhSecretsTy]

private theorem compNoDhB_mapComp_tlPrimKeyInd :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
      (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      legacyCompNoDhB c = true →
      compNoDhB (mapComp tlPrimKeyInd c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; cases s <;> rfl
  | query g e =>
    intro h
    exact compNoDhB_tlPrimKeyInd_mapQuery g (mapExpr e) ((exprNoDhB_mapExpr e).trans h)
  | _ => simp_all [mapComp, compNoDhB, legacyCompNoDhB, exprNoDhB_mapExpr]

private theorem compNoDhB_tlSigDdhKeyInd_mapQuery {Γ : List (Ty pqAtomicSig)}
    (g : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g)))
    (he : exprNoDhB e = true) :
    compNoDhB (tlSigDdhKeyInd.mapQuery (Γ := Γ) g e) = true := by
  rcases g with t | (m | _)
  · cases t <;>
      first
      | exact he
      | simp [tlSigDdhKeyInd, mapKeyIndPrimTag, compNoDhB, exprNoDhB, isDhSecretsTy]
  · exact he
  · exact he

private theorem compNoDhB_mapComp_tlSigDdhKeyInd :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
      (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t),
      legacyCompNoDhB c = true →
      compNoDhB (mapComp tlSigDdhKeyInd c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; cases s <;> rfl
  | query g e =>
    intro h
    exact compNoDhB_tlSigDdhKeyInd_mapQuery g (mapExpr e) ((exprNoDhB_mapExpr e).trans h)
  | _ => simp_all [mapComp, compNoDhB, legacyCompNoDhB, exprNoDhB_mapExpr]

private theorem legacyCompNoDhB_liftPrimComp
    {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    legacyCompNoDhB (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (C := C) c) =
      legacyCompNoDhB c := by
  induction c with
  | query _ _ => rfl
  | _ => simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp,
      legacyCompNoDhB, *]

private theorem legacyCompNoDhB_liftGdhComp
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    legacyCompNoDhB (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) =
      legacyCompNoDhB c := by
  induction c with
  | query g _ => rcases g with _ | _ <;> rfl
  | _ => simp [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
      legacyCompNoDhB, *]

private theorem legacyCompNoDhB_bind
    {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ a}
    {k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I (a :: Γ) b}
    (hc : legacyCompNoDhB c = true) (hk : legacyCompNoDhB k = true) :
    legacyCompNoDhB (.bind c k) = true := by
  simp [legacyCompNoDhB, hc, hk]

private theorem legacyCompNoDhB_letC
    {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a}
    {k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I (a :: Γ) b}
    (he : legacyExprNoDhB e = true) (hk : legacyCompNoDhB k = true) :
    legacyCompNoDhB (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) = true :=
  legacyCompNoDhB_bind he hk

private theorem legacyCompNoDhB_ite
    {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool}
    {c d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ t}
    (hb : legacyExprNoDhB b = true)
    (hc : legacyCompNoDhB c = true) (hd : legacyCompNoDhB d = true) :
    legacyCompNoDhB (.ite b c d) = true := by
  simp [legacyCompNoDhB, hb, hc, hd]

private theorem legacyCompNoDhB_caseSum
    {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.sum a b)}
    {l : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I (a :: Γ) t}
    {r : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I (b :: Γ) t}
    (he : legacyExprNoDhB e = true)
    (hl : legacyCompNoDhB l = true) (hr : legacyCompNoDhB r = true) :
    legacyCompNoDhB (.caseSum e l r) = true := by
  simp [legacyCompNoDhB, he, hl, hr]

/-! ## 2. Structural combinators for `compNoDhB` -/

private theorem compNoDhB_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    (hc : compNoDhB c = true) (hk : compNoDhB k = true) :
    compNoDhB (.bind c k) = true := by
  simp [compNoDhB, hc, hk]

private theorem compNoDhB_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ .bool} {l r : Comp pqAtomicOps I Γ b}
    (he : exprNoDhB e = true) (hl : compNoDhB l = true) (hr : compNoDhB r = true) :
    compNoDhB (.ite e l r) = true := by
  simp [compNoDhB, he, hl, hr]

private theorem compNoDhB_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps I Γ b}
    {s : Comp pqAtomicOps I (a :: Γ) b}
    (he : exprNoDhB e = true) (hn : compNoDhB n = true) (hs : compNoDhB s = true) :
    compNoDhB (.caseOpt e n s) = true := by
  simp [compNoDhB, he, hn, hs]

private theorem compNoDhB_caseSum {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b out : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) out}
    {r : Comp pqAtomicOps I (b :: Γ) out}
    (he : exprNoDhB e = true) (hl : compNoDhB l = true) (hr : compNoDhB r = true) :
    compNoDhB (.caseSum e l r) = true := by
  simp [compNoDhB, he, hl, hr]

private theorem compNoDhB_shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    (hd1 : isDhSecretsTy (.prod r (.prod σR sh)) = false)
    (hd2 : isDhSecretsTy (.prod σR sh) = false)
    (h : compNoDhB arm = true) :
    compNoDhB (shadowArmC (sh := sh) arm) = true := by
  simp [shadowArmC, compNoDhB, exprNoDhB, compNoDhB_rename, hd1, hd2, h]

private theorem compNoDhB_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)}
    (hd1 : isDhSecretsTy (.prod r (.prod σR sh)) = false)
    (hd2 : isDhSecretsTy (.prod σR sh) = false)
    (h1 : compNoDhB pre = true) (h2 : compNoDhB post = true) :
    compNoDhB (shadowBindC pre post) = true := by
  simp [shadowBindC, compNoDhB, exprNoDhB, compNoDhB_rename, hd1, hd2, h1, h2]

private theorem compNoDhB_shadowBind2C {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post1 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR)}
    (hd1 : isDhSecretsTy (.prod r (.prod σR sh)) = false)
    (hd2 : isDhSecretsTy (.prod σR sh) = false)
    (h1 : compNoDhB pre = true) (h2 : compNoDhB post1 = true) (h3 : compNoDhB post2 = true) :
    compNoDhB (shadowBind2C pre post1 post2) = true := by
  simp [shadowBind2C, compNoDhB, exprNoDhB, compNoDhB_rename, hd1, hd2, h1, h2, h3]

private theorem compNoDhB_dispatchAuthQ {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 : Comp pqAtomicOps I _ out} {a2 : Comp pqAtomicOps I _ out}
    {a3 : Comp pqAtomicOps I _ out} {a4 : Comp pqAtomicOps I _ out}
    {a5 : Comp pqAtomicOps I _ out} {a6 : Comp pqAtomicOps I _ out}
    {a7 : Comp pqAtomicOps I _ out} {a8 : Comp pqAtomicOps I _ out}
    {a9 : Comp pqAtomicOps I _ out} {a10 : Comp pqAtomicOps I _ out}
    {a11 : Comp pqAtomicOps I _ out} {a12 : Comp pqAtomicOps I _ out}
    (hq : exprNoDhB qE = true) (h1 : compNoDhB a1 = true) (h2 : compNoDhB a2 = true)
    (h3 : compNoDhB a3 = true) (h4 : compNoDhB a4 = true) (h5 : compNoDhB a5 = true)
    (h6 : compNoDhB a6 = true) (h7 : compNoDhB a7 = true) (h8 : compNoDhB a8 = true)
    (h9 : compNoDhB a9 = true) (h10 : compNoDhB a10 = true) (h11 : compNoDhB a11 = true)
    (h12 : compNoDhB a12 = true) :
    compNoDhB (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  simp [dispatchAuthQ, compNoDhB, compNoDhB_rename, Expr.v0, exprNoDhB, *]

private theorem compNoDhB_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R}
    {a3 : Comp pqAtomicOps I _ R} {a4 : Comp pqAtomicOps I _ R}
    {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R}
    {a9 : Comp pqAtomicOps I _ R} {a10 : Comp pqAtomicOps I _ R}
    {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (hq : exprNoDhB qE = true) (h1 : compNoDhB a1 = true) (h2 : compNoDhB a2 = true)
    (h3 : compNoDhB a3 = true) (h4 : compNoDhB a4 = true) (h5 : compNoDhB a5 = true)
    (h6 : compNoDhB a6 = true) (h7 : compNoDhB a7 = true) (h8 : compNoDhB a8 = true)
    (h9 : compNoDhB a9 = true) (h10 : compNoDhB a10 = true) (h11 : compNoDhB a11 = true)
    (h12 : compNoDhB a12 = true) (h13 : compNoDhB a13 = true) (h14 : compNoDhB a14 = true) :
    compNoDhB (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = true := by
  simp [dispatchKeyIndQ, compNoDhB, compNoDhB_rename, Expr.v0, exprNoDhB, *]

private theorem compNoDhB_runAt2 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B}
    {c : Comp pqAtomicOps I [A, B] R}
    (ha : exprNoDhB aE = true) (hb : exprNoDhB bE = true) (hc : compNoDhB c = true) :
    compNoDhB (runAt2 aE bE c) = true := by
  simp [runAt2, compNoDhB, exprNoDhB_rename, compNoDhB_rename, ha, hb, hc]

private theorem compNoDhB_runAt3 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {c : Comp pqAtomicOps I [A, B, C] R}
    (ha : exprNoDhB aE = true) (hb : exprNoDhB bE = true) (hcE : exprNoDhB cE = true)
    (hc : compNoDhB c = true) :
    compNoDhB (runAt3 aE bE cE c) = true := by
  simp [runAt3, compNoDhB, exprNoDhB_rename, compNoDhB_rename, ha, hb, hcE, hc]

private theorem compNoDhB_runAt4 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {dE : Expr pqAtomicOps Γ D} {c : Comp pqAtomicOps I [A, B, C, D] R}
    (ha : exprNoDhB aE = true) (hb : exprNoDhB bE = true) (hcE : exprNoDhB cE = true)
    (hd : exprNoDhB dE = true) (hc : compNoDhB c = true) :
    compNoDhB (runAt4 aE bE cE dE c) = true := by
  simp [runAt4, compNoDhB, exprNoDhB_rename, compNoDhB_rename, ha, hb, hcE, hd, hc]

private theorem compNoDhB_runAt5 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {dE : Expr pqAtomicOps Γ D} {eE : Expr pqAtomicOps Γ E}
    {c : Comp pqAtomicOps I [A, B, C, D, E] R}
    (ha : exprNoDhB aE = true) (hb : exprNoDhB bE = true) (hcE : exprNoDhB cE = true)
    (hd : exprNoDhB dE = true) (he : exprNoDhB eE = true) (hc : compNoDhB c = true) :
    compNoDhB (runAt5 aE bE cE dE eE c) = true := by
  simp [runAt5, compNoDhB, exprNoDhB_rename, compNoDhB_rename, ha, hb, hcE, hd, he, hc]

private theorem compNoDhB_runAt6 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E F R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {dE : Expr pqAtomicOps Γ D} {eE : Expr pqAtomicOps Γ E} {fE : Expr pqAtomicOps Γ F}
    {c : Comp pqAtomicOps I [A, B, C, D, E, F] R}
    (ha : exprNoDhB aE = true) (hb : exprNoDhB bE = true) (hcE : exprNoDhB cE = true)
    (hd : exprNoDhB dE = true) (he : exprNoDhB eE = true) (hf : exprNoDhB fE = true)
    (hc : compNoDhB c = true) :
    compNoDhB (runAt6 aE bE cE dE eE fE c) = true := by
  simp [runAt6, compNoDhB, exprNoDhB_rename, compNoDhB_rename, ha, hb, hcE, hd, he, hf, hc]

/-! ## 3. `compNoDhB = true` for `ckH`, `mkH`, `hmH`, `a1s2H`, `a1g2H`, `sigH`, `gdhH`, `shcrKH` -/

private theorem compNoDhB_liftAuthPrim1 {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftAuthPrim1 c e) = true :=
  compNoDhB_bind he ((compNoDhB_rename (mapComp tlAuthPrim c) _).trans
    (compNoDhB_mapComp_tlAuthPrim c hc))

private theorem compNoDhB_liftPrfMk1 {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftPrfMk1 c e) = true :=
  compNoDhB_bind he ((compNoDhB_rename (mapComp tlPrfMk c) _).trans
    (compNoDhB_mapComp_tlPrfMk c hc))

private theorem compNoDhB_liftPrfHmac1 {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftPrfHmac1 c e) = true :=
  compNoDhB_bind he ((compNoDhB_rename (mapComp tlPrfHmac c) _).trans
    (compNoDhB_mapComp_tlPrfHmac c hc))

private theorem compNoDhB_liftCs1 {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftCs1 c e) = true :=
  compNoDhB_bind he ((compNoDhB_rename (mapComp tlAuthSigDdh c) _).trans
    (compNoDhB_mapComp_tlAuthSigDdh c hc))

private theorem compNoDhB_liftGdh1 {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqGapDhIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftGdh1 c e) = true :=
  compNoDhB_liftCs1 he ((legacyCompNoDhB_liftGdhComp c).trans hc)

theorem ckH_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (prfCk1KeyKindProgH S b).handle = true := by
  simp only [prfCk1KeyKindProgH, prfCkKindHandleC]
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold ckBaseArmC
    exact compNoDhB_bind (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold ckBaseArmC
    exact compNoDhB_bind (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold ckBaseArmC
    exact compNoDhB_bind (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold ckBaseArmC
    exact compNoDhB_bind (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowBind2C rfl rfl
      (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowBind2C rfl rfl
      (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowBind2C rfl rfl
      (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowBind2C rfl rfl
      (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC rfl rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC rfl rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC rfl rfl rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold ckBaseArmC
    exact compNoDhB_bind (compNoDhB_liftAuthPrim1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)

private theorem mkPostRunC_noDh (S : Setup) (K_on : ℕ)
    {Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (bud : Var Δ .nat)
    (core : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy)
    (pre : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPreTy)
    (sh : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :
    legacyCompNoDhB (mkPostRunC S K_on bud core pre sh) = true := by
  unfold mkPostRunC _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  refine legacyCompNoDhB_caseSum rfl rfl ?_
  refine legacyCompNoDhB_ite (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) ?_
  refine legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl
    (legacyCompNoDhB_bind (by as_aux_lemma => kernel_rfl) ?_))
  refine legacyCompNoDhB_bind ?_ rfl
  rw [legacyCompNoDhB_liftPrimComp]
  as_aux_lemma => kernel_rfl

private theorem mkSyncPost_noDh (S : Setup) (cap : ℕ)
    {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} :
    compNoDhB
      ((.bind (syncRoBothC cap
          (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (.snd .v2))
        (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
        Comp pqAtomicOps pqPrfMkIface
          [embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
              _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy),
           embedTy arg,
           .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy)
             Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy,
           (authCodec S).Q]
          (.prod (authCodec S).R
            (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy)
              Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy))) =
      true := by
  as_aux_lemma => kernel_rfl

theorem mkH_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (prfMsgKeys1KeyKindProgH S b).handle = true := by
  simp only [prfMsgKeys1KeyKindProgH, prfMkKindHandleC]
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold mkBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfMk1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold mkBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfMk1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold mkBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfMk1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold mkBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfMk1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowBindC rfl rfl (compNoDhB_liftPrfMk1 rfl ?_) (mkSyncPost_noDh S _)
    refine legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl ?_))))
    refine legacyCompNoDhB_bind ?_
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (mkPostRunC_noDh S _ _ _ _ _)))
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowBindC rfl rfl (compNoDhB_liftPrfMk1 rfl ?_) (mkSyncPost_noDh S _)
    refine legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl ?_))))
    refine legacyCompNoDhB_bind ?_
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (mkPostRunC_noDh S _ _ _ _ _)))
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowBindC rfl rfl (compNoDhB_liftPrfMk1 rfl ?_) (mkSyncPost_noDh S _)
    refine legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl ?_))))
    refine legacyCompNoDhB_bind ?_
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (mkPostRunC_noDh S _ _ _ _ _)))
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowBindC rfl rfl (compNoDhB_liftPrfMk1 rfl ?_) (mkSyncPost_noDh S _)
    refine legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl ?_))))
    refine legacyCompNoDhB_bind ?_
      (legacyCompNoDhB_letC rfl (legacyCompNoDhB_letC rfl (mkPostRunC_noDh S _ _ _ _ _)))
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · exact compNoDhB_shadowArmC rfl rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC rfl rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC rfl rfl rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold mkBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfMk1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl

theorem hmH_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (prfHmac1KeyKindProgH S b).handle = true := by
  simp only [prfHmac1KeyKindProgH, prfHmacKindHandleC]
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold hmBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfHmac1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold hmBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfHmac1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold hmBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfHmac1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold hmBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfHmac1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl
  · exact compNoDhB_shadowBindC rfl rfl
      (compNoDhB_liftPrfHmac1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowBindC rfl rfl
      (compNoDhB_liftPrfHmac1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowBindC rfl rfl
      (compNoDhB_liftPrfHmac1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowBindC rfl rfl
      (compNoDhB_liftPrfHmac1 rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC rfl rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC rfl rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC rfl rfl rfl
  · refine compNoDhB_shadowArmC rfl rfl ?_
    unfold hmBaseArmC
    refine compNoDhB_bind (compNoDhB_liftPrfHmac1 rfl ?_) (by as_aux_lemma => kernel_rfl)
    rw [legacyCompNoDhB_liftPrimComp]; as_aux_lemma => kernel_rfl

theorem a1s2H_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (a1s2KindProgH S b).handle = true := by
  show compNoDhB (a1s2KindHandleH S b) = true
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2H_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (a1g2KindProgH S b).handle = true := by
  show compNoDhB (a1g2KindHandleH S b) = true
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

private theorem exprNoDhB_shcrRoListAtomicE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy))
    (hs : exprNoDhB sE = true) :
    exprNoDhB (shcrRoListAtomicE sE) = true := by
  simp only [shcrRoListAtomicE, exprNoDhB, exprNoDhB_rename, hs, Bool.true_and]
  rfl

private theorem compNoDhB_roShadowQueryC_prim (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    {roListE : Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.roListAtomicTy}
    {tblE : Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.roAvlTy}
    {secE : Expr pqAtomicOps Γ (PB 192)}
    (h1 : exprNoDhB roListE = true) (h2 : exprNoDhB tblE = true) (h3 : exprNoDhB secE = true) :
    compNoDhB (roShadowQueryC tlPrimKeyInd cap roListE tblE secE) = true := by
  refine compNoDhB_bind ?_ ?_
  · simp [compNoDhB, exprNoDhB, isDhSecretsTy, isPB32ListTy, h1, h2, h3]
  · as_aux_lemma => kernel_rfl

private theorem compNoDhB_shcrLiftLegArmK (S : Setup) {A : Ty pqAtomicSig}
    {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {payE : Expr pqAtomicOps
      [A, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrKindStTy,
        (pqKeyIndCodec S).Q] (embedTy P)}
    {leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS}
    (hp : exprNoDhB payE = true)
    (hl : legacyCompNoDhB leg = true) :
    compNoDhB (shcrLiftLegArmK S payE leg) = true :=
  compNoDhB_bind (compNoDhB_runAt2 rfl hp (compNoDhB_mapComp_tlPrimKeyInd leg hl)) rfl

private theorem compNoDhB_shcrInitArmPostKH (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    compNoDhB (shcrInitArmPostKH S K_on capRo N_s opk) = true := by
  unfold shcrInitArmPostKH
  refine compNoDhB_bind (compNoDhB_runAt2 rfl (by as_aux_lemma => kernel_rfl)
    (compNoDhB_mapComp_tlPrimKeyInd _ (by cases opk <;> as_aux_lemma => kernel_rfl))) ?_
  refine compNoDhB_caseSum rfl rfl ?_
  refine compNoDhB_bind (compNoDhB_roShadowQueryC_prim capRo
    (exprNoDhB_shcrRoListAtomicE _ rfl) rfl rfl) ?_
  exact compNoDhB_bind (compNoDhB_runAt4 rfl rfl rfl rfl
    (compNoDhB_mapComp_tlPrimKeyInd _ (by as_aux_lemma => kernel_rfl))) rfl

private theorem compNoDhB_shcrInitArmPreKH (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    compNoDhB (shcrInitArmPreKH S K_on capRo N_s opk) = true := by
  unfold shcrInitArmPreKH
  refine compNoDhB_bind (compNoDhB_runAt2 rfl (by as_aux_lemma => kernel_rfl)
    (compNoDhB_mapComp_tlPrimKeyInd _ (by cases opk <;> as_aux_lemma => kernel_rfl))) ?_
  refine compNoDhB_caseOpt rfl ?_ rfl
  exact compNoDhB_bind ((compNoDhB_rename _ wkTop3).trans
    (compNoDhB_shcrInitArmPostKH S K_on capRo N_s opk)) rfl

private theorem compNoDhB_shcrAccArmPostKH (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    compNoDhB (shcrAccArmPostKH S K_on capRo N_o opk) = true := by
  unfold shcrAccArmPostKH
  refine compNoDhB_bind (compNoDhB_runAt2 rfl (by as_aux_lemma => kernel_rfl)
    (compNoDhB_mapComp_tlPrimKeyInd _ (by cases opk <;> as_aux_lemma => kernel_rfl))) ?_
  refine compNoDhB_caseOpt rfl rfl ?_
  refine compNoDhB_bind (compNoDhB_roShadowQueryC_prim capRo
    (exprNoDhB_shcrRoListAtomicE _ rfl) rfl rfl) ?_
  exact compNoDhB_bind (compNoDhB_runAt5 rfl rfl rfl rfl (by as_aux_lemma => kernel_rfl)
    (compNoDhB_mapComp_tlPrimKeyInd _ (by cases opk <;> as_aux_lemma => kernel_rfl))) rfl

theorem shcrKH_noDh_resume (S : Setup) (b : QueryBudget) :
    compNoDhB (shcrKeyInd1KeyKindAtomicProgH S b).resume = true := by
  show compNoDhB (shcr1KeyKindResumeCH S b) = true
  unfold shcr1KeyKindResumeCH shcrKindResumeCH
  dsimp only
  refine compNoDhB_bind (compNoDhB_runAt3 rfl rfl rfl
    (compNoDhB_mapComp_tlPrimKeyInd _ (by as_aux_lemma => kernel_rfl))) ?_
  refine compNoDhB_bind (compNoDhB_roShadowQueryC_prim _
    (exprNoDhB_shcrRoListAtomicE _ rfl) rfl rfl) ?_
  exact compNoDhB_bind (compNoDhB_runAt6 rfl rfl rfl rfl rfl rfl
    (compNoDhB_mapComp_tlPrimKeyInd _ (by as_aux_lemma => kernel_rfl))) rfl

theorem shcrKH_noDh_handlePost (S : Setup) (b : QueryBudget) :
    compNoDhB (shcrKeyInd1KeyKindAtomicProgH S b).handlePost = true := by
  show compNoDhB (shcr1KeyKindHandlePostCH S b) = true
  unfold shcr1KeyKindHandlePostCH shcrKindHandlePostCH
  dsimp only [↓reduceIte]
  refine compNoDhB_dispatchKeyIndQ S rfl ?_ ?_ ?_ ?_
    (compNoDhB_shcrInitArmPostKH S _ _ _ true)
    (compNoDhB_shcrInitArmPostKH S _ _ _ false)
    (compNoDhB_shcrAccArmPostKH S _ _ _ true)
    (compNoDhB_shcrAccArmPostKH S _ _ _ false)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact compNoDhB_shcrLiftLegArmK S rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shcrLiftLegArmK S rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · unfold shcrRoArmK
    refine compNoDhB_bind (compNoDhB_roShadowQueryC_prim _
      (exprNoDhB_shcrRoListAtomicE _ rfl) rfl rfl) ?_
    exact compNoDhB_bind (compNoDhB_runAt3 rfl rfl rfl
      (compNoDhB_mapComp_tlPrimKeyInd _ (by as_aux_lemma => kernel_rfl))) rfl
  · exact compNoDhB_shcrLiftLegArmK S rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shcrLiftLegArmK S rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)

theorem shcrKH_noDh_handlePre (S : Setup) (b : QueryBudget) :
    compNoDhB (shcrKeyInd1KeyKindAtomicProgH S b).handlePre = true := by
  show compNoDhB (shcr1KeyKindHandlePreCH S b) = true
  unfold shcr1KeyKindHandlePreCH shcrKindHandlePreCH
  dsimp only [↓reduceIte]
  refine compNoDhB_dispatchKeyIndQ S rfl ?_ ?_ ?_ ?_
    (compNoDhB_shcrInitArmPreKH S _ _ _ true)
    (compNoDhB_shcrInitArmPreKH S _ _ _ false)
    (compNoDhB_bind (compNoDhB_shcrAccArmPostKH S _ _ _ true) rfl)
    (compNoDhB_bind (compNoDhB_shcrAccArmPostKH S _ _ _ false) rfl)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact compNoDhB_bind (compNoDhB_shcrLiftLegArmK S rfl (by as_aux_lemma => kernel_rfl)) rfl
  · exact compNoDhB_bind (compNoDhB_shcrLiftLegArmK S rfl (by as_aux_lemma => kernel_rfl)) rfl
  · exact compNoDhB_bind (compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)) rfl
  · exact compNoDhB_bind (compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)) rfl
  · exact compNoDhB_bind (compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)) rfl
  · refine compNoDhB_bind ?_ rfl
    unfold shcrRoArmK
    refine compNoDhB_bind (compNoDhB_roShadowQueryC_prim _
      (exprNoDhB_shcrRoListAtomicE _ rfl) rfl rfl) ?_
    exact compNoDhB_bind (compNoDhB_runAt3 rfl rfl rfl
      (compNoDhB_mapComp_tlPrimKeyInd _ (by as_aux_lemma => kernel_rfl))) rfl
  · exact compNoDhB_bind (compNoDhB_shcrLiftLegArmK S rfl (by as_aux_lemma => kernel_rfl)) rfl
  · exact compNoDhB_bind (compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)) rfl
  · exact compNoDhB_bind (compNoDhB_shcrLiftLegArmK S rfl (by as_aux_lemma => kernel_rfl)) rfl
  · exact compNoDhB_bind (compNoDhB_shcrLiftLegArmK S (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)) rfl

end Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
