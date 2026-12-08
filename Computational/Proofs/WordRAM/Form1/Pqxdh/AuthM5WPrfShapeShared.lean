/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets

/-!
# Shared M5 Base-Arm, Slot/Finalize, `liftPrimComp`, & Structural Combinator Certs (`AuthM5WPrfShapeShared`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Proves once and reuses across all 4 Audit-M5 PRF arms (`ckSend`, `ckRecv`, `mkSend`, `mkRecv`),
allowing all 4 `*Shape` modules to elaborate in full 4-way parallel:
1. `evalCompMk_mapComp_liftPrim`, `compCapsOKMk_mapComp_liftPrim`, `compNoDhB_mapComp_liftPrim`
   (transfers any `pqPrimIface` reflective cert across `liftPrimComp` to `pqPrfMkIface`).
2. `chkM5BaseB` (`evalCompCk` tight + loose), `compCapsList`, and `compNoDhB` `kernel_rfl` certs
   for all 5 shared M5 base arms (`m5InitPrin1KeyB`, `m5CorruptB`, `m5GenSpkB`, `m5GenOpkB`,
   `m5RegisterB`) for both `checkAuth ∈ {true, false}`.
3. `m5SlotSendClosedHC` (`evalCompCk`, `compNoDhB`, `m5SlotSend_caps_ok`) shared by `ckRecv`/`mkRecv`,
   and `finalizeAuthM5ClosedKC true` (`finalizeM5T_*`) shared by `ckSend`/`mkSend`.
4. Shared structural combinators (`evalCompGen_shadow{Arm,Bind,Fst}C`, `evalComp{Ck,Mk}_*`,
   `compNoDhB_*`, `compCapsOKGen_*`, `isSome_of_stepCert{Ck,Mk}`, `m5SlotStShp_*`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeShared

open OracleSpec
open _root_.ReductionDsl (Comp Expr Iface PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfMk embedCtx embedTy mapComp
  tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authSendQAtomicTy roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPostRen
  shPreRen shadowArmC shadowBindC shadowFstC skipShadowRen swapShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy finalizeAuthM5ClosedKC liftM5Comp1 m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB
  m5RegisterB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (m5SlotMetaTy
  m5SlotResLegTy m5SlotShadowStTy slotSyncMetaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (m5SlotSendClosedHC m5SlotShadowStHTy)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (compNoDhB compNoDhB_rename exprNoDhB
  isDhSecretsTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (EnvCkShp LN TyCk tyCkStepStB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOK CompCapsOKGen
  CompCapsOKMk ExprCapsOK compCapsList compCapsOK_of_capsList evalCompCk evalCompGen evalCompMk
  evalExprCk qArgCkChk qArgMkChk queryOutCk queryOutMk sampCapOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (compCapsOKGen_rename
  evalCompGen_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (ckQShp ckSendQShp optAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase (M5ArmStepCertCk M5ArmStepCertMk
  m5RespShp m5RoAvlShp m5RootAvlShp m5ShShp m5SlotMetaShp m5SlotStShp m5StShp)

/-! ## §1. Exact `liftPrimComp` Transfers (`pqAuthPrimIface` → `pqPrfMkIface`) -/

private theorem evalCompMk_mapSamp {Γ : List (Ty pqAtomicSig)} (s : _root_.SignalPqxdh.LegacyCosted.PSamp)
    (cap : ℕ) (tight oneLip : Bool) (sh : EnvCkShp Γ) :
    evalCompMk cap tight oneLip sh
        (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp aiPrfMk s) =
      evalCompCk cap tight oneLip sh
        (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp aiAuthPrim s) := by
  cases s <;> rfl

private theorem evalCompMk_mapQuery_prim {Γ : List (Ty pqAtomicSig)} (g : _root_.SignalPqxdh.LegacyCosted.PTag)
    (e : Expr pqAtomicOps Γ (embedTy g.dom)) (cap : ℕ) (tight oneLip : Bool) (sh : EnvCkShp Γ) :
    evalCompMk cap tight oneLip sh
        (Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery
          (fun t' e' => Comp.query (I := aiPrfMk.toIface) (Sum.inl t') e') g e) =
      evalCompCk cap tight oneLip sh
        (Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery
          (fun t' e' => Comp.query (I := aiAuthPrim.toIface) t' e') g e) := by
  cases g <;>
    (dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery,
      evalCompMk, evalCompCk, evalCompGen, queryOutMk, qArgMkChk]
     cases evalExprCk false oneLip sh e with
     | none => rfl
     | some _ => rfl)

private theorem mk_ck_bind {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {cap : ℕ} {tight oneLip : Bool} {sh : EnvCkShp Γ}
    {c1 : Comp pqAtomicOps pqPrfMkIface Γ a} {k1 : Comp pqAtomicOps pqPrfMkIface (a :: Γ) b}
    {c2 : Comp pqAtomicOps pqAuthPrimIface Γ a} {k2 : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    (hc : evalCompMk cap tight oneLip sh c1 = evalCompCk cap tight oneLip sh c2)
    (hk : ∀ sc, evalCompMk cap tight oneLip (.cons sc sh) k1 = evalCompCk cap tight oneLip (.cons sc sh) k2) :
    evalCompMk cap tight oneLip sh (.bind c1 k1) = evalCompCk cap tight oneLip sh (.bind c2 k2) := by
  dsimp only [evalCompMk, evalCompCk] at hc hk ⊢
  dsimp only [evalCompGen]; rw [hc]
  cases evalCompGen AuthCkSimBase2.sampleOutCk (queryOutCk cap) (qArgCkChk tight) oneLip sh c2 with
  | none => rfl | some sc => exact hk sc

private theorem mk_ck_ite {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cap : ℕ} {tight oneLip : Bool} {sh : EnvCkShp Γ} {b : Expr pqAtomicOps Γ .bool}
    {c1 d1 : Comp pqAtomicOps pqPrfMkIface Γ t} {c2 d2 : Comp pqAtomicOps pqAuthPrimIface Γ t}
    (hc : evalCompMk cap tight oneLip sh c1 = evalCompCk cap tight oneLip sh c2)
    (hd : evalCompMk cap tight oneLip sh d1 = evalCompCk cap tight oneLip sh d2) :
    evalCompMk cap tight oneLip sh (.ite b c1 d1) = evalCompCk cap tight oneLip sh (.ite b c2 d2) := by
  dsimp only [evalCompMk, evalCompCk] at hc hd ⊢; dsimp only [evalCompGen]; rw [hc, hd]

private theorem mk_ck_caseOpt {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    {cap : ℕ} {tight oneLip : Bool} {sh : EnvCkShp Γ} {e : Expr pqAtomicOps Γ (.opt a)}
    {n1 : Comp pqAtomicOps pqPrfMkIface Γ t} {s1 : Comp pqAtomicOps pqPrfMkIface (a :: Γ) t}
    {n2 : Comp pqAtomicOps pqAuthPrimIface Γ t} {s2 : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) t}
    (hn : evalCompMk cap tight oneLip sh n1 = evalCompCk cap tight oneLip sh n2)
    (hs : ∀ se, evalCompMk cap tight oneLip (.cons se sh) s1 = evalCompCk cap tight oneLip (.cons se sh) s2) :
    evalCompMk cap tight oneLip sh (.caseOpt e n1 s1) = evalCompCk cap tight oneLip sh (.caseOpt e n2 s2) := by
  dsimp only [evalCompMk, evalCompCk] at hn hs ⊢; dsimp only [evalCompGen]
  cases evalExprCk false oneLip sh e with
  | none => rfl | some se => dsimp only; rw [hn, hs se]

private theorem mk_ck_caseSum {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    {cap : ℕ} {tight oneLip : Bool} {sh : EnvCkShp Γ} {e : Expr pqAtomicOps Γ (.sum a b)}
    {l1 : Comp pqAtomicOps pqPrfMkIface (a :: Γ) t} {r1 : Comp pqAtomicOps pqPrfMkIface (b :: Γ) t}
    {l2 : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) t} {r2 : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) t}
    (hl : ∀ se, evalCompMk cap tight oneLip (.cons se sh) l1 = evalCompCk cap tight oneLip (.cons se sh) l2)
    (hr : ∀ se, evalCompMk cap tight oneLip (.cons se sh) r1 = evalCompCk cap tight oneLip (.cons se sh) r2) :
    evalCompMk cap tight oneLip sh (.caseSum e l1 r1) = evalCompCk cap tight oneLip sh (.caseSum e l2 r2) := by
  dsimp only [evalCompMk, evalCompCk] at hl hr ⊢; dsimp only [evalCompGen]
  cases evalExprCk false oneLip sh e with
  | none => rfl | some se => dsimp only; rw [hl se.1, hr se.2]

private theorem mk_ck_iter {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cap : ℕ} {tight oneLip : Bool} {sh : EnvCkShp Γ} {n : ℕ} {e : Expr pqAtomicOps Γ t}
    {b1 : Comp pqAtomicOps pqPrfMkIface (t :: Γ) t} {b2 : Comp pqAtomicOps pqAuthPrimIface (t :: Γ) t}
    (hb : ∀ s, evalCompMk cap tight true (.cons s sh) b1 = evalCompCk cap tight true (.cons s sh) b2) :
    evalCompMk cap tight oneLip sh (.iter n e b1) = evalCompCk cap tight oneLip sh (.iter n e b2) := by
  dsimp only [evalCompMk, evalCompCk] at hb ⊢; dsimp only [evalCompGen]
  cases oneLip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases evalExprCk false false sh e with
    | none => rfl
    | some se =>
        dsimp only; rw [hb se]
        cases evalCompGen AuthCkSimBase2.sampleOutCk (queryOutCk cap) (qArgCkChk tight) true (.cons se sh) b2 with
        | none => rfl | some s1 => dsimp only; rw [hb _]
  · rfl

private theorem mk_ck_findM {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cap : ℕ} {tight oneLip : Bool} {sh : EnvCkShp Γ} {K : ℕ} {l : Expr pqAtomicOps Γ (.list t)}
    {p1 : Comp pqAtomicOps pqPrfMkIface (t :: Γ) .bool} {p2 : Comp pqAtomicOps pqAuthPrimIface (t :: Γ) .bool}
    (hp : ∀ s, evalCompMk cap tight oneLip (.cons s sh) p1 = evalCompCk cap tight oneLip (.cons s sh) p2) :
    evalCompMk cap tight oneLip sh (.findM K l p1) = evalCompCk cap tight oneLip sh (.findM K l p2) := by
  dsimp only [evalCompMk, evalCompCk] at hp ⊢; dsimp only [evalCompGen]
  cases evalExprCk false oneLip sh l with
  | none => rfl | some sl => dsimp only; rw [hp sl.2]

private theorem mk_ck_anyM {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cap : ℕ} {tight oneLip : Bool} {sh : EnvCkShp Γ} {K : ℕ} {l : Expr pqAtomicOps Γ (.list t)}
    {p1 : Comp pqAtomicOps pqPrfMkIface (t :: Γ) .bool} {p2 : Comp pqAtomicOps pqAuthPrimIface (t :: Γ) .bool}
    (hp : ∀ s, evalCompMk cap tight oneLip (.cons s sh) p1 = evalCompCk cap tight oneLip (.cons s sh) p2) :
    evalCompMk cap tight oneLip sh (.anyM K l p1) = evalCompCk cap tight oneLip sh (.anyM K l p2) := by
  dsimp only [evalCompMk, evalCompCk] at hp ⊢; dsimp only [evalCompGen]
  cases evalExprCk false oneLip sh l with
  | none => rfl | some sl => dsimp only; rw [hp sl.2]

private theorem mk_ck_mapM {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {cap : ℕ} {tight oneLip : Bool} {sh : EnvCkShp Γ} {K : ℕ} {l : Expr pqAtomicOps Γ (.list a)}
    {f1 : Comp pqAtomicOps pqPrfMkIface (a :: Γ) b} {f2 : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    (hf : ∀ s, evalCompMk cap tight oneLip (.cons s sh) f1 = evalCompCk cap tight oneLip (.cons s sh) f2) :
    evalCompMk cap tight oneLip sh (.mapM K l f1) = evalCompCk cap tight oneLip sh (.mapM K l f2) := by
  dsimp only [evalCompMk, evalCompCk] at hf ⊢; dsimp only [evalCompGen]
  cases evalExprCk false oneLip sh l with
  | none => rfl | some sl => dsimp only; rw [hf sl.2]

private theorem mk_ck_consumeFirstM {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cap : ℕ} {tight oneLip : Bool} {sh : EnvCkShp Γ} {K : ℕ} {l : Expr pqAtomicOps Γ (.list t)}
    {p1 : Comp pqAtomicOps pqPrfMkIface (t :: Γ) .bool} {p2 : Comp pqAtomicOps pqAuthPrimIface (t :: Γ) .bool}
    {mk : Expr pqAtomicOps (t :: Γ) t}
    (hp : ∀ s, evalCompMk cap tight oneLip (.cons s sh) p1 = evalCompCk cap tight oneLip (.cons s sh) p2) :
    evalCompMk cap tight oneLip sh (.consumeFirstM K l p1 mk) = evalCompCk cap tight oneLip sh (.consumeFirstM K l p2 mk) := by
  dsimp only [evalCompMk, evalCompCk] at hp ⊢; dsimp only [evalCompGen]
  cases evalExprCk false oneLip sh l with
  | none => rfl | some sl => dsimp only; rw [hp sl.2]

private theorem mk_ck_foldM {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {cap : ℕ} {tight oneLip : Bool} {sh : EnvCkShp Γ} {K : ℕ}
    {l : Expr pqAtomicOps Γ (.list a)} {z : Expr pqAtomicOps Γ b}
    {f1 : Comp pqAtomicOps pqPrfMkIface (a :: b :: Γ) b} {f2 : Comp pqAtomicOps pqAuthPrimIface (a :: b :: Γ) b}
    (hft : ∀ sa sb, evalCompMk cap tight true (.cons sa (.cons sb sh)) f1 = evalCompCk cap tight true (.cons sa (.cons sb sh)) f2)
    (hff : ∀ sa sb, evalCompMk cap tight false (.cons sa (.cons sb sh)) f1 = evalCompCk cap tight false (.cons sa (.cons sb sh)) f2) :
    evalCompMk cap tight oneLip sh (.foldM K l z f1) = evalCompCk cap tight oneLip sh (.foldM K l z f2) := by
  dsimp only [evalCompMk, evalCompCk] at hft hff ⊢; dsimp only [evalCompGen]
  cases oneLip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases evalExprCk false false sh l with
    | none => rfl
    | some sl => cases evalExprCk false false sh z with
      | none => rfl
      | some sz =>
          dsimp only; split_ifs
          · rw [hft sl.2 sz]
            cases evalCompGen AuthCkSimBase2.sampleOutCk (queryOutCk cap) (qArgCkChk tight) true (.cons sl.2 (.cons sz sh)) f2 with
            | none => rfl | some s1 => dsimp only; rw [hft sl.2 _]
          · rw [hff sl.2 sz]
            cases evalCompGen AuthCkSimBase2.sampleOutCk (queryOutCk cap) (qArgCkChk tight) false (.cons sl.2 (.cons sz sh)) f2 with
            | none => rfl | some s1 => dsimp only; rw [hff sl.2 _]
  · rfl

theorem evalCompMk_mapComp_liftPrim :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps pqPrimIface Γ t) (cap : ℕ) (tight oneLip : Bool)
      (sh : EnvCkShp (embedCtx Γ)),
      evalCompMk cap tight oneLip sh
          (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
            (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c)) =
        evalCompCk cap tight oneLip sh (mapComp tlAuthPrim c)
  | _, _, .ret _, _, _, _, _ => rfl
  | _, _, .sample s _, cap, tight, oneLip, sh => evalCompMk_mapSamp s cap tight oneLip sh
  | _, _, .query g _, cap, tight, oneLip, sh => evalCompMk_mapQuery_prim g _ cap tight oneLip sh
  | _, _, .bind c k, cap, tight, oneLip, sh =>
      mk_ck_bind (evalCompMk_mapComp_liftPrim c cap tight oneLip sh)
        (fun sc => evalCompMk_mapComp_liftPrim k cap tight oneLip (.cons sc sh))
  | _, _, .ite _ ct cf, cap, tight, oneLip, sh =>
      mk_ck_ite (evalCompMk_mapComp_liftPrim ct cap tight oneLip sh)
        (evalCompMk_mapComp_liftPrim cf cap tight oneLip sh)
  | _, _, .caseOpt _ cn cs, cap, tight, oneLip, sh =>
      mk_ck_caseOpt (evalCompMk_mapComp_liftPrim cn cap tight oneLip sh)
        (fun se => evalCompMk_mapComp_liftPrim cs cap tight oneLip (.cons se sh))
  | _, _, .caseSum _ cl cr, cap, tight, oneLip, sh =>
      mk_ck_caseSum (fun se => evalCompMk_mapComp_liftPrim cl cap tight oneLip (.cons se sh))
        (fun se => evalCompMk_mapComp_liftPrim cr cap tight oneLip (.cons se sh))
  | _, _, .iter _ _ b, cap, tight, _, sh =>
      mk_ck_iter (fun s => evalCompMk_mapComp_liftPrim b cap tight true (.cons s sh))
  | _, _, .findM _ _ p, cap, tight, oneLip, sh =>
      mk_ck_findM (fun s => evalCompMk_mapComp_liftPrim p cap tight oneLip (.cons s sh))
  | _, _, .anyM _ _ p, cap, tight, oneLip, sh =>
      mk_ck_anyM (fun s => evalCompMk_mapComp_liftPrim p cap tight oneLip (.cons s sh))
  | _, _, .mapM _ _ f, cap, tight, oneLip, sh =>
      mk_ck_mapM (fun s => evalCompMk_mapComp_liftPrim f cap tight oneLip (.cons s sh))
  | _, _, .consumeFirstM _ _ p _, cap, tight, oneLip, sh =>
      mk_ck_consumeFirstM (fun s => evalCompMk_mapComp_liftPrim p cap tight oneLip (.cons s sh))
  | _, _, .foldM _ _ _ f, cap, tight, _, sh =>
      mk_ck_foldM (fun a b => evalCompMk_mapComp_liftPrim f cap tight true (.cons a (.cons b sh)))
        (fun a b => evalCompMk_mapComp_liftPrim f cap tight false (.cons a (.cons b sh)))

theorem compCapsOKMk_mapComp_liftPrim {M0 H : ℕ} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    CompCapsOKMk M0 H
        (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
          (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c)) ↔
      CompCapsOK M0 H (mapComp tlAuthPrim c) := by
  induction c with
  | ret _ => exact Iff.rfl
  | sample s _ => cases s <;> exact Iff.rfl
  | query g _ => cases g <;> exact Iff.rfl
  | bind _ _ ih1 ih2 =>
      exact and_congr ih1 ih2
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact and_congr Iff.rfl (and_congr ih1 ih2)
  | iter _ _ _ ih =>
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ih))
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      exact and_congr Iff.rfl (and_congr Iff.rfl ih)
  | consumeFirstM _ _ _ _ ih =>
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ih Iff.rfl))
  | foldM _ _ _ _ ih =>
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ih))

theorem compNoDhB_mapComp_liftPrim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compNoDhB
        (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
          (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c)) =
      compNoDhB (mapComp tlAuthPrim c) := by
  induction c with
  | ret _ => rfl
  | sample s _ => cases s <;> rfl
  | query g _ => cases g <;> rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, compNoDhB]
      rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, compNoDhB]
      rw [ih]

/-! ## §2. Shared M5 Base-Arm Certs (`checkAuth ∈ {true, false}`) -/

@[expose] def chkM5BaseB {arg : Ty pqSig} (sArg : TyCk (embedTy arg))
    (c : Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5) : Bool :=
  (evalCompCk 30000 true false (.cons (m5StShp, sArg) .nil) (mapComp tlAuthPrim c)).isSome &&
  optAll (fun o => tyCkStepStB authRT o.1 m5RespShp && tyCkStepStB (embedTy authM5StateTy) o.2 m5StShp)
    (evalCompCk 932068 false false (.cons (m5StShp, sArg) .nil) (mapComp tlAuthPrim c))

abbrev m5BaseWrap {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)},
      Var Γ₁ authM5StateTy → Var Γ₂ arg →
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ] →
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ] →
      Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun mst =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
  step mst x

theorem m5Base_cert_b1 (checkAuth : Bool) (K_on : ℕ) :
    chkM5BaseB (arg := .nat) LN.lit0 (m5BaseWrap (m5InitPrin1KeyB checkAuth K_on)) = true := by
  cases checkAuth <;> as_aux_lemma => kernel_rfl

theorem m5Base_cert_b2 (checkAuth : Bool) (K_on : ℕ) :
    chkM5BaseB (arg := .nat) LN.lit0 (m5BaseWrap (m5CorruptB checkAuth K_on)) = true := by
  cases checkAuth <;> as_aux_lemma => kernel_rfl

theorem m5Base_cert_b3 (checkAuth : Bool) (K_on : ℕ) :
    chkM5BaseB (arg := .prod .nat .nat) (LN.lit0, LN.lit0) (m5BaseWrap (m5GenSpkB checkAuth K_on)) = true := by
  cases checkAuth <;> as_aux_lemma => kernel_rfl

theorem m5Base_cert_b4 (checkAuth : Bool) (K_on : ℕ) :
    chkM5BaseB (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0))
      (m5BaseWrap (m5GenOpkB checkAuth K_on)) = true := by
  cases checkAuth <;> as_aux_lemma => kernel_rfl

theorem m5Base_cert_b12 (checkAuth : Bool) :
    chkM5BaseB (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩
      (m5BaseWrap (m5RegisterB checkAuth)) = true := by
  cases checkAuth <;> as_aux_lemma => kernel_rfl

theorem m5Base_noDh_b1 (checkAuth : Bool) (K_on : ℕ) :
    compNoDhB (mapComp tlAuthPrim (m5BaseWrap (m5InitPrin1KeyB checkAuth K_on))) = true := by
  cases checkAuth <;> as_aux_lemma => kernel_rfl

theorem m5Base_noDh_b2 (checkAuth : Bool) (K_on : ℕ) :
    compNoDhB (mapComp tlAuthPrim (m5BaseWrap (m5CorruptB checkAuth K_on))) = true := by
  cases checkAuth <;> as_aux_lemma => kernel_rfl

theorem m5Base_noDh_b3 (checkAuth : Bool) (K_on : ℕ) :
    compNoDhB (mapComp tlAuthPrim (m5BaseWrap (m5GenSpkB checkAuth K_on))) = true := by
  cases checkAuth <;> as_aux_lemma => kernel_rfl

theorem m5Base_noDh_b4 (checkAuth : Bool) (K_on : ℕ) :
    compNoDhB (mapComp tlAuthPrim (m5BaseWrap (m5GenOpkB checkAuth K_on))) = true := by
  cases checkAuth <;> as_aux_lemma => kernel_rfl

theorem m5Base_noDh_b12 (checkAuth : Bool) :
    compNoDhB (mapComp tlAuthPrim (m5BaseWrap (m5RegisterB checkAuth))) = true := by
  cases checkAuth <;> as_aux_lemma => kernel_rfl

theorem m5Base_caps_b1 (checkAuth : Bool) {M0 H K_on : ℕ} (h32 : 4294967296 ≤ M0) (hKon : K_on ≤ M0) :
    CompCapsOK M0 H (mapComp tlAuthPrim (m5BaseWrap (m5InitPrin1KeyB checkAuth K_on))) := by
  have hL : compCapsList (mapComp tlAuthPrim (m5BaseWrap (m5InitPrin1KeyB checkAuth K_on))) = some ([K_on], []) := by
    cases checkAuth <;> as_aux_lemma => kernel_rfl
  exact compCapsOK_of_capsList h32 _ hL (by intro x hx; simp at hx; subst hx; exact hKon)
    (by intro _ hx; cases hx)

theorem m5Base_caps_b2 (checkAuth : Bool) {M0 H K_on : ℕ} (h32 : 4294967296 ≤ M0) (hKon : K_on ≤ M0) :
    CompCapsOK M0 H (mapComp tlAuthPrim (m5BaseWrap (m5CorruptB checkAuth K_on))) := by
  have hL : compCapsList (mapComp tlAuthPrim (m5BaseWrap (m5CorruptB checkAuth K_on))) = some ([K_on, K_on], []) := by
    cases checkAuth <;> as_aux_lemma => kernel_rfl
  exact compCapsOK_of_capsList h32 _ hL (by intro x hx; simp at hx; subst hx; exact hKon)
    (by intro _ hx; cases hx)

theorem m5Base_caps_b3 (checkAuth : Bool) {M0 H K_on : ℕ} (h32 : 4294967296 ≤ M0) (hKon : K_on ≤ M0) :
    CompCapsOK M0 H (mapComp tlAuthPrim (m5BaseWrap (m5GenSpkB checkAuth K_on))) := by
  have hL : compCapsList (mapComp tlAuthPrim (m5BaseWrap (m5GenSpkB checkAuth K_on))) = some ([K_on, K_on], []) := by
    cases checkAuth <;> as_aux_lemma => kernel_rfl
  exact compCapsOK_of_capsList h32 _ hL (by intro x hx; simp at hx; subst hx; exact hKon)
    (by intro _ hx; cases hx)

theorem m5Base_caps_b4 (checkAuth : Bool) {M0 H K_on : ℕ} (h32 : 4294967296 ≤ M0) (hKon : K_on ≤ M0) :
    CompCapsOK M0 H (mapComp tlAuthPrim (m5BaseWrap (m5GenOpkB checkAuth K_on))) := by
  have hL : compCapsList (mapComp tlAuthPrim (m5BaseWrap (m5GenOpkB checkAuth K_on))) = some ([K_on], []) := by
    cases checkAuth <;> as_aux_lemma => kernel_rfl
  exact compCapsOK_of_capsList h32 _ hL (by intro x hx; simp at hx; subst hx; exact hKon)
    (by intro _ hx; cases hx)

theorem m5Base_caps_b12 (checkAuth : Bool) {M0 H : ℕ} (h32 : 4294967296 ≤ M0) :
    CompCapsOK M0 H (mapComp tlAuthPrim (m5BaseWrap (m5RegisterB checkAuth))) := by
  have hL : compCapsList (mapComp tlAuthPrim (m5BaseWrap (m5RegisterB checkAuth))) = some ([], []) := by
    cases checkAuth <;> as_aux_lemma => kernel_rfl
  exact compCapsOK_of_capsList h32 _ hL (by intro _ hx; cases hx) (by intro _ hx; cases hx)

/-! ## §3. Shared `m5SlotSendClosedHC` + `slotSyncMetaC` Reflective Certs (Reused by `ckRecv` & `mkRecv`) -/

@[expose] def chkSlotPostCkT (K_cap : ℕ)
    (cT : Option (TyCk (embedTy m5SlotResLegTy) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    (evalCompCk 30000 true false (.cons o1.1 (.cons (t := m5SlotShadowStTy) m5SlotStShp.1 .nil))
      (slotSyncMetaC K_cap .v0 (.snd (.fst .v1)))).isSome) cT

@[expose] def chkSlotPostCkL (K_cap : ℕ)
    (cL : Option (TyCk (embedTy m5SlotResLegTy) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    optAll (fun o2 =>
      tyCkStepStB authRT o2.1 m5RespShp &&
      tyCkStepStB m5SlotShadowStTy o2.2 m5SlotStShp.1 &&
      tyCkStepStB shA o1.2 m5ShShp)
    (evalCompCk 932068 false false (.cons o1.1 (.cons (t := m5SlotShadowStTy) m5SlotStShp.1 .nil))
      (slotSyncMetaC K_cap .v0 (.snd (.fst .v1))))) cL

@[expose] def chkSlotPostMkT (K_cap : ℕ)
    (cT : Option (TyCk (embedTy m5SlotResLegTy) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    (evalCompMk 30000 true false (.cons o1.1 (.cons (t := m5SlotShadowStTy) m5SlotStShp.1 .nil))
      (slotSyncMetaC K_cap .v0 (.snd (.fst .v1)))).isSome) cT

@[expose] def chkSlotPostMkL (K_cap : ℕ)
    (cL : Option (TyCk (embedTy m5SlotResLegTy) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    optAll (fun o2 =>
      tyCkStepStB authRT o2.1 m5RespShp &&
      tyCkStepStB m5SlotShadowStTy o2.2 m5SlotStShp.1 &&
      tyCkStepStB shA o1.2 m5ShShp)
    (evalCompMk 932068 false false (.cons o1.1 (.cons (t := m5SlotShadowStTy) m5SlotStShp.1 .nil))
      (slotSyncMetaC K_cap .v0 (.snd (.fst .v1))))) cL

theorem m5SlotSend_post_tight_ok (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    (let r := evalCompCk 30000 true false (.cons ((((m5StShp, m5SlotMetaShp), ckSendQShp), m5ShShp)) .nil)
      (mapComp tlAuthPrim (m5SlotSendClosedHC S K_on K_ro opk))
     chkSlotPostCkT K_cap r && chkSlotPostMkT K_cap r) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

theorem m5SlotSend_post_loose_ok (S : Setup) (K_on K_ro K_cap : ℕ) (opk : Bool) :
    (let r := evalCompCk 932068 false false (.cons ((((m5StShp, m5SlotMetaShp), ckSendQShp), m5ShShp)) .nil)
      (mapComp tlAuthPrim (m5SlotSendClosedHC S K_on K_ro opk))
     chkSlotPostCkL K_cap r && chkSlotPostMkL K_cap r) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

theorem m5SlotSend_noDh (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compNoDhB (mapComp tlAuthPrim (m5SlotSendClosedHC S K_on K_ro opk)) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

abbrev dhCap (S : Setup) (K : ℕ) : ℕ := min K S.N_dh

private theorem caps_m5SlotSend (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compCapsList (mapComp tlAuthPrim (m5SlotSendClosedHC S K_on K_ro opk)) =
      some ([K_on, K_on, dhCap S K_on, dhCap S K_on, K_on, dhCap S K_on, K_on, dhCap S K_on,
        K_on, dhCap S K_on, dhCap S K_on, K_on, K_on, dhCap S K_on, dhCap S K_on, dhCap S K_on,
        K_ro, K_ro], []) := by
  cases opk <;> as_aux_lemma => kernel_rfl

theorem m5SlotSend_caps_ok (S : Setup) {M0 H K_on K_ro : ℕ} (opk : Bool)
    (h32 : 4294967296 ≤ M0) (hKon : K_on ≤ M0) (hKro : K_ro ≤ M0) :
    CompCapsOK M0 H (mapComp tlAuthPrim (m5SlotSendClosedHC S K_on K_ro opk)) := by
  have hDh : dhCap S K_on ≤ M0 := le_trans (Nat.min_le_left _ _) hKon
  exact compCapsOK_of_capsList h32 _ (caps_m5SlotSend S K_on K_ro opk)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (fun _ hx => False.elim (List.not_mem_nil hx))

/-! ## §4. Shared `finalizeAuthM5ClosedKC true` Reflective Certs (Reused by `ckSend` & `mkSend`) -/

theorem finalizeM5T_tight_ok (S : Setup) (K : ℕ) :
    (evalCompCk 30000 true false (.cons (m5StShp, ((), ())) .nil)
      (mapComp tlAuthPrim (finalizeAuthM5ClosedKC true S K))).isSome = true := by
  as_aux_lemma => kernel_rfl

theorem finalizeM5T_loose_ok (S : Setup) (K : ℕ) :
    (evalCompCk 932068 false false (.cons (m5StShp, ((), ())) .nil)
      (mapComp tlAuthPrim (finalizeAuthM5ClosedKC true S K))).isSome = true := by
  as_aux_lemma => kernel_rfl

theorem finalizeM5T_capsList (S : Setup) (K : ℕ) :
    compCapsList (mapComp tlAuthPrim (finalizeAuthM5ClosedKC true S K)) =
      some ([min K S.N_dh, min K S.N_dh, min K S.N_dh, min K S.N_dh,
        4 * min K S.N_dh, 4 * min K S.N_dh, 4 * min K S.N_dh, 4 * min K S.N_dh, 4 * min K S.N_dh,
        K, K, K, K, K, K, K], []) := by
  as_aux_lemma => kernel_rfl

theorem finalizeM5T_caps_ok (S : Setup) {M0 H K : ℕ} (h32 : 4294967296 ≤ M0)
    (h4K : 4 * K ≤ M0) :
    CompCapsOK M0 H (mapComp tlAuthPrim (finalizeAuthM5ClosedKC true S K)) := by
  refine compCapsOK_of_capsList h32 _ (finalizeM5T_capsList S K) (fun x hx => ?_)
    (fun _ hx => False.elim (List.not_mem_nil hx))
  have hdh : min K S.N_dh ≤ K := Nat.min_le_left K S.N_dh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## §5. Shared Structural Combinators (Reused by All 4 `*Shape` Modules) -/

theorem isSome_of_true {α : Type} {m : Option α} (h : m.isSome = true) :
    ∃ x, m = some x := by
  rcases m with _ | x
  · nomatch h
  · exact ⟨x, rfl⟩

theorem optAll_true {α : Type} {p : α → Bool} {m : Option α} (h : optAll p m = true) :
    ∃ x, m = some x ∧ p x = true := by
  rcases m with _ | x
  · nomatch h
  · exact ⟨x, rfl, h⟩

theorem stepSt_prod {a b : Ty pqAtomicSig} (x sx : TyCk a) (y sy : TyCk b) :
    tyCkStepStB (.prod a b) (x, y) (sx, sy) = (tyCkStepStB a x sx && tyCkStepStB b y sy) := rfl

theorem optBind_congr {α β : Type} {x y : Option α} {f g : α → Option β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) :
    Option.bind x f = Option.bind y g := by
  subst hxy; cases x with | none => rfl | some a => exact hfg a

theorem m5SlotStShp_hdr_step :
    (tyCkStepStB roBothAvlTy m5SlotStShp.1.1.2 m5SlotStShp.1.1.2 &&
     tyCkStepStB (embedTy m5SlotMetaTy) m5SlotMetaShp m5SlotMetaShp &&
     tyCkStepStB shA m5ShShp m5ShShp) = true := by
  as_aux_lemma => kernel_rfl

theorem m5SlotStShp_rebuild_base {sm : TyCk (embedTy authM5StateTy)}
    (hsm : tyCkStepStB (embedTy authM5StateTy) sm m5StShp = true) :
    tyCkStepStB m5SlotShadowStHTy
      (((sm, m5SlotStShp.1.1.2), m5SlotMetaShp), m5ShShp) m5SlotStShp = true := by
  have h := m5SlotStShp_hdr_step
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  change (((tyCkStepStB (embedTy authM5StateTy) sm m5StShp &&
      tyCkStepStB roBothAvlTy m5SlotStShp.1.1.2 m5SlotStShp.1.1.2) &&
    tyCkStepStB (embedTy m5SlotMetaTy) m5SlotMetaShp m5SlotMetaShp) &&
    tyCkStepStB shA m5ShShp m5ShShp) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hsm, h1⟩, h2⟩, h3⟩

theorem m5SlotStShp_mst : m5SlotStShp.1.1.1 = m5StShp := rfl
theorem m5SlotStShp_meta : m5SlotStShp.1.2 = m5SlotMetaShp := rfl
theorem m5SlotStShp_sh : m5SlotStShp.2 = m5ShShp := rfl

theorem evalCompGen_shadowArmC {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    {sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s)}
    {qOut : (g : I.Tag) → TyCk (I.cod g)}
    {qChk : (g : I.Tag) → TyCk (I.dom g) → Bool}
    {oneLip : Bool} {a σR sh r q : Ty pqAtomicSig}
    (sa : TyCk a) (st : TyCk (.prod σR sh)) (sq : TyCk q)
    (arm : Comp pqAtomicOps I [a, σR, q] (.prod r σR)) :
    evalCompGen sOut qOut qChk oneLip (.cons sa (.cons st (.cons sq .nil)))
        (shadowArmC (sh := sh) arm) =
      Option.map (fun o => (o.1, (o.2, st.2)))
        (evalCompGen sOut qOut qChk oneLip (.cons sa (.cons st.1 (.cons sq .nil))) arm) := by
  rcases st with ⟨sR, sSh⟩
  dsimp only [shadowArmC, evalCompGen, evalExprCk, EnvCkShp.get, Option.map]
  rw [evalCompGen_rename _ swapShadowRen (.cons sa (.cons sR (.cons sq .nil))) _
    (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
  cases evalCompGen sOut qOut qChk oneLip (.cons sa (.cons sR (.cons sq .nil))) arm <;> rfl

theorem evalCompGen_shadowBindC {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    {sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s)}
    {qOut : (g : I.Tag) → TyCk (I.cod g)}
    {qChk : (g : I.Tag) → TyCk (I.dom g) → Bool}
    {oneLip : Bool} {a σR sh t r q : Ty pqAtomicSig}
    (sa : TyCk a) (st : TyCk (.prod σR sh)) (sq : TyCk q)
    (pre : Comp pqAtomicOps I [a, σR, sh, q] (.prod t sh))
    (post : Comp pqAtomicOps I [t, a, σR, q] (.prod r σR)) :
    evalCompGen sOut qOut qChk oneLip (.cons sa (.cons st (.cons sq .nil)))
        (shadowBindC pre post) =
      Option.bind
        (evalCompGen sOut qOut qChk oneLip (.cons sa (.cons st.1 (.cons st.2 (.cons sq .nil)))) pre)
        (fun o1 => Option.map (fun o2 => (o2.1, (o2.2, o1.2)))
          (evalCompGen sOut qOut qChk oneLip (.cons o1.1 (.cons sa (.cons st.1 (.cons sq .nil)))) post)) := by
  rcases st with ⟨sR, sSh⟩
  dsimp only [shadowBindC, evalCompGen, evalExprCk, EnvCkShp.get, Option.map]
  rw [evalCompGen_rename _ shPreRen (.cons sa (.cons sR (.cons sSh (.cons sq .nil)))) _
    (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
  cases evalCompGen sOut qOut qChk oneLip (.cons sa (.cons sR (.cons sSh (.cons sq .nil)))) pre with
  | none => rfl
  | some o1 =>
      dsimp only [Option.bind]
      rw [evalCompGen_rename _ shPostRen (.cons o1.1 (.cons sa (.cons sR (.cons sq .nil)))) _
        (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
      cases evalCompGen sOut qOut qChk oneLip (.cons o1.1 (.cons sa (.cons sR (.cons sq .nil)))) post <;> rfl

theorem evalCompGen_shadowFstC {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    {sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s)}
    {qOut : (g : I.Tag) → TyCk (I.cod g)}
    {qChk : (g : I.Tag) → TyCk (I.dom g) → Bool}
    {oneLip : Bool} {σR sh r b : Ty pqAtomicSig}
    (st : TyCk (.prod σR sh)) (sb : TyCk b)
    (c : Comp pqAtomicOps I [σR, b] r) :
    evalCompGen sOut qOut qChk oneLip (.cons st (.cons sb .nil))
        (shadowFstC (sh := sh) c) =
      evalCompGen sOut qOut qChk oneLip (.cons st.1 (.cons sb .nil)) c := by
  rcases st with ⟨sR, sSh⟩
  dsimp only [shadowFstC, evalCompGen, evalExprCk, EnvCkShp.get, Option.map]
  exact evalCompGen_rename _ skipShadowRen (.cons sR (.cons sb .nil)) _
    (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)

theorem evalCompCk_shadowArmC {cap : ℕ} {tg oneLip : Bool}
    {a σR sh r q : Ty pqAtomicSig}
    (sa : TyCk a) (st : TyCk (.prod σR sh)) (sq : TyCk q)
    (arm : Comp pqAtomicOps pqAuthPrimIface [a, σR, q] (.prod r σR)) :
    evalCompCk cap tg oneLip (.cons sa (.cons st (.cons sq .nil))) (shadowArmC (sh := sh) arm) =
      Option.map (fun o => (o.1, (o.2, st.2)))
        (evalCompCk cap tg oneLip (.cons sa (.cons st.1 (.cons sq .nil))) arm) :=
  evalCompGen_shadowArmC sa st sq arm

theorem evalCompCk_shadowBindC {cap : ℕ} {tg oneLip : Bool}
    {a σR sh t r q : Ty pqAtomicSig}
    (sa : TyCk a) (st : TyCk (.prod σR sh)) (sq : TyCk q)
    (pre : Comp pqAtomicOps pqAuthPrimIface [a, σR, sh, q] (.prod t sh))
    (post : Comp pqAtomicOps pqAuthPrimIface [t, a, σR, q] (.prod r σR)) :
    evalCompCk cap tg oneLip (.cons sa (.cons st (.cons sq .nil))) (shadowBindC pre post) =
      Option.bind
        (evalCompCk cap tg oneLip (.cons sa (.cons st.1 (.cons st.2 (.cons sq .nil)))) pre)
        (fun o1 => Option.map (fun o2 => (o2.1, (o2.2, o1.2)))
          (evalCompCk cap tg oneLip (.cons o1.1 (.cons sa (.cons st.1 (.cons sq .nil)))) post)) :=
  evalCompGen_shadowBindC sa st sq pre post

theorem evalCompCk_bind_ret {cap : ℕ} {tg oneLip : Bool}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (sh : EnvCkShp Γ) (c : Comp pqAtomicOps pqAuthPrimIface Γ a) (e : Expr pqAtomicOps (a :: Γ) b)
    (x : Option (TyCk a)) (f : TyCk a → TyCk b)
    (hc : evalCompCk cap tg oneLip sh c = x)
    (he : ∀ sc, evalExprCk false oneLip (.cons sc sh) e = some (f sc)) :
    evalCompCk cap tg oneLip sh (.bind c (.ret e)) = Option.map f x := by
  dsimp only [evalCompCk, evalCompGen] at hc ⊢
  rw [hc]; cases x with | none => rfl | some sc => exact he sc

theorem evalCompCk_liftM5Comp1 {cap : ℕ} {tg oneLip : Bool}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqSig}
    (sh : EnvCkShp Γ) (cLeg : Comp pqxdhOps pqPrimIface [t] u)
    (e : Expr pqAtomicOps Γ (embedTy t)) (se : TyCk (embedTy t))
    (he : evalExprCk false oneLip sh e = some se) :
    evalCompCk cap tg oneLip sh
        (liftM5Comp1 tlAuthPrim cLeg e : Comp pqAtomicOps pqAuthPrimIface Γ (embedTy u)) =
      evalCompCk cap tg oneLip (.cons se .nil) (mapComp tlAuthPrim cLeg) := by
  dsimp only [liftM5Comp1, evalCompCk, evalCompGen]
  rw [he]; dsimp only
  exact evalCompGen_rename _ _ (.cons se .nil) _
    (fun v => by cases v with | zero => rfl | succ v => nomatch v)

theorem evalCompCk_liftM5Comp1_sh {cap : ℕ} {tg oneLip : Bool}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqSig}
    (sh : EnvCkShp Γ)
    (cLeg : Comp pqxdhOps pqPrimIface [t]
      (.prod u _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    (e : Expr pqAtomicOps Γ (embedTy t)) (se : TyCk (embedTy t))
    (he : evalExprCk false oneLip sh e = some se) :
    evalCompCk cap tg oneLip sh
        (liftM5Comp1 tlAuthPrim cLeg e : Comp pqAtomicOps pqAuthPrimIface Γ (.prod (embedTy u) shA)) =
      evalCompCk cap tg oneLip (.cons se .nil) (mapComp tlAuthPrim cLeg) :=
  evalCompCk_liftM5Comp1 sh cLeg e se he

theorem evalCompMk_shadowArmC {cap : ℕ} {tg oneLip : Bool}
    {a σR sh r q : Ty pqAtomicSig}
    (sa : TyCk a) (st : TyCk (.prod σR sh)) (sq : TyCk q)
    (arm : Comp pqAtomicOps pqPrfMkIface [a, σR, q] (.prod r σR)) :
    evalCompMk cap tg oneLip (.cons sa (.cons st (.cons sq .nil))) (shadowArmC (sh := sh) arm) =
      Option.map (fun o => (o.1, (o.2, st.2)))
        (evalCompMk cap tg oneLip (.cons sa (.cons st.1 (.cons sq .nil))) arm) :=
  evalCompGen_shadowArmC sa st sq arm

theorem evalCompMk_shadowBindC {cap : ℕ} {tg oneLip : Bool}
    {a σR sh t r q : Ty pqAtomicSig}
    (sa : TyCk a) (st : TyCk (.prod σR sh)) (sq : TyCk q)
    (pre : Comp pqAtomicOps pqPrfMkIface [a, σR, sh, q] (.prod t sh))
    (post : Comp pqAtomicOps pqPrfMkIface [t, a, σR, q] (.prod r σR)) :
    evalCompMk cap tg oneLip (.cons sa (.cons st (.cons sq .nil))) (shadowBindC pre post) =
      Option.bind
        (evalCompMk cap tg oneLip (.cons sa (.cons st.1 (.cons st.2 (.cons sq .nil)))) pre)
        (fun o1 => Option.map (fun o2 => (o2.1, (o2.2, o1.2)))
          (evalCompMk cap tg oneLip (.cons o1.1 (.cons sa (.cons st.1 (.cons sq .nil)))) post)) :=
  evalCompGen_shadowBindC sa st sq pre post

theorem evalCompMk_bind_ret {cap : ℕ} {tg oneLip : Bool}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (sh : EnvCkShp Γ) (c : Comp pqAtomicOps pqPrfMkIface Γ a) (e : Expr pqAtomicOps (a :: Γ) b)
    (x : Option (TyCk a)) (f : TyCk a → TyCk b)
    (hc : evalCompMk cap tg oneLip sh c = x)
    (he : ∀ sc, evalExprCk false oneLip (.cons sc sh) e = some (f sc)) :
    evalCompMk cap tg oneLip sh (.bind c (.ret e)) = Option.map f x := by
  dsimp only [evalCompMk, evalCompGen] at hc ⊢
  rw [hc]; cases x with | none => rfl | some sc => exact he sc

theorem evalCompMk_liftM5Comp1 {cap : ℕ} {tg oneLip : Bool}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqSig}
    (sh : EnvCkShp Γ) (cLeg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [t] u)
    (e : Expr pqAtomicOps Γ (embedTy t)) (se : TyCk (embedTy t))
    (he : evalExprCk false oneLip sh e = some se) :
    evalCompMk cap tg oneLip sh
        (liftM5Comp1 tlPrfMk cLeg e : Comp pqAtomicOps pqPrfMkIface Γ (embedTy u)) =
      evalCompMk cap tg oneLip (.cons se .nil) (mapComp tlPrfMk cLeg) := by
  dsimp only [liftM5Comp1, evalCompMk, evalCompGen]
  rw [he]; dsimp only
  exact evalCompGen_rename _ _ (.cons se .nil) _
    (fun v => by cases v with | zero => rfl | succ v => nomatch v)

theorem evalCompMk_liftM5Comp1_sh {cap : ℕ} {tg oneLip : Bool}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqSig}
    (sh : EnvCkShp Γ)
    (cLeg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [t]
      (.prod u _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    (e : Expr pqAtomicOps Γ (embedTy t)) (se : TyCk (embedTy t))
    (he : evalExprCk false oneLip sh e = some se) :
    evalCompMk cap tg oneLip sh
        (liftM5Comp1 tlPrfMk cLeg e : Comp pqAtomicOps pqPrfMkIface Γ (.prod (embedTy u) shA)) =
      evalCompMk cap tg oneLip (.cons se .nil) (mapComp tlPrfMk cLeg) :=
  evalCompMk_liftM5Comp1 sh cLeg e se he

theorem compNoDhB_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (h1 : isDhSecretsTy (.prod r (.prod σR sh)) = false)
    (h2 : isDhSecretsTy (.prod σR sh) = false)
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (hPre : compNoDhB pre = true) (hPost : compNoDhB post = true) :
    compNoDhB (shadowBindC pre post) = true := by
  dsimp only [shadowBindC, compNoDhB, exprNoDhB]
  rw [compNoDhB_rename pre, compNoDhB_rename post, hPre, hPost, h1, h2]
  rfl

theorem compNoDhB_liftM5Comp1 {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface pqSig T} {A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T}
    (tl : Computational.Proofs.SignalPqxdh.AtomicLift.TagLift I₁ A)
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqSig}
    (cLeg : Comp pqxdhOps I₁ [t] u) (e : Expr pqAtomicOps Γ (embedTy t))
    (he : exprNoDhB e = true) (hc : compNoDhB (mapComp tl cLeg) = true) :
    compNoDhB (liftM5Comp1 tl cLeg e) = true := by
  dsimp only [liftM5Comp1, compNoDhB]
  rw [compNoDhB_rename (mapComp tl cLeg), he, hc]; rfl

theorem compCapsOKGen_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {sCap : I.smp.Samp → Prop} {M0 H : ℕ}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (hPre : CompCapsOKGen sCap M0 H pre) (hPost : CompCapsOKGen sCap M0 H post) :
    CompCapsOKGen sCap M0 H (shadowBindC pre post) := by
  dsimp only [shadowBindC, CompCapsOKGen, ExprCapsOK]
  exact ⟨trivial, trivial, (compCapsOKGen_rename shPreRen pre).2 hPre,
    ⟨trivial, (compCapsOKGen_rename shPostRen post).2 hPost⟩, trivial, trivial, trivial⟩

theorem compCapsOKGen_liftM5Comp1 {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface pqSig T} {A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T}
    (tl : Computational.Proofs.SignalPqxdh.AtomicLift.TagLift I₁ A)
    {sCap : A.toIface.smp.Samp → Prop} {M0 H : ℕ}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqSig}
    (cLeg : Comp pqxdhOps I₁ [t] u) (e : Expr pqAtomicOps Γ (embedTy t))
    (he : ExprCapsOK M0 e) (hc : CompCapsOKGen sCap M0 H (mapComp tl cLeg)) :
    CompCapsOKGen sCap M0 H (liftM5Comp1 tl cLeg e) := by
  dsimp only [liftM5Comp1, CompCapsOKGen]
  exact ⟨he, (compCapsOKGen_rename _ (mapComp tl cLeg)).2 hc⟩

theorem isSome_of_stepCertCk {σ : Ty pqAtomicSig} {stShp : TyCk σ} {S : Setup}
    {a : Ty pqAtomicSig} {sa : TyCk a}
    {arm : Comp pqAtomicOps pqAuthPrimIface (a :: [σ, (authCodec S).Q]) (.prod authRT σ)}
    (c : M5ArmStepCertCk stShp (S := S) sa arm) :
    (evalCompGen AuthCkSimBase2.sampleOutCk (AuthCkSimBase2.queryOutCk 932068)
      (AuthCkSimBase2.qArgCkChk false) false (.cons sa (.cons stShp (.cons (ckQShp S) .nil))) arm).isSome = true := by
  obtain ⟨_, h, _, _⟩ := c
  exact congrArg Option.isSome h

theorem isSome_of_stepCertMk {σ : Ty pqAtomicSig} {stShp : TyCk σ} {S : Setup}
    {a : Ty pqAtomicSig} {sa : TyCk a}
    {arm : Comp pqAtomicOps pqPrfMkIface (a :: [σ, (authCodec S).Q]) (.prod authRT σ)}
    (c : M5ArmStepCertMk stShp (S := S) sa arm) :
    (evalCompGen AuthCkSimBase2.sampleOutCk (AuthCkSimBase2.queryOutMk 932068)
      (AuthCkSimBase2.qArgMkChk false) false (.cons sa (.cons stShp (.cons (ckQShp S) .nil))) arm).isSome = true := by
  obtain ⟨_, h, _, _⟩ := c
  exact congrArg Option.isSome h

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeShared
