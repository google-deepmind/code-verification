/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval1 -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# `Auth.mk` State/Query/Response Shapes & 1-Variable `kernel_rfl` Arm Certificates (`AuthMkSimEval4a`, `#18`)

Untrusted proof module (`std3` axioms only). Defines explicit O(1) `mkStShp` / `mkRespShp` shapes
and proves 1-variable `kernel_rfl` arm certificates for `prfMsgKeys1KeyKindProgH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a

open _root_.ReductionDsl (Comp Expr Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authRT pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (PSamp pqPrimIface pqSig pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (castLegacySamp compRename embedTy mapComp mapSamp
  mapSampCast mapSampH tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  corruptFixedKB fixedRoCacheE fixedRootRoCacheE genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB
  registerFixedKB roAvlTy roBothAvlTy roRootAvlTy syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (authMkSendPreKB
  mkPostRunC prfMsgKeys1KeyKindProgH shA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (BLen LN TyCk ValCk mkM0 tyCkBot
  tyCkCapOk tyCkLeB tyCkNormSt tyCkRel_eq tyCkStepStB valCkShift_rel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOKGen CompCapsOKMk ExprCapsOK
  evalCompMk sampCapOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (compCapsOKGen_rename
  exprCapsOK_mapExpr)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (FhstTy RSFTy ckBundleShp ckHdrShp
  ckQShp ckRecvQShp ckRespBoundOf ckSendQShp)

export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (compCapsListMk
  compCapsOKMk_of_capsList exprCapsList exprCapsOK_of_capsList)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (evalExprCk_rename exprCapsOK_mapExpr
  exprCapsOK_rename)

noncomputable section ReflectiveCerts

/-! ## §1. `Auth.mk` Rename & Legacy Lift Wrappers -/

theorem compCapsOK_rename {M0 H : ℕ}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    CompCapsOKMk M0 H (compRename ξ c) ↔ CompCapsOKMk M0 H c :=
  compCapsOKGen_rename ξ c

@[expose] def legacySampCapOK (M0 : ℕ) : PSamp → Prop
  | .index k => k ≤ M0
  | _ => True

abbrev LegacyMkCompCapsOK (M0 H : ℕ) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) : Prop :=
  CompCapsOKGen (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) (legacySampCapOK M0) M0 H c

theorem compCapsOK_mapCompMk {M0 H : ℕ} (h32 : 4294967296 ≤ M0) :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t),
      LegacyMkCompCapsOK M0 H c → CompCapsOKMk M0 H (mapComp tlPrfMk c)
  | _, _, .ret e, h => exprCapsOK_mapExpr h32 e h
  | _, _, .query g e, h => by
      have he := exprCapsOK_mapExpr h32 e h
      rcases g with pt | _
      · cases pt <;> exact he
      · exact he
  | _, _, .sample s e, h => by
      cases s <;>
        { dsimp only [mapComp, mapSampCast, mapSampH, castLegacySamp,
            Computational.Proofs.SignalPqxdh.AtomicLift.aop,
            tlPrfMk, mapSamp, CompCapsOKMk, CompCapsOKGen, sampCapOK, ExprCapsOK, Expr.v0, Expr.v1, Expr.v2]
          repeat' apply And.intro
          all_goals first | exact h.1 | exact exprCapsOK_mapExpr h32 e h.2 | trivial }
  | _, _, .bind c k, h => ⟨compCapsOK_mapCompMk h32 c h.1, compCapsOK_mapCompMk h32 k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprCapsOK_mapExpr h32 b h.1, compCapsOK_mapCompMk h32 c h.2.1, compCapsOK_mapCompMk h32 d h.2.2⟩
  | _, _, .iter _ e b, h => ⟨h.1, h.2.1, exprCapsOK_mapExpr h32 e h.2.2.1, compCapsOK_mapCompMk h32 b h.2.2.2⟩
  | _, _, .findM _ l p, h | _, _, .anyM _ l p, h | _, _, .mapM _ l p, h =>
      ⟨h.1, exprCapsOK_mapExpr h32 l h.2.1, compCapsOK_mapCompMk h32 p h.2.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨h.1, exprCapsOK_mapExpr h32 l h.2.1, compCapsOK_mapCompMk h32 p h.2.2.1, exprCapsOK_mapExpr h32 mk h.2.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨h.1, exprCapsOK_mapExpr h32 l h.2.1, exprCapsOK_mapExpr h32 z h.2.2.1, compCapsOK_mapCompMk h32 f h.2.2.2⟩

/-! ## §2. State/Query/Response Shapes & 1-Variable `kernel_rfl` Arm Certificates -/

abbrev MkStTy : Ty pqAtomicSig :=
  .prod (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy) roBothAvlTy) shA

@[expose] def mkStShp : TyCk MkStTy :=
  let c0 : BLen := .const 0
  let c32 : BLen := .const 32
  let c15k : BLen := .const 14564
  let c30k : BLen := .const 30000
  let g200k : BLen := ⟨200000, 0, 0, 0, 0, 1⟩
  let g1m : BLen := ⟨1000000, 0, 0, 0, 0, 2⟩
  let dkShp : BLen × (BLen × BLen) := (c32, (c32, c32))
  let sessShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy) :=
    (tyCkBot c0 LN.stBase _, (g200k, (g200k, (g200k, (g200k,
      ((), ((), ((), (c32, (c32, ((), ())))))))))))
  let initKemShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initKemRecordTy) :=
    (tyCkBot c0 LN.stBase _, (g200k, (c30k, c30k)))
  let recvKemShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvKemRecordTy) :=
    (LN.stBase, (LN.stBase, (c30k, (c30k, (g200k, c30k)))))
  let soShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentOPKEventTy) :=
    (c15k, (c15k, (g200k, (g200k, (c15k, (g200k, (c30k, (g200k, ()))))))))
  let snoShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentNoOPKEventTy) :=
    (c15k, (c15k, (g200k, (c15k, (g200k, (c30k, (g200k, ())))))))
  let authStShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) :=
    ((), ((), ((LN.stBase, (LN.stBase, tyCkBot c15k LN.stBase _)),
      (tyCkBot c30k LN.stBase _, (tyCkBot c15k LN.stBase _,
        ((LN.stBase, sessShp), (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _,
          (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _, ((LN.stBase, soShp),
            ((LN.stBase, snoShp), (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _,
              ((LN.stBase, (g200k, dkShp)),
                ((LN.stBase, ((g200k, g200k), (c32, c32))), tyCkBot g200k LN.stBase _))))))))))))))))
  let iasShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :=
    (tyCkBot c0 LN.stBase _, (c15k, (g200k, (g200k, (g200k, (g200k, (g200k, (g200k, (g200k,
      (.const 932068, (g1m, (g1m, (g1m, (g1m, (dkShp,
        (c15k, (c15k, (c15k, (c15k, (c15k, (c15k, c15k)))))))))))))))))))))
  let mkCacheShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authMkSaltCacheTy) :=
    (LN.stBase, ((tyCkBot c0 LN.stBase _, .const 932068), (LN.stBase, (c15k, (c15k, c15k)))))
  let fhstShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy) :=
    ((authStShp, ((LN.stBase, initKemShp), ((LN.stBase, recvKemShp), (LN.stBase, iasShp)))),
     (LN.stBase, (mkCacheShp, tyCkBot c0 LN.stBase _)))
  let prfShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy) :=
    (LN.stBase, ((), (LN.stBase, ((), fhstShp))))
  let roAvlShp : TyCk roAvlTy :=
    (LN.stBase, (LN.stBase, ((g200k, dkShp), (LN.stBase, (LN.stBase, LN.stBase)))))
  let rootAvlShp : TyCk roRootAvlTy :=
    (LN.stBase, (LN.stBase, (((g200k, g200k), (c32, c32)), (LN.stBase, (LN.stBase, LN.stBase)))))
  let shShp : TyCk shA := (LN.stBase, (iasShp, (c15k, (c15k, c15k))))
  ((prfShp, (roAvlShp, rootAvlShp)), shShp)

abbrev mkRespShp : TyCk authRT := ckRespBoundOf 30000 932068

theorem mkStShp_norm : tyCkNormSt MkStTy mkStShp = mkStShp := by kernel_rfl
theorem mkRespShp_norm : tyCkNormSt authRT mkRespShp = mkRespShp := by kernel_rfl
theorem mkStShp_capOk : tyCkCapOk MkStTy mkStShp = true := by kernel_rfl

@[expose] def AuMkReach (S : Setup) (b : QueryBudget) (n k : ℕ) (s : MkStTy.denote) : Prop :=
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
  k ≤ b.q_total ∧ ValCk 0 0 0 0 (mkM0 b) (k * (4 + 3 * H)) H (n / 9) MkStTy mkStShp s

theorem AuMkReach.mono {S : Setup} {b : QueryBudget} {n k k' : ℕ} {s : MkStTy.denote}
    (hk : k ≤ k') (hk' : k' ≤ b.q_total) (h : AuMkReach S b n k s) : AuMkReach S b n k' s := by
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
  refine ⟨hk', valCkShift_rel (RB := Eq) (RN := Eq) (fun _ _ e => e ▸ le_rfl)
    (fun l _ hy => ?_) MkStTy mkStShp mkStShp (tyCkRel_eq MkStTy mkStShp) h.2⟩
  subst hy; simp only [LN.eval]
  exact Nat.add_le_add_right
    (Nat.add_le_add_right
      (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left l.kst (Nat.mul_le_mul_right (4 + 3 * H) hk)) _) _) _) _

private theorem mk_init_loose_rfl (S : Setup) (b : QueryBudget) :
    (match evalCompMk 932068 false false (.cons () .nil)
        (prfMsgKeys1KeyKindProgH S b).init with
      | some (_, s') => tyCkLeB MkStTy s' mkStShp
      | none => false) = true := by kernel_rfl

theorem mk_init_loose_ok (S : Setup) (b : QueryBudget) :
    ∃ out, evalCompMk 932068 false false (.cons () .nil)
      (prfMsgKeys1KeyKindProgH S b).init = some out ∧
      tyCkLeB MkStTy out.2 mkStShp = true := by
  have h := mk_init_loose_rfl S b
  rcases he : evalCompMk 932068 false false (.cons () .nil)
    (prfMsgKeys1KeyKindProgH S b).init with _ | out <;> simp [he] at h
  exact ⟨out, he, h⟩

theorem mk_finish_tight_ok (S : Setup) (b : QueryBudget) :
    (evalCompMk 30000 true false (.cons mkStShp (.cons () .nil))
      (prfMsgKeys1KeyKindProgH S b).finish).isSome = true := by kernel_rfl

theorem mk_finish_loose_ok (S : Setup) (b : QueryBudget) :
    (evalCompMk 932068 false false (.cons mkStShp (.cons () .nil))
      (prfMsgKeys1KeyKindProgH S b).finish).isSome = true := by kernel_rfl

abbrev RStMkTy : Ty pqSig :=
  .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy
abbrev PrfRoTy : Ty pqAtomicSig :=
  .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy) roBothAvlTy
abbrev SendInTy : Ty pqSig :=
  .prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy
abbrev RecvInTy : Ty pqSig :=
  .prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy)
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy

@[expose] def chkBaseB {arg : Ty pqSig} (sArg : TyCk (embedTy arg))
    (c : Comp pqxdhOps pqPrimIface [.prod FhstTy arg] RSFTy) : Bool :=
  let cMk := mapComp (Γ := [.prod FhstTy arg]) tlPrfMk
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp c)
  (evalCompMk 30000 true false (.cons (mkStShp.1.1.2.2.2.2, sArg) .nil) cMk).isSome &&
  match evalCompMk 932068 false false (.cons (mkStShp.1.1.2.2.2.2, sArg) .nil) cMk with
  | some (sr, sf) =>
      tyCkStepStB authRT sr mkRespShp && tyCkStepStB (embedTy FhstTy) sf mkStShp.1.1.2.2.2.2
  | none => false

theorem cert_b1 (F : AuthKindFuels) :
    chkBaseB (arg := .nat) LN.lit0
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun u =>
       initPrin1KeyFixedKB F fhst u) = true := by kernel_rfl

theorem cert_b2 (F : AuthKindFuels) :
    chkBaseB (arg := .nat) LN.lit0
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun u =>
       corruptFixedKB F fhst u) = true := by kernel_rfl

theorem cert_b3 (F : AuthKindFuels) :
    chkBaseB (arg := .prod .nat .nat) (LN.lit0, LN.lit0)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       genSpkFixedKB F fhst x) = true := by kernel_rfl

theorem cert_b4 (F : AuthKindFuels) :
    chkBaseB (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       genOpkFixedKB F fhst x) = true := by kernel_rfl

theorem cert_b12 :
    chkBaseB (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun sk =>
       registerFixedKB fhst sk) = true := by kernel_rfl

@[expose] def mkSyncPostC (cap : ℕ) :
    Comp pqAtomicOps pqPrfMkIface [embedTy RStMkTy, PrfRoTy] (.prod authRT PrfRoTy) :=
  .bind (syncRoBothC cap
      (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
      (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
      (.snd .v1))
    (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))

@[expose] def chkSendRecvPostB (F : AuthKindFuels)
    (cT cL : Option (TyCk (embedTy RStMkTy) × TyCk shA)) : Bool :=
  match cT, cL with
  | some (rsT, _), some (rsL, ssh) =>
      (evalCompMk 30000 true false (.cons rsT (.cons (t := PrfRoTy) mkStShp.1 .nil))
        (mkSyncPostC F.K_cap)).isSome &&
      match evalCompMk 932068 false false (.cons rsL (.cons (t := PrfRoTy) mkStShp.1 .nil))
          (mkSyncPostC F.K_cap) with
      | some (sr, s1) =>
          tyCkStepStB authRT sr mkRespShp &&
          tyCkStepStB PrfRoTy s1 mkStShp.1 &&
          tyCkStepStB shA ssh mkStShp.2
      | none => false
  | _, _ => false

@[expose] def mkSendPreC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [SendInTy]
      (.prod RStMkTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)) fun _bud =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)) fun core =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (authMkSendPreKB S F.K_on F.K_ro opk core x sh)) fun preSh =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v preSh)) fun _pre =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v preSh)) fun _sh1 =>
  mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
    (.succ .zero) .zero

@[expose] def chkSendRecvPostOneT (F : AuthKindFuels)
    (cT : Option (TyCk (embedTy RStMkTy) × TyCk shA)) : Bool :=
  match cT with
  | some (rsT, _) =>
      (evalCompMk 30000 true false (.cons rsT (.cons (t := PrfRoTy) mkStShp.1 .nil))
        (mkSyncPostC F.K_cap)).isSome
  | none => false

@[expose] def chkSendRecvPostOneL (F : AuthKindFuels)
    (cL : Option (TyCk (embedTy RStMkTy) × TyCk shA)) : Bool :=
  match cL with
  | some (rsL, ssh) =>
      match evalCompMk 932068 false false (.cons rsL (.cons (t := PrfRoTy) mkStShp.1 .nil))
          (mkSyncPostC F.K_cap) with
      | some (sr, s1) =>
          tyCkStepStB authRT sr mkRespShp &&
          tyCkStepStB PrfRoTy s1 mkStShp.1 &&
          tyCkStepStB shA ssh mkStShp.2
      | none => false
  | none => false

theorem chkSendRecvPostB_of_parts (F : AuthKindFuels)
    {cT cL : Option (TyCk (embedTy RStMkTy) × TyCk shA)}
    (hT : chkSendRecvPostOneT F cT = true) (hL : chkSendRecvPostOneL F cL = true) :
    chkSendRecvPostB F cT cL = true := by
  rcases cT with _ | ⟨rsT, sshT⟩
  · simp [chkSendRecvPostOneT] at hT
  · rcases cL with _ | ⟨rsL, sshL⟩
    · simp [chkSendRecvPostOneL] at hL
    · exact Bool.and_eq_true_iff.2 ⟨hT, hL⟩

private theorem cert_send_t_T (S : Setup) (F : AuthKindFuels) :
    chkSendRecvPostOneT F
      (evalCompMk 30000 true false (.cons (t := embedTy SendInTy) ((mkStShp.1.1, ckSendQShp), mkStShp.2) .nil)
        (mapComp (Γ := [SendInTy]) tlPrfMk (mkSendPreC S F true))) = true := by kernel_rfl

private theorem cert_send_t_L (S : Setup) (F : AuthKindFuels) :
    chkSendRecvPostOneL F
      (evalCompMk 932068 false false (.cons (t := embedTy SendInTy) ((mkStShp.1.1, ckSendQShp), mkStShp.2) .nil)
        (mapComp (Γ := [SendInTy]) tlPrfMk (mkSendPreC S F true))) = true := by kernel_rfl

private theorem cert_send_f_T (S : Setup) (F : AuthKindFuels) :
    chkSendRecvPostOneT F
      (evalCompMk 30000 true false (.cons (t := embedTy SendInTy) ((mkStShp.1.1, ckSendQShp), mkStShp.2) .nil)
        (mapComp (Γ := [SendInTy]) tlPrfMk (mkSendPreC S F false))) = true := by kernel_rfl

private theorem cert_send_f_L (S : Setup) (F : AuthKindFuels) :
    chkSendRecvPostOneL F
      (evalCompMk 932068 false false (.cons (t := embedTy SendInTy) ((mkStShp.1.1, ckSendQShp), mkStShp.2) .nil)
        (mapComp (Γ := [SendInTy]) tlPrfMk (mkSendPreC S F false))) = true := by kernel_rfl

theorem cert_send (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    chkSendRecvPostB F
      (evalCompMk 30000 true false (.cons (t := embedTy SendInTy) ((mkStShp.1.1, ckSendQShp), mkStShp.2) .nil)
        (mapComp (Γ := [SendInTy]) tlPrfMk (mkSendPreC S F opk)))
      (evalCompMk 932068 false false (.cons (t := embedTy SendInTy) ((mkStShp.1.1, ckSendQShp), mkStShp.2) .nil)
        (mapComp (Γ := [SendInTy]) tlPrfMk (mkSendPreC S F opk))) = true := by
  cases opk
  · exact chkSendRecvPostB_of_parts F (cert_send_f_T S F) (cert_send_f_L S F)
  · exact chkSendRecvPostB_of_parts F (cert_send_t_T S F) (cert_send_t_L S F)

end ReflectiveCerts

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a
