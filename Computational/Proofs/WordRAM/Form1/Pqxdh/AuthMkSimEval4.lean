/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4b -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# `Auth.mk` Arm Wrapper Composition, `CompCapsOKMk`, & Query/Response Wire-Length Bounds (`AuthMkSimEval4`, `#18`)

Untrusted proof module (`std3` axioms only). Composes the 1-variable `kernel_rfl` arm certificates
of `AuthMkSimEval4a` across `dispatchAuthQ` of `prfMkKindHandleC`, proves `mk_prog_caps_ok`, and
establishes `authQ_valCk` and `mk_rdec_encode_len_le`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty Var pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfMk compRename embedTy mapComp tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authSendQAtomicTy corruptFixedKB dispatchAuthQ fixedRoCacheE
  fixedRootRoCacheE genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB registerFixedKB roBothAvlTy
  roFixedShadowArmC roRootFixedShadowArmC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPostRen
  shPreRen shadowArmC shadowBindC shadowFstC shadowInitC swapShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  liftPrfMk1 mkBaseArmC mkRebuildE prfMkKindFinishC prfMkKindHandleC prfMkKindInitC
  prfMsgKeys1KeyKindProgH shA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (EnvCkShp LN ParamAuthSide TyCk mkM0
  mkM0_bounds tyCkJoin tyCkLeB tyCkStepStB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOKGen CompCapsOKMk ExprCapsOK
  compCapsListMk compCapsOKMk_of_capsList evalCompGen evalCompMk evalExprCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (evalCompGen_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (FhstTy RSFTy ckQShp ckRecvQShp
  ckRespBoundOf ckSendQShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a (LegacyMkCompCapsOK MkStTy
  PrfRoTy RStMkTy cert_b1 cert_b12 cert_b2 cert_b3 cert_b4 cert_send chkBaseB chkSendRecvPostB
  compCapsOK_mapCompMk compCapsOK_rename legacySampCapOK mkRespShp mkSendPreC mkStShp mkSyncPostC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4b (cert_recv mkRecvPreC)

noncomputable section ArmComposition

/-! ## §1. Arm Wrapper Composition & `dispatchAuthQ` Handle Certificates -/

private def ren2_01 {S₀ : Sig} {a b c : Ty S₀} : ∀ {t : Ty S₀}, Var [a, b] t → Var [a, b, c] t
  | _, .zero => .zero
  | _, .succ .zero => .succ .zero

private def ren2_02 {S₀ : Sig} {a b c d : Ty S₀} : ∀ {t : Ty S₀}, Var [a, c] t → Var [a, b, c, d] t
  | _, .zero => .zero
  | _, .succ .zero => .succ (.succ .zero)

private theorem stepSt_prod {a b : Ty pqAtomicSig} (x1 y1 : TyCk a) (x2 y2 : TyCk b) :
    tyCkStepStB (.prod a b) (x1, x2) (y1, y2) =
      (tyCkStepStB a x1 y1 && tyCkStepStB b x2 y2) := rfl

private theorem mkStShp_step_ro :
    tyCkStepStB roBothAvlTy mkStShp.1.2 mkStShp.1.2 = true := by kernel_rfl

private theorem mkStShp_step_sh :
    tyCkStepStB shA mkStShp.2 mkStShp.2 = true := by kernel_rfl

private theorem mkStShp_step_ln :
    tyCkStepStB .nat LN.stBase mkStShp.1.1.1 = true ∧
    tyCkStepStB .nat LN.stBase mkStShp.1.1.2.2.1 = true :=
  ⟨by kernel_rfl, by kernel_rfl⟩

private theorem mkStShp_rebuild_ok {sf : TyCk (embedTy FhstTy)} {sro : TyCk roBothAvlTy}
    {ssh : TyCk shA}
    (hsf : tyCkStepStB (embedTy FhstTy) sf mkStShp.1.1.2.2.2.2 = true)
    (hsro : tyCkStepStB roBothAvlTy sro mkStShp.1.2 = true)
    (hssh : tyCkStepStB shA ssh mkStShp.2 = true) :
    tyCkStepStB MkStTy (((LN.stBase, ((), (LN.stBase, ((), sf)))), sro), ssh) mkStShp = true := by
  obtain ⟨h1, h3⟩ := mkStShp_step_ln
  have hp : tyCkStepStB (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy)
      (LN.stBase, ((), (LN.stBase, ((), sf)))) mkStShp.1.1 = true := by
    rw [stepSt_prod]; refine Bool.and_eq_true_iff.2 ⟨h1, ?_⟩
    rw [stepSt_prod]; refine Bool.and_eq_true_iff.2 ⟨rfl, ?_⟩
    rw [stepSt_prod]; refine Bool.and_eq_true_iff.2 ⟨h3, ?_⟩
    rw [stepSt_prod]; exact Bool.and_eq_true_iff.2 ⟨rfl, hsf⟩
  rw [stepSt_prod]; refine Bool.and_eq_true_iff.2 ⟨?_, hssh⟩
  rw [stepSt_prod]; exact Bool.and_eq_true_iff.2 ⟨hp, hsro⟩

private theorem mk_baseArm_ok (S : Setup) {arg : Ty pqSig} (sa : TyCk (embedTy arg))
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ FhstTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSFTy)
    (h : chkBaseB sa
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       step fhst x) = true) :
    (evalCompMk 30000 true false (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (mkBaseArmC S step))).isSome = true ∧
    ∃ o, evalCompMk 932068 false false (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (mkBaseArmC S step)) = some o ∧
      tyCkStepStB authRT o.1 mkRespShp = true ∧ tyCkStepStB MkStTy o.2 mkStShp = true := by
  have ⟨hT0, hL0⟩ := Bool.and_eq_true_iff.1 h
  set cStep : Comp pqAtomicOps pqPrfMkIface [embedTy (.prod FhstTy arg)] (embedTy RSFTy) :=
    mapComp (Γ := [.prod FhstTy arg]) tlPrfMk
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
         step fhst x))
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompMk cap tg false (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (mkBaseArmC S step)) =
      match evalCompMk cap tg false
          (.cons (t := embedTy (.prod FhstTy arg)) (mkStShp.1.1.2.2.2.2, sa) .nil) cStep with
      | some (sr, sf) =>
          some (sr, (((LN.stBase, ((), (LN.stBase, ((), sf)))), mkStShp.1.2), mkStShp.2))
      | none => none := by
    intro cap tg
    dsimp only [shadowArmC, evalCompMk, evalCompGen, evalExprCk, EnvCkShp.get, Option.map]
    rw [evalCompGen_rename _ swapShadowRen (.cons sa (.cons mkStShp.1 (.cons (ckQShp S) .nil))) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
    dsimp only [mkBaseArmC, liftPrfMk1, evalCompMk, evalCompGen, evalExprCk, EnvCkShp.get, Option.map,
      Expr.v0, Expr.v1, Expr.v2]
    erw [evalCompGen_rename cStep (dropShadow0 (Γ := [embedTy arg, PrfRoTy, (authCodec S).Q]))
      (.cons (t := embedTy (.prod FhstTy arg)) (mkStShp.1.1.2.2.2.2, sa) .nil) _
      (fun v => by cases v with | zero => rfl | succ v => nomatch v)]
    rcases he : evalCompGen AuthCkSimBase2.sampleOutMk (AuthCkSimBase2.queryOutMk cap)
      (AuthCkSimBase2.qArgMkChk tg) false
      (.cons (t := embedTy (.prod FhstTy arg)) (mkStShp.1.1.2.2.2.2, sa) .nil) cStep with _ | ⟨sr, sf⟩
    · simp only [he]
    · simp only [he]; rfl
  refine ⟨?_, ?_⟩
  · rw [eqEval 30000 true]
    rcases he : evalCompMk 30000 true false (.cons (t := embedTy (.prod FhstTy arg)) (mkStShp.1.1.2.2.2.2, sa) .nil) cStep with _ | ⟨sr, sf⟩
    · change (evalCompMk 30000 true false (.cons (t := embedTy (.prod FhstTy arg)) (mkStShp.1.1.2.2.2.2, sa) .nil) cStep).isSome = true at hT0
      rw [he] at hT0; nomatch hT0
    · rfl
  · rw [eqEval 932068 false]
    change (match evalCompMk 932068 false false (.cons (t := embedTy (.prod FhstTy arg)) (mkStShp.1.1.2.2.2.2, sa) .nil) cStep with
      | some (sr, sf) => tyCkStepStB authRT sr mkRespShp && tyCkStepStB (embedTy FhstTy) sf mkStShp.1.1.2.2.2.2
      | none => false) = true at hL0
    rcases he : evalCompMk 932068 false false (.cons (t := embedTy (.prod FhstTy arg)) (mkStShp.1.1.2.2.2.2, sa) .nil) cStep with _ | ⟨sr, sf⟩
    · rw [he] at hL0; nomatch hL0
    · rw [he] at hL0; dsimp only at hL0
      have ⟨hsr, hsf⟩ := Bool.and_eq_true_iff.1 hL0
      exact ⟨_, rfl, hsr, mkStShp_rebuild_ok hsf mkStShp_step_ro mkStShp_step_sh⟩

private theorem mk_sendRecvArm_ok (S : Setup) (F : AuthKindFuels) {a : Ty pqSig} (sa : TyCk (embedTy a))
    (cPre : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy a)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod RStMkTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    (h : chkSendRecvPostB F
      (evalCompMk 30000 true false
        (.cons (t := embedTy (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy a)
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)) ((mkStShp.1.1, sa), mkStShp.2) .nil)
        (mapComp tlPrfMk cPre))
      (evalCompMk 932068 false false
        (.cons (t := embedTy (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy a)
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)) ((mkStShp.1.1, sa), mkStShp.2) .nil)
        (mapComp tlPrfMk cPre)) = true) :
    let arm := shadowBindC (t := embedTy RStMkTy)
      (liftPrfMk1 cPre (.pair (.pair (.fst .v1) .v0) .v2))
      (.bind (syncRoBothC F.K_cap
          (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (.snd .v2))
        (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))
    (evalCompMk 30000 true false (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil))) arm).isSome = true ∧
    ∃ o, evalCompMk 932068 false false (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil))) arm = some o ∧
      tyCkStepStB authRT o.1 mkRespShp = true ∧ tyCkStepStB MkStTy o.2 mkStShp = true := by
  intro arm
  let PreInTy := embedTy (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy a)
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
  set cPreM := mapComp tlPrfMk cPre
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompMk cap tg false (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil))) arm =
      match evalCompMk cap tg false (.cons (t := PreInTy) ((mkStShp.1.1, sa), mkStShp.2) .nil) cPreM with
      | some (rs, ssh) =>
          match evalCompMk cap tg false (.cons rs (.cons (t := PrfRoTy) mkStShp.1 .nil))
              (mkSyncPostC F.K_cap) with
          | some (sr, s1) => some (sr, (s1, ssh))
          | none => none
      | none => none := by
    intro cap tg
    dsimp only [arm, shadowBindC, evalCompMk, evalCompGen, evalExprCk, EnvCkShp.get, Option.map]
    rw [evalCompGen_rename _ shPreRen
      (.cons sa (.cons mkStShp.1 (.cons mkStShp.2 (.cons (ckQShp S) .nil)))) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
    dsimp only [liftPrfMk1, evalCompMk, evalCompGen, evalExprCk, EnvCkShp.get, Option.map, Expr.v0, Expr.v1, Expr.v2]
    erw [evalCompGen_rename cPreM (dropShadow0 (Γ := [embedTy a, PrfRoTy, shA, (authCodec S).Q]))
      (.cons (t := PreInTy) ((mkStShp.1.1, sa), mkStShp.2) .nil) _
      (fun v => by cases v with | zero => rfl | succ v => nomatch v)]
    rcases he1 : evalCompGen AuthCkSimBase2.sampleOutMk (AuthCkSimBase2.queryOutMk cap)
      (AuthCkSimBase2.qArgMkChk tg) false
      (.cons (t := PreInTy) ((mkStShp.1.1, sa), mkStShp.2) .nil) cPreM with
      _ | ⟨rs, ssh⟩
    · erw [he1]
    erw [he1]
    dsimp only [evalCompMk, evalCompGen, evalExprCk, EnvCkShp.get, Option.map]
    rw [evalCompGen_rename _ shPostRen (.cons rs (.cons sa (.cons mkStShp.1 (.cons (ckQShp S) .nil)))) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
    have hpost :
        (Comp.bind (syncRoBothC (I := pqPrfMkIface) F.K_cap
            (Γ := embedTy RStMkTy :: embedTy a :: PrfRoTy :: [(authCodec S).Q])
            (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
            (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
            (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) =
        compRename ren2_02 (mkSyncPostC F.K_cap) := rfl
    erw [hpost]
    rw [evalCompGen_rename _ ren2_02 (.cons rs (.cons mkStShp.1 .nil)) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
    rcases he2 : evalCompGen AuthCkSimBase2.sampleOutMk (AuthCkSimBase2.queryOutMk cap)
      (AuthCkSimBase2.qArgMkChk tg) false (.cons rs (.cons mkStShp.1 .nil)) (mkSyncPostC F.K_cap) with
      _ | ⟨sr, s1⟩
    · erw [he2]
    · erw [he2]; rfl
  dsimp only [chkSendRecvPostB] at h
  rcases hT : evalCompMk 30000 true false (.cons (t := PreInTy) ((mkStShp.1.1, sa), mkStShp.2) .nil) cPreM with
    _ | ⟨rsT, sshT⟩
  · rw [hT] at h; nomatch h
  rcases hL : evalCompMk 932068 false false (.cons (t := PreInTy) ((mkStShp.1.1, sa), mkStShp.2) .nil) cPreM with
    _ | ⟨rsL, sshL⟩
  · rw [hT, hL] at h; nomatch h
  rw [hT, hL] at h; dsimp only at h
  have ⟨hTs, hLs⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨?_, ?_⟩
  · rw [eqEval 30000 true, hT]; dsimp only
    rcases hsT : evalCompMk 30000 true false (.cons rsT (.cons mkStShp.1 .nil)) (mkSyncPostC F.K_cap) with
      _ | ⟨_, _⟩
    · change (evalCompMk 30000 true false (.cons rsT (.cons mkStShp.1 .nil)) (mkSyncPostC F.K_cap)).isSome = true at hTs
      rw [hsT] at hTs; nomatch hTs
    · rfl
  · rw [eqEval 932068 false, hL]; dsimp only
    change (match evalCompMk 932068 false false (.cons rsL (.cons mkStShp.1 .nil)) (mkSyncPostC F.K_cap) with
      | some (sr, s1) => _ | none => false) = true at hLs
    rcases hsL : evalCompMk 932068 false false (.cons rsL (.cons mkStShp.1 .nil)) (mkSyncPostC F.K_cap) with
      _ | ⟨sr, s1⟩
    · rw [hsL] at hLs; nomatch hLs
    · rw [hsL] at hLs
      have ⟨h12, hssh⟩ := Bool.and_eq_true_iff.1 hLs
      have ⟨hsr, hs1⟩ := Bool.and_eq_true_iff.1 h12
      refine ⟨_, rfl, hsr, ?_⟩
      rw [stepSt_prod]
      exact Bool.and_eq_true_iff.2 ⟨hs1, hssh⟩

private theorem mk_arm9_rfl (S : Setup) (F : AuthKindFuels) :
    (evalCompMk 30000 true false
      (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roFixedShadowArmC aiPrfMk F.K_cap
          (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0))))))).isSome = true ∧
    (match evalCompMk 932068 false false
        (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons mkStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (.bind (roFixedShadowArmC aiPrfMk F.K_cap
            (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))) with
      | some (sr, ss) =>
          tyCkLeB authRT sr (ckRespBoundOf 32 32) &&
          tyCkStepStB authRT sr mkRespShp &&
          tyCkStepStB MkStTy ss mkStShp
      | none => false) = true :=
  ⟨by kernel_rfl, by kernel_rfl⟩

private theorem mk_arm10_rfl (S : Setup) (F : AuthKindFuels) :
    (evalCompMk 30000 true false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
        (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roRootFixedShadowArmC aiPrfMk F.K_cap
          (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0))))))).isSome = true ∧
    (match evalCompMk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
          (.cons mkStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (.bind (roRootFixedShadowArmC aiPrfMk F.K_cap
            (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))) with
      | some (sr, ss) =>
          tyCkLeB authRT sr (ckRespBoundOf 32 32) &&
          tyCkStepStB authRT sr mkRespShp &&
          tyCkStepStB MkStTy ss mkStShp
      | none => false) = true :=
  ⟨by kernel_rfl, by kernel_rfl⟩

theorem mk_ro_arms_eval_ok (S : Setup) (F : AuthKindFuels) :
    (∃ o, evalCompMk 932068 false false
      (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roFixedShadowArmC aiPrfMk F.K_cap
          (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))) = some o ∧
      tyCkLeB authRT o.1 (ckRespBoundOf 32 32) = true) ∧
    (∃ o, evalCompMk 932068 false false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
        (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roRootFixedShadowArmC aiPrfMk F.K_cap
          (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))) = some o ∧
      tyCkLeB authRT o.1 (ckRespBoundOf 32 32) = true) := by
  have h9 := (mk_arm9_rfl S F).2
  have h10 := (mk_arm10_rfl S F).2
  refine ⟨?_, ?_⟩
  · rcases he9 : evalCompMk 932068 false false
      (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roFixedShadowArmC aiPrfMk F.K_cap
          (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))) with _ | ⟨sr, ss⟩
    · rw [he9] at h9; nomatch h9
    · rw [he9] at h9
      exact ⟨(sr, ss), rfl, (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h9).1).1⟩
  · rcases he10 : evalCompMk 932068 false false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
        (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roRootFixedShadowArmC aiPrfMk F.K_cap
          (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))) with _ | ⟨sr, ss⟩
    · rw [he10] at h10; nomatch h10
    · rw [he10] at h10
      exact ⟨(sr, ss), rfl, (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h10).1).1⟩

private theorem mk_arm11_rfl (S : Setup) :
    (match evalCompMk 932068 false false
        (.cons (t := .unit) () (.cons mkStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (.ret (.pair aNoneAtomicE .v1))) with
      | some (sr, ss) => tyCkStepStB authRT sr mkRespShp && tyCkStepStB MkStTy ss mkStShp
      | none => false) = true := by kernel_rfl

@[expose] def mkOnlineArmC (S : Setup) (F : AuthKindFuels) {a : Ty pqSig}
    (cPre : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy a)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod RStMkTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)) :
    Comp pqAtomicOps pqPrfMkIface [embedTy a, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  shadowBindC (t := embedTy RStMkTy)
    (liftPrfMk1 cPre (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

@[expose] def mkArm0 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.nat, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  shadowArmC (mkBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u))
@[expose] def mkArm1 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.nat, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  shadowArmC (mkBaseArmC S (fun fhst u => corruptFixedKB F fhst u))
@[expose] def mkArm2 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.prod .nat .nat, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  shadowArmC (mkBaseArmC S (fun fhst x => genSpkFixedKB F fhst x))
@[expose] def mkArm3 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.prod .nat (.prod .nat .nat), MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  shadowArmC (mkBaseArmC S (fun fhst x => genOpkFixedKB F fhst x))
@[expose] def mkArm4 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  mkOnlineArmC S F (mkSendPreC S F true)
@[expose] def mkArm5 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  mkOnlineArmC S F (mkSendPreC S F false)
@[expose] def mkArm6 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  mkOnlineArmC S F (mkRecvPreC S F true)
@[expose] def mkArm7 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  mkOnlineArmC S F (mkRecvPreC S F false)
@[expose] def mkArm8 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [PB 192, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  shadowArmC (.bind (roFixedShadowArmC aiPrfMk F.K_cap
      (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))
@[expose] def mkArm9 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.prod (PB 32) (PB 32), MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  shadowArmC (.bind (roRootFixedShadowArmC aiPrfMk F.K_cap
      (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))
@[expose] def mkArm10 (S : Setup) :
    Comp pqAtomicOps pqPrfMkIface [.unit, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  shadowArmC (.ret (.pair aNoneAtomicE .v1))
@[expose] def mkArm11 (S : Setup) :
    Comp pqAtomicOps pqPrfMkIface [PB 32, MkStTy, (authCodec S).Q] (.prod authRT MkStTy) :=
  shadowArmC (mkBaseArmC S (fun fhst sk => registerFixedKB fhst sk))

theorem prfMkKindHandleC_eq (S : Setup) (F : AuthKindFuels) :
    prfMkKindHandleC S F = dispatchAuthQ (.var (.succ .zero))
      (mkArm0 S F) (mkArm1 S F) (mkArm2 S F) (mkArm3 S F)
      (mkArm4 S F) (mkArm5 S F) (mkArm6 S F) (mkArm7 S F)
      (mkArm8 S F) (mkArm9 S F) (mkArm10 S) (mkArm11 S) := rfl

@[expose] def dispatchAuthQWire {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ) (t : AuthQuery S)
    (a0 a1 : Comp pqAtomicOps I (.nat :: Γ) out) (a2 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a4 a5 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a6 a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps I (PB 192 :: Γ) out) (a9 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a10 : Comp pqAtomicOps I (.unit :: Γ) out) (a11 : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    OracleComp (unifSpec + wireSpec I) out.denote :=
  match (authCodec S).qenc t with
  | .inl u => wireEval a0 (.cons u ρ) | .inr (.inl u) => wireEval a1 (.cons u ρ)
  | .inr (.inr (.inl x)) => wireEval a2 (.cons x ρ) | .inr (.inr (.inr (.inl x))) => wireEval a3 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inl x)))) => wireEval a4 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => wireEval a5 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => wireEval a6 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => wireEval a7 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec)))))))) => wireEval a8 (.cons sec ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => wireEval a9 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl u)))))))))) => wireEval a10 (.cons u ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk)))))))))) => wireEval a11 (.cons sk ρ)

private theorem wireEval_caseSum_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {out a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)} {ρ : Env Γ} :
    ∀ {v : (Ty.sum a b).denote}, e.eval ρ = v →
    ∀ (l : Comp pqAtomicOps I (a :: Γ) out) (r : Comp pqAtomicOps I (b :: Γ) out),
      wireEval (.caseSum e l r) ρ =
        Sum.casesOn v (fun x => wireEval l (.cons x ρ)) (fun y => wireEval r (.cons y ρ))
  | .inl _, he, _, _ => by dsimp only [wireEval]; rw [he]
  | .inr _, he, _, _ => by dsimp only [wireEval]; rw [he]

theorem wireEval_dispatchAuthQ_qenc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ (authCodec S).Q) (ρ : Env Γ) (t : AuthQuery S)
    (hQ : qE.eval ρ = (authCodec S).qenc t)
    (a0 a1 : Comp pqAtomicOps I (.nat :: Γ) out) (a2 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a4 a5 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a6 a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps I (PB 192 :: Γ) out) (a9 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a10 : Comp pqAtomicOps I (.unit :: Γ) out) (a11 : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    wireEval (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ =
      dispatchAuthQWire ρ t a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  unfold dispatchAuthQ
  refine (wireEval_caseSum_eq hQ _ _).trans ?_
  cases t
  · rfl
  all_goals dsimp only [dispatchAuthQWire, authCodec, SignalPqxdh.Costed.authQenc, wireEval, Expr.eval, Env.get, Expr.v0]
            exact wireEval_rename _ _ _ _ (fun v => by cases v <;> rfl)

private theorem evalCompMk_caseSum_eq (cap : ℕ) (tg ol : Bool) {Γ : List (Ty pqAtomicSig)}
    {a b t : Ty pqAtomicSig} (sh : EnvCkShp Γ) (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps pqPrfMkIface (a :: Γ) t) (r : Comp pqAtomicOps pqPrfMkIface (b :: Γ) t) :
    evalCompMk cap tg ol sh (.caseSum e l r) =
    match evalExprCk false ol sh e with
    | some se =>
        match evalCompMk cap tg ol (.cons se.1 sh) l, evalCompMk cap tg ol (.cons se.2 sh) r with
        | some sl, some sr => some (tyCkJoin t sl sr) | _, _ => none
    | none => none := rfl

private theorem evalCompMk_dispatchAuthQ_isSome (cap : ℕ) (tg : Bool) (S : Setup)
    (a0 a1 : Comp pqAtomicOps pqPrfMkIface (.nat :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a2 : Comp pqAtomicOps pqPrfMkIface (.prod .nat .nat :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a3 : Comp pqAtomicOps pqPrfMkIface (.prod .nat (.prod .nat .nat) :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a4 a5 : Comp pqAtomicOps pqPrfMkIface (authSendQAtomicTy :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a6 a7 : Comp pqAtomicOps pqPrfMkIface (authRecvQAtomicTy :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a8 : Comp pqAtomicOps pqPrfMkIface (PB 192 :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a9 : Comp pqAtomicOps pqPrfMkIface (.prod (PB 32) (PB 32) :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a10 : Comp pqAtomicOps pqPrfMkIface (.unit :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a11 : Comp pqAtomicOps pqPrfMkIface (PB 32 :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (h0 : (evalCompMk cap tg false (.cons LN.lit0 (.cons mkStShp (.cons (ckQShp S) .nil))) a0).isSome = true)
    (h1 : (evalCompMk cap tg false (.cons LN.lit0 (.cons mkStShp (.cons (ckQShp S) .nil))) a1).isSome = true)
    (h2 : (evalCompMk cap tg false (.cons (LN.lit0, LN.lit0) (.cons mkStShp (.cons (ckQShp S) .nil))) a2).isSome = true)
    (h3 : (evalCompMk cap tg false (.cons (LN.lit0, (LN.lit0, LN.lit0)) (.cons mkStShp (.cons (ckQShp S) .nil))) a3).isSome = true)
    (h4 : (evalCompMk cap tg false (.cons ckSendQShp (.cons mkStShp (.cons (ckQShp S) .nil))) a4).isSome = true)
    (h5 : (evalCompMk cap tg false (.cons ckSendQShp (.cons mkStShp (.cons (ckQShp S) .nil))) a5).isSome = true)
    (h6 : (evalCompMk cap tg false (.cons ckRecvQShp (.cons mkStShp (.cons (ckQShp S) .nil))) a6).isSome = true)
    (h7 : (evalCompMk cap tg false (.cons ckRecvQShp (.cons mkStShp (.cons (ckQShp S) .nil))) a7).isSome = true)
    (h8 : (evalCompMk cap tg false (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons mkStShp (.cons (ckQShp S) .nil))) a8).isSome = true)
    (h9 : (evalCompMk cap tg false (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) (.cons mkStShp (.cons (ckQShp S) .nil))) a9).isSome = true)
    (h10 : (evalCompMk cap tg false (.cons (t := .unit) () (.cons mkStShp (.cons (ckQShp S) .nil))) a10).isSome = true)
    (h11 : (evalCompMk cap tg false (.cons (t := PB 32) ⟨0, 1, 0, 0, 0, 0⟩ (.cons mkStShp (.cons (ckQShp S) .nil))) a11).isSome = true) :
    (evalCompMk cap tg false (.cons mkStShp (.cons (ckQShp S) .nil))
      (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)).isSome = true := by
  have br : ∀ {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} {sh : EnvCkShp Γ}
      {e : Expr pqAtomicOps Γ (.sum a b)} {sa : TyCk a} {sb : TyCk b}
      {l : Comp pqAtomicOps pqPrfMkIface (a :: Γ) (.prod authRT MkStTy)}
      {r : Comp pqAtomicOps pqPrfMkIface (b :: Γ) (.prod authRT MkStTy)},
      evalExprCk false false sh e = some (sa, sb) →
      (evalCompMk cap tg false (.cons sa sh) l).isSome = true →
      (evalCompMk cap tg false (.cons sb sh) r).isSome = true →
      (evalCompMk cap tg false sh (.caseSum e l r)).isSome = true := by
    intro _ _ _ sh e sa sb l r he hl hr
    rw [evalCompMk_caseSum_eq, he]; dsimp only
    cases r1 : evalCompMk cap tg false (.cons sa sh) l with
    | none => rw [r1] at hl; nomatch hl
    | some _ =>
        cases r2 : evalCompMk cap tg false (.cons sb sh) r with
        | none => rw [r2] at hr; nomatch hr
        | some _ => rfl
  have liftI : ∀ {Δ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig} {sh : EnvCkShp Δ}
      (sa : TyCk a)
      (arm : Comp pqAtomicOps pqPrfMkIface [a, MkStTy, (authCodec S).Q] (.prod authRT MkStTy))
      (ξ : ∀ {t}, Var [a, MkStTy, (authCodec S).Q] t → Var (a :: Δ) t),
      (∀ {t} (v : Var [a, MkStTy, (authCodec S).Q] t),
        (EnvCkShp.cons sa sh).get (ξ v) =
          (EnvCkShp.cons sa (.cons mkStShp (.cons (ckQShp S) .nil))).get v) →
      (evalCompMk cap tg false (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil))) arm).isSome = true →
      (evalCompMk cap tg false (.cons sa sh) (compRename ξ arm)).isSome = true := by
    intro _ _ sh sa arm ξ hξ hT
    dsimp only [evalCompMk] at hT ⊢
    rw [evalCompGen_rename arm ξ _ _ hξ]
    exact hT
  unfold dispatchAuthQ; dsimp only
  refine br rfl h0 ?_
  refine br rfl (liftI LN.lit0 a1 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h1) ?_
  refine br rfl (liftI (LN.lit0, LN.lit0) a2 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h2) ?_
  refine br rfl (liftI (LN.lit0, (LN.lit0, LN.lit0)) a3 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h3) ?_
  refine br rfl (liftI ckSendQShp a4 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h4) ?_
  refine br rfl (liftI ckSendQShp a5 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h5) ?_
  refine br rfl (liftI ckRecvQShp a6 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h6) ?_
  refine br rfl (liftI ckRecvQShp a7 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h7) ?_
  refine br rfl (liftI (a := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ a8 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h8) ?_
  refine br rfl (liftI (a := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) a9 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h9) ?_
  refine br rfl (liftI (a := .unit) () a10 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h10) ?_
  exact liftI (a := PB 32) ⟨0, 1, 0, 0, 0, 0⟩ a11 _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) h11

@[expose] def MkArmLooseOK (S : Setup) {a : Ty pqAtomicSig} (sa : TyCk a)
    (arm : Comp pqAtomicOps pqPrfMkIface [a, MkStTy, (authCodec S).Q] (.prod authRT MkStTy)) : Prop :=
  ∃ o, evalCompMk 932068 false false (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil))) arm = some o ∧
    tyCkStepStB authRT o.1 mkRespShp = true ∧ tyCkStepStB MkStTy o.2 mkStShp = true

section LooseAndTightHandle
private theorem mkArmLooseOK_iff (S : Setup) {a : Ty pqAtomicSig} (sa : TyCk a)
    (arm : Comp pqAtomicOps pqPrfMkIface [a, MkStTy, (authCodec S).Q] (.prod authRT MkStTy)) :
    MkArmLooseOK S sa arm ↔
      ∃ o, evalCompMk 932068 false false (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil))) arm = some o ∧
        tyCkStepStB authRT o.1 mkRespShp = true ∧ tyCkStepStB MkStTy o.2 mkStShp = true := Iff.rfl
private theorem mkArm0_eq (S : Setup) (F : AuthKindFuels) :
    mkArm0 S F = shadowArmC (mkBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u)) := rfl
private theorem mkArm1_eq (S : Setup) (F : AuthKindFuels) :
    mkArm1 S F = shadowArmC (mkBaseArmC S (fun fhst u => corruptFixedKB F fhst u)) := rfl
private theorem mkArm2_eq (S : Setup) (F : AuthKindFuels) :
    mkArm2 S F = shadowArmC (mkBaseArmC S (fun fhst x => genSpkFixedKB F fhst x)) := rfl
private theorem mkArm3_eq (S : Setup) (F : AuthKindFuels) :
    mkArm3 S F = shadowArmC (mkBaseArmC S (fun fhst x => genOpkFixedKB F fhst x)) := rfl
private theorem mkArm4_eq (S : Setup) (F : AuthKindFuels) :
    mkArm4 S F = mkOnlineArmC S F (mkSendPreC S F true) := rfl
private theorem mkArm5_eq (S : Setup) (F : AuthKindFuels) :
    mkArm5 S F = mkOnlineArmC S F (mkSendPreC S F false) := rfl
private theorem mkArm6_eq (S : Setup) (F : AuthKindFuels) :
    mkArm6 S F = mkOnlineArmC S F (mkRecvPreC S F true) := rfl
private theorem mkArm7_eq (S : Setup) (F : AuthKindFuels) :
    mkArm7 S F = mkOnlineArmC S F (mkRecvPreC S F false) := rfl
private theorem mkArm8_eq (S : Setup) (F : AuthKindFuels) :
    mkArm8 S F = shadowArmC (.bind (roFixedShadowArmC aiPrfMk F.K_cap
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0))))) := rfl
private theorem mkArm9_eq (S : Setup) (F : AuthKindFuels) :
    mkArm9 S F = shadowArmC (.bind (roRootFixedShadowArmC aiPrfMk F.K_cap
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0))))) := rfl
private theorem mkArm10_eq (S : Setup) :
    mkArm10 S = shadowArmC (.ret (.pair aNoneAtomicE .v1)) := rfl
private theorem mkArm11_eq (S : Setup) :
    mkArm11 S = shadowArmC (mkBaseArmC S (fun fhst sk => registerFixedKB fhst sk)) := rfl

attribute [local irreducible] MkArmLooseOK mkArm0 mkArm1 mkArm2 mkArm3 mkArm4 mkArm5
  mkArm6 mkArm7 mkArm8 mkArm9 mkArm10 mkArm11

private theorem mkArm8_loose_ok (S : Setup) (F : AuthKindFuels) :
    MkArmLooseOK S (a := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (mkArm8 S F) := by
  rw [mkArmLooseOK_iff, mkArm8_eq]
  have h9 := (mk_arm9_rfl S F).2
  rcases he9 : evalCompMk 932068 false false
      (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roFixedShadowArmC aiPrfMk F.K_cap
          (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))) with _ | ⟨sr, ss⟩
  · rw [he9] at h9; nomatch h9
  · rw [he9] at h9
    have ⟨h12, hr2⟩ := Bool.and_eq_true_iff.1 h9
    have ⟨_, hr1⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨(sr, ss), he9, hr1, hr2⟩

private theorem mkArm9_loose_ok (S : Setup) (F : AuthKindFuels) :
    MkArmLooseOK S (a := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) (mkArm9 S F) := by
  rw [mkArmLooseOK_iff, mkArm9_eq]
  have h10 := (mk_arm10_rfl S F).2
  rcases he10 : evalCompMk 932068 false false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
        (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roRootFixedShadowArmC aiPrfMk F.K_cap
          (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))) with _ | ⟨sr, ss⟩
  · rw [he10] at h10; nomatch h10
  · rw [he10] at h10
    have ⟨h12, hr2⟩ := Bool.and_eq_true_iff.1 h10
    have ⟨_, hr1⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨(sr, ss), he10, hr1, hr2⟩

private theorem mkArm10_loose_ok (S : Setup) :
    MkArmLooseOK S (a := .unit) () (mkArm10 S) := by
  rw [mkArmLooseOK_iff, mkArm10_eq]
  have h11 := mk_arm11_rfl S
  rcases he11 : evalCompMk 932068 false false
      (.cons (t := .unit) () (.cons mkStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.ret (.pair aNoneAtomicE .v1))) with _ | ⟨sr, ss⟩
  · rw [he11] at h11; nomatch h11
  · rw [he11] at h11
    have ⟨hr1, hr2⟩ := Bool.and_eq_true_iff.1 h11
    exact ⟨(sr, ss), rfl, hr1, hr2⟩

private theorem mk_arms_0_5_loose_ok (S : Setup) (F : AuthKindFuels) :
    MkArmLooseOK S LN.lit0 (mkArm0 S F) ∧ MkArmLooseOK S LN.lit0 (mkArm1 S F) ∧
    MkArmLooseOK S (LN.lit0, LN.lit0) (mkArm2 S F) ∧
    MkArmLooseOK S (LN.lit0, (LN.lit0, LN.lit0)) (mkArm3 S F) ∧
    MkArmLooseOK S ckSendQShp (mkArm4 S F) ∧ MkArmLooseOK S ckSendQShp (mkArm5 S F) :=
  ⟨(mkArmLooseOK_iff S _ _).2 (by rw [mkArm0_eq]; exact (mk_baseArm_ok S (arg := .nat) LN.lit0 (fun fhst u => initPrin1KeyFixedKB F fhst u) (cert_b1 F)).2),
   (mkArmLooseOK_iff S _ _).2 (by rw [mkArm1_eq]; exact (mk_baseArm_ok S (arg := .nat) LN.lit0 (fun fhst u => corruptFixedKB F fhst u) (cert_b2 F)).2),
   (mkArmLooseOK_iff S _ _).2 (by rw [mkArm2_eq]; exact (mk_baseArm_ok S (arg := .prod .nat .nat) (LN.lit0, LN.lit0) (fun fhst x => genSpkFixedKB F fhst x) (cert_b3 F)).2),
   (mkArmLooseOK_iff S _ _).2 (by rw [mkArm3_eq]; exact (mk_baseArm_ok S (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) (fun fhst x => genOpkFixedKB F fhst x) (cert_b4 F)).2),
   (mkArmLooseOK_iff S _ _).2 (by rw [mkArm4_eq]; exact (mk_sendRecvArm_ok S F ckSendQShp (mkSendPreC S F true) (cert_send S F true)).2),
   (mkArmLooseOK_iff S _ _).2 (by rw [mkArm5_eq]; exact (mk_sendRecvArm_ok S F ckSendQShp (mkSendPreC S F false) (cert_send S F false)).2)⟩

private theorem mk_arms_6_11_loose_ok (S : Setup) (F : AuthKindFuels) :
    MkArmLooseOK S ckRecvQShp (mkArm6 S F) ∧ MkArmLooseOK S ckRecvQShp (mkArm7 S F) ∧
    MkArmLooseOK S (a := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (mkArm8 S F) ∧
    MkArmLooseOK S (a := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) (mkArm9 S F) ∧
    MkArmLooseOK S (a := .unit) () (mkArm10 S) ∧
    MkArmLooseOK S (a := PB 32) ⟨0, 1, 0, 0, 0, 0⟩ (mkArm11 S) :=
  ⟨(mkArmLooseOK_iff S _ _).2 (by rw [mkArm6_eq]; exact (mk_sendRecvArm_ok S F ckRecvQShp (mkRecvPreC S F true) (cert_recv S F true)).2),
   (mkArmLooseOK_iff S _ _).2 (by rw [mkArm7_eq]; exact (mk_sendRecvArm_ok S F ckRecvQShp (mkRecvPreC S F false) (cert_recv S F false)).2),
   mkArm8_loose_ok S F, mkArm9_loose_ok S F, mkArm10_loose_ok S,
   (mkArmLooseOK_iff S _ _).2 (by rw [mkArm11_eq]; exact (mk_baseArm_ok S (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩ (fun fhst sk => registerFixedKB fhst sk) cert_b12).2)⟩

theorem mk_per_arm_loose_ok (S : Setup) (F : AuthKindFuels) :
    MkArmLooseOK S LN.lit0 (mkArm0 S F) ∧ MkArmLooseOK S LN.lit0 (mkArm1 S F) ∧
    MkArmLooseOK S (LN.lit0, LN.lit0) (mkArm2 S F) ∧
    MkArmLooseOK S (LN.lit0, (LN.lit0, LN.lit0)) (mkArm3 S F) ∧
    MkArmLooseOK S ckSendQShp (mkArm4 S F) ∧ MkArmLooseOK S ckSendQShp (mkArm5 S F) ∧
    MkArmLooseOK S ckRecvQShp (mkArm6 S F) ∧ MkArmLooseOK S ckRecvQShp (mkArm7 S F) ∧
    MkArmLooseOK S (a := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (mkArm8 S F) ∧
    MkArmLooseOK S (a := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) (mkArm9 S F) ∧
    MkArmLooseOK S (a := .unit) () (mkArm10 S) ∧
    MkArmLooseOK S (a := PB 32) ⟨0, 1, 0, 0, 0, 0⟩ (mkArm11 S) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mk_arms_0_5_loose_ok S F
  exact ⟨h0, h1, h2, h3, h4, h5, mk_arms_6_11_loose_ok S F⟩

theorem mk_handle_arms_loose_isSome (S : Setup) (F : AuthKindFuels) :
    (evalCompMk 932068 false false (.cons mkStShp (.cons (ckQShp S) .nil))
      (prfMkKindHandleC S F)).isSome = true := by
  have isS : ∀ {S : Setup} {a : Ty pqAtomicSig} {sa : TyCk a}
      {arm : Comp pqAtomicOps pqPrfMkIface [a, MkStTy, (authCodec S).Q] (.prod authRT MkStTy)},
      MkArmLooseOK S sa arm →
      (evalCompMk 932068 false false (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil))) arm).isSome = true := by
    intro _ _ _ _ h; rcases (mkArmLooseOK_iff _ _ _).1 h with ⟨o, ho, _⟩; rw [ho]; rfl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := mk_per_arm_loose_ok S F
  rw [prfMkKindHandleC_eq]
  exact evalCompMk_dispatchAuthQ_isSome 932068 false S _ _ _ _ _ _ _ _ _ _ _ _
    (isS h0) (isS h1) (isS h2) (isS h3) (isS h4) (isS h5)
    (isS h6) (isS h7) (isS h8) (isS h9) (isS h10) (isS h11)

end LooseAndTightHandle

private theorem mk_arm11_tight_rfl (S : Setup) :
    (evalCompMk 30000 true false (.cons (t := .unit) () (.cons mkStShp (.cons (ckQShp S) .nil)))
      (mkArm10 S)).isSome = true := by kernel_rfl

theorem mk_handle_arms_tight_ok (S : Setup) (F : AuthKindFuels) :
    (evalCompMk 30000 true false (.cons mkStShp (.cons (ckQShp S) .nil))
      (prfMkKindHandleC S F)).isSome = true := by
  rw [prfMkKindHandleC_eq]
  exact evalCompMk_dispatchAuthQ_isSome 30000 true S
    (mkArm0 S F) (mkArm1 S F) (mkArm2 S F) (mkArm3 S F)
    (mkArm4 S F) (mkArm5 S F) (mkArm6 S F) (mkArm7 S F)
    (mkArm8 S F) (mkArm9 S F) (mkArm10 S) (mkArm11 S)
    (mk_baseArm_ok S (arg := .nat) LN.lit0 (fun fhst u => initPrin1KeyFixedKB F fhst u) (cert_b1 F)).1
    (mk_baseArm_ok S (arg := .nat) LN.lit0 (fun fhst u => corruptFixedKB F fhst u) (cert_b2 F)).1
    (mk_baseArm_ok S (arg := .prod .nat .nat) (LN.lit0, LN.lit0) (fun fhst x => genSpkFixedKB F fhst x) (cert_b3 F)).1
    (mk_baseArm_ok S (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) (fun fhst x => genOpkFixedKB F fhst x) (cert_b4 F)).1
    (mk_sendRecvArm_ok S F ckSendQShp (mkSendPreC S F true) (cert_send S F true)).1
    (mk_sendRecvArm_ok S F ckSendQShp (mkSendPreC S F false) (cert_send S F false)).1
    (mk_sendRecvArm_ok S F ckRecvQShp (mkRecvPreC S F true) (cert_recv S F true)).1
    (mk_sendRecvArm_ok S F ckRecvQShp (mkRecvPreC S F false) (cert_recv S F false)).1
    (mk_arm9_rfl S F).1 (mk_arm10_rfl S F).1 (mk_arm11_tight_rfl S)
    (mk_baseArm_ok S (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩ (fun fhst sk => registerFixedKB fhst sk) cert_b12).1

/-! ## §2. `CompCapsOKMk` Certificates Across `init`, `handle`, and `finish` -/

private theorem caps_sync_rfl (cap : ℕ) :
    compCapsListMk (mkSyncPostC cap) =
      some ([1, avlHeightCap cap, avlHeightCap cap, 1, avlHeightCap cap, avlHeightCap cap],
        [avlHeightCap cap, avlHeightCap cap]) := by kernel_rfl

private theorem caps_ro1_rfl (cap : ℕ) :
    compCapsListMk (roFixedShadowArmC aiPrfMk cap (Γ := [PB 192, PrfRoTy])
      (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0) =
      some ([avlHeightCap cap, avlHeightCap cap], [avlHeightCap cap]) := by kernel_rfl

private theorem caps_ro2_rfl (cap : ℕ) :
    compCapsListMk (roRootFixedShadowArmC aiPrfMk cap (Γ := [.prod (PB 32) (PB 32), PrfRoTy])
      (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0) =
      some ([avlHeightCap cap, avlHeightCap cap], [avlHeightCap cap]) := by kernel_rfl

private def exprSmallCaps {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat n => decide (n ≤ 4294967296)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .letE a b => exprSmallCaps a && exprSmallCaps b
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => decide (k ≤ 4294967296) && exprSmallCaps a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a => exprSmallCaps a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprSmallCaps c && exprSmallCaps a && exprSmallCaps b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b
  | _, _, .mapB K a b => decide (K ≤ 4294967296) && exprSmallCaps a && exprSmallCaps b
  | _, _, .foldrB K a b c => decide (K ≤ 4294967296) && exprSmallCaps a && exprSmallCaps b && exprSmallCaps c

private theorem exprCapsOK_of_small {S₀ : Sig} {O : Ops S₀} {M0 : ℕ} (h32 : 4294967296 ≤ M0) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t), exprSmallCaps e = true → ExprCapsOK M0 e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .nat n, h => by show n ≤ M0; have hn := of_decide_eq_true h; omega
  | _, _, .mulK k a, h | _, _, .divK k a, h | _, _, .modK k a, h => by
      obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.1 h
      have hk' := of_decide_eq_true hk
      exact ⟨by omega, exprCapsOK_of_small h32 a ha⟩
  | _, _, .appendL K a b, h | _, _, .findB K a b, h | _, _, .anyB K a b, h
  | _, _, .mapB K a b, h => by
      obtain ⟨hka, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.1 hka
      have hk' := of_decide_eq_true hk
      exact ⟨by omega, exprCapsOK_of_small h32 a ha, exprCapsOK_of_small h32 b hb⟩
  | _, _, .foldrB K a b c, h => by
      obtain ⟨hkab, hc⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hka, hb⟩ := Bool.and_eq_true_iff.1 hkab
      obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.1 hka
      have hk' := of_decide_eq_true hk
      exact ⟨by omega, exprCapsOK_of_small h32 a ha, exprCapsOK_of_small h32 b hb, exprCapsOK_of_small h32 c hc⟩
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .tget a b, h | _, _, .letE a b, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨exprCapsOK_of_small h32 a h1, exprCapsOK_of_small h32 b h2⟩
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h | _, _, .op _ a, h =>
      exprCapsOK_of_small h32 a h
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h | _, _, .tset c a b, h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
      exact ⟨exprCapsOK_of_small h32 c h1, exprCapsOK_of_small h32 a h2, exprCapsOK_of_small h32 b h3⟩

private def ListLe (M : ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => x ≤ M ∧ ListLe M xs

private theorem mem_le_of_listLe {M : ℕ} : ∀ (l : List ℕ), ListLe M l → ∀ x ∈ l, x ≤ M
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | _ :: xs, ⟨hy, hxs⟩, x, hx =>
      match List.mem_cons.mp hx with
      | .inl rfl => hy
      | .inr hx' => mem_le_of_listLe xs hxs x hx'

private abbrev dhCap (S : Setup) (K : ℕ) : ℕ := min K S.N_dh

private theorem caps_fin_rfl (S : Setup) (K : ℕ) :
    compCapsListMk (mapComp tlPrfMk
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMsgKeysFinishDsl S K)) =
      some ([dhCap S K, dhCap S K, dhCap S K, dhCap S K,
        4 * dhCap S K, 4 * dhCap S K, 4 * dhCap S K, 4 * dhCap S K, 4 * dhCap S K,
        K, K, K, K, K, K, K], []) := by kernel_rfl

private theorem caps_b1_rfl (F : AuthKindFuels) :
    compCapsListMk (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod FhstTy .nat])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun u =>
       initPrin1KeyFixedKB F fhst u))) = some ([F.K_on], []) := by kernel_rfl

private theorem caps_b2_rfl (F : AuthKindFuels) :
    compCapsListMk (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod FhstTy .nat])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun u =>
       corruptFixedKB F fhst u))) = some ([F.K_on, F.K_on], []) := by kernel_rfl

private theorem caps_b3_rfl (F : AuthKindFuels) :
    compCapsListMk (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod FhstTy (.prod .nat .nat)])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       genSpkFixedKB F fhst x))) = some ([F.K_on, F.K_on], []) := by kernel_rfl

private theorem caps_b4_rfl (F : AuthKindFuels) :
    compCapsListMk (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
        (Γ := [.prod FhstTy (.prod .nat (.prod .nat .nat))])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       genOpkFixedKB F fhst x))) = some ([F.K_on], []) := by kernel_rfl

private theorem caps_b12_rfl :
    compCapsListMk (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
        (Γ := [.prod FhstTy (_root_.SignalPqxdh.LegacyCosted.B 32)])
        (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun sk =>
       registerFixedKB fhst sk))) = some ([], []) := by kernel_rfl

private def sendPreCaps (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, F.K_on,
    dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
    dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    F.K_ro, F.K_ro, dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on]

private def recvPreCapsT (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, dhCap S F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_ro, F.K_ro,
    F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
    F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on]

private def recvPreCapsF (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, dhCap S F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_ro, F.K_ro, F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, F.K_on,
    dhCap S F.K_on, dhCap S F.K_on, dhCap S F.K_on, F.K_on, dhCap S F.K_on, dhCap S F.K_on,
    dhCap S F.K_on, dhCap S F.K_on]

private theorem caps_send_t_rfl (S : Setup) (F : AuthKindFuels) :
    compCapsListMk (mapComp tlPrfMk (mkSendPreC S F true)) = some (sendPreCaps S F, []) := by
  kernel_rfl

private theorem caps_send_f_rfl (S : Setup) (F : AuthKindFuels) :
    compCapsListMk (mapComp tlPrfMk (mkSendPreC S F false)) = some (sendPreCaps S F, []) := by
  kernel_rfl

private theorem caps_recv_t_rfl (S : Setup) (F : AuthKindFuels) :
    compCapsListMk (mapComp tlPrfMk (mkRecvPreC S F true)) = some (recvPreCapsT S F, []) := by
  kernel_rfl

private theorem caps_recv_f_rfl (S : Setup) (F : AuthKindFuels) :
    compCapsListMk (mapComp tlPrfMk (mkRecvPreC S F false)) = some (recvPreCapsF S F, []) := by
  kernel_rfl

private theorem compCapsOK_baseArm {M0 H : ℕ} (S : Setup) {arg : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ FhstTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSFTy)
    (hs : CompCapsOKMk M0 H (mapComp tlPrfMk
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (Γ := [.prod FhstTy arg]) (.fst (.var .zero)) fun fhst =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
         step fhst x)))) :
    CompCapsOKMk M0 H (shadowArmC (sh := shA) (mkBaseArmC S step (Γ := Γ))) := by
  simp only [shadowArmC, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, true_and, and_true]
  refine (compCapsOK_rename _ _).mpr ?_
  simp only [mkBaseArmC, liftPrfMk1, mkRebuildE, Expr.v0, Expr.v1, Expr.v2,
    CompCapsOKMk, CompCapsOKGen, ExprCapsOK, true_and, and_true]
  exact (compCapsOK_rename _ _).mpr hs

private theorem compCapsOK_onlineArm {M0 H : ℕ} (S : Setup) (F : AuthKindFuels)
    {a : Ty pqSig}
    (cPre : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
      [.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy a)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod RStMkTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    (hc : CompCapsOKMk M0 H (mapComp tlPrfMk cPre))
    (hSync : CompCapsOKMk M0 H
      (Comp.bind (syncRoBothC (I := pqPrfMkIface) F.K_cap
          (Γ := [embedTy RStMkTy, embedTy a, PrfRoTy, (authCodec S).Q])
          (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (.snd .v2))
        (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))):
    CompCapsOKMk M0 H (mkOnlineArmC S F cPre) := by
  simp only [mkOnlineArmC, shadowBindC, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, true_and, and_true]
  refine ⟨(compCapsOK_rename _ _).mpr ?_, (compCapsOK_rename _ _).mpr hSync⟩
  simp only [liftPrfMk1, Expr.v0, Expr.v1, Expr.v2, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, true_and, and_true]
  exact (compCapsOK_rename _ _).mpr hc

private theorem compCapsOK_dispatchAuthQ {M0 H : ℕ} (S : Setup)
    (a0 a1 : Comp pqAtomicOps pqPrfMkIface (.nat :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a2 : Comp pqAtomicOps pqPrfMkIface (.prod .nat .nat :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a3 : Comp pqAtomicOps pqPrfMkIface (.prod .nat (.prod .nat .nat) :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a4 a5 : Comp pqAtomicOps pqPrfMkIface (authSendQAtomicTy :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a6 a7 : Comp pqAtomicOps pqPrfMkIface (authRecvQAtomicTy :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a8 : Comp pqAtomicOps pqPrfMkIface (PB 192 :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a9 : Comp pqAtomicOps pqPrfMkIface (.prod (PB 32) (PB 32) :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a10 : Comp pqAtomicOps pqPrfMkIface (.unit :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (a11 : Comp pqAtomicOps pqPrfMkIface (PB 32 :: [MkStTy, (authCodec S).Q]) (.prod authRT MkStTy))
    (h0 : CompCapsOKMk M0 H a0) (h1 : CompCapsOKMk M0 H a1) (h2 : CompCapsOKMk M0 H a2) (h3 : CompCapsOKMk M0 H a3)
    (h4 : CompCapsOKMk M0 H a4) (h5 : CompCapsOKMk M0 H a5) (h6 : CompCapsOKMk M0 H a6) (h7 : CompCapsOKMk M0 H a7)
    (h8 : CompCapsOKMk M0 H a8) (h9 : CompCapsOKMk M0 H a9) (h10 : CompCapsOKMk M0 H a10) (h11 : CompCapsOKMk M0 H a11) :
    CompCapsOKMk M0 H (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) := by
  dsimp only [dispatchAuthQ, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, Expr.v0]
  exact ⟨trivial, h0, trivial, (compCapsOK_rename _ a1).mpr h1,
    trivial, (compCapsOK_rename _ a2).mpr h2, trivial, (compCapsOK_rename _ a3).mpr h3,
    trivial, (compCapsOK_rename _ a4).mpr h4, trivial, (compCapsOK_rename _ a5).mpr h5,
    trivial, (compCapsOK_rename _ a6).mpr h6, trivial, (compCapsOK_rename _ a7).mpr h7,
    trivial, (compCapsOK_rename _ a8).mpr h8, trivial, (compCapsOK_rename _ a9).mpr h9,
    trivial, (compCapsOK_rename _ a10).mpr h10, (compCapsOK_rename _ a11).mpr h11⟩

section ProgCaps
attribute [local irreducible] mkArm0 mkArm1 mkArm2 mkArm3 mkArm4 mkArm5
  mkArm6 mkArm7 mkArm8 mkArm9 mkArm10 mkArm11 mkSendPreC mkRecvPreC

private theorem mk_arms_0_5_caps_ok {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : ParamAuthSide S b w n) :
    let F := AuthKindFuels.ofBudget S b
    let H := avlHeightCap F.K_cap
    CompCapsOKMk (mkM0 b) H (mkArm0 S F) ∧ CompCapsOKMk (mkM0 b) H (mkArm1 S F) ∧
    CompCapsOKMk (mkM0 b) H (mkArm2 S F) ∧ CompCapsOKMk (mkM0 b) H (mkArm3 S F) ∧
    CompCapsOKMk (mkM0 b) H (mkArm4 S F) ∧ CompCapsOKMk (mkM0 b) H (mkArm5 S F) := by
  intro F H
  obtain ⟨h32, _, _, _, _, _, _, hKon, hKro, _, _, _, _, hDh, _⟩ := mkM0_bounds hs
  have hNil : ∀ x ∈ ([] : List ℕ), x ≤ H := fun _ hx => False.elim (List.not_mem_nil hx)
  have hSync0 : CompCapsOKMk (mkM0 b) H (mkSyncPostC F.K_cap) :=
    compCapsOKMk_of_capsList h32 _ (caps_sync_rfl F.K_cap)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hSyncSh : ∀ {a : Ty pqAtomicSig}, CompCapsOKMk (mkM0 b) H
      (Comp.bind (syncRoBothC (I := pqPrfMkIface) F.K_cap
          (Γ := [embedTy RStMkTy, a, PrfRoTy, (authCodec S).Q])
          (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (.snd .v2))
        (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) := fun {a} =>
    (compCapsOK_rename (ren2_02 (b := a) (d := (authCodec S).Q)) (mkSyncPostC F.K_cap)).mpr hSync0
  have hSendLe : ListLe (mkM0 b) (sendPreCaps S F) := by
    dsimp only [F, sendPreCaps, dhCap, ListLe]
    repeat first | exact True.intro | refine ⟨hKon, ?_⟩ | refine ⟨hKro, ?_⟩ | refine ⟨hDh, ?_⟩
  exact ⟨by rw [mkArm0_eq]; exact compCapsOK_baseArm S _ (compCapsOKMk_of_capsList h32 _ (caps_b1_rfl F) (mem_le_of_listLe _ ⟨hKon, True.intro⟩) hNil),
    by rw [mkArm1_eq]; exact compCapsOK_baseArm S _ (compCapsOKMk_of_capsList h32 _ (caps_b2_rfl F) (mem_le_of_listLe _ ⟨hKon, hKon, True.intro⟩) hNil),
    by rw [mkArm2_eq]; exact compCapsOK_baseArm S _ (compCapsOKMk_of_capsList h32 _ (caps_b3_rfl F) (mem_le_of_listLe _ ⟨hKon, hKon, True.intro⟩) hNil),
    by rw [mkArm3_eq]; exact compCapsOK_baseArm S _ (compCapsOKMk_of_capsList h32 _ (caps_b4_rfl F) (mem_le_of_listLe _ ⟨hKon, True.intro⟩) hNil),
    by rw [mkArm4_eq]; exact compCapsOK_onlineArm S F _ (compCapsOKMk_of_capsList h32 _ (caps_send_t_rfl S F) (mem_le_of_listLe _ hSendLe) hNil) hSyncSh,
    by rw [mkArm5_eq]; exact compCapsOK_onlineArm S F _ (compCapsOKMk_of_capsList h32 _ (caps_send_f_rfl S F) (mem_le_of_listLe _ hSendLe) hNil) hSyncSh⟩

private theorem compCapsOK_shadowArm {M0 H : ℕ}
    {a σR r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {arm : Comp pqAtomicOps pqPrfMkIface (a :: σR :: Γ) (.prod r σR)}
    (harm : CompCapsOKMk M0 H arm) :
    CompCapsOKMk M0 H (shadowArmC (sh := shA) arm) := by
  simp only [shadowArmC, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, true_and, and_true]
  exact (compCapsOK_rename _ arm).mpr harm

private theorem recvPreCapsT_le_gen {M0 a r d : ℕ} (ha : a ≤ M0) (hr : r ≤ M0) (hd : d ≤ M0) :
    ListLe M0 [a, d, a, a, a, a, a, d, d, a, d, d, d, d, a, d, d, d, d, a, d, d, d, d,
      a, d, d, d, d, a, d, d, d, d, a, d, d, d, d, a, a, d, d, d, d, a, d, d, d, d,
      a, a, d, d, d, d, a, d, d, d, d, a, d, d, d, d, a, d, d, d, d, a, d, d, d, d,
      a, d, d, d, d, a, d, d, d, d, r, r, a, d, d, d, d, a, d, d, d, d, d, a, a, d,
      d, d, a, d, d, d, d] :=
  ⟨ha, hd, ha, ha, ha, ha, ha, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd,
    ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd,
    ha, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd,
    ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, hr, hr, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, hd, ha, ha, hd,
    hd, hd, ha, hd, hd, hd, hd, True.intro⟩

private theorem recvPreCapsF_le_gen {M0 a r d : ℕ} (ha : a ≤ M0) (hr : r ≤ M0) (hd : d ≤ M0) :
    ListLe M0 [a, d, a, a, a, a, d, d, a, d, d, d, d, a, d, d, d, d, a, d, d, d, d,
      a, d, d, d, d, a, d, d, d, d, a, d, d, d, d, a, a, d, d, d, d, a, d, d, d, d,
      a, a, d, d, d, d, a, d, d, d, d, a, d, d, d, d, a, d, d, d, d, a, d, d, d, d,
      a, d, d, d, d, a, d, d, d, d, r, r, a, d, d, d, d, a, d, d, d, d, d, a, a, d,
      d, d, a, d, d, d, d] :=
  ⟨ha, hd, ha, ha, ha, ha, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd,
    ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd,
    ha, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd,
    ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, hr, hr, ha, hd, hd, hd, hd, ha, hd, hd, hd, hd, hd, ha, ha, hd,
    hd, hd, ha, hd, hd, hd, hd, True.intro⟩

private theorem recvPreCapsT_le {S : Setup} {F : AuthKindFuels} {M0 : ℕ}
    (hKon : F.K_on ≤ M0) (hKro : F.K_ro ≤ M0) (hDh : dhCap S F.K_on ≤ M0) :
    ListLe M0 (recvPreCapsT S F) :=
  recvPreCapsT_le_gen hKon hKro hDh

private theorem recvPreCapsF_le {S : Setup} {F : AuthKindFuels} {M0 : ℕ}
    (hKon : F.K_on ≤ M0) (hKro : F.K_ro ≤ M0) (hDh : dhCap S F.K_on ≤ M0) :
    ListLe M0 (recvPreCapsF S F) :=
  recvPreCapsF_le_gen hKon hKro hDh

private theorem mk_arms_6_7_caps_ok {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : ParamAuthSide S b w n) :
    let F := AuthKindFuels.ofBudget S b
    let H := avlHeightCap F.K_cap
    CompCapsOKMk (mkM0 b) H (mkArm6 S F) ∧ CompCapsOKMk (mkM0 b) H (mkArm7 S F) := by
  intro F H
  obtain ⟨h32, _, _, _, _, _, _, hKon, hKro, _, _, _, _, hDh, _⟩ := mkM0_bounds hs
  have hNil : ∀ x ∈ ([] : List ℕ), x ≤ H := fun _ hx => False.elim (List.not_mem_nil hx)
  have hSync0 : CompCapsOKMk (mkM0 b) H (mkSyncPostC F.K_cap) :=
    compCapsOKMk_of_capsList h32 _ (caps_sync_rfl F.K_cap)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (by intro x hx; simp at hx; subst hx; exact le_rfl)
  have hSyncSh : ∀ {a : Ty pqAtomicSig}, CompCapsOKMk (mkM0 b) H
      (Comp.bind (syncRoBothC (I := pqPrfMkIface) F.K_cap
          (Γ := [embedTy RStMkTy, a, PrfRoTy, (authCodec S).Q])
          (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
          (.snd .v2))
        (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) := fun {a} =>
    (compCapsOK_rename (ren2_02 (b := a) (d := (authCodec S).Q)) (mkSyncPostC F.K_cap)).mpr hSync0
  have hRT : CompCapsOKMk (mkM0 b) H (mapComp tlPrfMk (mkRecvPreC S F true)) :=
    compCapsOKMk_of_capsList h32 (mapComp tlPrfMk (mkRecvPreC S F true))
      (caps_recv_t_rfl S F) (mem_le_of_listLe (recvPreCapsT S F) (recvPreCapsT_le hKon hKro hDh)) hNil
  have hRF : CompCapsOKMk (mkM0 b) H (mapComp tlPrfMk (mkRecvPreC S F false)) :=
    compCapsOKMk_of_capsList h32 (mapComp tlPrfMk (mkRecvPreC S F false))
      (caps_recv_f_rfl S F) (mem_le_of_listLe (recvPreCapsF S F) (recvPreCapsF_le hKon hKro hDh)) hNil
  exact ⟨by rw [mkArm6_eq]; exact compCapsOK_onlineArm S F (mkRecvPreC S F true) hRT hSyncSh,
    by rw [mkArm7_eq]; exact compCapsOK_onlineArm S F (mkRecvPreC S F false) hRF hSyncSh⟩

private theorem mk_arms_8_11_caps_ok {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : ParamAuthSide S b w n) :
    let F := AuthKindFuels.ofBudget S b
    let H := avlHeightCap F.K_cap
    CompCapsOKMk (mkM0 b) H (mkArm8 S F) ∧ CompCapsOKMk (mkM0 b) H (mkArm9 S F) ∧
    CompCapsOKMk (mkM0 b) H (mkArm10 S) ∧ CompCapsOKMk (mkM0 b) H (mkArm11 S) := by
  intro F H
  obtain ⟨h32, _, _, _, _, _, _, _, _, _, hHM0, _, _, _, _⟩ := mkM0_bounds hs
  have hNil : ∀ x ∈ ([] : List ℕ), x ≤ H := fun _ hx => False.elim (List.not_mem_nil hx)
  have hRo1 : CompCapsOKMk (mkM0 b) H
      (roFixedShadowArmC aiPrfMk F.K_cap (Γ := [PB 192, PrfRoTy, (authCodec S).Q])
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0) :=
    (compCapsOK_rename (ren2_01 (c := (authCodec S).Q))
      (roFixedShadowArmC aiPrfMk F.K_cap (Γ := [PB 192, PrfRoTy])
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)).mpr
      (compCapsOKMk_of_capsList h32 _ (caps_ro1_rfl F.K_cap)
        (by intro x hx; simp at hx; subst hx; exact hHM0)
        (by intro x hx; simp at hx; subst hx; exact le_rfl))
  have hRo2 : CompCapsOKMk (mkM0 b) H
      (roRootFixedShadowArmC aiPrfMk F.K_cap (Γ := [.prod (PB 32) (PB 32), PrfRoTy, (authCodec S).Q])
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0) :=
    (compCapsOK_rename (ren2_01 (c := (authCodec S).Q))
      (roRootFixedShadowArmC aiPrfMk F.K_cap (Γ := [.prod (PB 32) (PB 32), PrfRoTy])
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)).mpr
      (compCapsOKMk_of_capsList h32 _ (caps_ro2_rfl F.K_cap)
        (by intro x hx; simp at hx; subst hx; exact hHM0)
        (by intro x hx; simp at hx; subst hx; exact le_rfl))
  have hRebuildRo : ∀ {a : Ty pqAtomicSig}, CompCapsOKMk (mkM0 b) H
      (Comp.ret (I := pqPrfMkIface)
        (Γ := [.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authFixedShadowStTy,
          a, PrfRoTy, (authCodec S).Q])
        (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))) := fun {a} => by
    simp only [mkRebuildE, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, Expr.v0, Expr.v2, and_self]
  have hANone : CompCapsOKMk (mkM0 b) H
      (Comp.ret (I := pqPrfMkIface) (Γ := [.unit, PrfRoTy, (authCodec S).Q])
        (.pair aNoneAtomicE .v1)) := by
    simp only [aNoneAtomicE, CompCapsOKMk, CompCapsOKGen, ExprCapsOK, Expr.v1, and_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mkArm8_eq]; apply compCapsOK_shadowArm; exact ⟨hRo1, hRebuildRo⟩
  · rw [mkArm9_eq]; apply compCapsOK_shadowArm; exact ⟨hRo2, hRebuildRo⟩
  · rw [mkArm10_eq]; apply compCapsOK_shadowArm; exact hANone
  · rw [mkArm11_eq]; exact compCapsOK_baseArm S _ (compCapsOKMk_of_capsList h32 _ caps_b12_rfl (fun _ hx => False.elim (List.not_mem_nil hx)) hNil)

theorem mk_prog_caps_ok {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : ParamAuthSide S b w n) :
    let F := AuthKindFuels.ofBudget S b
    let H := avlHeightCap F.K_cap
    CompCapsOKMk (mkM0 b) H (prfMsgKeys1KeyKindProgH S b).init ∧
    CompCapsOKMk (mkM0 b) H (prfMsgKeys1KeyKindProgH S b).handle ∧
    CompCapsOKMk (mkM0 b) H (prfMsgKeys1KeyKindProgH S b).finish ∧
    (CompCapsOKMk (mkM0 b) H (mkArm0 S F) ∧ CompCapsOKMk (mkM0 b) H (mkArm1 S F) ∧
     CompCapsOKMk (mkM0 b) H (mkArm2 S F) ∧ CompCapsOKMk (mkM0 b) H (mkArm3 S F) ∧
     CompCapsOKMk (mkM0 b) H (mkArm4 S F) ∧ CompCapsOKMk (mkM0 b) H (mkArm5 S F) ∧
     CompCapsOKMk (mkM0 b) H (mkArm6 S F) ∧ CompCapsOKMk (mkM0 b) H (mkArm7 S F) ∧
     CompCapsOKMk (mkM0 b) H (mkArm8 S F) ∧ CompCapsOKMk (mkM0 b) H (mkArm9 S F) ∧
     CompCapsOKMk (mkM0 b) H (mkArm10 S) ∧ CompCapsOKMk (mkM0 b) H (mkArm11 S)) := by
  intro F H
  obtain ⟨h32, _, _, _, _, _, _, hKon, _, _, _, hSess, hRecvB, hDh, hDh4⟩ := mkM0_bounds hs
  have hNil : ∀ x ∈ ([] : List ℕ), x ≤ H := fun _ hx => False.elim (List.not_mem_nil hx)
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ := mk_arms_0_5_caps_ok hs
  obtain ⟨ha6, ha7⟩ := mk_arms_6_7_caps_ok hs
  obtain ⟨ha8, ha9, ha10, ha11⟩ := mk_arms_8_11_caps_ok hs
  refine ⟨?_, ?_, ?_, ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11⟩⟩
  · dsimp only [F, H, prfMsgKeys1KeyKindProgH, shadowInitC, prfMkKindInitC, CompCapsOKMk, CompCapsOKGen]
    refine ⟨⟨?_, exprCapsOK_of_small h32 _ (by kernel_rfl)⟩, exprCapsOK_of_small h32 _ (by kernel_rfl)⟩
    refine compCapsOK_mapCompMk (H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) h32 _ ?_
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMsgKeysInitDslK,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.mkcMk,
      LegacyMkCompCapsOK, CompCapsOKGen, legacySampCapOK, ExprCapsOK]
    exact ⟨⟨hSess, trivial⟩, ⟨trivial, trivial⟩, trivial, hRecvB,
      exprCapsOK_of_small h32 _ (by kernel_rfl),
      exprCapsOK_of_small h32 _ (by kernel_rfl),
      trivial,
      exprCapsOK_of_small h32 _ (by kernel_rfl)⟩
  · show CompCapsOKMk (mkM0 b) H (prfMkKindHandleC S F)
    rw [prfMkKindHandleC_eq]
    exact compCapsOK_dispatchAuthQ S _ _ _ _ _ _ _ _ _ _ _ _ ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11
  · dsimp only [F, H, prfMsgKeys1KeyKindProgH, shadowFstC, prfMkKindFinishC, CompCapsOKMk, CompCapsOKGen, ExprCapsOK]
    refine ⟨trivial, (compCapsOK_rename _ _).mpr ⟨trivial, (compCapsOK_rename _ _).mpr ?_⟩⟩
    exact compCapsOKMk_of_capsList h32 _ (caps_fin_rfl S (AuthKindFuels.ofBudget S b).K_on)
      (mem_le_of_listLe _ ⟨hDh, hDh, hDh, hDh, hDh4, hDh4, hDh4, hDh4, hDh4,
        hKon, hKon, hKon, hKon, hKon, hKon, hKon, True.intro⟩) hNil

end ProgCaps

end ArmComposition

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4
