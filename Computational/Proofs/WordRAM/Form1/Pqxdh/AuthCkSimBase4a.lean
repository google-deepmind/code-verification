/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4aSend -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4aRecvT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4aRecvF -- proof-setup: allow-public-import

/-!
# `Auth.ck` State/Query/Response Shapes & `kernel_rfl` Arm Certificates (`AuthCkSimBase4a`, `#17`)

Untrusted proof module (`std3` axioms only). Re-exports `AuthCkSimBase4a0` shapes and rename
invariance, defines `AuCkReach`, and assembles the 12-arm `ck_handle_tight_per_arm_ok` and
`ck_handle_per_arm_ok` certificates from `AuthCkSimBase4aSend`, `AuthCkSimBase4aRecvT`, and
`AuthCkSimBase4aRecvF`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a

open _root_.ReductionDsl (Comp Expr PB Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename embedTy exprRename mapComp
  tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE corruptFixedKB genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB registerFixedKB
  roBothAvlTy roFixedShadowArmC roRootFixedShadowArmC syncFixedShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPostRen
  shPreRen shadowArmC shadowBind2C swapShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (ckBaseArmC
  ckRebuildE dropShadow0 liftAuthPrim1 shA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (EnvCkShp LN TyCk ValCk ckM0 tyCkJoin
  tyCkLeB tyCkRel_eq tyCkStepStB valCkShift_rel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (evalCompCk evalCompGen evalExprCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (evalCompGen_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (FhstTy PrfRoTy RSFTy cert_b1 cert_b2
  cert_b3 cert_b4 cert_b12 chkBaseB chkSendRecvPostB ckQShp ckRecvPreLegC ckRecvQShp ckRespBoundOf
  ckRespShp ckSendPreLegC ckSendQShp optAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4aSend (cert_send)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4aRecvT (cert_recv_t_L cert_recv_t_T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4aRecvF (cert_recv_f_L cert_recv_f_T)

export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (CkStTy ckStShp)

noncomputable section ReflectiveBounds

set_option linter.unusedSimpArgs false

@[expose] def AuCkReach (S : Setup) (b : QueryBudget) (n k : ℕ) (s : CkStTy.denote) : Prop :=
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
  k ≤ b.q_total ∧ ValCk 0 0 0 0 (ckM0 b) (k * (4 + 3 * H)) H (n / 9) CkStTy ckStShp s

theorem AuCkReach.mono {S : Setup} {b : QueryBudget} {n k k' : ℕ} {s : CkStTy.denote}
    (hk : k ≤ k') (hk' : k' ≤ b.q_total) (h : AuCkReach S b n k s) : AuCkReach S b n k' s := by
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
  refine ⟨hk', valCkShift_rel (RB := Eq) (RN := Eq) (fun _ _ e => e ▸ le_rfl)
    (fun l _ hy => ?_) CkStTy ckStShp ckStShp (tyCkRel_eq CkStTy ckStShp) h.2⟩
  subst hy; simp only [LN.eval]
  exact Nat.add_le_add_right
    (Nat.add_le_add_right
      (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left l.kst (Nat.mul_le_mul_right (4 + 3 * H) hk)) _) _) _) _

private theorem cert_recv (S : Setup) (F : AuthKindFuels) : ∀ (opk : Bool),
    chkSendRecvPostB F
      (evalCompCk 30000 true false (.cons ((ckStShp.1.1, ckRecvQShp), ckStShp.2) .nil)
        (mapComp tlAuthPrim (ckRecvPreLegC S F opk)))
      (evalCompCk 932068 false false (.cons ((ckStShp.1.1, ckRecvQShp), ckStShp.2) .nil)
        (mapComp tlAuthPrim (ckRecvPreLegC S F opk))) = true
  | true => Bool.and_eq_true_iff.2 ⟨cert_recv_t_T S F, cert_recv_t_L S F⟩
  | false => Bool.and_eq_true_iff.2 ⟨cert_recv_f_T S F, cert_recv_f_L S F⟩

private theorem cert_ro1_T (S : Setup) (F : AuthKindFuels) :
    (evalCompCk 30000 true false (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons ckStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))))).isSome = true := by kernel_rfl

private theorem cert_ro1_L (S : Setup) (F : AuthKindFuels) :
    optAll (fun o =>
      tyCkLeB authRT o.1 (ckRespBoundOf 32 32) &&
      tyCkStepStB authRT o.1 ckRespShp &&
      tyCkStepStB CkStTy o.2 ckStShp)
      (evalCompCk 932068 false false (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons ckStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))))) = true := by kernel_rfl

private theorem cert_ro2_T (S : Setup) (F : AuthKindFuels) :
    (evalCompCk 30000 true false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) (.cons ckStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))))).isSome = true := by kernel_rfl

private theorem cert_ro2_L (S : Setup) (F : AuthKindFuels) :
    optAll (fun o =>
      tyCkLeB authRT o.1 (ckRespBoundOf 32 32) &&
      tyCkStepStB authRT o.1 ckRespShp &&
      tyCkStepStB CkStTy o.2 ckStShp)
      (evalCompCk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) (.cons ckStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))))) = true := by kernel_rfl

@[expose] def ren2_02 {S₀ : Sig} {a b c d : Ty S₀} : ∀ {t : Ty S₀}, Var [a, c] t → Var [a, b, c, d] t
  | _, .zero => .zero
  | _, .succ .zero => .succ (.succ .zero)

private theorem stepSt_prod {a b : Ty pqAtomicSig} (x sx : TyCk a) (y sy : TyCk b) :
    tyCkStepStB (.prod a b) (x, y) (sx, sy) = (tyCkStepStB a x sx && tyCkStepStB b y sy) := rfl

private theorem ckStShp_step_sh : tyCkStepStB shA ckStShp.2 ckStShp.2 = true := by kernel_rfl
private theorem ckStShp_step_ro : tyCkStepStB roBothAvlTy ckStShp.1.2 ckStShp.1.2 = true := by kernel_rfl
private theorem ckStShp_step_prfHdr :
    (tyCkStepStB .unit () ckStShp.1.1.1 &&
     tyCkStepStB .nat LN.stBase ckStShp.1.1.2.1 &&
     tyCkStepStB (.prod (PB 32) (PB 32)) (.const 32, .const 32) ckStShp.1.1.2.2.1) = true := by kernel_rfl

private theorem ckStShp_rebuild_ok {sf : TyCk (embedTy FhstTy)} {sro : TyCk roBothAvlTy} {ssh : TyCk shA}
    (hsf : tyCkStepStB (embedTy FhstTy) sf ckStShp.1.1.2.2.2 = true)
    (hsro : tyCkStepStB roBothAvlTy sro ckStShp.1.2 = true)
    (hssh : tyCkStepStB shA ssh ckStShp.2 = true) :
    tyCkStepStB CkStTy ((((), (LN.stBase, ((.const 32, .const 32), sf))), sro), ssh) ckStShp = true := by
  have ⟨hp12, hp3⟩ := Bool.and_eq_true_iff.1 ckStShp_step_prfHdr
  have ⟨hp1, hp2⟩ := Bool.and_eq_true_iff.1 hp12
  rw [stepSt_prod, stepSt_prod, stepSt_prod, stepSt_prod, stepSt_prod]
  exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
    ⟨hp1, Bool.and_eq_true_iff.2 ⟨hp2, Bool.and_eq_true_iff.2 ⟨hp3, hsf⟩⟩⟩, hsro⟩, hssh⟩

theorem evalCompCk_caseSum_eq {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    (cap : ℕ) (tg : Bool) (sh : EnvCkShp Γ) (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) t)
    (r : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) t) :
    evalCompCk cap tg false sh (.caseSum e l r) =
      match evalExprCk false false sh e with
      | some se =>
          match evalCompCk cap tg false (.cons se.1 sh) l,
                evalCompCk cap tg false (.cons se.2 sh) r with
          | some sl, some sr => some (tyCkJoin t sl sr)
          | _, _ => none
      | none => none := rfl

private theorem isSome_of_true {α : Type} {m : Option α} (h : m.isSome = true) :
    ∃ x, m = some x := by
  rcases m with _ | x
  · nomatch h
  · exact ⟨x, rfl⟩

private theorem optAll_true {α : Type} {p : α → Bool} {m : Option α}
    (h : optAll p m = true) : ∃ x, m = some x ∧ p x = true := by
  rcases m with _ | x
  · nomatch h
  · exact ⟨x, rfl, h⟩

private theorem opt_map_eq {α γ : Type} {hm : Option γ} {m1 : Option α} {f : α → γ} {o : α}
    (heq : hm = Option.map f m1) (h1 : m1 = some o) : hm = some (f o) := by
  subst h1; exact heq

private theorem opt_bind_map_eq {α β γ : Type} {hm : Option γ} {m1 : Option α}
    {m2 : α → Option β} {f : α → β → γ} {o1 : α} {o2 : β}
    (heq : hm = Option.bind m1 (fun x => Option.map (f x) (m2 x)))
    (h1 : m1 = some o1) (h2 : m2 o1 = some o2) :
    hm = some (f o1 o2) := by
  subst h1; dsimp only [Option.bind] at heq; rw [h2] at heq; exact heq

private theorem ck_baseArm_ok (S : Setup) {arg : Ty pqSig} (sa : TyCk (embedTy arg))
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ FhstTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSFTy)
    (h : chkBaseB sa
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       step fhst x) = true) :
    (evalCompCk 30000 true false (.cons sa (.cons ckStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (ckBaseArmC S step))).isSome = true ∧
    ∃ o, evalCompCk 932068 false false (.cons sa (.cons ckStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (ckBaseArmC S step)) = some o ∧
      tyCkStepStB authRT o.1 ckRespShp = true ∧ tyCkStepStB CkStTy o.2 ckStShp = true := by
  have ⟨hT0, hL0⟩ := Bool.and_eq_true_iff.1 h
  set cStep : Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod FhstTy arg)] (embedTy RSFTy) :=
    mapComp (Γ := [.prod FhstTy arg]) tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       step fhst x)
  set env0 : EnvCkShp [embedTy (.prod FhstTy arg)] := .cons (ckStShp.1.1.2.2.2, sa) .nil
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompCk cap tg false (.cons sa (.cons ckStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (ckBaseArmC S step)) =
      Option.map (fun (o : TyCk (embedTy RSFTy)) =>
        (o.1, ((((), (LN.stBase, ((.const 32, .const 32), o.2))), ckStShp.1.2), ckStShp.2)))
        (evalCompCk cap tg false env0 cStep) := by
    intro cap tg
    dsimp only [shadowArmC, evalCompCk, evalCompGen, evalExprCk, EnvCkShp.get, Option.map]
    rw [evalCompGen_rename _ swapShadowRen (.cons sa (.cons ckStShp.1 (.cons (ckQShp S) .nil))) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
    dsimp only [ckBaseArmC, liftAuthPrim1, evalCompCk, evalCompGen, evalExprCk, EnvCkShp.get, Option.map,
      Expr.v0, Expr.v1, Expr.v2]
    rw [evalCompGen_rename _ dropShadow0 env0 _
      (fun v => by cases v with | zero => rfl | succ v => nomatch v)]
    rw [show mapComp (Γ := [.prod FhstTy arg]) tlAuthPrim
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       step fhst x) = cStep from rfl]
    rcases he : evalCompGen AuthCkSimBase2.sampleOutCk (AuthCkSimBase2.queryOutCk cap)
      (AuthCkSimBase2.qArgCkChk tg) false env0 cStep with _ | ⟨sr, sf⟩ <;>
      simp only [he] <;> rfl
  obtain ⟨oT, hoT⟩ := isSome_of_true hT0
  obtain ⟨oL, hoL, hpL⟩ := optAll_true hL0
  have ⟨hsr, hsf⟩ := Bool.and_eq_true_iff.1 hpL
  refine ⟨?_, _, opt_map_eq (eqEval 932068 false) hoL, hsr,
      ckStShp_rebuild_ok hsf ckStShp_step_ro ckStShp_step_sh⟩
  rw [opt_map_eq (eqEval 30000 true) hoT]; rfl

private theorem ck_sendRecvArm_ok (S : Setup) (F : AuthKindFuels) {a : Ty pqSig} (sa : TyCk (embedTy a))
    (cPre : Comp pqxdhOps pqPrimIface [.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy a)
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
      (.prod RSFTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    (h : chkSendRecvPostB F
      (evalCompCk 30000 true false (.cons ((ckStShp.1.1, sa), ckStShp.2) .nil) (mapComp tlAuthPrim cPre))
      (evalCompCk 932068 false false (.cons ((ckStShp.1.1, sa), ckStShp.2) .nil) (mapComp tlAuthPrim cPre)) = true) :
    let arm := shadowBind2C (t := embedTy RSFTy)
      (liftAuthPrim1 cPre (.pair (.pair (.fst .v1) .v0) .v2))
      (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))
    (evalCompCk 30000 true false (.cons sa (.cons ckStShp (.cons (ckQShp S) .nil))) arm).isSome = true ∧
    ∃ o, evalCompCk 932068 false false (.cons sa (.cons ckStShp (.cons (ckQShp S) .nil))) arm = some o ∧
      tyCkStepStB authRT o.1 ckRespShp = true ∧ tyCkStepStB CkStTy o.2 ckStShp = true := by
  intro arm
  set cPreM := mapComp tlAuthPrim cPre
  set envP : EnvCkShp [embedTy (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy a)
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)] :=
    .cons ((ckStShp.1.1, sa), ckStShp.2) .nil
  set cSync : Comp pqAtomicOps pqAuthPrimIface [embedTy RSFTy, PrfRoTy] (.prod authRT (.prod (embedTy FhstTy) roBothAvlTy)) :=
    syncFixedShadowRespC F.K_cap .v0 (.snd .v1)
  have eqEval : ∀ (cap : ℕ) (tg : Bool),
      evalCompCk cap tg false (.cons sa (.cons ckStShp (.cons (ckQShp S) .nil))) arm =
      Option.bind (evalCompCk cap tg false envP cPreM) (fun o1 =>
        Option.map (fun o2 =>
          (o2.1, ((((), (LN.stBase, ((.const 32, .const 32), o2.2.1))), o2.2.2), o1.2)))
          (evalCompCk cap tg false (.cons o1.1 (.cons (t := PrfRoTy) ckStShp.1 .nil)) cSync)) := by
    intro cap tg
    dsimp only [arm, shadowBind2C, evalCompCk, evalCompGen, evalExprCk, EnvCkShp.get, Option.map, Option.bind]
    rw [evalCompGen_rename _ shPreRen
      (.cons sa (.cons ckStShp.1 (.cons ckStShp.2 (.cons (ckQShp S) .nil)))) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
    dsimp only [liftAuthPrim1, evalCompCk, evalCompGen, evalExprCk, EnvCkShp.get, Option.map, Expr.v0, Expr.v1, Expr.v2]
    rw [evalCompGen_rename _ dropShadow0 envP _
      (fun v => by cases v with | zero => rfl | succ v => nomatch v)]
    rw [show mapComp tlAuthPrim cPre = cPreM from rfl]
    rcases he1 : evalCompGen AuthCkSimBase2.sampleOutCk (AuthCkSimBase2.queryOutCk cap)
      (AuthCkSimBase2.qArgCkChk tg) false envP cPreM with _ | ⟨rsf, ssh⟩
    · simp only [he1]
    simp only [he1]
    dsimp only [evalCompCk, evalCompGen, evalExprCk, Option.map, compRename, exprRename]
    rw [evalCompGen_rename _ shPostRen (.cons rsf (.cons sa (.cons ckStShp.1 (.cons (ckQShp S) .nil)))) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
    have hsync : syncFixedShadowRespC (I := pqAuthPrimIface) F.K_cap
        (Γ := embedTy RSFTy :: embedTy a :: PrfRoTy :: [(authCodec S).Q])
        (.var .zero) (.snd (.var (.succ (.succ .zero)))) =
      compRename ren2_02 cSync := rfl
    rw [hsync, evalCompGen_rename _ ren2_02 (.cons rsf (.cons (t := PrfRoTy) ckStShp.1 .nil)) _
      (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)]
    rcases he2 : evalCompGen AuthCkSimBase2.sampleOutCk (AuthCkSimBase2.queryOutCk cap)
      (AuthCkSimBase2.qArgCkChk tg) false (.cons rsf (.cons (t := PrfRoTy) ckStShp.1 .nil)) cSync with
      _ | ⟨sr, ⟨sf, sro⟩⟩
    · simp only [he2]
    simp only [he2]
    dsimp only [evalCompCk, evalCompGen, evalExprCk, Option.map, compRename, exprRename, shPostRen, ckRebuildE,
      EnvCkShp.get, Expr.v0, Expr.v2]
    rfl
  have ⟨hT0, hL0⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨oT1, hoT1, hsT0⟩ := optAll_true hT0
  obtain ⟨oT2, hoT2⟩ := isSome_of_true hsT0
  obtain ⟨oL1, hoL1, hsL0⟩ := optAll_true hL0
  obtain ⟨oL2, hoL2, hpL⟩ := optAll_true hsL0
  have ⟨h123, hssh⟩ := Bool.and_eq_true_iff.1 hpL
  have ⟨h12, hsro⟩ := Bool.and_eq_true_iff.1 h123
  have ⟨hsr, hsf⟩ := Bool.and_eq_true_iff.1 h12
  refine ⟨?_, _, opt_bind_map_eq (eqEval 932068 false) hoL1 hoL2, hsr,
      ckStShp_rebuild_ok hsf hsro hssh⟩
  rw [opt_bind_map_eq (eqEval 30000 true) hoT1 hoT2]; rfl

private theorem ck_ro1_ok (S : Setup) (F : AuthKindFuels) :
    ∃ o, evalCompCk 932068 false false
      (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons ckStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap
          (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))) = some o ∧
      tyCkLeB authRT o.1 (ckRespBoundOf 32 32) = true ∧
      tyCkStepStB authRT o.1 ckRespShp = true ∧
      tyCkStepStB CkStTy o.2 ckStShp = true := by
  obtain ⟨o, ho, hp⟩ := optAll_true (cert_ro1_L S F)
  have ⟨h12, hs⟩ := Bool.and_eq_true_iff.1 hp
  have ⟨hle, hr⟩ := Bool.and_eq_true_iff.1 h12
  exact ⟨o, ho, hle, hr, hs⟩

private theorem ck_ro2_ok (S : Setup) (F : AuthKindFuels) :
    ∃ o, evalCompCk 932068 false false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
        (.cons ckStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap
          (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))) = some o ∧
      tyCkLeB authRT o.1 (ckRespBoundOf 32 32) = true ∧
      tyCkStepStB authRT o.1 ckRespShp = true ∧
      tyCkStepStB CkStTy o.2 ckStShp = true := by
  obtain ⟨o, ho, hp⟩ := optAll_true (cert_ro2_L S F)
  have ⟨h12, hs⟩ := Bool.and_eq_true_iff.1 hp
  have ⟨hle, hr⟩ := Bool.and_eq_true_iff.1 h12
  exact ⟨o, ho, hle, hr, hs⟩

private theorem ck_arm11_rfl (S : Setup) :
    optAll (fun o => tyCkStepStB authRT o.1 ckRespShp && tyCkStepStB CkStTy o.2 ckStShp)
      (evalCompCk 932068 false false
        (.cons (t := .unit) () (.cons ckStShp (.cons (ckQShp S) .nil)))
        (shadowArmC (.ret (.pair aNoneAtomicE .v1)))) = true := by kernel_rfl

private theorem ck_arm11_ok (S : Setup) :
    (evalCompCk 30000 true false (.cons (t := .unit) () (.cons ckStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.ret (.pair aNoneAtomicE .v1)))).isSome = true ∧
    ∃ o, evalCompCk 932068 false false
      (.cons (t := .unit) () (.cons ckStShp (.cons (ckQShp S) .nil)))
      (shadowArmC (.ret (.pair aNoneAtomicE .v1))) = some o ∧
      tyCkStepStB authRT o.1 ckRespShp = true ∧ tyCkStepStB CkStTy o.2 ckStShp = true := by
  refine ⟨by kernel_rfl, ?_⟩
  obtain ⟨o, ho, hp⟩ := optAll_true (ck_arm11_rfl S)
  have ⟨hr, hs⟩ := Bool.and_eq_true_iff.1 hp
  exact ⟨o, ho, hr, hs⟩

theorem ck_handle_tight_per_arm_ok (S : Setup) (F : AuthKindFuels) :
    let sh : EnvCkShp [CkStTy, (authCodec S).Q] := .cons ckStShp (.cons (ckQShp S) .nil)
    (evalCompCk 30000 true false (.cons (t := .nat) LN.lit0 sh)
      (shadowArmC (ckBaseArmC S fun fhst u => initPrin1KeyFixedKB F fhst u))).isSome = true ∧
    (evalCompCk 30000 true false (.cons (t := .nat) LN.lit0 sh)
      (shadowArmC (ckBaseArmC S fun fhst u => corruptFixedKB F fhst u))).isSome = true ∧
    (evalCompCk 30000 true false (.cons (t := .prod .nat .nat) (LN.lit0, LN.lit0) sh)
      (shadowArmC (ckBaseArmC S fun fhst x => genSpkFixedKB F fhst x))).isSome = true ∧
    (evalCompCk 30000 true false (.cons (t := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) sh)
      (shadowArmC (ckBaseArmC S fun fhst x => genOpkFixedKB F fhst x))).isSome = true ∧
    (evalCompCk 30000 true false (.cons ckSendQShp sh)
      (shadowBind2C (liftAuthPrim1 (ckSendPreLegC S F true) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))).isSome = true ∧
    (evalCompCk 30000 true false (.cons ckSendQShp sh)
      (shadowBind2C (liftAuthPrim1 (ckSendPreLegC S F false) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))).isSome = true ∧
    (evalCompCk 30000 true false (.cons ckRecvQShp sh)
      (shadowBind2C (liftAuthPrim1 (ckRecvPreLegC S F true) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))).isSome = true ∧
    (evalCompCk 30000 true false (.cons ckRecvQShp sh)
      (shadowBind2C (liftAuthPrim1 (ckRecvPreLegC S F false) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))).isSome = true ∧
    (evalCompCk 30000 true false (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ sh)
      (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap
          (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))))).isSome = true ∧
    (evalCompCk 30000 true false (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) sh)
      (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap
          (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))))).isSome = true ∧
    (evalCompCk 30000 true false (.cons (t := .unit) () sh)
      (shadowArmC (.ret (.pair aNoneAtomicE .v1)))).isSome = true ∧
    (evalCompCk 30000 true false (.cons (t := PB 32) ⟨0, 1, 0, 0, 0, 0⟩ sh)
      (shadowArmC (ckBaseArmC S fun fhst sk => registerFixedKB fhst sk))).isSome = true := by
  intro sh
  exact ⟨(ck_baseArm_ok S (arg := .nat) LN.lit0 (fun fhst u => initPrin1KeyFixedKB F fhst u) (cert_b1 F)).1,
    (ck_baseArm_ok S (arg := .nat) LN.lit0 (fun fhst u => corruptFixedKB F fhst u) (cert_b2 F)).1,
    (ck_baseArm_ok S (arg := .prod .nat .nat) (LN.lit0, LN.lit0) (fun fhst x => genSpkFixedKB F fhst x) (cert_b3 F)).1,
    (ck_baseArm_ok S (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) (fun fhst x => genOpkFixedKB F fhst x) (cert_b4 F)).1,
    (ck_sendRecvArm_ok S F ckSendQShp (ckSendPreLegC S F true) (cert_send S F true)).1,
    (ck_sendRecvArm_ok S F ckSendQShp (ckSendPreLegC S F false) (cert_send S F false)).1,
    (ck_sendRecvArm_ok S F ckRecvQShp (ckRecvPreLegC S F true) (cert_recv S F true)).1,
    (ck_sendRecvArm_ok S F ckRecvQShp (ckRecvPreLegC S F false) (cert_recv S F false)).1,
    cert_ro1_T S F, cert_ro2_T S F, (ck_arm11_ok S).1,
    (ck_baseArm_ok S (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩ (fun fhst sk => registerFixedKB fhst sk) cert_b12).1⟩

@[expose] def CkArmStepCert {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig} (sa : TyCk a) (sh : EnvCkShp Γ)
    (arm : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) (.prod authRT CkStTy)) : Prop :=
  ∃ o, evalCompCk 932068 false false (.cons sa sh) arm = some o ∧
    tyCkStepStB authRT o.1 ckRespShp = true ∧ tyCkStepStB CkStTy o.2 ckStShp = true

theorem ck_handle_per_arm_ok (S : Setup) (F : AuthKindFuels) :
    let sh : EnvCkShp [CkStTy, (authCodec S).Q] := .cons ckStShp (.cons (ckQShp S) .nil)
    CkArmStepCert (a := .nat) LN.lit0 sh
      (shadowArmC (ckBaseArmC S fun fhst u => initPrin1KeyFixedKB F fhst u)) ∧
    CkArmStepCert (a := .nat) LN.lit0 sh
      (shadowArmC (ckBaseArmC S fun fhst u => corruptFixedKB F fhst u)) ∧
    CkArmStepCert (a := .prod .nat .nat) (LN.lit0, LN.lit0) sh
      (shadowArmC (ckBaseArmC S fun fhst x => genSpkFixedKB F fhst x)) ∧
    CkArmStepCert (a := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) sh
      (shadowArmC (ckBaseArmC S fun fhst x => genOpkFixedKB F fhst x)) ∧
    CkArmStepCert ckSendQShp sh
      (shadowBind2C (liftAuthPrim1 (ckSendPreLegC S F true) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))) ∧
    CkArmStepCert ckSendQShp sh
      (shadowBind2C (liftAuthPrim1 (ckSendPreLegC S F false) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))) ∧
    CkArmStepCert ckRecvQShp sh
      (shadowBind2C (liftAuthPrim1 (ckRecvPreLegC S F true) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))) ∧
    CkArmStepCert ckRecvQShp sh
      (shadowBind2C (liftAuthPrim1 (ckRecvPreLegC S F false) (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))) ∧
    CkArmStepCert (a := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ sh
      (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap
          (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))) ∧
    CkArmStepCert (a := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) sh
      (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap
          (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))) ∧
    CkArmStepCert (a := .unit) () sh (shadowArmC (.ret (.pair aNoneAtomicE .v1))) ∧
    CkArmStepCert (a := PB 32) ⟨0, 1, 0, 0, 0, 0⟩ sh
      (shadowArmC (ckBaseArmC S fun fhst sk => registerFixedKB fhst sk)) := by
  intro sh
  obtain ⟨o9, ho9, _, hr9, hs9⟩ := ck_ro1_ok S F
  obtain ⟨o10, ho10, _, hr10, hs10⟩ := ck_ro2_ok S F
  exact ⟨(ck_baseArm_ok S (arg := .nat) LN.lit0 (fun fhst u => initPrin1KeyFixedKB F fhst u) (cert_b1 F)).2,
    (ck_baseArm_ok S (arg := .nat) LN.lit0 (fun fhst u => corruptFixedKB F fhst u) (cert_b2 F)).2,
    (ck_baseArm_ok S (arg := .prod .nat .nat) (LN.lit0, LN.lit0) (fun fhst x => genSpkFixedKB F fhst x) (cert_b3 F)).2,
    (ck_baseArm_ok S (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) (fun fhst x => genOpkFixedKB F fhst x) (cert_b4 F)).2,
    (ck_sendRecvArm_ok S F ckSendQShp (ckSendPreLegC S F true) (cert_send S F true)).2,
    (ck_sendRecvArm_ok S F ckSendQShp (ckSendPreLegC S F false) (cert_send S F false)).2,
    (ck_sendRecvArm_ok S F ckRecvQShp (ckRecvPreLegC S F true) (cert_recv S F true)).2,
    (ck_sendRecvArm_ok S F ckRecvQShp (ckRecvPreLegC S F false) (cert_recv S F false)).2,
    ⟨o9, ho9, hr9, hs9⟩, ⟨o10, ho10, hr10, hs10⟩, (ck_arm11_ok S).2,
    (ck_baseArm_ok S (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩ (fun fhst sk => registerFixedKB fhst sk) cert_b12).2⟩

end ReflectiveBounds

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a
