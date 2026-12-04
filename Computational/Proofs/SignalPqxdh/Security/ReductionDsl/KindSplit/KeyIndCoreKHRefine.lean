/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndCoreSim

/-!
# Refinement of the Hoisted `KemShCr` Arm Helpers (E8 lane A1)

Under `primElim0 P`, the `KeyIndCoreKH` helpers (`koskBundleOkHC`, `koskSenderOkHC`,
`checkSigsHC`, `preCheckHC`, `tryPauseHC`) agree with their `KeyIndCore`/`KeyIndSigKem`
originals when the supplied `pow8` values are `P.pow8` of the wire keys and the state is related
by `liftSt P`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface B bundleT sidT)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v bindV letV caseOptV keyIndStateTy qPow8 findHonestC findHonestHC isGameSpkC
  isGameSpkHC isGameOpkC isGameOpkHC stPrin stSpks stOpks stSess stAdv seSid sidEq eAny eFind
  eqB natEq orE isSomeE isAdvRegC koskBundleOkC koskSenderOkC preCheckC checkSigsC
  resolveSigPkC resolveSigPkHC qSigVerify principalEntryTy encEC encKEM consB buSpkB buPqspkB eLet eLet2
  shcrStTy initQTy scBase scCnt scSIdx initGuardE initSidE tryPauseC SCS sBytes32 qKemEncaps
  qX25519 qX25519Base getDBytes optSnd eCaseOpt buildSecretsE honestPeerC honestPeerHC checkProvC
  checkProvHC findMV partnerC partnerHC sDrKey96 bundleP8C optFst rs
  rInitUnfresh shcrFinE scUpd scIR pauseTy accQTy hdIkAPk qHdr
  eqU32 u32OfNat qJ qK qO optU32Eq lenB nat2Eq nat3Eq qKJO stUsedN stUsedO stKyb kyberCheckE
  acceptKeysC qKemDecaps eMap accInpTy aiIkSk aiSpkSk aiOpkSk aiPqSk aiReplay aiHdr qIsCanonical
  qHkdfDerive96 guardE nonZero32 dhOptNZ kyberEq recordRespC recordRespHC keyIndRespEntryTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  liftSe liftSt v_eval_cons' v_zero_eval' qPow8_eval_elim findHonest_refine isGameSpk_refine
  isGameOpk_refine resolveSigPk_refine bundleP8_elim honestPeer_refine checkProv_refine partner_refine
  simulateQ_findML findML_congr findML_map recordResp_refine)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (
  koskBundleOkHC koskSenderOkHC preCheckHC checkSigsHC tryPauseHC shcrInitiatePreRoCH
  initFinishPostRoCH shcrInitiatePostRoCH shcrResumePostRoCH
  coreAcceptPreRoCH shcrAcceptPreRoCH shcrAcceptPostRoCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  initFinishPreRoC initFinishPostRoC shcrInitiatePreRoC shcrInitiatePostRoC shcrResumePostRoC
  shcrInitMidTy shcrAccMidTy coreAcceptPreRoC roListLegacyTy shcrAcceptPreRoC shcrAcceptPostRoC)

section Helpers

variable (P : Primitives) (S : _root_.SignalPqxdh.Setup) (K : Nat) {Δ Δ' : List PT}

/-! ## `liftSt` component facts -/

theorem stPrin_lift (e : Expr pqxdhOps Δ keyIndStateTy) (e' : Expr pqxdhOps Δ' keyIndStateTy)
    (env : Env Δ) (env' : Env Δ') (h : e'.eval env' = liftSt P (e.eval env)) :
    (stPrin e).eval env = (stPrin e').eval env' := by
  simp only [Expr.eval, h, liftSt]

theorem stSpks_lift (e : Expr pqxdhOps Δ keyIndStateTy) (e' : Expr pqxdhOps Δ' keyIndStateTy)
    (env : Env Δ) (env' : Env Δ') (h : e'.eval env' = liftSt P (e.eval env)) :
    (stSpks e).eval env = (stSpks e').eval env' := by
  simp only [Expr.eval, h, liftSt]

theorem stOpks_lift (e : Expr pqxdhOps Δ keyIndStateTy) (e' : Expr pqxdhOps Δ' keyIndStateTy)
    (env : Env Δ) (env' : Env Δ') (h : e'.eval env' = liftSt P (e.eval env)) :
    (stOpks e).eval env = (stOpks e').eval env' := by
  simp only [Expr.eval, h, liftSt]

theorem stAdv_lift (e : Expr pqxdhOps Δ keyIndStateTy) (e' : Expr pqxdhOps Δ' keyIndStateTy)
    (env : Env Δ) (env' : Env Δ') (h : e'.eval env' = liftSt P (e.eval env)) :
    (stAdv e).eval env = (stAdv e').eval env' := by
  simp only [Expr.eval, h, liftSt]

/-! ## KOSK checks -/

theorem koskBundleOk_refine {Γ₁ Γ₂ Γ₁' Γ₃ Γ₄ Γ₅ : List PT}
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st' : Var Γ₁' keyIndStateTy) (ikP8 : Var Γ₃ (B 32)) (spkP8 : Var Γ₄ (B 32))
    (opkP8 : Var Γ₅ (.opt (B 32))) [Ext Γ₁' Δ'] [Ext Γ₃ Δ'] [Ext Γ₄ Δ'] [Ext Γ₅ Δ']
    (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hSpks : (stSpks (v st)).eval env = (stSpks (v st')).eval env')
    (hOpks : (stOpks (v st)).eval env = (stOpks (v st')).eval env')
    (hAdv : (stAdv (v st)).eval env = (stAdv (v st')).eval env')
    (hIk : (v ikP8).eval env' = P.pow8 ((v bu).eval env).1)
    (hSpk : (v spkP8).eval env' = P.pow8 ((v bu).eval env).2.2.1)
    (hOpk : (v opkP8).eval env' = ((v bu).eval env).2.2.2.2.1.map (fun o => P.pow8 o.2)) :
    simulateQ (primElim0 P) ((koskBundleOkC S K st bu).eval env) =
      simulateQ (primElim0 P) ((koskBundleOkHC S K st' ikP8 spkP8 opkP8).eval env') := by
  simp only [koskBundleOkC, koskBundleOkHC, isAdvRegC, letV, bindV, caseOptV, Comp.eval,
    pure_bind, simulateQ_bind]
  refine congr (congrArg (· >>= ·)
    (findHonest_refine P S K st st' _ _ _ _ (by exact hPrin) (by exact hIk))) (funext fun f => ?_)
  rw [qPow8_eval_elim, pure_bind, simulateQ_pure, pure_bind]
  refine congr (congrArg (· >>= ·)
    (isGameSpk_refine P S K st st' _ _ _ _ (by exact hSpks) (by exact hSpk)))
    (funext fun spkG => ?_)
  rw [qPow8_eval_elim, pure_bind, simulateQ_pure, pure_bind]
  have hOpk' := hOpk
  simp only [Expr.eval, v_eval_cons'] at hIk hSpk hOpk' hAdv ⊢
  rw [hOpk']
  cases ((v bu).eval env).2.2.2.2.1 with
  | none =>
    simp only [Option.map_none, orE, isSomeE, eAny, eqB, Expr.eval, v_eval_cons', v_zero_eval',
      hIk, hSpk, hAdv]
    rfl
  | some o =>
    simp only [Option.map_some, simulateQ_bind]
    refine congr (congrArg (· >>= ·)
      (isGameOpk_refine P S K st st' _ _ _ _ (by exact hOpks) ?hpk)) (funext fun opkG => ?_)
    case hpk => rfl
    rw [qPow8_eval_elim, pure_bind, simulateQ_pure, pure_bind]
    simp only [orE, isSomeE, eAny, eqB, Expr.eval, v_eval_cons', v_zero_eval', hIk, hSpk, hAdv]
    rfl

theorem koskSenderOk_refine {Γ₁ Γ₁' Γ₂ : List PT}
    (st : Var Γ₁ keyIndStateTy) [Ext Γ₁ Δ] (st' : Var Γ₁' keyIndStateTy) (ikP8 : Var Γ₂ (B 32))
    [Ext Γ₁' Δ'] [Ext Γ₂ Δ'] (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hAdv : (stAdv (v st)).eval env = (stAdv (v st')).eval env')
    (hIk : (v ikP8).eval env' = P.pow8 (ik.eval env)) :
    simulateQ (primElim0 P) ((koskSenderOkC S K st ik).eval env) =
      simulateQ (primElim0 P) ((koskSenderOkHC S K st' ikP8).eval env') := by
  simp only [koskSenderOkC, koskSenderOkHC, isAdvRegC, letV, bindV, Comp.eval, pure_bind,
    simulateQ_bind]
  refine congr (congrArg (· >>= ·)
    (findHonest_refine P S K st st' _ _ _ _ (by exact hPrin) (by exact hIk))) (funext fun f => ?_)
  rw [qPow8_eval_elim, pure_bind, simulateQ_pure, pure_bind]
  simp only [Expr.eval] at hIk hAdv
  simp only [orE, isSomeE, eAny, eqB, Expr.eval, v_eval_cons', v_zero_eval', hIk, hAdv]
  rfl

/-! ## Signature check and pre-check -/

theorem checkSigs_refine {Γ₁ Γ₂ Γ₁' Γ₂' Γ₃ : List PT}
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st' : Var Γ₁' keyIndStateTy) (bu' : Var Γ₂' bundleT) (ikP8 : Var Γ₃ (B 32))
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃ Δ'] (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hbu : (v bu').eval env' = (v bu).eval env)
    (hIk : (v ikP8).eval env' = P.pow8 ((v bu).eval env).1) :
    simulateQ (primElim0 P) ((checkSigsC S K st bu).eval env) =
      simulateQ (primElim0 P) ((checkSigsHC S K st' bu' ikP8).eval env') := by
  simp only [checkSigsC, checkSigsHC, bindV, Comp.eval, simulateQ_bind]
  refine congr (congrArg (· >>= ·)
    (resolveSigPk_refine P S K st st' ikP8 _ _ _ _ hPrin ?hEq (by exact hIk)))
    (funext fun spk => ?_)
  case hEq => simp only [Expr.eval, hbu]
  have hs1 : ∀ a : (B 32).denote, (buSpkB (v bu')).eval (Env.cons a env') =
      (buSpkB (v bu)).eval (Env.cons a env) := fun _ => by
    change (Expr.eval (v bu') env').2.2.1 = (Expr.eval (v bu) env).2.2.1
    rw [hbu]
  have hs2 : ∀ (a : (B 32).denote) (b : Ty.bool.denote),
      (buPqspkB (v bu')).eval (Env.cons b (Env.cons a env')) =
        (buPqspkB (v bu)).eval (Env.cons b (Env.cons a env)) := fun _ _ => by
    change (Expr.eval (v bu') env').2.2.2.2.2.2.1 = (Expr.eval (v bu) env).2.2.2.2.2.2.1
    rw [hbu]
  have hb1 : ∀ a : (B 32).denote,
      (v bu').eval (Env.cons a env') = (v bu).eval (Env.cons a env) := fun _ => hbu
  have hb2 : ∀ (a : (B 32).denote) (b : Ty.bool.denote),
      (v bu').eval (Env.cons b (Env.cons a env')) = (v bu).eval (Env.cons b (Env.cons a env)) :=
    fun _ _ => hbu
  simp only [Expr.eval] at hs1 hs2
  simp only [qSigVerify, Comp.eval, Expr.eval, encEC, encKEM, consB]
  refine congr (congrArg (· >>= ·) ?a) (funext fun x => congr (congrArg (· >>= ·) ?b) rfl)
  case a => erw [hs1 spk, hb1 spk]; rfl
  case b => erw [hs2 spk x, hb2 spk x]; rfl

theorem preCheck_refine {Γ₁ Γ₂ Γ₃ Γ₄ Γ₁' Γ₂' Γ₃' Γ₄' Γ₅ Γ₆ Γ₇ : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) (u : Var Γ₃ .nat) (bu : Var Γ₄ bundleT)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st' : Var Γ₁' keyIndStateTy) (sid' : Var Γ₂' sidT) (u' : Var Γ₃' .nat)
    (bu' : Var Γ₄' bundleT) (ikP8 : Var Γ₅ (B 32)) (spkP8 : Var Γ₆ (B 32))
    (opkP8 : Var Γ₇ (.opt (B 32)))
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₄' Δ'] [Ext Γ₅ Δ'] [Ext Γ₆ Δ'] [Ext Γ₇ Δ']
    (env : Env Δ) (env' : Env Δ')
    (hSid : (eAny K (stSess (v st)) fun e => sidEq (seSid (v e)) (v sid)).eval env =
      (eAny K (stSess (v st')) fun e => sidEq (seSid (v e)) (v sid')).eval env')
    (hU : (eFind K (stPrin (v st)) fun e => natEq (.fst (v e)) (v u)).eval env =
      (eFind K (stPrin (v st')) fun e => natEq (.fst (v e)) (v u')).eval env')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hSpks : (stSpks (v st)).eval env = (stSpks (v st')).eval env')
    (hOpks : (stOpks (v st)).eval env = (stOpks (v st')).eval env')
    (hAdv : (stAdv (v st)).eval env = (stAdv (v st')).eval env')
    (hIk : (v ikP8).eval env' = P.pow8 ((v bu).eval env).1)
    (hSpk : (v spkP8).eval env' = P.pow8 ((v bu).eval env).2.2.1)
    (hOpk : (v opkP8).eval env' = ((v bu).eval env).2.2.2.2.1.map (fun o => P.pow8 o.2)) :
    simulateQ (primElim0 P) ((preCheckC S K st sid u bu).eval env) =
      simulateQ (primElim0 P)
        ((preCheckHC S K st' sid' u' bu' ikP8 spkP8 opkP8).eval env') := by
  simp only [preCheckC, preCheckHC, bindV, caseOptV, Comp.eval]
  rw [hSid, hU]
  split
  · rfl
  · split
    · rfl
    · simp only [simulateQ_bind]
      refine congr (congrArg (· >>= ·)
        (koskBundleOk_refine P S K st bu st' ikP8 spkP8 opkP8 _ _ (by exact hPrin)
          (by exact hSpks) (by exact hOpks) (by exact hAdv) (by exact hIk) (by exact hSpk)
          (by exact hOpk))) (funext fun ok => ?_)
      rfl

/-! ## Session-id freshness check under `liftSt` -/

theorem sidEq_congr {Γ Γ' : List PT} (a b : Expr pqxdhOps Γ sidT) (a' b' : Expr pqxdhOps Γ' sidT)
    (ρ : Env Γ) (ρ' : Env Γ') (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (sidEq a' b').eval ρ' = (sidEq a b).eval ρ := by
  simp only [sidEq, eLet2, eLet, Expr.eval, ha, hb]
  rfl

theorem sessSidAny_lift {Γ₁ Γ₂ Γ₁' Γ₂' : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st' : Var Γ₁' keyIndStateTy) (sid' : Var Γ₂' sidT) [Ext Γ₁' Δ'] [Ext Γ₂' Δ']
    (env : Env Δ) (env' : Env Δ')
    (hst : (v st').eval env' = liftSt P ((v st).eval env))
    (hsid : (v sid').eval env' = (v sid).eval env) :
    (eAny K (stSess (v st)) fun e => sidEq (seSid (v e)) (v sid)).eval env =
      (eAny K (stSess (v st')) fun e => sidEq (seSid (v e)) (v sid')).eval env' := by
  simp only [eAny, Expr.eval, hst, liftSt, ← List.map_take, List.any_map]
  refine congrArg _ (funext fun e => ?_)
  refine (sidEq_congr _ _ _ _ (Env.cons e env) (Env.cons (liftSe P e) env') rfl ?_).symm
  exact hsid

theorem prinFind_congr {Γ₁ Γ₂ Γ₁' Γ₂' : List PT}
    (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st' : Var Γ₁' keyIndStateTy) (u' : Var Γ₂' .nat) [Ext Γ₁' Δ'] [Ext Γ₂' Δ']
    (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hu : (v u').eval env' = (v u).eval env) :
    (eFind K (stPrin (v st)) fun e => natEq (.fst (v e)) (v u)).eval env =
      (eFind K (stPrin (v st')) fun e => natEq (.fst (v e)) (v u')).eval env' := by
  have hu' : ∀ e : (Ty.prod .nat principalEntryTy).denote,
      (v u').eval (Env.cons e env') = (v u).eval (Env.cons e env) := fun _ => hu
  simp only [Expr.eval] at hPrin
  simp only [eFind, natEq, Expr.eval, hPrin]
  refine congrArg (List.find? · _) (funext fun e => ?_)
  erw [hu' e]
  rfl

/-! ## `tryPause` -/

theorem tryPause_refine (opk : Bool) {Γ₁ Γ₂ Γ₁' Γ₂' : List PT}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s' : Var Γ₁' shcrStTy) (x' : Var Γ₂' initQTy) [Ext Γ₁' Δ'] [Ext Γ₂' Δ']
    (env : Env Δ) (env' : Env Δ')
    (hst : (scBase (v s')).eval env' = liftSt P ((scBase (v s)).eval env))
    (hCnt : (scCnt (v s')).eval env' = (scCnt (v s)).eval env)
    (hSIdx : (scSIdx (v s')).eval env' = (scSIdx (v s)).eval env)
    (hx : (v x').eval env' = (v x).eval env) :
    simulateQ (primElim0 P) ((tryPauseC S K opk s x).eval env) =
      simulateQ (primElim0 P) ((tryPauseHC S K opk s' x').eval env') := by
  have hG : (initGuardE opk (v x)).eval env = (initGuardE opk (v x')).eval env' := by
    cases opk
    · simp only [initGuardE, Bool.false_eq_true, ↓reduceIte, isSomeE, Expr.eval, hx]
    · simp only [initGuardE, ↓reduceIte, isSomeE, Expr.eval, hx]
  have hSid : (initSidE opk (v x')).eval env' = (initSidE opk (v x)).eval env := by
    cases opk
    · simp only [initSidE, Bool.false_eq_true, ↓reduceIte, Expr.eval, hx]
    · simp only [initSidE, ↓reduceIte, Expr.eval, hx]
  simp only [tryPauseC, tryPauseHC, letV, bindV, caseOptV, Comp.eval]
  rw [hG]
  split
  · rfl
  · simp only [simulateQ_bind, pure_bind]
    rw [bundleP8_elim, pure_bind]
    refine congr (congrArg (· >>= ·)
      (preCheck_refine P S K _ _ _ _ _ _ _ _ _ _ _ _ _ ?hSid ?hU ?hPrin ?hSpks ?hOpks ?hAdv
        ?hIk ?hSpk ?hOpk)) (funext fun pc => ?_)
    case hSid =>
      cases opk <;> exact sessSidAny_lift P K _ _ _ _ _ _ (by exact hst) (by exact hSid)
    case hU =>
      refine prinFind_congr K _ _ _ _ _ _ (stPrin_lift P _ _ _ _ hst) ?_
      show ((v x').eval env').1 = ((v x).eval env).1
      rw [hx]
    case hPrin => exact stPrin_lift P _ _ _ _ hst
    case hSpks => exact stSpks_lift P _ _ _ _ hst
    case hOpks => exact stOpks_lift P _ _ _ _ hst
    case hAdv => exact stAdv_lift P _ _ _ _ hst
    case hIk =>
      show P.pow8 (((v x').eval env').2.2).1 = P.pow8 (((v x).eval env).2.2).1
      rw [hx]
    case hSpk =>
      show P.pow8 (((v x').eval env').2.2).2.2.1 = P.pow8 (((v x).eval env).2.2).2.2.1
      rw [hx]
    case hOpk =>
      show (((v x').eval env').2.2).2.2.2.2.1.map (fun o => P.pow8 o.2) =
        (((v x).eval env).2.2).2.2.2.2.1.map (fun o => P.pow8 o.2)
      rw [hx]
    cases pc with
    | none => rfl
    | some uE =>
      simp only [v_zero_eval', simulateQ_bind]
      refine congr (congrArg (· >>= ·)
        (checkSigs_refine P S K _ _ _ _ _ _ _ ?hPrin2 ?hbu ?hIk2)) (funext fun ok => ?_)
      case hPrin2 => exact stPrin_lift P _ _ _ _ hst
      case hbu =>
        show ((v x').eval env').2.2 = ((v x).eval env).2.2
        rw [hx]
      case hIk2 =>
        show P.pow8 (((v x').eval env').2.2).1 = P.pow8 (((v x).eval env).2.2).1
        rw [hx]
      simp only [Expr.eval] at hCnt hSIdx
      cases opk <;> simp only [initSidE, Bool.false_eq_true, ↓reduceIte, natEq, Expr.eval,
        v_eval_cons', v_zero_eval', hx, hCnt, hSIdx] <;> rfl

end Helpers

/-! ## State lifts for the `KemShCr` arm state -/

/-- `liftSt` on the base of a `shcrStTy` value. -/
@[expose] def liftSc (P : Primitives) (s : shcrStTy.denote) : shcrStTy.denote := (liftSt P s.1, s.2)

/-- `liftSc` on the state half of an arm result. -/
@[expose] def liftScs (P : Primitives) (r : SCS.denote) : SCS.denote := (r.1, liftSc P r.2)

section Arms

variable (P : Primitives) (S : _root_.SignalPqxdh.Setup) (K : Nat)

theorem initFinishPreRo_congr {Δ Δ' Γ₁ Γ₂ Γ₃ Γ₄ Γ₁' Γ₂' Γ₃' Γ₄' : List PT}
    (bu : Var Γ₁ bundleT) (uE : Var Γ₂ (.prod .nat principalEntryTy)) (ekSk : Var Γ₃ (B 32))
    (sc : Var Γ₄ (.prod (B 32) (B 1568))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (bu' : Var Γ₁' bundleT) (uE' : Var Γ₂' (.prod .nat principalEntryTy)) (ekSk' : Var Γ₃' (B 32))
    (sc' : Var Γ₄' (.prod (B 32) (B 1568))) [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₄' Δ']
    (env : Env Δ) (env' : Env Δ')
    (hbu : (v bu').eval env' = (v bu).eval env) (huE : (v uE').eval env' = (v uE).eval env)
    (hek : (v ekSk').eval env' = (v ekSk).eval env) (hsc : (v sc').eval env' = (v sc).eval env) :
    (initFinishPreRoC bu uE ekSk sc).eval env = (initFinishPreRoC bu' uE' ekSk' sc').eval env' := by
  simp only [initFinishPreRoC, bindV, qX25519Base, qX25519, Comp.eval, Expr.eval, v_eval_cons',
    v_zero_eval', getDBytes, optSnd, eCaseOpt, buildSecretsE, eLet2, eLet]
  rw [hbu, huE, hek, hsc]
  erw [hek]
  rfl

abbrev preSV : Var [shcrStTy, initQTy] shcrStTy := .zero
abbrev preXV : Var [shcrStTy, initQTy] initQTy := .succ .zero

theorem shcrInitiatePreRo_refine (opk : Bool) (env env' : Env [shcrStTy, initQTy])
    (hs : (v preSV).eval env' = liftSc P ((v preSV).eval env))
    (hx : (v preXV).eval env' = (v preXV).eval env) :
    Sum.map (liftScs P) id <$> simulateQ (primElim0 P) ((shcrInitiatePreRoC S K opk).eval env) =
      simulateQ (primElim0 P) ((shcrInitiatePreRoCH S K opk).eval env') := by
  have hG : (initGuardE opk (v preXV)).eval env = (initGuardE opk (v preXV)).eval env' := by
    cases opk
    · simp only [initGuardE, Bool.false_eq_true, ↓reduceIte, isSomeE, Expr.eval]
      erw [hx]
    · simp only [initGuardE, ↓reduceIte, isSomeE, Expr.eval]
      erw [hx]
  have hSid : (initSidE opk (v preXV)).eval env' = (initSidE opk (v preXV)).eval env := by
    cases opk
    · simp only [initSidE, Bool.false_eq_true, ↓reduceIte, Expr.eval]
      erw [hx]
    · simp only [initSidE, ↓reduceIte, Expr.eval]
      erw [hx]
  have hst : (scBase (v preSV)).eval env' = liftSt P ((scBase (v preSV)).eval env) := by
    simp only [Expr.eval]
    erw [hs]
    rfl
  simp only [shcrInitiatePreRoC, shcrInitiatePreRoCH, letV, bindV, caseOptV, Comp.eval]
  rw [hG]
  split
  · simp only [simulateQ_pure, map_pure, Expr.eval]
    erw [hs]
    rfl
  · simp only [simulateQ_bind, pure_bind, map_bind]
    rw [bundleP8_elim, pure_bind]
    refine congr (congrArg (· >>= ·)
      (preCheck_refine P S K _ _ _ _ _ _ _ _ _ _ _ _ _ ?hSid ?hU ?hPrin ?hSpks ?hOpks ?hAdv
        ?hIk ?hSpk ?hOpk)) (funext fun pc => ?_)
    case hSid =>
      cases opk <;> exact sessSidAny_lift P K _ _ _ _ _ _ (by exact hst) (by exact hSid)
    case hU =>
      refine prinFind_congr K _ _ _ _ _ _ (stPrin_lift P _ _ _ _ hst) ?_
      show ((v preXV).eval env').1 = ((v preXV).eval env).1
      rw [hx]
    case hPrin => exact stPrin_lift P _ _ _ _ hst
    case hSpks => exact stSpks_lift P _ _ _ _ hst
    case hOpks => exact stOpks_lift P _ _ _ _ hst
    case hAdv => exact stAdv_lift P _ _ _ _ hst
    case hIk =>
      show P.pow8 (((v preXV).eval env').2.2).1 = P.pow8 (((v preXV).eval env).2.2).1
      rw [hx]
    case hSpk =>
      show P.pow8 (((v preXV).eval env').2.2).2.2.1 = P.pow8 (((v preXV).eval env).2.2).2.2.1
      rw [hx]
    case hOpk =>
      show (((v preXV).eval env').2.2).2.2.2.2.1.map (fun o => P.pow8 o.2) =
        (((v preXV).eval env).2.2).2.2.2.2.1.map (fun o => P.pow8 o.2)
      rw [hx]
    cases pc with
    | none =>
      simp only [v_zero_eval', simulateQ_pure, map_pure, Expr.eval]
      erw [hs]
      rfl
    | some uE =>
      simp only [v_zero_eval', simulateQ_bind, map_bind]
      refine congr (congrArg (· >>= ·) rfl) (funext fun ekSk => ?_)
      refine congr (congrArg (· >>= ·) rfl) (funext fun coins => ?_)
      refine congr (congrArg (· >>= ·)
        (checkSigs_refine P S K _ _ _ _ _ _ _ ?hPrin2 ?hbu ?hIk2)) (funext fun ok => ?_)
      case hPrin2 => exact stPrin_lift P _ _ _ _ hst
      case hbu =>
        show ((v preXV).eval env').2.2 = ((v preXV).eval env).2.2
        rw [hx]
      case hIk2 =>
        show P.pow8 (((v preXV).eval env').2.2).1 = P.pow8 (((v preXV).eval env).2.2).1
        rw [hx]
      cases ok
      · simp only [Expr.eval, v_zero_eval', Bool.not_false, ↓reduceIte, simulateQ_pure, map_pure,
          v_eval_cons']
        erw [hs]
        rfl
      · simp only [Expr.eval, v_zero_eval', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          simulateQ_bind, map_bind]
        refine congr (congrArg (· >>= ·) ?_) (funext fun enc => ?_)
        · simp only [qKemEncaps, Comp.eval, Expr.eval, v_eval_cons', v_zero_eval']
          erw [hx]
        cases enc with
        | none =>
          simp only [v_zero_eval', simulateQ_pure, map_pure, v_eval_cons']
          erw [hs]
          rfl
        | some sc =>
          simp only [simulateQ_bind, map_bind]
          refine congr (congrArg (· >>= ·) (congrArg (simulateQ (primElim0 P))
            (initFinishPreRo_congr _ _ _ _ _ _ _ _ _ _ ?a rfl rfl rfl)))
            (funext fun sp => ?_)
          case a =>
            show ((v preXV).eval env').2.2 = ((v preXV).eval env).2.2
            rw [hx]
          simp only [simulateQ_pure, map_pure, Sum.map_inr, id]
          cases opk <;> simp only [initSidE, ↓reduceIte, Bool.false_eq_true, Expr.eval,
            v_eval_cons', v_zero_eval'] <;> erw [hx]

theorem initFinishPostRo_refine
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Γ₉ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) (bu : Var Γ₃ bundleT)
    (uE : Var Γ₄ (.prod .nat principalEntryTy)) (ekSk : Var Γ₅ (B 32))
    (sc : Var Γ₆ (.prod (B 32) (B 1568))) (ekPk : Var Γ₇ (B 32))
    (dk : Var Γ₈ _root_.SignalPqxdh.LegacyCosted.drKeyT) (roNew : Var Γ₉ roListLegacyTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ] [Ext Γ₉ Δ] (env env' : Env Δ)
    (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hsid : (v sid).eval env' = (v sid).eval env) (hbu : (v bu).eval env' = (v bu).eval env)
    (huE : (v uE).eval env' = (v uE).eval env) (hek : (v ekSk).eval env' = (v ekSk).eval env)
    (hsc : (v sc).eval env' = (v sc).eval env) (hekPk : (v ekPk).eval env' = (v ekPk).eval env)
    (hdk : (v dk).eval env' = (v dk).eval env) (hro : (v roNew).eval env' = (v roNew).eval env) :
    (fun r => (r.1, liftSt P r.2)) <$>
        simulateQ (primElim0 P) ((initFinishPostRoC S K st sid bu uE ekSk sc ekPk dk roNew).eval env) =
      simulateQ (primElim0 P)
        ((initFinishPostRoCH S K st sid bu uE ekSk sc ekPk dk roNew).eval env') := by
  simp only [initFinishPostRoC, initFinishPostRoCH, letV, bindV, caseOptV, findMV, Comp.eval,
    simulateQ_bind, simulateQ_pure, pure_bind, map_bind]
  rw [bundleP8_elim, pure_bind]
  refine congr (congrArg (· >>= ·) (honestPeer_refine P S K st st _ _ _ _
    (stPrin_lift P _ _ _ _ (by exact hst)) ?hIk)) (funext fun hp => ?_)
  case hIk =>
    show P.pow8 ((v bu).eval env').1 = P.pow8 ((v bu).eval env).1
    rw [hbu]
  refine congr (congrArg (· >>= ·) (checkProv_refine P S K st bu st bu _ _ _ _ _
    (stPrin_lift P _ _ _ _ (by exact hst)) (stSpks_lift P _ _ _ _ (by exact hst))
    (stOpks_lift P _ _ _ _ (by exact hst)) (by exact hbu) ?hIk2 ?hSpk2 ?hOpk2))
    (funext fun prov => ?_)
  case hIk2 =>
    show P.pow8 ((v bu).eval env').1 = P.pow8 ((v bu).eval env).1
    rw [hbu]
  case hSpk2 =>
    show P.pow8 ((v bu).eval env').2.2.1 = P.pow8 ((v bu).eval env).2.2.1
    rw [hbu]
  case hOpk2 =>
    show ((v bu).eval env').2.2.2.2.1.map (fun o => P.pow8 o.2) =
      ((v bu).eval env).2.2.2.2.1.map (fun o => P.pow8 o.2)
    rw [hbu]
  refine congr (congrArg (· >>= ·) ?find) (funext fun found => ?_)
  case find =>
    simp only [simulateQ_findML]
    refine congr (congrArg _ (funext fun r => ?_)) (congrArg (List.take _) ?_)
    · refine partner_refine P _ _ _ _ _ _ ?hs rfl
      simp only [Expr.eval, v_eval_cons', v_zero_eval', liftSe, hsid, hbu, hek, hdk, huE, hekPk,
        hsc, optSnd, optFst, eCaseOpt, isSomeE]
      cases ((v bu).eval env).2.2.2.2.1 <;> rfl
    · exact (congrArg (fun s => s.2.2.2.2.2.1) hst).symm
  refine congr (congrArg (· >>= ·) ?drr) (funext fun drr => ?_)
  case drr => cases found <;> rfl
  refine congr (congrArg (· >>= ·) (findHonest_refine P S K st st _ _ _ _
    (stPrin_lift P _ _ _ _ (by exact hst)) ?hIk3)) (funext fun fh => ?_)
  case hIk3 =>
    show P.pow8 ((v bu).eval env').1 = P.pow8 ((v bu).eval env).1
    rw [hbu]
  simp only [map_pure]
  refine congrArg pure ?_
  simp only [rs, Expr.eval, v_eval_cons', v_zero_eval', liftSt, liftSe, hsid, hbu, hek, hdk, huE,
    hekPk, hsc, hro, hst, optSnd, optFst, eCaseOpt, isSomeE, List.map_cons]
  cases fh
  · simp only [rInitUnfresh, Expr.eval, v_eval_cons', v_zero_eval', hdk]
    cases ((v bu).eval env).2.2.2.2.1 <;> rfl
  · cases ((v bu).eval env).2.2.2.2.1 <;> rfl

/-- Bind form of `initFinishPostRo_refine`, for use under a continuation. -/
theorem initFinishPostRo_refine_bind
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Γ₉ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) (bu : Var Γ₃ bundleT)
    (uE : Var Γ₄ (.prod .nat principalEntryTy)) (ekSk : Var Γ₅ (B 32))
    (sc : Var Γ₆ (.prod (B 32) (B 1568))) (ekPk : Var Γ₇ (B 32))
    (dk : Var Γ₈ _root_.SignalPqxdh.LegacyCosted.drKeyT) (roNew : Var Γ₉ roListLegacyTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ] [Ext Γ₉ Δ] (env env' : Env Δ)
    (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hsid : (v sid).eval env' = (v sid).eval env) (hbu : (v bu).eval env' = (v bu).eval env)
    (huE : (v uE).eval env' = (v uE).eval env) (hek : (v ekSk).eval env' = (v ekSk).eval env)
    (hsc : (v sc).eval env' = (v sc).eval env) (hekPk : (v ekPk).eval env' = (v ekPk).eval env)
    (hdk : (v dk).eval env' = (v dk).eval env) (hro : (v roNew).eval env' = (v roNew).eval env)
    {β : Type} (k k' : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.RS).denote →
      OracleComp _root_.SignalPqxdh.PrimBaseSpec β)
    (hk : ∀ r, k r = k' (r.1, liftSt P r.2)) :
    simulateQ (primElim0 P) ((initFinishPostRoC S K st sid bu uE ekSk sc ekPk dk roNew).eval env)
        >>= k =
      simulateQ (primElim0 P)
        ((initFinishPostRoCH S K st sid bu uE ekSk sc ekPk dk roNew).eval env') >>= k' := by
  rw [← initFinishPostRo_refine P S K st sid bu uE ekSk sc ekPk dk roNew env env' hst hsid hbu
    huE hek hsc hekPk hdk hro, bind_map_left]
  exact congrArg _ (funext hk)

abbrev postDkV : Var [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrInitMidTy,
  shcrStTy] _root_.SignalPqxdh.LegacyCosted.drKeyT := .zero
abbrev postRoV : Var [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrInitMidTy,
  shcrStTy] roListLegacyTy := .succ .zero
abbrev postMidV : Var [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrInitMidTy,
  shcrStTy] shcrInitMidTy := .succ (.succ .zero)
abbrev postSV : Var [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrInitMidTy,
  shcrStTy] shcrStTy := .succ (.succ (.succ .zero))

theorem shcrInitiatePostRo_refine
    (env env' : Env [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrInitMidTy,
      shcrStTy])
    (hs : (v postSV).eval env' = liftSc P ((v postSV).eval env))
    (hdk : (v postDkV).eval env' = (v postDkV).eval env)
    (hro : (v postRoV).eval env' = (v postRoV).eval env)
    (hmid : (v postMidV).eval env' = (v postMidV).eval env) :
    liftScs P <$> simulateQ (primElim0 P) ((shcrInitiatePostRoC S K).eval env) =
      simulateQ (primElim0 P) ((shcrInitiatePostRoCH S K).eval env') := by
  simp only [shcrInitiatePostRoC, shcrInitiatePostRoCH, letV, bindV, Comp.eval, simulateQ_bind,
    simulateQ_pure, pure_bind, map_bind]
  refine initFinishPostRo_refine_bind P S K _ _ _ _ _ _ _ _ _ _ _
    ?hst ?hsid ?hbu ?huE ?hek ?hsc ?hekPk ?hdk ?hro _ _ (fun r => ?_)
  case hst =>
    show ((v postSV).eval env').1 = liftSt P ((v postSV).eval env).1
    rw [hs]
    rfl
  case hsid =>
    show ((v postMidV).eval env').2.1 = ((v postMidV).eval env).2.1
    rw [hmid]
  case hbu =>
    show ((v postMidV).eval env').2.2.1 = ((v postMidV).eval env).2.2.1
    rw [hmid]
  case huE =>
    show ((v postMidV).eval env').2.2.2.1 = ((v postMidV).eval env).2.2.2.1
    rw [hmid]
  case hek =>
    show ((v postMidV).eval env').2.2.2.2.1 = ((v postMidV).eval env).2.2.2.2.1
    rw [hmid]
  case hsc =>
    show ((v postMidV).eval env').2.2.2.2.2.1 = ((v postMidV).eval env).2.2.2.2.2.1
    rw [hmid]
  case hekPk =>
    show ((v postMidV).eval env').2.2.2.2.2.2 = ((v postMidV).eval env).2.2.2.2.2.2
    rw [hmid]
  case hdk => exact hdk
  case hro => exact hro
  rw [map_pure]
  refine congrArg pure ?_
  simp only [shcrFinE, liftScs, liftSc, Expr.eval, v_eval_cons', v_zero_eval']
  erw [hs, hmid]
  rfl

abbrev ResCtx : List PT :=
  [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, .prod (B 32) (B 32), shcrStTy, pauseTy,
   .prod (B 32) (B 1568)]
abbrev resDkV : Var ResCtx _root_.SignalPqxdh.LegacyCosted.drKeyT := .zero
abbrev resRoV : Var ResCtx roListLegacyTy := .succ .zero
abbrev resEpV : Var ResCtx (.prod (B 32) (B 32)) := .succ (.succ .zero)
abbrev resSV : Var ResCtx shcrStTy := .succ (.succ (.succ .zero))
abbrev resDV : Var ResCtx pauseTy := .succ (.succ (.succ (.succ .zero)))
abbrev resScV : Var ResCtx (.prod (B 32) (B 1568)) := .succ (.succ (.succ (.succ (.succ .zero))))

theorem shcrResumePostRo_refine (env env' : Env ResCtx)
    (hs : (v resSV).eval env' = liftSc P ((v resSV).eval env))
    (hdk : (v resDkV).eval env' = (v resDkV).eval env)
    (hro : (v resRoV).eval env' = (v resRoV).eval env)
    (hep : (v resEpV).eval env' = (v resEpV).eval env)
    (hd : (v resDV).eval env' = (v resDV).eval env)
    (hsc : (v resScV).eval env' = (v resScV).eval env) :
    liftScs P <$> simulateQ (primElim0 P) ((shcrResumePostRoC S K).eval env) =
      simulateQ (primElim0 P) ((shcrResumePostRoCH S K).eval env') := by
  simp only [shcrResumePostRoC, shcrResumePostRoCH, letV, bindV, Comp.eval, simulateQ_bind,
    simulateQ_pure, pure_bind, map_bind]
  refine initFinishPostRo_refine_bind P S K _ _ _ _ _ _ _ _ _ _ _
    ?hst ?hsid ?hbu ?huE ?hek ?hsc ?hekPk ?hdk ?hro _ _ (fun r => ?_)
  case hst =>
    show ((v resSV).eval env').1 = liftSt P ((v resSV).eval env).1
    rw [hs]
    rfl
  case hsid =>
    show ((v resDV).eval env').1 = ((v resDV).eval env).1
    rw [hd]
  case hbu =>
    show ((v resDV).eval env').2.1 = ((v resDV).eval env).2.1
    rw [hd]
  case huE =>
    show ((v resDV).eval env').2.2 = ((v resDV).eval env).2.2
    rw [hd]
  case hek =>
    show ((v resEpV).eval env').1 = ((v resEpV).eval env).1
    rw [hep]
  case hsc => exact hsc
  case hekPk =>
    show ((v resEpV).eval env').2 = ((v resEpV).eval env).2
    rw [hep]
  case hdk => exact hdk
  case hro => exact hro
  rw [map_pure]
  refine congrArg pure ?_
  simp only [shcrFinE, liftScs, liftSc, Expr.eval, v_eval_cons', v_zero_eval']
  erw [hs, hd, hsc]
  rfl

/-- `acceptKeysC` depends on its environment only through its input value. -/
theorem acceptKeys_congr {Δ Δ' : List PT} (e : Expr pqxdhOps Δ accInpTy)
    (e' : Expr pqxdhOps Δ' accInpTy) (env : Env Δ) (env' : Env Δ')
    (h : e'.eval env' = e.eval env) :
    (acceptKeysC e).eval env = (acceptKeysC e').eval env' := by
  rw [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.acceptKeysC_eval,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.acceptKeysC_eval, h]

/-- `liftSt` on the state half of an accept mid value. -/
@[expose] def liftMid (P : Primitives) (m : shcrAccMidTy.denote) : shcrAccMidTy.denote :=
  (m.1, (liftSt P m.2.1, m.2.2))

theorem coreAcceptPreRo_refine (opk : Bool) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ accQTy) (env env' : Env Δ)
    (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hx : (v x).eval env' = (v x).eval env) :
    Option.map (liftMid P) <$> simulateQ (primElim0 P) ((coreAcceptPreRoC S K opk st x).eval env) =
      simulateQ (primElim0 P) ((coreAcceptPreRoCH S K opk st x).eval env') := by
  have hst' : env'.get (Ext.wk st) = liftSt P (env.get (Ext.wk st)) := hst
  have hx' : env'.get (Ext.wk x) = env.get (Ext.wk x) := hx
  cases opk
  · simp only [coreAcceptPreRoC, coreAcceptPreRoCH, Bool.false_eq_true, ↓reduceIte, Comp.eval,
      bindV, apply_ite (simulateQ (primElim0 P)), simulateQ_bind]
    rw [qPow8_eval_elim, pure_bind]
    rw [← koskSenderOk_refine P S K st st (Var.zero : Var (B 32 :: Δ) (B 32)) (hdIkAPk (qHdr (v x))) env
      (Env.cons (t := B 32) (P.pow8 ((hdIkAPk (qHdr (v x))).eval env')) env')
      (stPrin_lift P _ _ _ _ (by exact hst)) (stAdv_lift P _ _ _ _ (by exact hst))
      (by simp only [v_zero_eval', Expr.eval, qHdr, hx])]
    core_simp [hst', hx', liftSt, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.acceptKeysC_eval]
    erw [hx']
    split_ifs
    all_goals try (simp only [simulateQ_pure, map_pure, Option.map]; done)
    all_goals
      rw [map_bind]
      refine bind_congr fun ok => ?_
      split_ifs
      · simp
      generalize List.find? (fun a => a.1 == (env.get (Ext.wk x)).1)
        (List.take K (env.get (Ext.wk st)).2.1) = A
      rcases A with _ | a
      · simp
      generalize List.find? (fun b => b.1.1 == (env.get (Ext.wk x)).1 && b.1.2 == (env.get (Ext.wk x)).2.1)
        (List.take K (env.get (Ext.wk st)).2.2.1) = B
      rcases B with _ | b
      · simp
      simp only [simulateQ_bind, map_bind]
      refine bind_congr fun r => ?_
      rcases r with _ | r
      · simp
      simp only [simulateQ_bind, map_bind]
      refine bind_congr fun r2 => ?_
      rcases r2 with _ | r2
      · simp
      simp [map_bind, liftMid, liftSt]
  · simp only [coreAcceptPreRoC, coreAcceptPreRoCH, ↓reduceIte, Comp.eval,
      bindV, apply_ite (simulateQ (primElim0 P)), simulateQ_bind]
    rw [qPow8_eval_elim, pure_bind]
    rw [← koskSenderOk_refine P S K st st (Var.zero : Var (B 32 :: Δ) (B 32)) (hdIkAPk (qHdr (v x))) env
      (Env.cons (t := B 32) (P.pow8 ((hdIkAPk (qHdr (v x))).eval env')) env')
      (stPrin_lift P _ _ _ _ (by exact hst)) (stAdv_lift P _ _ _ _ (by exact hst))
      (by simp only [v_zero_eval', Expr.eval, qHdr, hx])]
    core_simp [hst', hx', liftSt, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.acceptKeysC_eval]
    erw [hx']
    split_ifs
    all_goals try (simp only [simulateQ_pure, map_pure, Option.map]; done)
    all_goals
      rw [map_bind]
      refine bind_congr fun ok => ?_
      split_ifs
      · simp
      generalize List.find? (fun a => a.1 == (env.get (Ext.wk x)).1)
        (List.take K (env.get (Ext.wk st)).2.1) = A
      rcases A with _ | a
      · simp
      generalize List.find? (fun b => b.1.1 == (env.get (Ext.wk x)).1 && b.1.2 == (env.get (Ext.wk x)).2.1)
        (List.take K (env.get (Ext.wk st)).2.2.1) = B
      rcases B with _ | b
      · simp
      generalize List.find? _ (List.take K (env.get (Ext.wk st)).2.2.2.1) = C
      rcases C with _ | c
      · simp
      dsimp only
      split_ifs
      · simp
      simp only [simulateQ_bind, map_bind]
      refine bind_congr fun r => ?_
      rcases r with _ | r
      · simp
      simp only [simulateQ_bind, map_bind]
      refine bind_congr fun r2 => ?_
      rcases r2 with _ | r2
      · simp
      simp [map_bind, liftMid, liftSt]

abbrev accSV : Var [shcrStTy, accQTy] shcrStTy := .zero
abbrev accXV : Var [shcrStTy, accQTy] accQTy := .succ .zero

theorem shcrAcceptPreRo_refine (opk : Bool) (env env' : Env [shcrStTy, accQTy])
    (hs : (v accSV).eval env' = liftSc P ((v accSV).eval env))
    (hx : (v accXV).eval env' = (v accXV).eval env) :
    Option.map (liftMid P) <$> simulateQ (primElim0 P) ((shcrAcceptPreRoC S K opk).eval env) =
      simulateQ (primElim0 P) ((shcrAcceptPreRoCH S K opk).eval env') := by
  simp only [shcrAcceptPreRoC, shcrAcceptPreRoCH, letV, Comp.eval, pure_bind]
  refine coreAcceptPreRo_refine P S K opk _ _ _ _ ?_ ?_
  · simp only [Expr.eval, v_zero_eval']
    erw [hs]
    rfl
  · exact hx

/-- Bind form of `recordResp_refine`. -/
theorem recordResp_refine_bind {Δ Δ' : List PT}
    (p : Expr pqxdhOps Δ (.prod keyIndRespEntryTy keyIndStateTy))
    (p' : Expr pqxdhOps Δ' (.prod keyIndRespEntryTy keyIndStateTy))
    (env : Env Δ) (env' : Env Δ')
    (hp : p'.eval env' = ((p.eval env).1, liftSt P (p.eval env).2))
    {β : Type} (k k' : keyIndStateTy.denote → OracleComp _root_.SignalPqxdh.PrimBaseSpec β)
    (hk : ∀ r, k r = k' (liftSt P r)) :
    simulateQ (primElim0 P) ((recordRespC S K p).eval env) >>= k =
      simulateQ (primElim0 P) ((recordRespHC S K p').eval env') >>= k' := by
  rw [← recordResp_refine P S K p p' env env' hp, bind_map_left]
  exact congrArg _ (funext hk)

abbrev AccCtx : List PT :=
  [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrAccMidTy, shcrStTy, accQTy]
abbrev accDkV : Var AccCtx _root_.SignalPqxdh.LegacyCosted.drKeyT := .zero
abbrev accRoV : Var AccCtx roListLegacyTy := .succ .zero
abbrev accMidV : Var AccCtx shcrAccMidTy := .succ (.succ .zero)
abbrev accPSV : Var AccCtx shcrStTy := .succ (.succ (.succ .zero))
abbrev accPXV : Var AccCtx accQTy := .succ (.succ (.succ (.succ .zero)))

theorem shcrAcceptPostRo_refine (opk : Bool) (env env' : Env AccCtx)
    (hs : (v accPSV).eval env' = liftSc P ((v accPSV).eval env))
    (hdk : (v accDkV).eval env' = (v accDkV).eval env)
    (hro : (v accRoV).eval env' = (v accRoV).eval env)
    (hmid : (v accMidV).eval env' = liftMid P ((v accMidV).eval env))
    (hx : (v accPXV).eval env' = (v accPXV).eval env) :
    liftScs P <$> simulateQ (primElim0 P) ((shcrAcceptPostRoC S K opk).eval env) =
      simulateQ (primElim0 P) ((shcrAcceptPostRoCH S K opk).eval env') := by
  simp only [shcrAcceptPostRoC, shcrAcceptPostRoCH, letV, bindV, caseOptV, Comp.eval,
    simulateQ_bind, pure_bind, map_bind]
  rw [qPow8_eval_elim, pure_bind]
  have hs' : env'.get (.succ (.succ (.succ .zero)) : Var AccCtx shcrStTy) =
      liftSc P (env.get (.succ (.succ (.succ .zero)) : Var AccCtx shcrStTy)) := hs
  have hdk' : env'.get (.zero : Var AccCtx _root_.SignalPqxdh.LegacyCosted.drKeyT) =
      env.get (.zero : Var AccCtx _root_.SignalPqxdh.LegacyCosted.drKeyT) := hdk
  have hro' : env'.get (.succ .zero : Var AccCtx roListLegacyTy) =
      env.get (.succ .zero : Var AccCtx roListLegacyTy) := hro
  have hmid' : env'.get (.succ (.succ .zero) : Var AccCtx shcrAccMidTy) =
      liftMid P (env.get (.succ (.succ .zero) : Var AccCtx shcrAccMidTy)) := hmid
  have hx' : env'.get (.succ (.succ (.succ (.succ .zero))) : Var AccCtx accQTy) =
      env.get (.succ (.succ (.succ (.succ .zero))) : Var AccCtx accQTy) := hx
  refine congr (congrArg (· >>= ·) (findHonest_refine P S K _ _ _ _ _ _ ?hPrin ?hIk))
    (funext fun sh => ?_)
  case hPrin =>
    core_simp [hs', liftSc, liftSt]
  case hIk =>
    core_simp [hx']
  refine recordResp_refine_bind P S K _ _ _ _ ?hp _ _ (fun st2 => ?_)
  case hp =>
    split <;> core_simp [hs', hx', hmid', hdk', hro', liftSc, liftSt, liftMid]
  refine congr (congrArg (· >>= ·) (findHonest_refine P S K _ _ _ _ _ _ ?hPrin2 ?hIk2))
    (funext fun sh2 => ?_)
  case hPrin2 =>
    core_simp [hs', liftSc, liftSt]
  case hIk2 =>
    core_simp [hx']
  core_simp [hs', hx', hdk', liftSc, liftSt,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.isNoneRespE]
  split_ifs
  · simp [liftScs, liftSc, liftSt]
  generalize List.find? _ (List.take K st2.2.2.1) = A
  rcases A with _ | a
  · simp [liftScs, liftSc, liftSt]
  simp only [simulateQ_bind, map_bind]
  erw [hx']
  refine bind_congr fun r => ?_
  rcases r with _ | r
  · simp [liftScs, liftSc, liftSt]
  · simp [liftScs, liftSc, liftSt]

end Arms

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHRefine
