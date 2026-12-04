/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine -- proof-setup: allow-public-import

/-!
# Refinement of the Hoisted `KeyInd` Gap-DH Accept Legs (E8 lane A1)

Under `primElimL gapDhOracleSpec P`, the hoisted responder (accept) legs of `KeyIndGapDhKH` agree
with their `KeyIndGapDhK` originals when the simulator state is related by `liftSm P` /
`liftSt P`; the output state is related the same way.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHAcceptRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives PrimBaseSpec gapDhOracleSpec Setup)
open _root_.ReductionDsl (Sig Ty Var Expr Comp Env Ops Iface)
open _root_.SignalPqxdh.LegacyCosted (B U32 pqSig pqxdhOps pqPrimIface pqGapDhIface)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (gPrim_eval embedPrim_pure')
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT bindV caseOptV computePosC
  mkSecretPosC drKeyTy eCaseOpt eFind eAny eMap fgPatchEntryTy fgPosTy gPrim accQTy isSomeE
  keyIndRespTy keyIndStateTy letV natEq nat2Eq nat3Eq rNone rDrKey rAccFresh reMk reUpd simTy
  smFgL smMk smLog smPows smRaw smUpd stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb
  stUpd v qIsCanonical qKemDecaps qX25519 qPow8 finishAcceptGdhC finishAcceptGdhHC
  koskSenderOkPowsC koskSenderOkPowsHC qHdr hdIkAPk qKJO params2Ty pa2OpkMode paramsTy paOpkMode
  principalEntryTy spkBundleEntryTy opkEntryTy oeConsumed qK qJ qO
  eqU32 u32OfNat optU32Eq hdSpkId hdPqspkId hdOpkId hdEkAPk hdKemCt lenB kyberCheckE nonZero32
  oeOpkPk oeOpkSk oeUpd sbSpkSk sbSpkPk sbPqspkSk peSecIKA0 peIkAPk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels fgSessCtrTy acceptOpkGdhCoreShadowB acceptOpkGdh2ShadowB acceptOpkGdhShadowB
  acceptNoOpkGdhShadowB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  acceptOpkGdhCoreShadowBH acceptOpkGdh2ShadowBH acceptNoOpkGdhShadowBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  liftSe liftSt v_eval_cons' v_zero_eval' findHonest_refine koskSenderOkPows_refine
  qPow8_eval_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine (
  gPrim_refine liftSm chooseRespRand_refine stPrin_lift simulateQ_primElimL_embedPrim
  qX25519_eval_congr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine (
  ref_bind ref_bind_eq ref_ret ref_ite ref_caseOpt_eq ref_pureR ref_letG ref_letG_eq
  computePos_congr fgPatchShadow_congr)

/-! ## Shared congruences -/

section Shared

variable {Γ Γ' : List PT}

theorem qIsCanonical_eval_congr (e : Expr pqxdhOps Γ (B 32)) (e' : Expr pqxdhOps Γ' (B 32))
    (env : Env Γ) (env' : Env Γ') (h : e.eval env = e'.eval env') :
    (qIsCanonical e).eval env = (qIsCanonical e').eval env' := by
  have hc : ∀ {Γ₀ : List PT} (e₀ : Expr pqxdhOps Γ₀ (B 32)) (env₀ : Env Γ₀),
      (qIsCanonical e₀).eval env₀ =
        (qIsCanonical (Γ := [B 32]) (.var .zero)).eval (Env.cons (e₀.eval env₀) Env.nil) :=
    fun _ _ => rfl
  rw [hc e env, hc e' env', h]

theorem qKemDecaps_eval_congr (e : Expr pqxdhOps Γ (.prod (B 3168) (B 1568)))
    (e' : Expr pqxdhOps Γ' (.prod (B 3168) (B 1568))) (env : Env Γ) (env' : Env Γ')
    (h : e.eval env = e'.eval env') : (qKemDecaps e).eval env = (qKemDecaps e').eval env' := by
  have hc : ∀ {Γ₀ : List PT} (e₀ : Expr pqxdhOps Γ₀ (.prod (B 3168) (B 1568))) (env₀ : Env Γ₀),
      (qKemDecaps e₀).eval env₀ =
        (qKemDecaps (Γ := [.prod (B 3168) (B 1568)]) (.var .zero)).eval
          (Env.cons (e₀.eval env₀) Env.nil) := fun _ _ => rfl
  rw [hc e env, hc e' env', h]

theorem mkSecretPos_congr (e : Expr pqxdhOps Γ (B 32)) (e' : Expr pqxdhOps Γ' (B 32))
    (env : Env Γ) (env' : Env Γ') (h : e.eval env = e'.eval env') :
    (mkSecretPosC e).eval env = (mkSecretPosC e').eval env' := by
  have hc : ∀ {Γ₀ : List PT} (e₀ : Expr pqxdhOps Γ₀ (B 32)) (env₀ : Env Γ₀),
      (mkSecretPosC e₀).eval env₀ =
        (mkSecretPosC (Γ := [B 32]) (.var .zero)).eval (Env.cons (e₀.eval env₀) Env.nil) :=
    fun _ _ => rfl
  rw [hc e env, hc e' env', h]

/-- The accept-leg header guard (`hasOpk` selects the OPK-id clause). -/
@[expose] def accGuardE (hasOpk : Bool) (x : Expr pqxdhOps Γ accQTy) : Expr pqxdhOps Γ .bool :=
  let hdr := qHdr x
  Expr.and
    (.and (.and (.and (eqU32 (hdSpkId hdr) (u32OfNat (qJ x)))
                      (eqU32 (hdPqspkId hdr) (u32OfNat (qJ x))))
                (if hasOpk then optU32Eq (hdOpkId hdr) (.some (u32OfNat (qO x)))
                  else optU32Eq (hdOpkId hdr) .none))
          (natEq (lenB (hdIkAPk hdr)) (.nat 32)))
    (natEq (lenB (hdEkAPk hdr)) (.nat 32))

theorem accGuard_congr (hasOpk : Bool) (x : Expr pqxdhOps Γ accQTy) (x' : Expr pqxdhOps Γ' accQTy)
    (env : Env Γ) (env' : Env Γ') (h : x'.eval env' = x.eval env) :
    (Expr.not (accGuardE hasOpk x')).eval env' = (Expr.not (accGuardE hasOpk x)).eval env := by
  have hc : ∀ {Γ₀ : List PT} (e₀ : Expr pqxdhOps Γ₀ accQTy) (env₀ : Env Γ₀),
      (Expr.not (accGuardE hasOpk e₀)).eval env₀ =
        (Expr.not (accGuardE hasOpk (Γ := [accQTy]) (.var .zero))).eval
          (Env.cons (e₀.eval env₀) Env.nil) := by
    intro _ _ _; cases hasOpk <;> rfl
  rw [hc x env, hc x' env', h]

theorem kyberCheck_congr (K : Nat)
    (u : Expr pqxdhOps Γ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (e : Expr pqxdhOps Γ (.prod .nat (.prod U32 (.prod U32 (B 32)))))
    (u' : Expr pqxdhOps Γ' (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (e' : Expr pqxdhOps Γ' (.prod .nat (.prod U32 (.prod U32 (B 32)))))
    (env : Env Γ) (env' : Env Γ') (hu : u'.eval env' = u.eval env)
    (he : e'.eval env' = e.eval env) :
    (kyberCheckE K u' e').eval env' = (kyberCheckE K u e).eval env := by
  have hc : ∀ {Γ₀ : List PT}
      (u₀ : Expr pqxdhOps Γ₀ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
      (e₀ : Expr pqxdhOps Γ₀ (.prod .nat (.prod U32 (.prod U32 (B 32))))) (env₀ : Env Γ₀),
      (kyberCheckE K u₀ e₀).eval env₀ =
        (kyberCheckE K (Γ := [.list (.prod .nat (.prod U32 (.prod U32 (B 32)))),
            .prod .nat (.prod U32 (.prod U32 (B 32)))]) (.var .zero) (.var (.succ .zero))).eval
          (Env.cons (u₀.eval env₀) (Env.cons (e₀.eval env₀) Env.nil)) := by
    intro _ _ _ _
    simp only [kyberCheckE, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eLet2,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eLet, eAny, Expr.eval, v_eval_cons',
      v_zero_eval', Env.get, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.kyberEq]
    rfl
  rw [hc u e env, hc u' e' env', hu, he]

end Shared

/-! ## Accept legs -/

section Legs

variable (P : Primitives) (S : Setup)

/-- Definitional unfolding of `Expr.eval` and the DSL accessors (no hypotheses). -/
local macro "evd" : tactic => `(tactic| (try dsimp only [Expr.eval, v_eval_cons', v_zero_eval',
  rNone, isSomeE, smPows, smFgL, eCaseOpt, natEq, nat2Eq, nat3Eq, smUpd, smMk, stSess, stPrin,
  stSpks, stOpks, stUsedO, stUsedN, stKyb, stResps, stUpd, reMk, reUpd, pa2OpkMode, paOpkMode,
  qKJO, qK, qJ, qO, qHdr, smRaw, smLog, eqU32, u32OfNat, optU32Eq, hdSpkId, hdPqspkId, hdOpkId,
  hdEkAPk, hdIkAPk, hdKemCt, lenB, kyberCheckE, oeConsumed, eAny, eFind, eMap, nonZero32,
  oeOpkPk, oeOpkSk, oeUpd, sbSpkSk, sbSpkPk, sbPqspkSk, peSecIKA0, peIkAPk,
  ↓reduceIte]))

set_option hygiene false in
/-- Evaluation normaliser for `finishAcceptGdh_refine`. -/
local macro "evf" : tactic => `(tactic| (evd <;> (try simp only [Expr.eval, v_eval_cons',
  v_zero_eval', hsm, hbSt, hx, hke, hbe, ho, hos, hO, hN, hk, hpr, hIk, liftSm, liftSt,
  Bool.false_eq_true, ↓reduceIte]) <;> try rfl))

theorem finishAcceptGdh_refine (K : Nat)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₂' Γ₃' Γ₄' Γ₅' Γ₆' Γ₇' Γ₈' Δ Δ' : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ]
    [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₄' Δ'] [Ext Γ₅' Δ'] [Ext Γ₆' Δ'] [Ext Γ₇' Δ'] [Ext Γ₈' Δ']
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy)))
    (sm₁ : Var Γ₂' simTy) (bSt₁ : Var Γ₃' keyIndStateTy) (x₁ : Var Γ₄' accQTy)
    (ke₁ : Var Γ₅' (.prod .nat principalEntryTy))
    (be₁ : Var Γ₆' (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt₁ : Expr pqxdhOps Δ' (.opt (B 32)))
    (opks₁ : Expr pqxdhOps Δ' (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO₁ usedN₁ : Expr pqxdhOps Δ' (.list (.prod .nat (.prod .nat .nat))))
    (kyb₁ : Expr pqxdhOps Δ' (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR₁ : Var Γ₇' (.prod drKeyTy (.list fgPatchEntryTy))) (ikP8 : Var Γ₈' (B 32))
    (env : Env Δ) (env' : Env Δ')
    (hsm : (v sm₁).eval env' = liftSm P ((v sm).eval env))
    (hbSt : (v bSt₁).eval env' = liftSt P ((v bSt).eval env))
    (hx : (v x₁).eval env' = (v x).eval env) (hke : (v ke₁).eval env' = (v ke).eval env)
    (hbe : (v be₁).eval env' = (v be).eval env) (ho : opkPkOpt₁.eval env' = opkPkOpt.eval env)
    (hos : opks₁.eval env' = opks'.eval env) (hO : usedO₁.eval env' = usedO'.eval env)
    (hN : usedN₁.eval env' = usedN'.eval env) (hk : kyb₁.eval env' = kyb'.eval env)
    (hpr : (v patchR₁).eval env' = (v patchR).eval env)
    (hIk : (v ikP8).eval env' = P.pow8 ((hdIkAPk (qHdr (v x))).eval env)) :
    (fun r => (r.1, liftSm P r.2)) <$> simulateQ (primElimL gapDhOracleSpec P)
        ((finishAcceptGdhC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb'
          patchR).eval env) =
      simulateQ (primElimL gapDhOracleSpec P)
        ((finishAcceptGdhHC S K sm₁ bSt₁ hasOpk x₁ ke₁ be₁ opkPkOpt₁ opks₁ usedO₁ usedN₁ kyb₁
          patchR₁ ikP8).eval env') := by
  simp only [finishAcceptGdhC, finishAcceptGdhHC, letV, bindV]
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by evf) fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by evf) fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by evf) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (findHonest_refine P S K _ _ _ _ _ _ (stPrin_lift P _ _ _ _ (by evf)) (by evf))) fun sh => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by cases hasOpk <;> evf) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _
    (chooseRespRand_refine P S K _ _ _ _ _ _ (by exact hbSt) rfl) fun _ => ?_
  refine ref_letG _ _ (liftSm P) _ _ _ _ _ _ (by evf) fun _ => ?_
  refine ref_ret _ _ _ _ _ _ ?_
  cases sh <;> evf

set_option hygiene false in
/-- Evaluation normaliser for the accept legs (uses the leg hypotheses by name). -/
local macro "evc" : tactic => `(tactic| (evd <;> (try simp only [Expr.eval, v_eval_cons',
  v_zero_eval', hob, hsm, hbSt, hfg, hx, liftSm, liftSt, Bool.false_eq_true, ↓reduceIte]) <;>
  try rfl))

set_option hygiene false in
/-- A `rNone` early return on both sides (accept legs). -/
local macro "rnc" : tactic => `(tactic| (refine ref_ret _ _ _ _ _ _ ?_; evc))

theorem acceptOpkGdhCore_refine (f : KeyIndKFuels) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (ob : Var Γ₁ .bool) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (env env' : Env Δ)
    (hob : (v ob).eval env' = (v ob).eval env)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hbSt : (v bSt).eval env' = liftSt P ((v bSt).eval env))
    (hfg : (v fgSh).eval env' = (v fgSh).eval env)
    (hx : (v x).eval env' = (v x).eval env) :
    (fun r => (r.1, (liftSm P r.2.1, r.2.2))) <$> simulateQ (primElimL gapDhOracleSpec P)
        ((acceptOpkGdhCoreShadowB S f ob sm bSt fgSh x).eval env) =
      simulateQ (primElimL gapDhOracleSpec P)
        ((acceptOpkGdhCoreShadowBH S f ob sm bSt fgSh x).eval env') := by
  simp only [acceptOpkGdhCoreShadowB, acceptOpkGdhCoreShadowBH, letV, bindV, caseOptV]
  -- header guard, used-OPK guard
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (accGuard_congr true (v x) (v x) env env' hx)
    (fun _ => by rnc) (fun _ => ?_)
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ => ?_)
  -- hoisted `pow8 ik` (right only)
  refine ref_pureR (u := .prod keyIndRespTy (.prod simTy fgSessCtrTy)) _ _ _ _ _ _ ?a ?hp8 ?_
  case hp8 => rw [gPrim_eval, simulateQ_primElimL_embedPrim, qPow8_eval_elim, embedPrim_pure']
  -- KOSK sender check
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (koskSenderOkPows_refine P S f.kOn _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc))) fun _ => ?_
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ => ?_)
  -- principal, signed-prekey and one-time-prekey lookups
  refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ _ => ?_)
  refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ _ => ?_)
  refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ _ => ?_)
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ => ?_)
  -- Kyber replay check, canonicity, zero checks
  refine ref_letG_eq _ _ _ _ _ _ _ _ (kyberCheck_congr _ _ _ _ _ _ _ (by evc) (by evc)) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qIsCanonical_eval_congr _ _ _ _ (by evc)))) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qX25519_eval_congr _ _ _ _ (by evc)))) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qX25519_eval_congr _ _ _ _ (by evc)))) fun _ => ?_
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => ?_) (fun _ => ?_)
  · -- OPK-mode branch
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (congrArg _ (qKemDecaps_eval_congr _ _ _ _ (by evc)))) fun _ => ?_
    refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ => ?_)
    refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ _ => ?_)
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computePos_congr _ _ _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computePos_congr _ _ _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computePos_congr _ _ _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computePos_congr _ _ _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by evc) fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (fgPatchShadow_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by evc) fun _ => ?_
    refine ref_bind _ _ (fun r : (Ty.prod keyIndRespTy simTy).denote => (r.1, liftSm P r.2))
      _ _ _ _ _ _
      (finishAcceptGdh_refine P S f.kOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc)
        (by evc) (by evc) (by evc)) fun _ => ?_
    exact ref_ret _ _ _ _ _ _ (by evc)
  · -- secret-position branch
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (congrArg _ (qX25519_eval_congr _ _ _ _ (by evc)))) fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
      (congrArg _ (qKemDecaps_eval_congr _ _ _ _ (by evc)))) fun _ => ?_
    refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ => ?_)
    refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ _ => ?_)
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computePos_congr _ _ _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computePos_congr _ _ _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (computePos_congr _ _ _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (mkSecretPos_congr _ _ _ _ (by evc))) fun _ => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by evc) fun _ => ?_
    refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
      (fgPatchShadow_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
    refine ref_letG_eq _ _ _ _ _ _ _ _ (by evc) fun _ => ?_
    refine ref_bind _ _ (fun r : (Ty.prod keyIndRespTy simTy).denote => (r.1, liftSm P r.2))
      _ _ _ _ _ _
      (finishAcceptGdh_refine P S f.kOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc)
        (by evc) (by evc) (by evc)) fun _ => ?_
    exact ref_ret _ _ _ _ _ _ (by evc)

theorem acceptOpkGdh2_refine (f : KeyIndKFuels) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (env env' : Env Δ)
    (hpa : (v pa).eval env' = (v pa).eval env)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hbSt : (v bSt).eval env' = liftSt P ((v bSt).eval env))
    (hfg : (v fgSh).eval env' = (v fgSh).eval env)
    (hx : (v x).eval env' = (v x).eval env) :
    (fun r => (r.1, (liftSm P r.2.1, r.2.2))) <$> simulateQ (primElimL gapDhOracleSpec P)
        ((acceptOpkGdh2ShadowB S f pa sm bSt fgSh x).eval env) =
      simulateQ (primElimL gapDhOracleSpec P)
        ((acceptOpkGdh2ShadowBH S f pa sm bSt fgSh x).eval env') := by
  simp only [acceptOpkGdh2ShadowB, acceptOpkGdh2ShadowBH, letV]
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by simp only [pa2OpkMode, Expr.eval, hpa]) fun _ => ?_
  exact acceptOpkGdhCore_refine P S f _ _ _ _ _ _ _ rfl (by simp only [v_eval_cons', hsm])
    (by simp only [v_eval_cons', hbSt]) (by simp only [v_eval_cons', hfg])
    (by simp only [v_eval_cons', hx])

theorem acceptNoOpkGdh_refine (f : KeyIndKFuels) {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (env env' : Env Δ)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hbSt : (v bSt).eval env' = liftSt P ((v bSt).eval env))
    (hfg : (v fgSh).eval env' = (v fgSh).eval env)
    (hx : (v x).eval env' = (v x).eval env) :
    (fun r => (r.1, (liftSm P r.2.1, r.2.2))) <$> simulateQ (primElimL gapDhOracleSpec P)
        ((acceptNoOpkGdhShadowB S f sm bSt fgSh x).eval env) =
      simulateQ (primElimL gapDhOracleSpec P)
        ((acceptNoOpkGdhShadowBH S f sm bSt fgSh x).eval env') := by
  have hob : True := trivial
  simp only [acceptNoOpkGdhShadowB, acceptNoOpkGdhShadowBH, letV, bindV, caseOptV]
  -- header guard, used-nonce guard
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (accGuard_congr false (v x) (v x) env env' hx)
    (fun _ => by rnc) (fun _ => ?_)
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ => ?_)
  -- hoisted `pow8 ik` (right only)
  refine ref_pureR (u := .prod keyIndRespTy (.prod simTy fgSessCtrTy)) _ _ _ _ _ _ ?a ?hp8 ?_
  case hp8 => rw [gPrim_eval, simulateQ_primElimL_embedPrim, qPow8_eval_elim, embedPrim_pure']
  -- KOSK sender check
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (koskSenderOkPows_refine P S f.kOn _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc))) fun _ => ?_
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ => ?_)
  -- principal and signed-prekey lookups
  refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ _ => ?_)
  refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ _ => ?_)
  -- Kyber replay check, canonicity, zero checks, decapsulation
  refine ref_letG_eq _ _ _ _ _ _ _ _ (kyberCheck_congr _ _ _ _ _ _ _ (by evc) (by evc)) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qIsCanonical_eval_congr _ _ _ _ (by evc)))) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qX25519_eval_congr _ _ _ _ (by evc)))) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qX25519_eval_congr _ _ _ _ (by evc)))) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (gPrim_refine P _ _ _ _
    (congrArg _ (qKemDecaps_eval_congr _ _ _ _ (by evc)))) fun _ => ?_
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ => ?_)
  refine ref_caseOpt_eq _ _ _ _ _ _ _ _ _ _ (by evc) (fun _ => by rnc) (fun _ _ => ?_)
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
    (computePos_congr _ _ _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
    (computePos_congr _ _ _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
    (computePos_congr _ _ _ _ _ _ _ _ _ _ (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by evc) fun _ => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (congrArg _
    (fgPatchShadow_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc))) fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ (by evc) fun _ => ?_
  refine ref_bind _ _ (fun r : (Ty.prod keyIndRespTy simTy).denote => (r.1, liftSm P r.2))
    _ _ _ _ _ _
    (finishAcceptGdh_refine P S f.kOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc) (by evc)
      (by evc) (by evc) (by evc)) fun _ => ?_
  exact ref_ret _ _ _ _ _ _ (by evc)

end Legs

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHAcceptRefine
