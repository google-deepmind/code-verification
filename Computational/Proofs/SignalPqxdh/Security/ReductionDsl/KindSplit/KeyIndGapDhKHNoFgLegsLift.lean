/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHSessLegRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHLegsLift -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhStep

/-!
# State-Lift Invariance of the Non-Session Gap-DH One-Key Legs (E8 lane A1)

The non-session legs of `gdh1KeyKindHandleC` (shared verbatim by `gdh1KeyKindHandleCH`) never read
the session list of the base `keyIndStateTy`, except for `testB`/`revealB`, which only map over it.
Hence running them on a `liftAS P`-lifted active state yields the `liftAS P`-lifted output, exactly,
at the `OracleComp` level (no primitive elimination needed).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHNoFgLegsLift

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives CryptoWellFormedPrimitivesδ gapDhOracleSpec sigAndDdhSpec)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface pqSigAndDdhIface B sidT)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v bindV letV caseOptV keyIndStateTy RS initPrinB corruptB genSpkB
  genOpkB testB revealB registerB revealSpkB simTy paramsTy params2Ty gdhState2Ty smUpd smMk smBase
  smFgL smRaw smLog smPows gPrim wrapBase2 wrapSim2 registerGdhB paU paV paUp paPrinFlag paPrinIdx
  paSpkIdx paOpkMode paOpkIdx pa2Mk litB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (eAny eFind eMap eLet eLet2 eCaseOpt eCaseSum
  natEq nat2Eq nat3Eq sidEq lenB eqB u32OfNat encEC encKEM rs rNone rInitPrin rCorr rBundle rPk
  rDrKey rDh rSpkSk stPrin stSess sBytes32 sRandom64 qX25519Base qSigPkGen qSigSign qKemKeyGen
  qPow8 stUpd keyIndRespTy takeKB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (gdh1KeyStateTy liftGdhComp
  liftGdhComp_eval liftGdhToSign_map sigChalQ_dsl)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (gPrim_eval embedPrim_map')
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (gdh1KeyActiveStateTy
  initPrin1KeyActiveGdhB genSpkGdhActiveB genSpk1KeyActiveGdhB genOpkActiveGdhB optNatMatchesE)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  gdhKindInitPrinLeg gdhKindGenSpkLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  genSpkGdhActiveBH genSpk1KeyActiveGdhBH gdhKindGenSpkLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  liftSe liftSt v_eval_cons' v_zero_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine (
  liftSm simulateQ_primElimL_embedPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHSessLegRefine (
  liftAS simulateQ_primElimL_liftGdhToSign)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHLegsLift (
  liftRs evQ evE sBytes32_eval sRandom64_eval qX25519Base_eval qSigPkGen_eval qPow8_eval
  qKemKeyGen_eval qSigSign_eval u32OfNat_eval lenB_eval encEC_eval encKEM_eval eqB_eval
  corruptB_lift testB_lift revealB_lift revealSpkB_lift)

variable (P : Primitives)

/-! ## Output lifts -/

/-- `liftSm` on the simulator half of a `gdh1KeyStateTy` value. -/
@[expose] def liftG1 (g : gdh1KeyStateTy.denote) : gdh1KeyStateTy.denote :=
  ((g.1.1, liftSm P g.1.2), g.2)

/-- `liftAS` on the state half of a non-session leg result. -/
@[expose] def liftNR (r : (Ty.prod keyIndRespTy gdh1KeyActiveStateTy).denote) :
    (Ty.prod keyIndRespTy gdh1KeyActiveStateTy).denote :=
  (r.1, liftAS P r.2)

/-- `liftSm` on the simulator half of a Gap-DH simulator result. -/
@[expose] def liftSR (r : (Ty.prod keyIndRespTy simTy).denote) : (Ty.prod keyIndRespTy simTy).denote :=
  (r.1, liftSm P r.2)

/-- `liftSm` on the simulator half of a `gdhState2Ty` result. -/
@[expose] def liftG2R (r : (Ty.prod keyIndRespTy gdhState2Ty).denote) :
    (Ty.prod keyIndRespTy gdhState2Ty).denote :=
  (r.1, (r.2.1, liftSm P r.2.2))

/-! ## Interface-generic compositional lift rules -/

section GRules

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {σ t u : PT}
  (ρ ρ' : Env Γ)

theorem glift_ret (e : Expr pqxdhOps Γ t) (g : t.denote → t.denote) (h : e.eval ρ' = g (e.eval ρ)) :
    (Comp.ret (I := I) e).eval ρ' = g <$> (Comp.ret (I := I) e).eval ρ := by
  simp only [Comp.eval, map_pure, h]

theorem glift_bind (c : Comp pqxdhOps I Γ t) (k : Comp pqxdhOps I (t :: Γ) u)
    (g : u.denote → u.denote) (h1 : c.eval ρ' = c.eval ρ)
    (h2 : ∀ x, k.eval (.cons x ρ') = g <$> k.eval (.cons x ρ)) :
    (Comp.bind c k).eval ρ' = g <$> (Comp.bind c k).eval ρ := by
  simp only [Comp.eval, h1, map_bind, h2]

theorem glift_bindR (f : t.denote → t.denote) (c : Comp pqxdhOps I Γ t)
    (k : Comp pqxdhOps I (t :: Γ) u) (g : u.denote → u.denote)
    (h1 : c.eval ρ' = f <$> c.eval ρ)
    (h2 : ∀ x, k.eval (.cons (f x) ρ') = g <$> k.eval (.cons x ρ)) :
    (Comp.bind c k).eval ρ' = g <$> (Comp.bind c k).eval ρ := by
  simp only [Comp.eval, h1, map_bind, bind_map_left, h2]

/-- `letV` with a lifted bound value. -/
theorem glift_letR (f : t.denote → t.denote) (e : Expr pqxdhOps Γ t)
    (k : Comp pqxdhOps I (t :: Γ) u) (g : u.denote → u.denote)
    (h1 : e.eval ρ' = f (e.eval ρ))
    (h2 : ∀ x, k.eval (.cons (f x) ρ') = g <$> k.eval (.cons x ρ)) :
    (Comp.bind (Comp.ret e) k).eval ρ' = g <$> (Comp.bind (Comp.ret e) k).eval ρ := by
  simp only [Comp.eval, h1, pure_bind, h2]

theorem glift_ite (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps I Γ t)
    (g : t.denote → t.denote) (h : b.eval ρ' = b.eval ρ) (h1 : c.eval ρ' = g <$> c.eval ρ)
    (h2 : d.eval ρ' = g <$> d.eval ρ) :
    (Comp.ite b c d).eval ρ' = g <$> (Comp.ite b c d).eval ρ := by
  simp only [Comp.eval, h]
  split <;> assumption

theorem glift_caseOptEq (e : Expr pqxdhOps Γ (.opt σ))
    (n : Comp pqxdhOps I Γ t) (s : Comp pqxdhOps I (σ :: Γ) t)
    (g : t.denote → t.denote) (h : e.eval ρ' = e.eval ρ) (hn : n.eval ρ' = g <$> n.eval ρ)
    (hs : ∀ x, s.eval (.cons x ρ') = g <$> s.eval (.cons x ρ)) :
    (Comp.caseOpt e n s).eval ρ' = g <$> (Comp.caseOpt e n s).eval ρ := by
  simp only [Comp.eval, h]
  cases e.eval ρ
  · exact hn
  · exact hs _

end GRules

section Leaves

variable {Γ : List PT} {t : PT} (ρ ρ' : Env Γ)

theorem gPrim_liftR (c : Comp pqxdhOps pqPrimIface Γ t) (g : t.denote → t.denote)
    (h : c.eval ρ' = g <$> c.eval ρ) :
    (gPrim c).eval ρ' = g <$> (gPrim c).eval ρ := by
  rw [gPrim_eval, gPrim_eval, h, embedPrim_map']

theorem liftGdhComp_liftR (c : Comp pqxdhOps pqGapDhIface Γ t) (g : t.denote → t.denote)
    (h : c.eval ρ' = g <$> c.eval ρ) :
    (liftGdhComp c).eval ρ' = g <$> (liftGdhComp c).eval ρ := by
  rw [liftGdhComp_eval, liftGdhComp_eval, h, liftGdhToSign_map]

theorem sigChalQ_eval (m : ℕ+) (e : Expr pqxdhOps Γ (B m)) :
    (sigChalQ_dsl m e).eval ρ = (sigChalQ_dsl m (v (Var.zero (Γ := [])))).eval (.cons (e.eval ρ) .nil) :=
  rfl

end Leaves

/-- Closes a side condition by unfolding expression evaluation. -/
syntax "glift_close" " [" (Lean.Parser.Tactic.simpLemma),* "]" : tactic
macro_rules
  | `(tactic| glift_close [$ts,*]) => `(tactic| ((simp only [Expr.eval, Comp.eval, natEq, nat2Eq,
      nat3Eq, rs, rNone, rInitPrin, rCorr, rBundle, rPk, rDrKey, rDh, rSpkSk, sidEq, eLet, eLet2,
      eCaseOpt, eCaseSum, eAny, eFind, eMap, u32OfNat_eval, encEC_eval, encKEM_eval, lenB_eval,
      eqB_eval, sBytes32_eval, sRandom64_eval, qX25519Base_eval, qSigPkGen_eval, qSigSign_eval,
      qKemKeyGen_eval, qPow8_eval, sigChalQ_eval, liftGdhComp_eval, gPrim_eval, v_eval_cons',
      v_zero_eval', liftRs, liftSt, liftSe, liftSm, liftAS, liftG1, liftNR, liftSR, liftG2R,
      smUpd, smMk, smBase, smFgL, smRaw, smLog, smPows, paU, paV, paUp, paPrinFlag, paPrinIdx,
      paSpkIdx, paOpkMode, paOpkIdx, pa2Mk, litB, optNatMatchesE, ← List.map_take,
      List.find?_map, List.any_map, List.map_map, Function.comp_def, Option.map_map, $ts,*]) <;> rfl))

/-- Runs the interface-generic lift rules, closing side conditions with `glift_close`. -/
syntax "glift_auto" " [" (Lean.Parser.Tactic.simpLemma),* "]" : tactic
macro_rules
  | `(tactic| glift_auto [$ts,*]) => `(tactic| repeat' (first
      | refine glift_ret _ _ _ _ (by glift_close [$ts,*])
      | refine glift_ite _ _ _ _ _ _ (by glift_close [$ts,*]) ?_ ?_
      | refine glift_bind _ _ _ _ _ (by glift_close [$ts,*]) (fun _ => ?_)
      | refine glift_caseOptEq _ _ _ _ _ _ (by glift_close [$ts,*]) ?_ (fun _ => ?_)))

/-! ## Gap-DH bodies -/

section Bodies

variable (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}

theorem wrapBase2_lift (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) (env env' : Env Δ)
    (hpa : (v pa).eval env' = (v pa).eval env)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hc : c.eval env' = liftRs P <$> c.eval env) :
    (wrapBase2 pa sm c).eval env' = liftG2R P <$> (wrapBase2 pa sm c).eval env := by
  simp only [wrapBase2, bindV]
  refine glift_bindR _ _ (liftRs P) _ _ _ (gPrim_liftR _ _ _ _ hc) (fun _ => ?_)
  refine glift_ret _ _ _ _ ?_
  glift_close [hpa, hsm]

theorem wrapSim2_lift (pa : Var Γ₁ params2Ty) [Ext Γ₁ Δ]
    (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) (env env' : Env Δ)
    (hpa : (v pa).eval env' = (v pa).eval env)
    (hc : c.eval env' = liftSR P <$> c.eval env) :
    (wrapSim2 pa c).eval env' = liftG2R P <$> (wrapSim2 pa c).eval env := by
  simp only [wrapSim2, bindV]
  refine glift_bindR _ _ (liftSR P) _ _ _ hc (fun _ => ?_)
  refine glift_ret _ _ _ _ ?_
  glift_close [hpa]

theorem registerGdhB_lift (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sk : Var Γ₄ (B 32))
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env env' : Env Δ)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hst : (v bSt).eval env' = liftSt P ((v bSt).eval env))
    (hsk : (v sk).eval env' = (v sk).eval env) :
    (registerGdhB sm bSt sk).eval env' = liftSR P <$> (registerGdhB sm bSt sk).eval env := by
  simp only [registerGdhB, bindV]
  glift_auto [hsm, hst, hsk]

theorem genSpkGdhActiveB_lift (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy)
    (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ (.prod .nat .nat))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env env' : Env Δ)
    (hpa : (v pa).eval env' = (v pa).eval env)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hst : (v bSt).eval env' = liftSt P ((v bSt).eval env))
    (hx : (v x).eval env' = (v x).eval env) :
    (genSpkGdhActiveB K pa sm bSt x).eval env' =
      liftSR P <$> (genSpkGdhActiveB K pa sm bSt x).eval env := by
  simp only [genSpkGdhActiveB, bindV, letV, caseOptV]
  glift_auto [hpa, hsm, hst, hx]

end Bodies

/-! ## Non-session legs -/

section Legs

variable (K : Nat)

/-- The body environment of `gdhWrapDelegNoFgLeg` at a lifted state. -/
abbrev BodyEnv (qPayTy : PT) : Type :=
  Env [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]

theorem gdhWrapDelegNoFgLeg_lift {qPayTy : PT}
    (gdhBody : Var [params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty))
    (hBody : ∀ (b : keyIndStateTy.denote) (s : simTy.denote) (p2 : params2Ty.denote)
      (p : paramsTy.denote) (g : gdh1KeyStateTy.denote) (sA : gdh1KeyActiveStateTy.denote)
      (q : qPayTy.denote),
      (gdhBody .zero .zero .zero (.succ .zero)).eval
          (.cons (liftSt P b) (.cons (liftSm P s) (.cons p2 (.cons p (.cons (liftG1 P g)
            (.cons (liftAS P sA) (.cons q .nil))))))) =
        liftG2R P <$> (gdhBody .zero .zero .zero (.succ .zero)).eval
          (.cons b (.cons s (.cons p2 (.cons p (.cons g (.cons sA (.cons q .nil))))))))
    (sA : gdh1KeyActiveStateTy.denote) (q : qPayTy.denote) :
    (gdhWrapDelegNoFgLeg gdhBody).eval (.cons (liftAS P sA) (.cons q .nil)) =
      liftNR P <$> (gdhWrapDelegNoFgLeg gdhBody).eval (.cons sA (.cons q .nil)) := by
  simp only [gdhWrapDelegNoFgLeg, letV, bindV]
  refine glift_letR _ _ (liftG1 P) _ _ _ (by glift_close []) fun g => ?_
  refine glift_bind _ _ _ _ _ (by glift_close []) fun p => ?_
  refine glift_bind _ _ _ _ _ (by glift_close []) fun p2 => ?_
  refine glift_letR _ _ (liftSm P) _ _ _ (by glift_close []) fun s => ?_
  refine glift_letR _ _ (liftSt P) _ _ _ (by glift_close []) fun b => ?_
  refine glift_bindR _ _ (liftG2R P) _ _ _ (liftGdhComp_liftR _ _ _ _ (hBody b s p2 p g sA q))
    fun _ => ?_
  refine glift_ret _ _ _ _ ?_
  glift_close []

theorem gdhKindInitPrinLeg_lift (sA : gdh1KeyActiveStateTy.denote) (u : ℕ) :
    (gdhKindInitPrinLeg K).eval (.cons (liftAS P sA) (.cons u .nil)) =
      liftNR P <$> (gdhKindInitPrinLeg K).eval (.cons sA (.cons u .nil)) := by
  simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, letV, bindV]
  refine glift_letR _ _ (liftG1 P) _ _ _ (by glift_close []) fun g => ?_
  refine glift_bind _ _ _ _ _ (by glift_close []) fun p => ?_
  refine glift_letR _ _ (liftSm P) _ _ _ (by glift_close []) fun s => ?_
  refine glift_letR _ _ (liftSt P) _ _ _ (by glift_close []) fun b => ?_
  glift_auto []

theorem gdhKindGenOpkLeg_lift (sA : gdh1KeyActiveStateTy.denote) (x : (Ty.prod .nat (.prod .nat .nat) : PT).denote) :
    (gdhKindGenOpkLeg K).eval (.cons (liftAS P sA) (.cons x .nil)) =
      liftNR P <$> (gdhKindGenOpkLeg K).eval (.cons sA (.cons x .nil)) := by
  simp only [gdhKindGenOpkLeg, genOpkActiveGdhB, letV, bindV]
  refine glift_letR _ _ (liftG1 P) _ _ _ (by glift_close []) fun g => ?_
  refine glift_bind _ _ _ _ _ (by glift_close []) fun p => ?_
  refine glift_letR _ _ (liftSm P) _ _ _ (by glift_close []) fun s => ?_
  refine glift_letR _ _ (liftSt P) _ _ _ (by glift_close []) fun b => ?_
  glift_auto []

theorem gdhKindGenSpkLeg_lift (sA : gdh1KeyActiveStateTy.denote) (x : (Ty.prod .nat .nat : PT).denote) :
    (gdhKindGenSpkLeg K).eval (.cons (liftAS P sA) (.cons x .nil)) =
      liftNR P <$> (gdhKindGenSpkLeg K).eval (.cons sA (.cons x .nil)) := by
  simp only [gdhKindGenSpkLeg, genSpk1KeyActiveGdhB, letV, bindV, caseOptV]
  refine glift_letR _ _ (liftG1 P) _ _ _ (by glift_close []) fun g => ?_
  refine glift_bind _ _ _ _ _ (by glift_close []) fun p => ?_
  refine glift_letR _ _ (liftSm P) _ _ _ (by glift_close []) fun s => ?_
  refine glift_letR _ _ (liftSt P) _ _ _ (by glift_close []) fun b => ?_
  refine glift_bind _ _ _ _ _ (by glift_close []) fun sigB => ?_
  refine glift_ite _ _ _ _ _ _ (by glift_close []) ?_ ?_
  · glift_auto []
  · refine glift_bindR _ _ (liftSR P) _ _ _ (liftGdhComp_liftR _ _ _ _
      (genSpkGdhActiveB_lift P K _ _ _ _ _ _ (by glift_close []) (by glift_close [])
        (by glift_close []) (by glift_close []))) fun _ => ?_
    refine glift_ret _ _ _ _ ?_
    glift_close []

theorem qX25519Base_primElim0 {Γ₀ : List PT} (e : Expr pqxdhOps Γ₀ (B 32)) (ρ : Env Γ₀) :
    simulateQ (primElim0 P) ((qX25519Base e).eval ρ) = pure (P.x25519Base (e.eval ρ)) := by
  simp [qX25519Base, Comp.eval, pqPrimIface, _root_.SignalPqxdh.LegacyCosted.PTag.enc,
    _root_.SignalPqxdh.LegacyCosted.PTag.dec, primElim0, KeyIndPrimElim.primVal]

theorem qKemKeyGen_primElim0 {Γ₀ : List PT} (e : Expr pqxdhOps Γ₀ (B 64)) (ρ : Env Γ₀) :
    simulateQ (primElim0 P) ((qKemKeyGen e).eval ρ) = pure (P.kemKeyGen (e.eval ρ)) := by
  simp [qKemKeyGen, Comp.eval, pqPrimIface, _root_.SignalPqxdh.LegacyCosted.PTag.enc,
    _root_.SignalPqxdh.LegacyCosted.PTag.dec, primElim0, KeyIndPrimElim.primVal]

private theorem takeKB_eval_loc {w k : ℕ+} {Γ₀ : List PT} (e : Expr pqxdhOps Γ₀ (B w)) (ρ : Env Γ₀) :
    (takeKB w k e).eval ρ = (e.eval ρ).take k := rfl

private theorem letV_loc {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ₀ : List PT} {a b : PT}
    (e : Expr pqxdhOps Γ₀ a) (k : Var (a :: Γ₀) a → Comp pqxdhOps I (a :: Γ₀) b) (ρ : Env Γ₀) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) :=
  pure_bind _ _

private theorem bindV_loc {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ₀ : List PT} {a b : PT}
    (c : Comp pqxdhOps I Γ₀ a) (k : Var (a :: Γ₀) a → Comp pqxdhOps I (a :: Γ₀) b) (ρ : Env Γ₀) :
    (bindV c k).eval ρ = (c.eval ρ >>= fun x => (k .zero).eval (.cons x ρ)) := rfl

private theorem ite_len_le_32 (b : Bool) (a c : _root_.SignalPqxdh.Bytes)
    (ha : a.length ≤ 32) (hc : c.length ≤ 32) :
    (if b then a else c).length ≤ 32 := by
  cases b <;> assumption

private theorem congr_sim_iteV {ι ι' : Type} {T : OracleSpec ι} {S' : OracleSpec ι'}
    {I : _root_.ReductionDsl.Iface pqSig T} {Γ₀ : List PT} {a : PT}
    (impl : QueryImpl T (OracleComp S')) (c : Expr pqxdhOps Γ₀ .bool)
    (t₁ e₁ t₂ e₂ : Comp pqxdhOps I Γ₀ a) (ρ : Env Γ₀)
    (ht : simulateQ impl (t₁.eval ρ) = simulateQ impl (t₂.eval ρ))
    (hf : simulateQ impl (e₁.eval ρ) = simulateQ impl (e₂.eval ρ)) :
    simulateQ impl ((Comp.ite c t₁ e₁).eval ρ) = simulateQ impl ((Comp.ite c t₂ e₂).eval ρ) := by
  simp only [Comp.eval]
  cases c.eval ρ
  · exact hf
  · exact ht

private theorem congr_sim_caseOptV {ι ι' : Type} {T : OracleSpec ι} {S' : OracleSpec ι'}
    {I : _root_.ReductionDsl.Iface pqSig T} {Γ₀ : List PT} {a b : PT}
    (impl : QueryImpl T (OracleComp S')) (e : Expr pqxdhOps Γ₀ (.opt a))
    (n₁ n₂ : Comp pqxdhOps I Γ₀ b)
    (s₁ s₂ : Var (a :: Γ₀) a → Comp pqxdhOps I (a :: Γ₀) b) (ρ : Env Γ₀)
    (hn : simulateQ impl (n₁.eval ρ) = simulateQ impl (n₂.eval ρ))
    (hs : ∀ x, simulateQ impl ((s₁ .zero).eval (.cons x ρ)) =
      simulateQ impl ((s₂ .zero).eval (.cons x ρ))) :
    simulateQ impl ((caseOptV e n₁ s₁).eval ρ) = simulateQ impl ((caseOptV e n₂ s₂).eval ρ) := by
  simp only [caseOptV, Comp.eval]
  cases e.eval ρ
  · exact hn
  · exact hs _

private theorem qSigSign_takeKB_32_eq {Γ₀ : List PT}
    (sk : Expr pqxdhOps Γ₀ (B 32)) (pk : Expr pqxdhOps Γ₀ (B 32)) (r : Expr pqxdhOps Γ₀ (B 64))
    (ρ : Env Γ₀) (h : (pk.eval ρ).length ≤ 32) :
    (qSigSign 33 (.pair sk (.pair (encEC (takeKB 32 32 pk)) r))).eval ρ =
      (qSigSign 33 (.pair sk (.pair (encEC pk) r))).eval ρ := by
  simp only [qSigSign_eval, encEC_eval, takeKB_eval_loc, Expr.eval, PNat.val_ofNat,
    List.take_of_length_le h]

private theorem qSigSign_takeKB_1568_eq {Γ₀ : List PT}
    (sk : Expr pqxdhOps Γ₀ (B 32)) (pk : Expr pqxdhOps Γ₀ (B 1568)) (r : Expr pqxdhOps Γ₀ (B 64))
    (ρ : Env Γ₀) (h : (pk.eval ρ).length ≤ 1568) :
    (qSigSign 1569 (.pair sk (.pair (encKEM (takeKB 1568 1568 pk)) r))).eval ρ =
      (qSigSign 1569 (.pair sk (.pair (encKEM pk) r))).eval ρ := by
  simp only [qSigSign_eval, encKEM_eval, takeKB_eval_loc, Expr.eval, PNat.val_ofNat,
    List.take_of_length_le h]

private theorem sigChalQ_takeKB_32_eq {Γ₀ : List PT}
    (pk : Expr pqxdhOps Γ₀ (B 32)) (ρ : Env Γ₀) (h : (pk.eval ρ).length ≤ 32) :
    (sigChalQ_dsl 33 (encEC (takeKB 32 32 pk))).eval ρ =
      (sigChalQ_dsl 33 (encEC pk)).eval ρ := by
  simp only [sigChalQ_eval, encEC_eval, takeKB_eval_loc, v_zero_eval', PNat.val_ofNat,
    List.take_of_length_le h]

private theorem sigChalQ_takeKB_1568_eq {Γ₀ : List PT}
    (pk : Expr pqxdhOps Γ₀ (B 1568)) (ρ : Env Γ₀) (h : (pk.eval ρ).length ≤ 1568) :
    (sigChalQ_dsl 1569 (encKEM (takeKB 1568 1568 pk))).eval ρ =
      (sigChalQ_dsl 1569 (encKEM pk)).eval ρ := by
  simp only [sigChalQ_eval, encKEM_eval, takeKB_eval_loc, v_zero_eval', PNat.val_ofNat,
    List.take_of_length_le h]

theorem genSpkGdhActiveBH_eq (hP : CryptoWellFormedPrimitivesδ P)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) (env : Env Δ)
    (hV : ((paV (v pa)).eval env).length ≤ 32) :
    simulateQ (primElimL gapDhOracleSpec P) ((genSpkGdhActiveBH K pa sm bSt x).eval env) =
      simulateQ (primElimL gapDhOracleSpec P) ((genSpkGdhActiveB K pa sm bSt x).eval env) := by
  unfold genSpkGdhActiveBH genSpkGdhActiveB
  refine congr_sim_iteV _ _ _ _ _ _ _ rfl ?_
  refine congr_sim_caseOptV _ _ _ _ _ _ _ rfl fun ue => ?_
  rw [letV_loc, letV_loc, bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
  refine congrArg _ (funext fun (spkSkRaw : (B 32).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
    gPrim_eval, simulateQ_primElimL_embedPrim, qX25519Base_primElim0,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure',
    pure_bind, pure_bind, letV_loc, letV_loc, letV_loc, letV_loc,
    bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
  refine congrArg _ (funext fun (rSpk : (B 64).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind, gPrim_eval, gPrim_eval,
    qSigSign_takeKB_32_eq _ _ _ _ (by
      simp only [Expr.eval, v_eval_cons', v_zero_eval']
      exact ite_len_le_32 _ _ _ (by simpa only [paV, Expr.eval, v_eval_cons'] using hV)
        (hP.x25519Base_len spkSkRaw).le)]
  refine congrArg _ (funext fun (spkSig : (B 64).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
  refine congrArg _ (funext fun (seed : (B 64).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
    gPrim_eval, simulateQ_primElimL_embedPrim, qKemKeyGen_primElim0,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure',
    pure_bind, pure_bind, bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
  refine congrArg _ (funext fun (rPq : (B 64).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind, gPrim_eval, gPrim_eval,
    qSigSign_takeKB_1568_eq _ _ _ _ (by
      simp only [Expr.eval, v_eval_cons', v_zero_eval']
      exact ((hP.kemKeyGen_valid seed).1).le)]

theorem gdhKindGenSpkLegH_ref (hP : CryptoWellFormedPrimitivesδ P)
    (sA : gdh1KeyActiveStateTy.denote) (x : (Ty.prod .nat .nat : PT).denote)
    (hV : sA.1.1.1.2.1.length ≤ 32) :
    simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindGenSpkLegH K).eval (.cons (liftAS P sA) (.cons x .nil))) =
      liftNR P <$> simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindGenSpkLeg K).eval (.cons sA (.cons x .nil))) := by
  rw [← simulateQ_map, ← gdhKindGenSpkLeg_lift P K sA x]
  have hV' : (liftAS P sA).1.1.1.2.1.length ≤ 32 := hV
  generalize liftAS P sA = sA' at hV' ⊢
  unfold gdhKindGenSpkLegH gdhKindGenSpkLeg genSpk1KeyActiveGdhBH genSpk1KeyActiveGdhB
  iterate 5 rw [letV_loc, letV_loc]
  simp only [smBase, Expr.eval, v_eval_cons', v_zero_eval']
  refine congr_sim_iteV _ _ _ _ _ _ _ ?_ ?_
  · refine congr_sim_iteV _ _ _ _ _ _ _ rfl ?_
    refine congr_sim_caseOptV _ _ _ _ _ _ _ rfl fun ue => ?_
    refine congr_sim_iteV _ _ _ _ _ _ _ rfl ?_
    rw [letV_loc, letV_loc, bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
    refine congrArg _ (funext fun (spkSkRaw : (B 32).denote) => ?_)
    rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
      liftGdhComp_eval, gPrim_eval, simulateQ_primElimL_liftGdhToSign,
      simulateQ_primElimL_embedPrim, qX25519Base_primElim0,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure',
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhToSign_pure, pure_bind, pure_bind,
      letV_loc, letV_loc, letV_loc, letV_loc,
      bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
      sigChalQ_takeKB_32_eq _ _ (by
        simp only [paV, Expr.eval, v_eval_cons', v_zero_eval']
        exact ite_len_le_32 _ _ _ hV' (hP.x25519Base_len spkSkRaw).le)]
    refine congrArg _ (funext fun (spkSig : (B 64).denote) => ?_)
    rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
    refine congrArg _ (funext fun (seed : (B 64).denote) => ?_)
    rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
      liftGdhComp_eval, gPrim_eval, simulateQ_primElimL_liftGdhToSign,
      simulateQ_primElimL_embedPrim, qKemKeyGen_primElim0,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure',
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhToSign_pure, pure_bind, pure_bind,
      bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
      sigChalQ_takeKB_1568_eq _ _ (by
        simp only [Expr.eval, v_eval_cons', v_zero_eval']
        exact ((hP.kemKeyGen_valid seed).1).le)]
  · rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
      liftGdhComp_eval, liftGdhComp_eval, simulateQ_primElimL_liftGdhToSign,
      simulateQ_primElimL_liftGdhToSign,
      genSpkGdhActiveBH_eq P K hP _ _ _ _ _
        (by simp only [paV, Expr.eval, v_eval_cons', v_zero_eval']; exact hV')]
    rfl

/-! ### Wrapped legs -/

theorem corruptLeg_lift (sA : gdh1KeyActiveStateTy.denote) (u : ℕ) :
    (gdhWrapDelegNoFgLeg (qPayTy := .nat) fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB K bSt u)).eval
        (.cons (liftAS P sA) (.cons u .nil)) =
      liftNR P <$> (gdhWrapDelegNoFgLeg (qPayTy := .nat)
        fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB K bSt u)).eval (.cons sA (.cons u .nil)) := by
  refine gdhWrapDelegNoFgLeg_lift P _ (fun _ _ _ _ _ _ _ => ?_) _ _
  exact (
    wrapBase2_lift P _ _ _ _ _ (by glift_close []) (by glift_close [])
      (corruptB_lift P K _ _ _ _ (by glift_close []) (by glift_close [])))

theorem testLeg_lift (sA : gdh1KeyActiveStateTy.denote) (sid : sidT.denote) :
    (gdhWrapDelegNoFgLeg (qPayTy := sidT) fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB K bSt sid)).eval
        (.cons (liftAS P sA) (.cons sid .nil)) =
      liftNR P <$> (gdhWrapDelegNoFgLeg (qPayTy := sidT)
        fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB K bSt sid)).eval (.cons sA (.cons sid .nil)) := by
  refine gdhWrapDelegNoFgLeg_lift P _ (fun _ _ _ _ _ _ _ => ?_) _ _
  exact (
    wrapBase2_lift P _ _ _ _ _ (by glift_close []) (by glift_close [])
      (testB_lift P K _ _ _ _ (by glift_close []) (by glift_close [])))

theorem revealLeg_lift (sA : gdh1KeyActiveStateTy.denote) (sid : sidT.denote) :
    (gdhWrapDelegNoFgLeg (qPayTy := sidT) fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB K bSt sid)).eval
        (.cons (liftAS P sA) (.cons sid .nil)) =
      liftNR P <$> (gdhWrapDelegNoFgLeg (qPayTy := sidT)
        fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB K bSt sid)).eval (.cons sA (.cons sid .nil)) := by
  refine gdhWrapDelegNoFgLeg_lift P _ (fun _ _ _ _ _ _ _ => ?_) _ _
  exact (
    wrapBase2_lift P _ _ _ _ _ (by glift_close []) (by glift_close [])
      (revealB_lift P K _ _ _ _ (by glift_close []) (by glift_close [])))

theorem revealSpkLeg_lift (sA : gdh1KeyActiveStateTy.denote) (x : (Ty.prod .nat .nat : PT).denote) :
    (gdhWrapDelegNoFgLeg (qPayTy := .prod .nat .nat)
        fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB K bSt x)).eval
        (.cons (liftAS P sA) (.cons x .nil)) =
      liftNR P <$> (gdhWrapDelegNoFgLeg (qPayTy := .prod .nat .nat)
        fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB K bSt x)).eval (.cons sA (.cons x .nil)) := by
  refine gdhWrapDelegNoFgLeg_lift P _ (fun _ _ _ _ _ _ _ => ?_) _ _
  exact (
    wrapBase2_lift P _ _ _ _ _ (by glift_close []) (by glift_close [])
      (revealSpkB_lift P K _ _ _ _ (by glift_close []) (by glift_close [])))

theorem registerLeg_lift (sA : gdh1KeyActiveStateTy.denote) (sk : (B 32).denote) :
    (gdhWrapDelegNoFgLeg (qPayTy := B 32)
        fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk)).eval
        (.cons (liftAS P sA) (.cons sk .nil)) =
      liftNR P <$> (gdhWrapDelegNoFgLeg (qPayTy := B 32)
        fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk)).eval (.cons sA (.cons sk .nil)) := by
  refine gdhWrapDelegNoFgLeg_lift P _ (fun _ _ _ _ _ _ _ => ?_) _ _
  exact (
    wrapSim2_lift P _ _ _ _ (by glift_close [])
      (registerGdhB_lift P _ _ _ _ _ (by glift_close []) (by glift_close []) (by glift_close [])))

end Legs

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHNoFgLegsLift
