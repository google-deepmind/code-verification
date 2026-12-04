/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHSessLegRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHNoFgLegsLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigEval -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq

/-!
# State-Lift Invariance of the Non-Session Sig One-Key Legs (E8 lane A1)

The non-session legs of `sig1KeyKindHandleC` (shared verbatim by `sig1KeyKindHandleCH`) never read
the session list of the base `keyIndStateTy`, except for `testB`/`revealB`, which only map over it.
Hence running them on a `liftSA P`-lifted active state yields the `liftSA P`-lifted output, exactly,
at the `OracleComp` level (no primitive elimination needed). Sig analogue of
`KeyIndGapDhKHNoFgLegsLift`, reusing its interface-generic `glift_*` rules.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHNoSessLegsLift

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives CryptoWellFormedPrimitivesδ gapDhOracleSpec sigAndDdhSpec)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface)
open _root_.SignalPqxdh.LegacyCosted
  (pqSig pqxdhOps pqPrimIface pqGapDhIface pqSigAndDdhIface B sidT)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v bindV letV caseOptV keyIndStateTy corruptB testB revealB registerB revealSpkB simTy
  params2Ty gdhState2Ty wrapBase2 wrapSim2 registerGdhB genSpkGdh2B genOpkGdh2B keyIndRespTy
  sig1KeyStTy S1RS sig1KeyTargetGenSpkB liftGdhToSigDdh liftGdhToSigDdh_eval embedGdhSigDdh_bind
  embedGdhSigDdh_map embedGdhSigDdh_pure s1Prim s1Prim_eval qSigDdhSign qSigDdhSign_eval isSomeE
  stUpd smUpd pa2Mk pa2OpkMode pa2OpkTarget pa2SpkTarget pa2V s1Pk s1Fg smBase s1Upd litB
  gPrim qX25519Base qKemKeyGen qSigSign encEC encKEM takeKB eFind)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveStTy S1ARS
  sig1KeyActiveInitPrinB saInner saTP optNatMatchesE)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sigKindInitPrinLeg sigKindGenSpkLeg sigWrapGdh2NoFgLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sig1KeyTargetGenSpkBH genSpkGdh2BH sigKindGenSpkLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  liftSe liftSt v_eval_cons' v_zero_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine (
  liftSm simulateQ_primElimL_embedPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHSessLegRefine (
  liftS1 liftSA simulateQ_primElimL_embedGdhSigDdh)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHLegsLift (
  corruptB_lift testB_lift revealB_lift revealSpkB_lift qSigSign_eval encEC_eval encKEM_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHNoFgLegsLift (
  liftSR liftG2R glift_ret glift_bind glift_bindR glift_letR glift_ite wrapBase2_lift wrapSim2_lift
  registerGdhB_lift qX25519Base_primElim0 qKemKeyGen_primElim0)

variable (P : Primitives)

/-! ## Output lifts -/

/-- `liftS1` on the state half of a sig inner result. -/
@[expose] def liftS1R (r : S1RS.denote) : S1RS.denote := (r.1, liftS1 P r.2)

/-- `liftSA` on the state half of a sig non-session leg result. -/
@[expose] def liftSNR (r : S1ARS.denote) : S1ARS.denote := (r.1, liftSA P r.2)

theorem liftGdhToSigDdh_liftR {Γ : List PT} {t : PT} (ρ ρ' : Env Γ)
    (c : Comp pqxdhOps pqGapDhIface Γ t) (g : t.denote → t.denote)
    (h : c.eval ρ' = g <$> c.eval ρ) :
    (liftGdhToSigDdh c).eval ρ' = g <$> (liftGdhToSigDdh c).eval ρ := by
  rw [liftGdhToSigDdh_eval, liftGdhToSigDdh_eval, h, embedGdhSigDdh_map]

/-! ## Gap-DH and sig bodies -/

section Bodies

variable (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}

theorem genOpkGdh2B_lift (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ (.prod .nat (.prod .nat .nat)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env env' : Env Δ)
    (hpa : (v pa).eval env' = (v pa).eval env)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hst : (v bSt).eval env' = liftSt P ((v bSt).eval env))
    (hx : (v x).eval env' = (v x).eval env) :
    (genOpkGdh2B K pa sm bSt x).eval env' = liftSR P <$> (genOpkGdh2B K pa sm bSt x).eval env := by
  simp only [genOpkGdh2B, bindV, letV]
  glift_auto [hpa, hsm, hst, hx, pa2OpkMode, pa2OpkTarget, pa2V]

theorem genSpkGdh2B_lift (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ (.prod .nat .nat))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env env' : Env Δ)
    (hpa : (v pa).eval env' = (v pa).eval env)
    (hsm : (v sm).eval env' = liftSm P ((v sm).eval env))
    (hst : (v bSt).eval env' = liftSt P ((v bSt).eval env))
    (hx : (v x).eval env' = (v x).eval env) :
    (genSpkGdh2B K pa sm bSt x).eval env' = liftSR P <$> (genSpkGdh2B K pa sm bSt x).eval env := by
  simp only [genSpkGdh2B, bindV, letV, caseOptV]
  glift_auto [hpa, hsm, hst, hx, pa2SpkTarget, pa2V]

theorem sig1KeyTargetGenSpkB_lift (s : Var Γ₁ sig1KeyStTy) (x : Var Γ₂ (.prod .nat .nat))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env env' : Env Δ)
    (hs : (v s).eval env' = liftS1 P ((v s).eval env))
    (hx : (v x).eval env' = (v x).eval env) :
    (sig1KeyTargetGenSpkB K s x).eval env' =
      liftS1R P <$> (sig1KeyTargetGenSpkB K s x).eval env := by
  simp only [sig1KeyTargetGenSpkB, bindV, caseOptV]
  glift_auto [hs, hx, liftS1, liftS1R, s1Prim_eval, qSigDdhSign_eval, stUpd, smUpd]

end Bodies

/-! ## Non-session legs -/

section Legs

variable (K : Nat)

theorem sigWrapGdh2NoFgLeg_lift {qPayTy : PT}
    (gdhBody : Var [params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] keyIndStateTy →
      Var [sig1KeyActiveStTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty))
    (hBody : ∀ (b : keyIndStateTy.denote) (s : simTy.denote) (p2 : params2Ty.denote)
      (g : sig1KeyStTy.denote) (sA : sig1KeyActiveStTy.denote) (q : qPayTy.denote),
      (gdhBody .zero .zero .zero (.succ .zero)).eval
          (.cons (liftSt P b) (.cons (liftSm P s) (.cons p2 (.cons (liftS1 P g)
            (.cons (liftSA P sA) (.cons q .nil)))))) =
        liftG2R P <$> (gdhBody .zero .zero .zero (.succ .zero)).eval
          (.cons b (.cons s (.cons p2 (.cons g (.cons sA (.cons q .nil)))))))
    (sA : sig1KeyActiveStTy.denote) (q : qPayTy.denote) :
    (sigWrapGdh2NoFgLeg gdhBody).eval (.cons (liftSA P sA) (.cons q .nil)) =
      liftSNR P <$> (sigWrapGdh2NoFgLeg gdhBody).eval (.cons sA (.cons q .nil)) := by
  simp only [sigWrapGdh2NoFgLeg, letV, bindV]
  refine glift_ite _ _ _ _ _ _ (by glift_close [isSomeE, liftSA, liftS1])
    (glift_ret _ _ _ _ (by glift_close [liftSNR])) ?_
  refine glift_letR _ _ (liftS1 P) _ _ _ (by glift_close [liftSA]) fun g => ?_
  refine glift_bind _ _ _ _ _ (by glift_close [liftS1]) fun p2 => ?_
  refine glift_letR _ _ (liftSm P) _ _ _ (by glift_close [liftS1]) fun s => ?_
  refine glift_letR _ _ (liftSt P) _ _ _ (by glift_close []) fun b => ?_
  refine glift_bindR _ _ (liftG2R P) _ _ _
    (liftGdhToSigDdh_liftR _ _ _ _ (hBody b s p2 g sA q)) fun _ => ?_
  refine glift_ret _ _ _ _ ?_
  glift_close [liftSNR, liftSA, liftS1]

theorem sigKindInitPrinLeg_lift (sA : sig1KeyActiveStTy.denote) (u : ℕ) :
    (sigKindInitPrinLeg K).eval (.cons (liftSA P sA) (.cons u .nil)) =
      liftSNR P <$> (sigKindInitPrinLeg K).eval (.cons sA (.cons u .nil)) := by
  simp only [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, letV, bindV]
  refine glift_ite _ _ _ _ _ _ (by glift_close [isSomeE, liftSA, liftS1])
    (glift_ret _ _ _ _ (by glift_close [liftSNR])) ?_
  refine glift_letR _ _ (liftS1 P) _ _ _ (by glift_close [liftSA]) fun g => ?_
  glift_auto [liftSNR, liftSA, liftS1, s1Prim_eval, stUpd, smUpd]

theorem sigKindGenSpkLeg_lift (sA : sig1KeyActiveStTy.denote)
    (x : (Ty.prod .nat .nat : PT).denote) :
    (sigKindGenSpkLeg K).eval (.cons (liftSA P sA) (.cons x .nil)) =
      liftSNR P <$> (sigKindGenSpkLeg K).eval (.cons sA (.cons x .nil)) := by
  simp only [sigKindGenSpkLeg, letV, bindV]
  refine glift_ite _ _ _ _ _ _ (by glift_close [isSomeE, liftSA, liftS1])
    (glift_ret _ _ _ _ (by glift_close [liftSNR])) ?_
  refine glift_ite _ _ _ _ _ _ (by glift_close [liftSA]) ?_ ?_
  · refine glift_letR _ _ (liftS1 P) _ _ _ (by glift_close [liftSA]) fun g => ?_
    refine glift_bindR _ _ (liftS1R P) _ _ _
      (sig1KeyTargetGenSpkB_lift P K _ _ _ _ (by glift_close []) (by glift_close [])) fun _ => ?_
    refine glift_ret _ _ _ _ ?_
    glift_close [liftSNR, liftSA, liftS1R]
  · refine glift_letR _ _ (liftS1 P) _ _ _ (by glift_close [liftSA]) fun g => ?_
    refine glift_bind _ _ _ _ _ (by glift_close [liftS1]) fun p2 => ?_
    refine glift_letR _ _ (liftSm P) _ _ _ (by glift_close [liftS1]) fun s => ?_
    refine glift_letR _ _ (liftSt P) _ _ _ (by glift_close []) fun b => ?_
    refine glift_bindR _ _ (liftG2R P) _ _ _ (liftGdhToSigDdh_liftR _ _ _ _
      (wrapSim2_lift P _ _ _ _ (by glift_close [])
        (genSpkGdh2B_lift P K _ _ _ _ _ _ (by glift_close []) (by glift_close [])
          (by glift_close []) (by glift_close [])))) fun _ => ?_
    refine glift_ret _ _ _ _ ?_
    glift_close [liftSNR, liftSA, liftS1]

private theorem takeKB_eval_loc {w k : ℕ+} {Γ₀ : List PT} (e : Expr pqxdhOps Γ₀ (B w)) (ρ : Env Γ₀) :
    (takeKB w k e).eval ρ = (e.eval ρ).take k := rfl

private theorem letV_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List PT} {a b : PT}
    (e : Expr pqxdhOps Γ₀ a) (k : Var (a :: Γ₀) a → Comp pqxdhOps I (a :: Γ₀) b) (ρ : Env Γ₀) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) :=
  pure_bind _ _

private theorem bindV_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List PT} {a b : PT}
    (c : Comp pqxdhOps I Γ₀ a) (k : Var (a :: Γ₀) a → Comp pqxdhOps I (a :: Γ₀) b) (ρ : Env Γ₀) :
    (bindV c k).eval ρ = (c.eval ρ >>= fun x => (k .zero).eval (.cons x ρ)) := rfl

private theorem ite_len_le_32 (b : Bool) (a c : _root_.SignalPqxdh.Bytes)
    (ha : a.length ≤ 32) (hc : c.length ≤ 32) :
    (if b then a else c).length ≤ 32 := by
  cases b <;> assumption

private theorem congr_sim_iteV {ι ι' : Type} {T : OracleSpec ι} {S' : OracleSpec ι'}
    {I : Iface pqSig T} {Γ₀ : List PT} {a : PT}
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
    {I : Iface pqSig T} {Γ₀ : List PT} {a b : PT}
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

private theorem qSigDdhSign_takeKB_32_eq {Γ₀ : List PT}
    (pk : Expr pqxdhOps Γ₀ (B 32)) (ρ : Env Γ₀) (h : (pk.eval ρ).length ≤ 32) :
    (qSigDdhSign 33 (encEC (takeKB 32 32 pk))).eval ρ =
      (qSigDdhSign 33 (encEC pk)).eval ρ := by
  simp only [qSigDdhSign_eval, encEC_eval, takeKB_eval_loc, PNat.val_ofNat,
    List.take_of_length_le h]

private theorem qSigDdhSign_takeKB_1568_eq {Γ₀ : List PT}
    (pk : Expr pqxdhOps Γ₀ (B 1568)) (ρ : Env Γ₀) (h : (pk.eval ρ).length ≤ 1568) :
    (qSigDdhSign 1569 (encKEM (takeKB 1568 1568 pk))).eval ρ =
      (qSigDdhSign 1569 (encKEM pk)).eval ρ := by
  simp only [qSigDdhSign_eval, encKEM_eval, takeKB_eval_loc, PNat.val_ofNat,
    List.take_of_length_le h]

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

theorem sig1KeyTargetGenSpkBH_eq (hP : CryptoWellFormedPrimitivesδ P)
    {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (x : Var Γ₂ (.prod .nat .nat)) (env : Env Δ) :
    simulateQ (primElimL sigAndDdhSpec P) ((sig1KeyTargetGenSpkBH K s x).eval env) =
      simulateQ (primElimL sigAndDdhSpec P) ((sig1KeyTargetGenSpkB K s x).eval env) := by
  unfold sig1KeyTargetGenSpkBH sig1KeyTargetGenSpkB
  refine congr_sim_iteV _ _ _ _ _ _ _ rfl ?_
  refine congr_sim_caseOptV _ _ _ _ _ _ _ rfl fun uE => ?_
  refine congr_sim_iteV _ _ _ _ _ _ _ rfl ?_
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
  refine congrArg _ (funext fun (spkSk : (B 32).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
    s1Prim_eval, simulateQ_primElimL_embedPrim, qX25519Base_primElim0,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure',
    pure_bind, pure_bind, bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
    qSigDdhSign_takeKB_32_eq _ _ (by
      simp only [v_zero_eval']
      exact (hP.x25519Base_len spkSk).le)]
  refine congrArg _ (funext fun (sig1 : (B 64).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
  refine congrArg _ (funext fun (seed : (B 64).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
    s1Prim_eval, simulateQ_primElimL_embedPrim, qKemKeyGen_primElim0,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure',
    pure_bind, pure_bind, bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
    qSigDdhSign_takeKB_1568_eq _ _ (by
      simp only [Expr.eval, v_zero_eval']
      exact ((hP.kemKeyGen_valid seed).1).le)]

theorem genSpkGdh2BH_eq (hP : CryptoWellFormedPrimitivesδ P)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) (env : Env Δ)
    (hV : ((pa2V (v pa)).eval env).length ≤ 32) :
    simulateQ (primElimL gapDhOracleSpec P) ((genSpkGdh2BH K pa sm bSt x).eval env) =
      simulateQ (primElimL gapDhOracleSpec P) ((genSpkGdh2B K pa sm bSt x).eval env) := by
  unfold genSpkGdh2BH genSpkGdh2B
  refine congr_sim_iteV _ _ _ _ _ _ _ rfl ?_
  refine congr_sim_caseOptV _ _ _ _ _ _ _ rfl fun ue => ?_
  rw [letV_loc, letV_loc, bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
  refine congrArg _ (funext fun (spkSkRaw : (B 32).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.gPrim_eval,
    simulateQ_primElimL_embedPrim, qX25519Base_primElim0,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure',
    pure_bind, pure_bind, letV_loc, letV_loc, letV_loc, letV_loc,
    bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
  refine congrArg _ (funext fun (rSpk : (B 64).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.gPrim_eval,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.gPrim_eval,
    qSigSign_takeKB_32_eq _ _ _ _ (by
      simp only [Expr.eval, v_eval_cons', v_zero_eval']
      exact ite_len_le_32 _ _ _ (by simpa only [pa2V, Expr.eval, v_eval_cons'] using hV)
        (hP.x25519Base_len spkSkRaw).le)]
  refine congrArg _ (funext fun (spkSig : (B 64).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
  refine congrArg _ (funext fun (seed : (B 64).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.gPrim_eval,
    simulateQ_primElimL_embedPrim, qKemKeyGen_primElim0,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.embedPrim_pure',
    pure_bind, pure_bind, bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind]
  refine congrArg _ (funext fun (rPq : (B 64).denote) => ?_)
  rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.gPrim_eval,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.gPrim_eval,
    qSigSign_takeKB_1568_eq _ _ _ _ (by
      simp only [Expr.eval, v_eval_cons', v_zero_eval']
      exact ((hP.kemKeyGen_valid seed).1).le)]

theorem sigKindGenSpkLegH_ref (hP : CryptoWellFormedPrimitivesδ P)
    (sA : sig1KeyActiveStTy.denote) (x : (Ty.prod .nat .nat : PT).denote)
    (hPk : sA.2.2.2.1.length ≤ 32) :
    simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindGenSpkLegH K).eval (.cons (liftSA P sA) (.cons x .nil))) =
      liftSNR P <$> simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindGenSpkLeg K).eval (.cons sA (.cons x .nil))) := by
  rw [← simulateQ_map, ← sigKindGenSpkLeg_lift P K sA x]
  have hPk' : (liftSA P sA).2.2.2.1.length ≤ 32 := hPk
  generalize liftSA P sA = sA' at hPk' ⊢
  unfold sigKindGenSpkLegH sigKindGenSpkLeg
  refine congr_sim_iteV _ _ _ _ _ _ _ rfl ?_
  refine congr_sim_iteV _ _ _ _ _ _ _ ?_ ?_
  · rw [letV_loc, letV_loc, bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
      sig1KeyTargetGenSpkBH_eq P K hP]
  · iterate 4 rw [letV_loc, letV_loc]
    rw [bindV_loc, bindV_loc, simulateQ_bind, simulateQ_bind,
      liftGdhToSigDdh_eval, liftGdhToSigDdh_eval, simulateQ_primElimL_embedGdhSigDdh,
      simulateQ_primElimL_embedGdhSigDdh]
    simp only [wrapSim2, bindV, Comp.eval, embedGdhSigDdh_bind, simulateQ_bind]
    rw [genSpkGdh2BH_eq P K hP _ _ _ _ _
      (by simp only [pa2V, pa2Mk, s1Pk, Expr.eval, v_eval_cons', v_zero_eval']; exact hPk')]

/-! ### Wrapped legs -/

theorem sigCorruptLeg_lift (sA : sig1KeyActiveStTy.denote) (u : ℕ) :
    (sigWrapGdh2NoFgLeg (qPayTy := .nat)
        fun pa sm bSt u => wrapBase2 pa sm (corruptB K bSt u)).eval
        (.cons (liftSA P sA) (.cons u .nil)) =
      liftSNR P <$> (sigWrapGdh2NoFgLeg (qPayTy := .nat)
        fun pa sm bSt u => wrapBase2 pa sm (corruptB K bSt u)).eval (.cons sA (.cons u .nil)) := by
  refine sigWrapGdh2NoFgLeg_lift P _ (fun _ _ _ _ _ _ => ?_) _ _
  exact wrapBase2_lift P _ _ _ _ _ (by glift_close []) (by glift_close [])
    (corruptB_lift P K _ _ _ _ (by glift_close []) (by glift_close []))

theorem sigGenOpkLeg_lift (sA : sig1KeyActiveStTy.denote)
    (x : (Ty.prod .nat (.prod .nat .nat) : PT).denote) :
    (sigWrapGdh2NoFgLeg (qPayTy := .prod .nat (.prod .nat .nat))
        fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B K pa sm bSt x)).eval
        (.cons (liftSA P sA) (.cons x .nil)) =
      liftSNR P <$> (sigWrapGdh2NoFgLeg (qPayTy := .prod .nat (.prod .nat .nat))
        fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B K pa sm bSt x)).eval
          (.cons sA (.cons x .nil)) := by
  refine sigWrapGdh2NoFgLeg_lift P _ (fun _ _ _ _ _ _ => ?_) _ _
  exact wrapSim2_lift P _ _ _ _ (by glift_close [])
    (genOpkGdh2B_lift P K _ _ _ _ _ _ (by glift_close []) (by glift_close [])
      (by glift_close []) (by glift_close []))

theorem sigTestLeg_lift (sA : sig1KeyActiveStTy.denote) (sid : sidT.denote) :
    (sigWrapGdh2NoFgLeg (qPayTy := sidT)
        fun pa sm bSt sid => wrapBase2 pa sm (testB K bSt sid)).eval
        (.cons (liftSA P sA) (.cons sid .nil)) =
      liftSNR P <$> (sigWrapGdh2NoFgLeg (qPayTy := sidT)
        fun pa sm bSt sid => wrapBase2 pa sm (testB K bSt sid)).eval
          (.cons sA (.cons sid .nil)) := by
  refine sigWrapGdh2NoFgLeg_lift P _ (fun _ _ _ _ _ _ => ?_) _ _
  exact wrapBase2_lift P _ _ _ _ _ (by glift_close []) (by glift_close [])
    (testB_lift P K _ _ _ _ (by glift_close []) (by glift_close []))

theorem sigRevealLeg_lift (sA : sig1KeyActiveStTy.denote) (sid : sidT.denote) :
    (sigWrapGdh2NoFgLeg (qPayTy := sidT)
        fun pa sm bSt sid => wrapBase2 pa sm (revealB K bSt sid)).eval
        (.cons (liftSA P sA) (.cons sid .nil)) =
      liftSNR P <$> (sigWrapGdh2NoFgLeg (qPayTy := sidT)
        fun pa sm bSt sid => wrapBase2 pa sm (revealB K bSt sid)).eval
          (.cons sA (.cons sid .nil)) := by
  refine sigWrapGdh2NoFgLeg_lift P _ (fun _ _ _ _ _ _ => ?_) _ _
  exact wrapBase2_lift P _ _ _ _ _ (by glift_close []) (by glift_close [])
    (revealB_lift P K _ _ _ _ (by glift_close []) (by glift_close []))

theorem sigRegisterLeg_lift (sA : sig1KeyActiveStTy.denote) (sk : (B 32).denote) :
    (sigWrapGdh2NoFgLeg (qPayTy := B 32)
        fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)).eval
        (.cons (liftSA P sA) (.cons sk .nil)) =
      liftSNR P <$> (sigWrapGdh2NoFgLeg (qPayTy := B 32)
        fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)).eval
          (.cons sA (.cons sk .nil)) := by
  refine sigWrapGdh2NoFgLeg_lift P _ (fun _ _ _ _ _ _ => ?_) _ _
  exact wrapSim2_lift P _ _ _ _ (by glift_close [])
    (registerGdhB_lift P _ _ _ _ _ (by glift_close []) (by glift_close []) (by glift_close []))

theorem sigRevealSpkLeg_lift (sA : sig1KeyActiveStTy.denote) (x : (Ty.prod .nat .nat : PT).denote) :
    (sigWrapGdh2NoFgLeg (qPayTy := .prod .nat .nat)
        fun pa sm bSt x => wrapBase2 pa sm (revealSpkB K bSt x)).eval
        (.cons (liftSA P sA) (.cons x .nil)) =
      liftSNR P <$> (sigWrapGdh2NoFgLeg (qPayTy := .prod .nat .nat)
        fun pa sm bSt x => wrapBase2 pa sm (revealSpkB K bSt x)).eval
          (.cons sA (.cons x .nil)) := by
  refine sigWrapGdh2NoFgLeg_lift P _ (fun _ _ _ _ _ _ => ?_) _ _
  exact wrapBase2_lift P _ _ _ _ _ (by glift_close []) (by glift_close [])
    (revealSpkB_lift P K _ _ _ _ (by glift_close []) (by glift_close []))

end Legs

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHNoSessLegsLift
