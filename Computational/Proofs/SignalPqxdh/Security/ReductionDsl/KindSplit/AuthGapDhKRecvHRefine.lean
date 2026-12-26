/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine -- proof-setup: allow-public-import

/-!
# Refinement `a1g2RecvKindProgH ≈ a1g2RecvKindProg` (Audit-M5 Arm 4 `gdhRecv`)

Under `primElimL sigAndDdhSpec P` and `CryptoWellFormedPrimitivesδ P`, proves `AuthCoinDropRel`
between `a1g2RecvKindProgH` and `a1g2RecvKindProg` on challenger base-point inputs by factoring
each modified leg into:
1. a same-environment (or `comp_eval_drop_tail`-bridged) primitive-elimination / coin-drop
   refinement between the hoisted and unhoisted legs (`fgM5RecvSendShadowLeg_coinDrop`,
   `fgM5RecvShadowB_elim`); and
2. an `EnvRel`/`ScrubAndSupp` root-list scrubbing & invariant-preservation theorem on the
   unhoisted leg (`fgM5RecvSendShadowLegC_scrub_and_pres`, `fgM5RecvShadowB_scrub_and_pres`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Bytes Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec Setup
  QueryBudget AuthQuery authSpec sigAndDdhSpec gapDhOracleSpec authMaxMsgLen authMaxWireLen)
open _root_.ReductionDsl (Ty Var Expr Comp Env pqAtomicSig pqAtomicOps PB)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface
  gapDhDdhOracle B U32 PTag)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security.FgGapDh1Key (liftGdhToSign)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authRespTy preKeyBundleTy handshakeHdrTy
  sessionIdTy fgPosTy fgPatchEntryTy principalEntryTy spkBundleEntryTy preKeyMsgTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (idealAuthSessionTy iasIkAPk
  iasPeerIkPk iasPeerSpkPk iasPeerOpkPk? iasEkAPk iasPeerPqspkPk iasKemCt
  iasEphAPk iasSpqrSalt? iasDrKey iasRk1 iasCk1_1 sameSaltKeyE widenB matchIdealAuthHandshakeC
  saltBytesE takeKB catB litB bytesBeq queryPrim hdrIkAPk hdrEkAPk hdrKemCt)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf renaming
  Ext → PrfExt, v → prfV, bindV → prfBindV, caseOptV → prfCaseOptV, eCaseOpt → prfECaseOpt
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext renaming wk → prfExtWk
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp_eval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v letV bindV caseOptV findMV anyMV eMap eCaseOpt eLet eLet2 kyberEq
  natEq nat2Eq nat3Eq sendGuardE
  stPrin stSpks stOpks stUsedO stUsedN stUpd
  peSecIKA0 peCorrupted sbSpkSk oeUpd
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdIkAPk hdEkAPk pmEphAPk pmPqMsg pmAeadCt
  fgSimTy sendQTy recvQTy a1gParams2Ty quadTy patchKeyTy rootEntryTy twoSideC twoSideOptC firstMsgADE
  fsBase fsL fsRootL fsPows fsUpd q4 kyberCheckE
  koskSenderOkPowsC findHonestC findHonestHC isAdvPowsC
  aNone aRecvHonest aRecvUnfresh)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal compRename_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primVal primElim0 primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine
  (simulateQ_findML simulateQ_anyML)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine
  (findHonest_elim koskBundleOkPows_elim resolveSigPk_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy authRespAtomicTy aNoneAtomicE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  sessAuxLegTy a1g2ShadowStTy seqFgEntryTy seqRootEntryTy patchWithShadowC rootPatchWithShadowC
  auxSessSliceE auxPutSessSliceE liftGdh1 a1gHaltGuard2E
  saFgSess saFgCtr saRootSess saRootCtr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine (
  AuthCoinDropRel embedPrim_elim
  liftGdh1_eval mem_support_liftGdhToSign mem_support_map_iff'
  AuthBaseStInv AuthSimBaseInv AuthSimFullInv A1gFullShadowInv
  v_eval_cons v_zero_eval comp_bind_eval comp_ite_eval queryPrimC_gdh_elim queryPrim_primElim0
  findHonestC_primElim0 boolOr_eval isSomeE_eval
  letV_eval letV_eval_eq bindV_eval_eq caseOptV_eval_eq
  sim_letV_eq sim_iteC_eq sim_caseOptV_eq sim_bindV_eq
  sim_letV_eq_diff sim_iteC_eq_diff sim_caseOptV_eq_diff sim_bindV_eq_diff
  rel_letV rel_iteC_L rel_letV_R rel_letV_R_gen rel_ret_R rel_iteC_R rel_caseOptV_R
  rel_bindV_liftChalPureR rel_bindV_koskR rel_bindV_coin4R rel_kosk_b5_split
  sendBundleOkB5E_eval of_boolNot_eval_true of_boolNot_eval_false
  sendB5_bad_len_reject liftChal_elim_gdh
  CompRetInLast authSimFullInv_of_eq_fields recvStUpdE authBaseStInv_recvUpd
  AuthSpecC mem_init_mapComp posIs32 scrubSim scrubSimAtom scrubA1gSt
  projVal_scrubSimAtom scrubSimAtom_embedVal authSimBaseInv_scrubSim
  bind_congr_eq comp_ret_eval ckx_get_succ ckx_get_zero
  comp_eval_drop_tail comp_eval_drop_tail2 eAny_eval_congr eFind_eval_congr
  mkSecretPosC_primElimL_eval twoSideC_supp_posIs32 patchWithShadowC_supp_rk32
  ScrubMask simMask midSimMask simMask_rel_scrub eq_midSim_of_mask compMapOk
  EnvRel
  ScrubAndSupp scrubAndSupp_letV_mask scrubAndSupp_iteC scrubAndSupp_caseOptV
  scrubAndSupp_bindV scrubAndSupp_rootPatch_env
  scrubAndSupp_of_raw_compRetInLast SasGoal scrubAndSupp_sasStepN sas_letV
  sessOutTy scrubSessOut SessFullInv liftGdh1_rel_and_supp auxPutSessSliceE_eval
  a1gHaltGuard2E_scrub_eq
  a1gArm_initPrin_step_q a1gArm_corrupt_step_q a1gArm_genSPK_step_q a1gArm_genOPK_step_q
  a1gArm_ro_step_q a1gArm_roRoot_step_q a1gArm_revealDh_step_q a1gArm_register_step_q
  dispatchAuthQEval_match a1gShadowSt_init_inv costedReduction_auth_elim_scrub)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv (
  m5RecvExtraTy a1g2RecvShadowStTy iasAdG iasAeadCtG iasMsgPlainWireG
  liftA1gArmRen a1gRecvLiftA1gArm
  checkBundleProvExactGdhC checkBundleSpkHonIdealGdhC
  fgInitRecv2Dsl a1g2RecvInitDsl
  fgM5RecvSendShadowC fgM5RecvSendShadowLegC fgM5RecvShadowC fgM5RecvShadowB fgExtractM5RecvK
  a1gRecvArm_send a1gRecvArm_recv a1g2RecvKindInit a1g2RecvKindHandle a1g2RecvKindFinish
  a1g2RecvKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH (
  clampBundleB5E koskSenderOkPowsHC checkBundleProvExactGdhCH checkBundleSpkHonIdealGdhCH
  matchIdealAuthHandshakePreC
  fgM5RecvSendShadowCH fgM5RecvSendShadowLegCH fgM5RecvShadowCH fgM5RecvShadowBH
  a1gRecvArm_sendH a1gRecvArm_recvH a1g2RecvKindHandleH a1g2RecvKindProgH)

/-! ## 1. Abbreviations, invariants, and local automation macros -/

private abbrev PT := Ty pqSig
private abbrev E (Γ : List PT) (t : PT) := Expr pqxdhOps Γ t
private abbrev CG (Γ : List PT) (t : PT) := Comp pqxdhOps pqGapDhIface Γ t
local macro "simG" P:term:max m:term:max : term =>
  `(simulateQ (primElimL gapDhOracleSpec $P) $m)
local macro "simA" P:term:max m:term:max : term =>
  `(simulateQ (primElimL AuthSpecC $P) $m)

private abbrev m5SendOutTy : PT :=
  .prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))

private noncomputable def scrubM5SendOut (r : m5SendOutTy.denote) : m5SendOutTy.denote :=
  (r.1, (scrubSim r.2.1, r.2.2))

private def M5SendFullInv (P : Primitives) (r : m5SendOutTy.denote) : Prop :=
  AuthSimFullInv P r.2.1 ∧
  ∀ se ∈ r.2.2.1.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true

private def scrubA1gRecvSt (s : a1g2RecvShadowStTy.denote) : a1g2RecvShadowStTy.denote :=
  (scrubA1gSt s.1, s.2)

private def A1gRecvFullInv (P : Primitives) (s : a1g2RecvShadowStTy.denote) : Prop :=
  A1gFullShadowInv P s.1

private theorem firstMsgADE_eval_congr {Γ₁ Γ₂ : List PT}
    {a₁ b₁ c₁ : E Γ₁ (B 32)} {d₁ : E Γ₁ _} {ρ₁ : Env Γ₁}
    {a₂ b₂ c₂ : E Γ₂ (B 32)} {d₂ : E Γ₂ _} {ρ₂ : Env Γ₂}
    (ha : a₁.eval ρ₁ = a₂.eval ρ₂) (hb : b₁.eval ρ₁ = b₂.eval ρ₂)
    (hc : c₁.eval ρ₁ = c₂.eval ρ₂) (hd : d₁.eval ρ₁ = d₂.eval ρ₂) :
    (firstMsgADE a₁ b₁ c₁ d₁).eval ρ₁ = (firstMsgADE a₂ b₂ c₂ d₂).eval ρ₂ := by
  have hLit : ∀ {Γ : List PT} (a b c : E Γ (B 32)) (d : E Γ _) (ρ : Env Γ),
      (firstMsgADE a b c d).eval ρ =
        (firstMsgADE (.litBytes 32 (a.eval ρ)) (.litBytes 32 (b.eval ρ))
          (.litBytes 32 (c.eval ρ)) (.litBytes _ (d.eval ρ))).eval .nil :=
    fun _ _ _ _ _ => rfl
  rw [hLit a₁ b₁ c₁ d₁ ρ₁, hLit a₂ b₂ c₂ d₂ ρ₂, ha, hb, hc, hd]

private theorem twoSideC_eval_congr {Δ₁ Δ₂ : List PT}
    {q₁ : E Δ₁ quadTy} {q₂ : E Δ₂ quadTy} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hq : q₁.eval ρ₁ = q₂.eval ρ₂) :
    (twoSideC q₁).eval ρ₁ = (twoSideC q₂).eval ρ₂ := by
  have h1 : ∀ {Δ : List PT} (q : E Δ quadTy) (ρ : Env Δ),
      (twoSideC q).eval ρ = (twoSideC (.var .zero)).eval (.cons (q.eval ρ) .nil) := by
    intro Δ q ρ
    unfold twoSideC
    rw [letV_eval, letV_eval]
    refine comp_eval_drop_tail ?_ _ _
    rfl
  rw [h1 q₁ ρ₁, h1 q₂ ρ₂, hq]

private theorem twoSideOptC_eval_congr {Δ₁ Δ₂ : List PT}
    {q₁ : E Δ₁ (.opt quadTy)} {q₂ : E Δ₂ (.opt quadTy)} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hq : q₁.eval ρ₁ = q₂.eval ρ₂) :
    (twoSideOptC q₁).eval ρ₁ = (twoSideOptC q₂).eval ρ₂ := by
  unfold twoSideOptC
  rw [caseOptV_eval_eq, caseOptV_eval_eq, hq]
  cases q₂.eval ρ₂ with
  | none => rfl
  | some q =>
    dsimp only [bindV, Comp.eval]
    rw [twoSideC_eval_congr (rfl : (v (.zero : Var (quadTy :: Δ₁) quadTy)).eval (.cons q ρ₁) =
      (v (.zero : Var (quadTy :: Δ₂) quadTy)).eval (.cons q ρ₂))]
    rfl

private theorem patchWithShadowC_eval_congr {K_ro : ℕ} {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    {k₁ : Var Γ₁ patchKeyTy} [Ext Γ₁ Δ₁] {fgL₁ : E Δ₁ (.list fgPatchEntryTy)}
    {fgS₁ : E Δ₁ (.list seqFgEntryTy)} {fgC₁ : E Δ₁ .nat} {ρ₁ : Env Δ₁}
    {k₂ : Var Γ₂ patchKeyTy} [Ext Γ₂ Δ₂] {fgL₂ : E Δ₂ (.list fgPatchEntryTy)}
    {fgS₂ : E Δ₂ (.list seqFgEntryTy)} {fgC₂ : E Δ₂ .nat} {ρ₂ : Env Δ₂}
    (hk : (v k₁).eval ρ₁ = (v k₂).eval ρ₂) (hL : fgL₁.eval ρ₁ = fgL₂.eval ρ₂)
    (hS : fgS₁.eval ρ₁ = fgS₂.eval ρ₂) (hC : fgC₁.eval ρ₁ = fgC₂.eval ρ₂) :
    (patchWithShadowC K_ro k₁ fgL₁ fgS₁ fgC₁).eval ρ₁ =
      (patchWithShadowC K_ro k₂ fgL₂ fgS₂ fgC₂).eval ρ₂ := by
  let T : PT := .prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat)
  have h1 : ∀ {Γ Δ : List PT} (k : Var Γ patchKeyTy) [Ext Γ Δ]
      (fgL : E Δ (.list fgPatchEntryTy)) (fgS : E Δ (.list seqFgEntryTy)) (fgC : E Δ .nat) (ρ : Env Δ),
      (patchWithShadowC K_ro k fgL fgS fgC).eval ρ =
        (patchWithShadowC K_ro (.zero : Var [patchKeyTy, T] patchKeyTy)
          (.fst (.var (.succ .zero))) (.fst (.snd (.var (.succ .zero))))
          (.snd (.snd (.var (.succ .zero))))).eval
          (.cons ((v k).eval ρ) (.cons (fgL.eval ρ, (fgS.eval ρ, fgC.eval ρ)) .nil)) := by
    intro Γ Δ k _ fgL fgS fgC ρ
    unfold patchWithShadowC
    rw [letV_eval, letV_eval]
    refine comp_eval_drop_tail2 (Ext.wk k) ?_ _ _
    rfl
  rw [h1 k₁ fgL₁ fgS₁ fgC₁ ρ₁, h1 k₂ fgL₂ fgS₂ fgC₂ ρ₂, hk, hL, hS, hC]

private theorem rootPatchWithShadowC_eval_congr {K_ro : ℕ} {Δ₁ Δ₂ : List PT}
    {rk₁ : E Δ₁ (B 32)} {pos₁ : E Δ₁ fgPosTy} {rL₁ : E Δ₁ (.list rootEntryTy)}
    {rS₁ : E Δ₁ (.list seqRootEntryTy)} {rC₁ : E Δ₁ .nat} {ρ₁ : Env Δ₁}
    {rk₂ : E Δ₂ (B 32)} {pos₂ : E Δ₂ fgPosTy} {rL₂ : E Δ₂ (.list rootEntryTy)}
    {rS₂ : E Δ₂ (.list seqRootEntryTy)} {rC₂ : E Δ₂ .nat} {ρ₂ : Env Δ₂}
    (hrk : rk₁.eval ρ₁ = rk₂.eval ρ₂) (hpos : pos₁.eval ρ₁ = pos₂.eval ρ₂)
    (hL : rL₁.eval ρ₁ = rL₂.eval ρ₂) (hS : rS₁.eval ρ₁ = rS₂.eval ρ₂)
    (hC : rC₁.eval ρ₁ = rC₂.eval ρ₂) :
    (rootPatchWithShadowC K_ro rk₁ pos₁ rL₁ rS₁ rC₁).eval ρ₁ =
      (rootPatchWithShadowC K_ro rk₂ pos₂ rL₂ rS₂ rC₂).eval ρ₂ := by
  have h1 : ∀ {Δ : List PT} (rk : E Δ (B 32)) (pos : E Δ fgPosTy)
      (rL : E Δ (.list rootEntryTy)) (rS : E Δ (.list seqRootEntryTy)) (rC : E Δ .nat) (ρ : Env Δ),
      (rootPatchWithShadowC K_ro rk pos rL rS rC).eval ρ =
        (rootPatchWithShadowC K_ro (.fst (.var .zero)) (.fst (.snd (.var .zero)))
          (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.snd (.snd (.var .zero)))))
          (.snd (.snd (.snd (.snd (.var .zero)))))).eval
          (.cons (rk.eval ρ, (pos.eval ρ, (rL.eval ρ, (rS.eval ρ, rC.eval ρ)))) .nil) := by
    intro Δ rk pos rL rS rC ρ
    unfold rootPatchWithShadowC
    rw [letV_eval, letV_eval]
    refine comp_eval_drop_tail ?_ _ _
    rfl
  rw [h1 rk₁ pos₁ rL₁ rS₁ rC₁ ρ₁, h1 rk₂ pos₂ rL₂ rS₂ rC₂ ρ₂, hrk, hpos, hL, hS, hC]

private theorem kyberCheckE_eval_congr (K : ℕ) {Δ₁ Δ₂ : List PT}
    {u₁ : E Δ₁ (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {e₁ : E Δ₁ (.prod .nat (.prod U32 (.prod U32 (B 32))))} {ρ₁ : Env Δ₁}
    {u₂ : E Δ₂ (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {e₂ : E Δ₂ (.prod .nat (.prod U32 (.prod U32 (B 32))))} {ρ₂ : Env Δ₂}
    (hu : u₁.eval ρ₁ = u₂.eval ρ₂) (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (kyberCheckE K u₁ e₁).eval ρ₁ = (kyberCheckE K u₂ e₂).eval ρ₂ := by
  dsimp only [kyberCheckE, eLet2, eLet, Expr.eval, v_eval_cons, v_zero_eval]
  refine ite_congr (congrArg (· = true) (eAny_eval_congr hu fun _ => ?_))
    (fun _ => by rw [hu]) (fun _ => by rw [hu, he])
  dsimp only [kyberEq, natEq, Expr.eval, v_eval_cons, v_zero_eval]
  rw [he]
  rfl

private theorem sim_bindV_queryPrimC {P : Primitives} {Γ₁ Γ₂ : List PT} {g : PTag} {τ : PT}
    {e₁ : E Γ₁ g.dom} {e₂ : E Γ₂ g.dom}
    {k₁ : Var (g.cod :: Γ₁) g.cod → CG (g.cod :: Γ₁) τ}
    {k₂ : Var (g.cod :: Γ₂) g.cod → CG (g.cod :: Γ₂) τ}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ a : g.cod.denote,
      simG P ((k₁ .zero).eval (.cons a ρ₁)) = simG P ((k₂ .zero).eval (.cons a ρ₂))) :
    simG P ((bindV (.queryPrimC (C := gapDhDdhOracle) g e₁) k₁).eval ρ₁) =
      simG P ((bindV (.queryPrimC (C := gapDhDdhOracle) g e₂) k₂).eval ρ₂) := by
  rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind,
    queryPrimC_gdh_elim, queryPrimC_gdh_elim, he, pure_bind, pure_bind]
  exact hk _

private theorem sim_letV_eq_diff' {P : Primitives} {Γ₁ Γ₂ : List PT} {τ₁ τ₂ : PT}
    {e₁ : E Γ₁ τ₁} {k₁ : Var (τ₁ :: Γ₁) τ₁ → CG (τ₁ :: Γ₁) τ₂} {ρ₁ : Env Γ₁}
    {e₂ : E Γ₂ τ₁} {k₂ : Var (τ₁ :: Γ₂) τ₁ → CG (τ₁ :: Γ₂) τ₂} {ρ₂ : Env Γ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ a : τ₁.denote,
      simG P ((k₁ .zero).eval (.cons a ρ₁)) = simG P ((k₂ .zero).eval (.cons a ρ₂))) :
    simG P ((letV e₁ k₁).eval ρ₁) = simG P ((letV e₂ k₂).eval ρ₂) :=
  sim_letV_eq_diff he fun a _ => hk a

private theorem sim_iteC_eq_diff' {P : Primitives} {Γ₁ Γ₂ : List PT} {τ : PT}
    {b₁ : E Γ₁ .bool} {t₁ e₁ : CG Γ₁ τ} {ρ₁ : Env Γ₁}
    {b₂ : E Γ₂ .bool} {t₂ e₂ : CG Γ₂ τ} {ρ₂ : Env Γ₂}
    (hb : b₁.eval ρ₁ = b₂.eval ρ₂)
    (ht : simG P (t₁.eval ρ₁) = simG P (t₂.eval ρ₂))
    (he : simG P (e₁.eval ρ₁) = simG P (e₂.eval ρ₂)) :
    simG P ((Comp.iteC b₁ t₁ e₁).eval ρ₁) = simG P ((Comp.iteC b₂ t₂ e₂).eval ρ₂) :=
  sim_iteC_eq_diff hb (fun _ => ht) (fun _ => he)

/-! ## 2. Bundle-clamp and hoisted-helper primitive-elimination lemmas -/

private theorem eval_bytesTakeK {Γ : List PT} {k : ℕ+} (e : E Γ (B k)) (ρ : Env Γ) :
    (Expr.bytesTakeK k e).eval ρ = (e.eval ρ).take k := rfl

private theorem eval_bytesLen {Γ : List PT} {k : ℕ+} (e : E Γ (B k)) (ρ : Env Γ) :
    (Expr.bytesLen e).eval ρ = (e.eval ρ).length := rfl

private theorem eval_bytesBeq {Γ : List PT} {k : ℕ+} (a b : E Γ (B k)) (ρ : Env Γ) :
    (Expr.bytesBeq a b).eval ρ = (a.eval ρ == b.eval ρ) := rfl

private theorem clampBundleB5E_eval_of_b5 {Γ : List PT} (opk : Bool)
    (buE : E Γ preKeyBundleTy) (ρ : Env Γ)
    (hSG : (if opk then !(buE.eval ρ).2.2.2.2.1.isSome
      else (buE.eval ρ).2.2.2.2.1.isSome) = false)
    (hB5 : (decide ((buE.eval ρ).1.length = 32) &&
       decide ((buE.eval ρ).2.2.1.length = 32) &&
       (if opk then
          match (buE.eval ρ).2.2.2.2.1 with
          | none => false
          | some o => decide (o.2.length = 32)
        else true) &&
       decide ((buE.eval ρ).2.2.2.2.2.2.1.length = 1568) &&
       decide ((buE.eval ρ).2.2.2.1.length = 64) &&
       decide ((buE.eval ρ).2.2.2.2.2.2.2.length = 64)) = true) :
    (clampBundleB5E buE).eval ρ = buE.eval ρ := by
  simp only [Bool.and_eq_true] at hB5
  obtain ⟨⟨⟨⟨⟨hik, hspk⟩, hopk⟩, hpq⟩, hssig⟩, hpqsig⟩ := hB5
  have hTake := fun {b : Bytes} {k : ℕ} (h : decide (b.length = k) = true) =>
    List.take_of_length_le (of_decide_eq_true h).le
  dsimp only [clampBundleB5E, buMk, buIkB, buSpkId, buSpkB, buSpkSig, buOpkB,
    buPqspkId, buPqspkB, buPqspkSig, eCaseOpt]
  generalize hbu : buE.eval ρ = bu
  rcases bu with ⟨ik, spkId, spk, spkSig, opk?, pqspkId, pqspk, pqspkSig⟩
  simp only [hbu] at hik hspk hopk hpq hssig hpqsig hSG
  simp only [Expr.eval, eval_bytesTakeK, v_zero_eval, PNat.val_ofNat, hbu,
    hTake hik, hTake hspk, hTake hssig, hTake hpq, hTake hpqsig]
  cases opk? with
  | none => rfl
  | some o =>
    cases opk with
    | false => simp at hSG
    | true =>
      rcases o with ⟨oid, opkPk⟩
      simp only [↓reduceIte] at hopk
      change (ik, spkId, spk, spkSig, some (oid, List.take 32 opkPk),
          pqspkId, pqspk, pqspkSig) = _
      rw [hTake hopk]

private theorem findHonestHC_gdh_elim (P : Primitives) (S : Setup) (K : ℕ)
    {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    (st₁ : Var Γ₁ authStateTy) [Ext Γ₁ Δ₁] (ik₁ : E Δ₁ (B 32)) (ρ₁ : Env Δ₁)
    (st₂ : Var Γ₂ authStateTy) [Ext Γ₂ Δ₂] (ik₂ : E Δ₂ (B 32)) (ρ₂ : Env Δ₂)
    (hst : (v st₁).eval ρ₁ = (v st₂).eval ρ₂) (hik : ik₁.eval ρ₁ = ik₂.eval ρ₂) :
    simG P ((Comp.liftChal (C := gapDhDdhOracle) (findHonestHC S K st₁ ik₁)).eval ρ₁) =
      simG P ((Comp.liftChal (C := gapDhDdhOracle) (findHonestC S K st₂ ik₂)).eval ρ₂) := by
  rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim,
    findHonest_elim S K P st₁ ik₁ ρ₁,
    findHonestC_primElim0 P S K st₁ ik₁ ρ₁, findHonestC_primElim0 P S K st₂ ik₂ ρ₂, hst, hik]

private theorem koskSenderOkPowsHC_elim (P : Primitives) (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List PT}
    (st₁ : Var Γ₁ authStateTy) (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32))))
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] (ik₁ : E Δ₁ (B 32)) (ρ₁ : Env Δ₁)
    (st₂ : Var Γ₁' authStateTy) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32))))
    [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] (ik₂ : E Δ₂ (B 32)) (ρ₂ : Env Δ₂)
    (hst : (v st₁).eval ρ₁ = (v st₂).eval ρ₂)
    (hpows : (v pows₁).eval ρ₁ = (v pows₂).eval ρ₂)
    (hik : ik₁.eval ρ₁ = ik₂.eval ρ₂) :
    simG P ((Comp.liftChal (C := gapDhDdhOracle) (koskSenderOkPowsHC S K st₁ pows₁ ik₁)).eval ρ₁) =
      simG P ((Comp.liftChal (C := gapDhDdhOracle) (koskSenderOkPowsC S K st₂ pows₂ ik₂)).eval ρ₂) := by
  rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim]
  congr 1
  unfold koskSenderOkPowsHC koskSenderOkPowsC
  refine sim_letV_eq_diff hik fun ik _ => ?_
  refine sim_bindV_eq_diff ?_ fun f => ?_
  · rw [findHonest_elim S K P, findHonestC_primElim0, findHonestC_primElim0]
    simp only [v_eval_cons, v_zero_eval, hst]
  · refine sim_bindV_eq_diff ?_ fun _ => by
      dsimp only [Comp.eval, Expr.eval, isSomeE_eval, boolOr_eval, v_eval_cons, v_zero_eval]
      rfl
    unfold isAdvPowsC
    rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind,
      queryPrim_primElim0, queryPrim_primElim0, pure_bind, pure_bind,
      comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure]
    change pure ((((v pows₁).eval ρ₁).take K).any _) = pure ((((v pows₂).eval ρ₂).take K).any _)
    rw [hpows]
    dsimp only [v_eval_cons, v_zero_eval]
    rfl

private theorem bindV_pow8_gdh (P : Primitives) {Γ : List PT} (e : E Γ (B 32)) {α : PT}
    (k : Var (B 32 :: Γ) (B 32) → CG (B 32 :: Γ) α) (ρ : Env Γ) :
    simG P ((bindV (.queryPrimC (C := gapDhDdhOracle) .pow8 e) k).eval ρ) =
      simG P ((k .zero).eval (.cons (P.pow8 (e.eval ρ)) ρ)) := by
  rw [bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind]
  rfl

private theorem bindV_pow8_prim0 (P : Primitives) {Γ : List PT} {β : PT} (e : E Γ (B 32))
    (k : Var (B 32 :: Γ) (B 32) → Comp pqxdhOps pqPrimIface (B 32 :: Γ) β) (ρ : Env Γ) :
    simulateQ (primElim0 P) ((prfBindV
        (queryPrim PTag.pow8 e) k).eval ρ) =
      simulateQ (primElim0 P) ((k .zero).eval (.cons (P.pow8 (e.eval ρ)) ρ)) := by
  dsimp only [prfBindV, Comp.eval]
  rw [simulateQ_bind]
  simp [pqPrimIface]
  rfl

private theorem anyMV_pow8_hoist_elim (P : Primitives) (K : ℕ) {Δ : List PT} {τ : PT}
    (keyE : E Δ (B 32)) (lH : E (B 32 :: Δ) (.list τ)) (lC : E Δ (.list τ))
    (pH : Var (τ :: B 32 :: Δ) τ → CG (τ :: B 32 :: Δ) .bool)
    (pC : Var (τ :: Δ) τ → CG (τ :: Δ) .bool) (ρ : Env Δ)
    (hl : lH.eval (.cons (P.pow8 (keyE.eval ρ)) ρ) = lC.eval ρ)
    (hp : ∀ x, simG P ((pH .zero).eval (.cons x (.cons (P.pow8 (keyE.eval ρ)) ρ))) =
      simG P ((pC .zero).eval (.cons x ρ))) :
    simG P ((bindV (.queryPrimC (C := gapDhDdhOracle) .pow8 keyE) fun _ => anyMV K lH pH).eval ρ) =
      simG P ((anyMV K lC pC).eval ρ) := by
  rw [bindV_pow8_gdh]
  dsimp only [anyMV, Comp.anyBoundedM, Comp.eval]
  rw [simulateQ_anyML, simulateQ_anyML, hl]
  exact congrArg (fun g => _root_.ReductionDsl.anyML g _) (funext hp)

private theorem checkBundleProvExactGdhCH_elim (P : Primitives) (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    simG P ((checkBundleProvExactGdhCH S F st bu).eval ρ) =
      simG P ((checkBundleProvExactGdhC S F st bu).eval ρ) := by
  unfold checkBundleProvExactGdhCH checkBundleProvExactGdhC
  refine sim_bindV_eq (findHonestHC_gdh_elim P S F.K_on st _ ρ st _ ρ rfl rfl) fun _ =>
    sim_caseOptV_eq rfl fun _ => sim_letV_eq fun _ _ => sim_letV_eq fun _ _ =>
    sim_letV_eq fun _ _ => sim_bindV_eq (sim_caseOptV_eq rfl fun _ =>
      anyMV_pow8_hoist_elim P _ _ _ _ _ _ _ rfl fun _ => by
        rw [bindV_pow8_gdh, bindV_pow8_gdh, bindV_pow8_gdh]
        rfl) fun _ => rfl

private theorem checkBundleSpkHonIdealGdhCH_elim (P : Primitives) (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    simG P ((checkBundleSpkHonIdealGdhCH S F st bu).eval ρ) =
      simG P ((checkBundleSpkHonIdealGdhC S F st bu).eval ρ) := by
  unfold checkBundleSpkHonIdealGdhCH checkBundleSpkHonIdealGdhC
  refine sim_bindV_eq (findHonestHC_gdh_elim P S F.K_on st _ ρ st _ ρ rfl rfl) fun _ =>
    sim_caseOptV_eq rfl fun _ => sim_letV_eq fun _ _ => sim_letV_eq fun _ _ =>
      anyMV_pow8_hoist_elim P _ _ _ _ _ _ _ rfl fun _ => by
        rw [bindV_pow8_gdh, bindV_pow8_gdh, bindV_pow8_gdh]
        rfl

private theorem matchIdeal_findMV_elim (P : Primitives) (N : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ₁ Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Δ₂ : List PT}
    (pIk1 : Var Γ₁ (B 32)) (pPeerIk1 : Var Γ₂ (B 32)) (pSpk1 : Var Γ₃ (B 32))
    (pOpk1? : Var Γ₄ (.opt (B 32))) (pEk1 : Var Γ₅ (B 32)) (pqspkB₁ : Var Γ₆ (B 1568))
    (kemLenOk : Var Γ₇ .bool) (kemCt1568 : Var Γ₈ (B 1568))
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₄ Δ₁]
    [Ext Γ₅ Δ₁] [Ext Γ₆ Δ₁] [Ext Γ₇ Δ₁] [Ext Γ₈ Δ₁]
    (l₁ : E Δ₁ (.list idealAuthSessionTy)) (ρ₁ : Env Δ₁)
    (ikB₂ : Var Γ₁' (B 32)) (spkB₂ : Var Γ₂' (B 32)) (opkB₂? : Var Γ₃' (.opt (B 32)))
    (pqspkB₂ : Var Γ₄' (B 1568)) (hdr₂ : Var Γ₅' handshakeHdrTy)
    [PrfExt Γ₁' Δ₂] [PrfExt Γ₂' Δ₂] [PrfExt Γ₃' Δ₂] [PrfExt Γ₄' Δ₂] [PrfExt Γ₅' Δ₂]
    (l₂ : E Δ₂ (.list idealAuthSessionTy)) (ρ₂ : Env Δ₂)
    (hL : l₁.eval ρ₁ = l₂.eval ρ₂)
    (hpIk : (v pIk1).eval ρ₁ = P.pow8 ((prfV hdr₂).eval ρ₂).1)
    (hpPeerIk : (v pPeerIk1).eval ρ₁ = P.pow8 ((prfV ikB₂).eval ρ₂))
    (hpSpk : (v pSpk1).eval ρ₁ = P.pow8 ((prfV spkB₂).eval ρ₂))
    (hpOpk : (v pOpk1?).eval ρ₁ = ((prfV opkB₂?).eval ρ₂).map P.pow8)
    (hpEk : (v pEk1).eval ρ₁ = P.pow8 ((prfV hdr₂).eval ρ₂).2.1)
    (hpqspk : (v pqspkB₁).eval ρ₁ = (prfV pqspkB₂).eval ρ₂)
    (hkemLen : (v kemLenOk).eval ρ₁ = true)
    (hkemCt : (v kemCt1568).eval ρ₁ = ((prfV hdr₂).eval ρ₂).2.2.2.2.2) :
    simG P ((findMV N l₁ fun s =>
        matchIdealAuthHandshakePreC pIk1 pPeerIk1 pSpk1 pOpk1? pEk1
          pqspkB₁ kemLenOk kemCt1568 s).eval ρ₁) =
      simG P ((findMV N l₂ fun s => Comp.liftChal (C := gapDhDdhOracle)
        (matchIdealAuthHandshakeC ikB₂ spkB₂ opkB₂? pqspkB₂ hdr₂ s)).eval ρ₂) := by
  dsimp only [findMV, Comp.findBoundedM, Comp.eval]
  rw [simulateQ_findML, simulateQ_findML, hL]
  refine congrArg (fun f => _root_.ReductionDsl.findML f ((l₂.eval ρ₂).take N)) (funext fun s => ?_)
  unfold matchIdealAuthHandshakePreC matchIdealAuthHandshakeC
  rw [Comp.eval_liftChal, embedPrim_elim]
  rw [bindV_pow8_gdh, bindV_pow8_gdh, bindV_pow8_gdh, bindV_eval_eq, simulateQ_bind]
  conv_rhs =>
    arg 1
    rw [bindV_pow8_prim0, bindV_pow8_prim0, bindV_pow8_prim0, bindV_pow8_prim0,
      bindV_pow8_prim0, bindV_pow8_prim0]
    rw [show ∀ {Γ : List PT} {τ₁ τ₂ : PT} (c : Comp pqxdhOps pqPrimIface Γ τ₁)
          (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₂) (ρ : Env Γ),
          (prfBindV c k).eval ρ =
            (c.eval ρ >>= fun a => (k .zero).eval (.cons a ρ)) from fun _ _ _ => rfl,
      simulateQ_bind]
  conv_lhs =>
    arg 1
    rw [caseOptV_eval_eq]
    simp only [v_eval_cons]
    rw [hpOpk]
  conv_rhs =>
    arg 1
    arg 1
    dsimp only [prfCaseOptV, Comp.caseOptC, Comp.eval]
  cases hOpkB : (prfV opkB₂?).eval ρ₂
  all_goals
    cases hsOpk : s.2.2.2.2.1
    all_goals
      dsimp only [prfV, Expr.eval] at hOpkB
      dsimp only [Option.map]
      conv_lhs =>
        arg 1
        rw [caseOptV_eval_eq]
      dsimp only [iasPeerOpkPk?, v, prfV, Ext.wk, prfExtWk, Var.vz, Var.vs, Expr.eval]
      simp only [ckx_get_succ, ckx_get_zero]
      rw [hOpkB, hsOpk]
      dsimp only []
      simp only [comp_ret_eval, simulateQ_pure, pure_bind, bindV_pow8_gdh P, bindV_pow8_prim0 P]
      dsimp only [Expr.eval, v, prfV, hdrIkAPk, hdrEkAPk, hdrKemCt,
        Var.vz, Var.vs, primVal, iasIkAPk, iasPeerIkPk,
        iasPeerSpkPk, iasEkAPk, iasPeerPqspkPk, iasKemCt, PTag.enc, PTag.dec]
      dsimp only [Expr.eval, v, prfV]
        at hpIk hpPeerIk hpSpk hpEk hpqspk hkemLen hkemCt
      simp only [eval_bytesBeq, Expr.eval, ckx_get_succ, ckx_get_zero]
      rw [hpIk, hpPeerIk, hpSpk, hpEk, hpqspk, hkemLen, hkemCt, Bool.true_and]
      simp [_root_.SignalPqxdh.Security.embedPrim, Expr.eval]

/-! ## 3. `fgM5RecvSendShadowLegCH` refinement, scrubbing, and base preservation -/

private theorem sim_letV_L {P : Primitives} {Γ₀ : List PT} {τ₁ τ₂ : PT}
    {e : E Γ₀ τ₁} {k : Var (τ₁ :: Γ₀) τ₁ → CG (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    {m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    (a : τ₁.denote) (ha : e.eval ρ = a)
    (hk : simG P ((k .zero).eval (.cons a ρ)) = m₂) :
    simG P ((letV e k).eval ρ) = m₂ :=
  (letV_eval_eq e a ha k).symm ▸ hk

private theorem sendGuardE_eval {Γ : List PT} (opk : Bool) (xE : E Γ sendQTy) (ρ : Env Γ) :
    (sendGuardE opk xE).eval ρ =
      if opk then !(xE.eval ρ).2.2.1.2.2.2.2.1.isSome
      else (xE.eval ρ).2.2.1.2.2.2.2.1.isSome := by
  cases opk
  · simp [sendGuardE, isSomeE_eval, buOpkB, Expr.eval]
  · simp [sendGuardE, isSomeE_eval, buOpkB, Expr.eval]

private theorem fgM5RecvSendShadowLeg_coinDrop {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (ρ : Env [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy))])
    (hSim : AuthSimBaseInv P (ρ.get .zero).1) :
    AuthCoinDropRel
      (simG P ((fgM5RecvSendShadowLegCH S F opk).eval ρ))
      (simG P ((fgM5RecvSendShadowLegC S F opk).eval ρ)) := by
  unfold fgM5RecvSendShadowLegCH fgM5RecvSendShadowLegC fgM5RecvSendShadowCH fgM5RecvSendShadowC
  set inpVal := ρ.get .zero
  refine rel_letV inpVal.1 rfl <| rel_letV inpVal.2.1 rfl <|
    rel_letV inpVal.2.2.1 rfl <| rel_letV inpVal.2.2.2 rfl ?_
  set buVal := inpVal.2.2.2.2.2.1
  set sidVal : sessionIdTy.denote :=
    if opk then .inl (inpVal.2.2.2.1, inpVal.2.2.2.2.1)
    else .inr (.inl (inpVal.2.2.2.1, inpVal.2.2.2.2.1))
  refine rel_letV_R inpVal.1.1 rfl <| rel_letV_R inpVal.1.2.2.2.2.2.2 rfl <|
    rel_letV_R inpVal.2.2.2.1 rfl <| rel_letV_R inpVal.2.2.2.2.1 rfl <|
    rel_letV_R buVal rfl <| rel_letV_R inpVal.2.2.2.2.2.2.1 rfl <|
    rel_letV_R inpVal.2.2.2.2.2.2.2 rfl <| rel_letV_R sidVal (by
      cases opk
      · rfl
      · rfl) ?_
  refine rel_iteC_L (fun hSG => ?_) (fun hSG => ?_)
  · rw [sendGuardE_eval] at hSG
    refine rel_iteC_R (fun _ => .refl _) fun hSG' => by
      rw [sendGuardE_eval] at hSG'
      exact absurd (hSG.symm.trans hSG') (by decide)
  · rw [sendGuardE_eval] at hSG
    refine rel_iteC_R (fun hSG' => by
      rw [sendGuardE_eval] at hSG'
      exact absurd (hSG'.symm.trans hSG) (by decide)) fun _ => ?_
    refine rel_iteC_L (fun hNotB5 => ?_) (fun hNotB5 => ?_)
    · have hB5 := of_boolNot_eval_true hNotB5
      rw [sendBundleOkB5E_eval] at hB5
      conv_lhs =>
        rw [comp_ret_eval, simulateQ_pure]
        dsimp only [Expr.eval, v_eval_cons, v_zero_eval]
      refine rel_iteC_R (fun _ => rel_ret_R rfl) fun _ =>
        rel_iteC_R (fun _ => rel_ret_R rfl) fun _ =>
        rel_caseOptV_R (rel_ret_R rfl) fun _ =>
        rel_bindV_liftChalPureR (findHonestC_primElim0 P S F.K_on _ _ _) <|
        rel_letV_R_gen fun _ => rel_iteC_R (fun _ => rel_ret_R rfl) fun _ =>
        rel_bindV_koskR hP S F.K_on hSim.1 hSim.2 fun ok hOkLen =>
        rel_kosk_b5_split opk ok hSG hB5 hOkLen rfl (rel_ret_R rfl) fun hBad3 =>
          rel_bindV_coin4R fun _ _ _ _ =>
            sendB5_bad_len_reject hP S F.K_on hBad3 (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    · have hB5 := of_boolNot_eval_false hNotB5
      rw [sendBundleOkB5E_eval] at hB5
      refine AuthCoinDropRel.of_eq ?_
      refine sim_letV_L inpVal.1.1 rfl <| sim_letV_L inpVal.1.2.2.2.2.2.2 rfl <|
        sim_letV_L inpVal.2.2.2.1 rfl <| sim_letV_L inpVal.2.2.2.2.1 rfl <|
        sim_letV_L buVal (clampBundleB5E_eval_of_b5 opk _ _ hSG hB5) <|
        sim_letV_L inpVal.2.2.2.2.2.2.1 rfl <| sim_letV_L inpVal.2.2.2.2.2.2.2 rfl <|
        sim_letV_L sidVal (by
          cases opk
          · rfl
          · rfl) ?_
      refine sim_iteC_eq rfl <| sim_iteC_eq rfl <| sim_caseOptV_eq rfl fun _ =>
        sim_bindV_eq (liftChal_elim_gdh P (findHonest_elim S F.K_on P _ _ _)) fun _ =>
        sim_letV_eq fun _ _ => sim_iteC_eq rfl <|
        sim_bindV_eq (liftChal_elim_gdh P (koskBundleOkPows_elim S F.K_on P _ _ _ _)) fun _ =>
        sim_iteC_eq rfl <| sim_bindV_eq rfl fun _ => sim_bindV_eq rfl fun _ =>
        sim_bindV_eq rfl fun _ => sim_bindV_eq rfl fun _ =>
        sim_bindV_eq (liftChal_elim_gdh P (resolveSigPk_elim S F.K_on P _ _ _)) fun _ =>
        sim_bindV_eq rfl fun _ => sim_bindV_eq rfl fun _ => sim_iteC_eq rfl <|
        sim_bindV_eq rfl fun _ => sim_caseOptV_eq rfl fun _ =>
        sim_bindV_eq rfl fun _ => sim_bindV_eq rfl fun _ =>
        sim_bindV_eq (checkBundleProvExactGdhCH_elim P S F _ _ _) fun _ =>
        sim_bindV_eq (checkBundleSpkHonIdealGdhCH_elim P S F _ _ _) fun _ => rfl

private theorem fgM5RecvSendShadowLegC_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (sim : fgSimTy.denote) (saux : sessAuxLegTy.denote) (extra : m5RecvExtraTy.denote)
    (x : sendQTy.denote) (hSim : AuthSimFullInv P sim)
    (hSess : ∀ se ∈ saux.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    ScrubAndSupp scrubM5SendOut (M5SendFullInv P)
      (simG P ((fgM5RecvSendShadowLegC S F opk).eval
        (Env.cons (t := .prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy)))
          (scrubSim sim, (saux, (extra, x))) .nil)))
      (simG P ((fgM5RecvSendShadowLegC S F opk).eval
        (Env.cons (t := .prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy)))
          (sim, (saux, (extra, x))) .nil))) := by
  let inpTy : PT := .prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy))
  have hEnv : EnvRel [.pair simMask .eq]
      (Env.cons (t := inpTy) (scrubSim sim, (saux, (extra, x))) .nil)
      (Env.cons (t := inpTy) (sim, (saux, (extra, x))) .nil) :=
    EnvRel.nil.cons ⟨simMask_rel_scrub sim, rfl⟩
  unfold fgM5RecvSendShadowLegC fgM5RecvSendShadowC
  refine sas_letV (scrubSim sim) sim rfl rfl <| sas_letV saux saux rfl rfl <|
    sas_letV extra extra rfl rfl <| sas_letV x x rfl rfl <| sas_letV sim.1 sim.1 rfl rfl ?_
  have hEnv := (((((hEnv.cons (simMask_rel_scrub sim)).cons_eq saux).cons_eq extra).cons_eq x).cons_eq sim.1)
  refine scrubAndSupp_sasStepN eq_midSim_of_mask (M5SendFullInv P) 32 _ _ hEnv (by
    cases opk
    · rfl
    · rfl) ?_
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, SasGoal, CompRetInLast,
    M5SendFullInv, Expr.eval, v_eval_cons, v_zero_eval]
  repeat' first | refine ⟨⟨⟨hSim, hSess⟩⟩, ?_⟩ | intro _
  rename_i hEnv
  refine scrubAndSupp_iteC scrubM5SendOut (M5SendFullInv P)
    (hEnv.expr_eval _ rfl) (fun _ => ?_) (fun _ => ?_)
  · refine scrubAndSupp_of_raw_compRetInLast (hEnv.comp_map_eval eq_midSim_of_mask _ rfl) ?_
    dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, CompRetInLast]
    repeat' first | apply And.intro | intro _
    all_goals
      refine ⟨?_⟩
      dsimp only [M5SendFullInv, AuthSimFullInv, AuthSimBaseInv, AuthBaseStInv,
        fsUpd, stUpd, fsBase, stPrin, stSpks, stOpks, fsPows, Expr.eval, v_eval_cons, v_zero_eval]
      exact ⟨hSim, hSess⟩
  · refine scrubAndSupp_sasStepN eq_midSim_of_mask (M5SendFullInv P) 7 _ _ hEnv rfl ?_
    dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, SasGoal, CompRetInLast]
    repeat' intro _
    rename_i hEnv
    refine scrubAndSupp_bindV hEnv scrubM5SendOut (M5SendFullInv P)
      (hEnv.comp_eval _ rfl) fun dr hdr hEnv => ?_
    obtain ⟨hdrRk32, hdrFgL⟩ : dr.1.1.length = 32 ∧ ∀ e ∈ dr.2.1, e.2.2.2.2.2.1.length = 32 :=
      patchWithShadowC_supp_rk32 F.K_ro _ _ _ _ _
        (by
          dsimp only [fsL, Expr.eval, v_eval_cons, v_zero_eval]
          exact hSim.2.1) hdr
    refine scrubAndSupp_bindV hEnv scrubM5SendOut (M5SendFullInv P)
      (hEnv.comp_eval _ rfl) fun dhR hdhR hEnv => ?_
    rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hdhR
    have hdhR32 : dhR.length = 32 := by
      rw [hdhR]
      exact hP.x25519_len _ _
    refine scrubAndSupp_bindV hEnv scrubM5SendOut (M5SendFullInv P)
      (hEnv.comp_eval _ rfl) fun posR hposR hEnv => ?_
    rw [mkSecretPosC_primElimL_eval, support_pure, Set.mem_singleton_iff] at hposR
    have hposR32 : posIs32 posR = true := by
      rw [hposR]
      exact decide_eq_true hdhR32
    refine scrubAndSupp_rootPatch_env hEnv F.K_ro scrubM5SendOut (M5SendFullInv P)
      rfl rfl rfl rfl rfl hdrRk32 hposR32 hSim.2.2 hSess fun rkOut hEnv hNewCanon hNewSess => ?_
    refine scrubAndSupp_of_raw_compRetInLast (hEnv.comp_map_eval eq_midSim_of_mask _ rfl) ?_
    dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, CompRetInLast]
    repeat' first | apply And.intro | intro _
    all_goals
      refine ⟨?_⟩
      dsimp only [M5SendFullInv, AuthSimFullInv, AuthSimBaseInv, AuthBaseStInv,
        fsUpd, stUpd, fsBase, stPrin, stSpks, stOpks, fsPows, Expr.eval, v_eval_cons, v_zero_eval]
      exact ⟨⟨hSim.1, hdrFgL, hNewCanon⟩, hNewSess⟩

/-! ## 4. `fgM5RecvShadowBH` refinement, scrubbing, and base preservation -/

private theorem sim_bindV_kemDecaps_caseOpt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {Γ₁ Γ₂ : List PT} {τ : PT}
    {sk₁ : E Γ₁ (B 3168)} {ct₁ : E Γ₁ (B 1568)} {none₁ : CG (.opt (B 32) :: Γ₁) τ}
    {some₁ : Var (B 32 :: .opt (B 32) :: Γ₁) (B 32) → CG (B 32 :: .opt (B 32) :: Γ₁) τ}
    {sk₂ : E Γ₂ (B 3168)} {ct₂ : E Γ₂ (B 1568)} {none₂ : CG (.opt (B 32) :: Γ₂) τ}
    {some₂ : Var (B 32 :: .opt (B 32) :: Γ₂) (B 32) → CG (B 32 :: .opt (B 32) :: Γ₂) τ}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (ct : Bytes)
    (hsk : sk₁.eval ρ₁ = sk₂.eval ρ₂) (hct₁ : ct₁.eval ρ₁ = ct) (hct₂ : ct₂.eval ρ₂ = ct)
    (hNone : simG P (none₁.eval (.cons none ρ₁)) = simG P (none₂.eval (.cons none ρ₂)))
    (hSome : ∀ ss : (B 32).denote, ct.length = 1568 →
      simG P ((some₁ .zero).eval (.cons ss (.cons (some ss) ρ₁))) =
      simG P ((some₂ .zero).eval (.cons ss (.cons (some ss) ρ₂)))) :
    simG P ((bindV (.queryPrimC (C := gapDhDdhOracle) .kemDecaps (.pair sk₁ ct₁)) fun ss? =>
        caseOptV (v ss?) none₁ some₁).eval ρ₁) =
      simG P ((bindV (.queryPrimC (C := gapDhDdhOracle) .kemDecaps (.pair sk₂ ct₂)) fun ss? =>
        caseOptV (v ss?) none₂ some₂).eval ρ₂) := by
  have hPair : (Expr.pair sk₁ ct₁).eval ρ₁ = (Expr.pair sk₂ ct₂).eval ρ₂ := by
    simp only [Expr.eval, hsk, hct₁, hct₂]
  rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind,
    queryPrimC_gdh_elim, queryPrimC_gdh_elim, hPair, pure_bind, pure_bind,
    caseOptV_eval_eq, caseOptV_eval_eq]
  dsimp only [Expr.eval, v_zero_eval, PTag.dec, PTag.enc, primVal]
  rw [hct₂]
  cases hDec : P.kemDecaps (sk₂.eval ρ₂) ct with
  | none => exact hNone
  | some ss =>
    have hLen : ct.length = 1568 := by
      by_contra hne
      rw [hP.kemDecaps_len_reject _ _ hne] at hDec
      cases hDec
    exact hSome ss hLen

private theorem sim_ret_eq {P : Primitives} {Γ₁ Γ₂ : List PT} {τ : PT}
    {e₁ : E Γ₁ τ} {e₂ : E Γ₂ τ} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (h : e₁.eval ρ₁ = e₂.eval ρ₂) :
    simG P ((Comp.ret (I := pqGapDhIface) e₁).eval ρ₁) =
      simG P ((Comp.ret (I := pqGapDhIface) e₂).eval ρ₂) := by
  rw [comp_ret_eval, comp_ret_eval, h]

private theorem sim_letV_L_bytesTake {P : Primitives} {Γ : List PT} {τ : PT} {k : ℕ+}
    {e : E Γ (B k)} {body : Var (B k :: Γ) (B k) → CG (B k :: Γ) τ} {ρ : Env Γ}
    {rhs : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ.denote}
    (x : Bytes) (hx : e.eval ρ = x) (hlen : x.length = k)
    (hk : simG P ((body .zero).eval (.cons x ρ)) = rhs) :
    simG P ((letV (.bytesTakeK k e) body).eval ρ) = rhs :=
  sim_letV_L x (by
    rw [eval_bytesTakeK, hx]
    exact List.take_of_length_le hlen.le) hk

private theorem sim_bindV_caseOpt_pow8_L {P : Primitives} {Γ₁ Γ : List PT} {τ : PT}
    {opk? : Var Γ₁ (.opt (B 32))} [Ext Γ₁ Γ]
    {k : Var (.opt (B 32) :: Γ) (.opt (B 32)) → CG (.opt (B 32) :: Γ) τ}
    {ρ : Env Γ} {rhs : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ.denote}
    (x : Option (B 32).denote) (hx : (v opk?).eval ρ = x)
    (hk : simG P ((k .zero).eval (.cons (x.map P.pow8) ρ)) = rhs) :
    simG P ((bindV (caseOptV (v opk?) (.ret .noneE) fun pk =>
        bindV (.queryPrimC (C := gapDhDdhOracle) .pow8 (v pk)) fun q =>
          .ret (.someE (v q))) k).eval ρ) = rhs := by
  rw [bindV_eval_eq, simulateQ_bind, caseOptV_eval_eq, hx]
  cases x with
  | none =>
    rw [comp_ret_eval, simulateQ_pure, pure_bind]
    exact hk
  | some pk1 =>
    rw [bindV_pow8_gdh, comp_ret_eval, simulateQ_pure, pure_bind]
    exact hk

private theorem v_eval_refl {Γ : List PT} {τ : PT} (x : Var Γ τ) (ρ : Env Γ) :
    (v x).eval ρ = ρ.get x := rfl

private theorem recvStUpd_eval_congr (F : AuthKindFuels) (opk : Bool)
    {Γk₁ Δ₁ Γk₂ Δ₂ : List PT}
    {st₁ : E Δ₁ authStateTy} {kjo₁ : Var Γk₁ (.prod .nat (.prod .nat .nat))} [Ext Γk₁ Δ₁]
    {kc₁ : E Δ₁ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))}
    {st₂ : E Δ₂ authStateTy} {kjo₂ : Var Γk₂ (.prod .nat (.prod .nat .nat))} [Ext Γk₂ Δ₂]
    {kc₂ : E Δ₂ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))}
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hst : st₁.eval ρ₁ = st₂.eval ρ₂) (hkjo : (v kjo₁).eval ρ₁ = (v kjo₂).eval ρ₂)
    (hkc : kc₁.eval ρ₁ = kc₂.eval ρ₂) :
    (recvStUpdE F opk st₁ kjo₁ kc₁).eval ρ₁ = (recvStUpdE F opk st₂ kjo₂ kc₂).eval ρ₂ := by
  cases opk
  · simp only [recvStUpdE, Bool.false_eq_true, ↓reduceIte, stUpd, stUsedN, Expr.eval, hst, hkjo, hkc]
  · simp only [recvStUpdE, ↓reduceIte, stUpd, stOpks, stUsedO, eMap, Expr.mapBounded, nat3Eq, nat2Eq,
      natEq, oeUpd, Expr.eval, v_eval_cons, v_zero_eval, hst, hkjo, hkc]
    rfl

private abbrev fgM5RecvNoneBody (F : AuthKindFuels) (opk : Bool) {Δ : List PT}
    (sim : Var Δ fgSimTy) (saux : Var Δ sessAuxLegTy) (st : Var Δ authStateTy)
    (msg : Var Δ preKeyMsgTy) (kjo : Var Δ (.prod .nat (.prod .nat .nat)))
    (kc : Var Δ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))))
    (kE' : Var Δ principalEntryTy) (bE' : Var Δ spkBundleEntryTy) (ss : Var Δ (B 32))
    (p4 : Var Δ (.opt fgPosTy)) (ikBPk : Var Δ (B 32)) (spkBPk : Var Δ (B 32))
    (ad : Var Δ (B 8318))
    (ikA ekA ephA : ∀ {Δ' : List PT} [Ext Δ Δ'], E Δ' (B 32))
    (findH : ∀ {Δ' : List PT} [Ext Δ Δ'], CG Δ' (.opt (.prod .nat principalEntryTy))) :
    CG Δ sessOutTy :=
  bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE')) ikA (v spkBPk))) fun p1 =>
  bindV (twoSideC (q4 (.litBytes 32 []) (peSecIKA0 (v kE')) ekA (v ikBPk))) fun p2 =>
  bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE')) ekA (v spkBPk))) fun p3 =>
  letV (.pair (v p1) (.pair (v p2) (.pair (v p3) (.pair (v p4) (v ss))))) fun pk =>
  bindV (patchWithShadowC F.K_ro pk (fsL (v sim)) (saFgSess (v saux)) (saFgCtr (v saux))) fun dkL =>
  bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE')) ephA (v spkBPk))) fun posR =>
  bindV (rootPatchWithShadowC F.K_ro (.fst (.fst (v dkL))) (v posR)
      (fsRootL (v sim)) (saRootSess (v saux)) (saRootCtr (v saux))) fun rkOut =>
  letV (fsUpd (v sim) (fgL := .fst (.snd (v dkL))) (rootL := .fst (.snd (v rkOut)))) fun simP =>
  letV (.pair (.fst (.snd (.snd (v dkL))))
      (.pair (.snd (.snd (.snd (v dkL)))) (.snd (.snd (v rkOut))))) fun sauxP =>
  bindV findH fun sp =>
  .iteC (eCaseOpt (v sp) (.litBool false) fun s => .boolNot (peCorrupted (.snd (v s))))
    (.ret (.pair aNone (.pair (v simP) (v sauxP)))) <|
  bindV (.queryPrimC .chainKdfSeed (.snd (.fst (v rkOut)))) fun mkSeed =>
  bindV (.queryPrimC .chainKdfNext (.snd (.fst (v rkOut)))) fun ck11 =>
  bindV (.queryPrimC (.spqrInitRecv 32 authMaxWireLen)
      (.pair (.snd (.snd (.fst (v dkL)))) (pmPqMsg (v msg)))) fun spqr? =>
  caseOptV (v spqr?) (.ret (.pair aNone (.pair (v simP) (v sauxP)))) fun spqr =>
  bindV (.queryPrimC (.deriveMsgKeys 32) (.pair (v mkSeed) (.snd (v spqr)))) fun mk =>
  bindV (.queryPrimC (.aeadDec 8318 authMaxWireLen authMaxWireLen)
      (.pair (v mk) (.pair (v ad) (pmAeadCt (v msg))))) fun pt? =>
  caseOptV (v pt?) (.ret (.pair aNone (.pair (v simP) (v sauxP)))) fun pt =>
  letV (recvStUpdE F opk (v st) kjo (v kc)) fun st' =>
  .ret (.pair (eCaseOpt (v sp)
      (aRecvUnfresh (.fst (v dkL)) (.fst (.fst (v rkOut))) (v ck11) (v pt))
      fun _ => aRecvHonest)
    (.pair (fsUpd (v simP) (base := v st')) (v sauxP)))

private theorem fgM5RecvNoneBody_elim {P : Primitives} (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Δ₁ Δ₂ : List PT}
    {sim₁ : Var Δ₁ fgSimTy} {saux₁ : Var Δ₁ sessAuxLegTy} {st₁ : Var Δ₁ authStateTy}
    {msg₁ : Var Δ₁ preKeyMsgTy} {kjo₁ : Var Δ₁ (.prod .nat (.prod .nat .nat))}
    {kc₁ : Var Δ₁ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))}
    {kE'₁ : Var Δ₁ principalEntryTy} {bE'₁ : Var Δ₁ spkBundleEntryTy} {ss₁ : Var Δ₁ (B 32)}
    {p4₁ : Var Δ₁ (.opt fgPosTy)} {ikBPk₁ : Var Δ₁ (B 32)} {spkBPk₁ : Var Δ₁ (B 32)}
    {ad₁ : Var Δ₁ (B 8318)} {ikA₁ ekA₁ ephA₁ : Var Δ₁ (B 32)}
    {sim₂ : Var Δ₂ fgSimTy} {saux₂ : Var Δ₂ sessAuxLegTy} {st₂ : Var Δ₂ authStateTy}
    {msg₂ : Var Δ₂ preKeyMsgTy} {kjo₂ : Var Δ₂ (.prod .nat (.prod .nat .nat))}
    {kc₂ : Var Δ₂ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))}
    {kE'₂ : Var Δ₂ principalEntryTy} {bE'₂ : Var Δ₂ spkBundleEntryTy} {ss₂ : Var Δ₂ (B 32)}
    {p4₂ : Var Δ₂ (.opt fgPosTy)} {ikBPk₂ : Var Δ₂ (B 32)} {spkBPk₂ : Var Δ₂ (B 32)}
    {ad₂ : Var Δ₂ (B 8318)} {hdr₂ : Var Δ₂ handshakeHdrTy}
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hSim : ρ₁.get sim₁ = ρ₂.get sim₂) (hSaux : ρ₁.get saux₁ = ρ₂.get saux₂)
    (hSt : ρ₁.get st₁ = ρ₂.get st₂) (hMsg : ρ₁.get msg₁ = ρ₂.get msg₂)
    (hKjo : ρ₁.get kjo₁ = ρ₂.get kjo₂) (hKc : ρ₁.get kc₁ = ρ₂.get kc₂)
    (hKE : ρ₁.get kE'₁ = ρ₂.get kE'₂) (hBE : ρ₁.get bE'₁ = ρ₂.get bE'₂)
    (hSs : ρ₁.get ss₁ = ρ₂.get ss₂) (hP4 : ρ₁.get p4₁ = ρ₂.get p4₂)
    (hIkB : ρ₁.get ikBPk₁ = ρ₂.get ikBPk₂) (hSpkB : ρ₁.get spkBPk₁ = ρ₂.get spkBPk₂)
    (hAd : ρ₁.get ad₁ = ρ₂.get ad₂) (hIkA : ρ₁.get ikA₁ = (ρ₂.get hdr₂).1)
    (hEkA : ρ₁.get ekA₁ = (ρ₂.get hdr₂).2.1) (hEphA : ρ₁.get ephA₁ = (ρ₂.get msg₂).2.1) :
    simG P ((fgM5RecvNoneBody F opk sim₁ saux₁ st₁ msg₁ kjo₁ kc₁ kE'₁ bE'₁ ss₁ p4₁ ikBPk₁ spkBPk₁
        ad₁ (fun {_ _} => v ikA₁) (fun {_ _} => v ekA₁) (fun {_ _} => v ephA₁)
        (fun {_ _} => Comp.liftChal (C := gapDhDdhOracle)
          (findHonestHC S F.K_on st₁ (v ikA₁)))).eval ρ₁) =
      simG P ((fgM5RecvNoneBody F opk sim₂ saux₂ st₂ msg₂ kjo₂ kc₂ kE'₂ bE'₂ ss₂ p4₂ ikBPk₂ spkBPk₂
        ad₂ (fun {_ _} => hdIkAPk (v hdr₂)) (fun {_ _} => hdEkAPk (v hdr₂))
        (fun {_ _} => pmEphAPk (v msg₂))
        (fun {_ _} => Comp.liftChal (C := gapDhDdhOracle)
          (findHonestC S F.K_on st₂ (hdIkAPk (v hdr₂))))).eval ρ₂) := by
  dsimp only [fgM5RecvNoneBody]
  refine sim_bindV_eq_diff (congrArg _ (twoSideC_eval_congr ?_)) fun _ => ?_
  · simp only [v_eval_refl, Expr.eval, hBE, hIkA, hSpkB]
    rfl
  refine sim_bindV_eq_diff (congrArg _ (twoSideC_eval_congr ?_)) fun _ => ?_
  · simp only [v_eval_cons, v_eval_refl, Expr.eval, hKE, hEkA, hIkB]
    rfl
  refine sim_bindV_eq_diff (congrArg _ (twoSideC_eval_congr ?_)) fun _ => ?_
  · simp only [v_eval_cons, v_eval_refl, Expr.eval, hBE, hEkA, hSpkB]
    rfl
  refine sim_letV_eq_diff'
    (by simp only [v_eval_cons, v_eval_refl, ckx_get_zero, Expr.eval, hP4, hSs]) fun _ => ?_
  refine sim_bindV_eq_diff (congrArg _ (patchWithShadowC_eval_congr rfl
    (by simp only [v_eval_cons, v_eval_refl, Expr.eval, hSim])
    (by simp only [v_eval_cons, v_eval_refl, Expr.eval, hSaux])
    (by simp only [v_eval_cons, v_eval_refl, Expr.eval, hSaux]))) fun _ => ?_
  refine sim_bindV_eq_diff (congrArg _ (twoSideC_eval_congr ?_)) fun _ => ?_
  · simp only [v_eval_cons, v_eval_refl, Expr.eval, hBE, hEphA, hSpkB]
    rfl
  refine sim_bindV_eq_diff (congrArg _ (rootPatchWithShadowC_eval_congr rfl rfl
    (by simp only [v_eval_cons, v_eval_refl, Expr.eval, hSim])
    (by simp only [v_eval_cons, v_eval_refl, Expr.eval, hSaux])
    (by simp only [v_eval_cons, v_eval_refl, Expr.eval, hSaux]))) fun _ => ?_
  refine sim_letV_eq_diff'
    (by simp only [v_eval_cons, v_eval_refl, ckx_get_zero, Expr.eval, hSim]) fun _ => ?_
  refine sim_letV_eq_diff' rfl fun _ => ?_
  refine sim_bindV_eq_diff (findHonestHC_gdh_elim P S F.K_on _ _ _ _ _ _
    (by simp only [v_eval_cons, v_eval_refl, hSt])
    (by simp only [v_eval_cons, v_eval_refl, Expr.eval, hIkA])) fun _ => ?_
  refine sim_iteC_eq_diff' rfl (sim_ret_eq rfl) <|
    sim_bindV_queryPrimC rfl fun _ => sim_bindV_queryPrimC rfl fun _ =>
    sim_bindV_queryPrimC
      (by simp only [v_eval_cons, v_eval_refl, ckx_get_zero, Expr.eval, hMsg]) fun _ =>
    sim_caseOptV_eq_diff rfl (sim_ret_eq rfl) fun _ =>
    sim_bindV_queryPrimC rfl fun _ =>
    sim_bindV_queryPrimC
      (by simp only [v_eval_cons, v_eval_refl, ckx_get_zero, Expr.eval, hAd, hMsg]) fun _ =>
    sim_caseOptV_eq_diff rfl (sim_ret_eq rfl) fun _ =>
    sim_letV_eq_diff' (recvStUpd_eval_congr F opk
      (by simp only [v_eval_cons, v_eval_refl, hSt])
      (by simp only [v_eval_cons, v_eval_refl, hKjo])
      (by simp only [v_eval_cons, v_eval_refl, hKc])) fun _ => sim_ret_eq rfl

private abbrev fgM5RecvSomeBody (F : AuthKindFuels) (opk : Bool) {Δ : List PT}
    (sim : Var Δ fgSimTy) (saux : Var Δ sessAuxLegTy) (st : Var Δ authStateTy)
    (msg : Var Δ preKeyMsgTy) (kjo : Var Δ (.prod .nat (.prod .nat .nat)))
    (kc : Var Δ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))))
    (ad : Var Δ (B 8318)) (s : Var Δ idealAuthSessionTy)
    (ephA : ∀ {Δ' : List PT} [Ext Δ Δ'], E Δ' (B 32))
    (findH : ∀ {Δ' : List PT} [Ext Δ Δ'], CG Δ' (.opt (.prod .nat principalEntryTy))) :
    CG Δ sessOutTy :=
  bindV (.queryPrimC .pow8 ephA) fun pEph1 =>
  bindV (.queryPrimC .pow8 (iasEphAPk (v s))) fun pEph2 =>
  .iteC (.boolNot (.bytesBeq (v pEph1) (v pEph2))) (.ret (.pair aNone (.pair (v sim) (v saux)))) <|
  bindV (.queryPrimC (.spqrInitRecv 32 authMaxWireLen)
      (.pair (.snd (.snd (iasDrKey (v s)))) (pmPqMsg (v msg)))) fun spqr? =>
  caseOptV (v spqr?) (.ret (.pair aNone (.pair (v sim) (v saux)))) fun spqr =>
  .iteC (.boolAnd (.boolAnd (sameSaltKeyE (.snd (v spqr)) (iasSpqrSalt? (v s)))
      (.bytesBeq (v ad) (iasAdG (v s))))
      (.bytesBeq (pmAeadCt (v msg)) (iasAeadCtG (v s))))
    (bindV findH fun sp =>
     letV (recvStUpdE F opk (v st) kjo (v kc)) fun st' =>
     .ret (.pair (eCaseOpt (v sp)
         (aRecvUnfresh (iasDrKey (v s)) (iasRk1 (v s)) (iasCk1_1 (v s)) (iasMsgPlainWireG (v s)))
         fun _ => aRecvHonest)
       (.pair (fsUpd (v sim) (base := v st')) (v saux))))
    (.ret (.pair aNone (.pair (v sim) (v saux))))

private theorem sameSaltKeyE_eval_congr {Γ₁ Γ₂ : List PT}
    {a₁ b₁ : E Γ₁ (.opt (B 32))} {a₂ b₂ : E Γ₂ (.opt (B 32))} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (ha : a₁.eval ρ₁ = a₂.eval ρ₂) (hb : b₁.eval ρ₁ = b₂.eval ρ₂) :
    (sameSaltKeyE a₁ b₁).eval ρ₁ = (sameSaltKeyE a₂ b₂).eval ρ₂ := by
  have hSalt : ∀ {o₁ : E Γ₁ (.opt (B 32))} {o₂ : E Γ₂ (.opt (B 32))},
      o₁.eval ρ₁ = o₂.eval ρ₂ →
      (saltBytesE o₁).eval ρ₁ = (saltBytesE o₂).eval ρ₂ := by
    intro o₁ o₂ ho
    dsimp only [saltBytesE, prfECaseOpt, Expr.eval]
    rw [ho]
    cases o₂.eval ρ₂ with
    | none => rfl
    | some y =>
      dsimp only []
      have hL : ∀ {Γ : List PT} (e : E Γ (B 32)) (ρ : Env Γ),
          (takeKB 64 32 (catB 32 32 e (litB 32 (List.replicate 32 0)))).eval ρ =
          (takeKB 64 32
            (catB 32 32 (.litBytes 32 (e.eval ρ)) (litB 32 (List.replicate 32 0)))).eval .nil :=
        fun _ _ => rfl
      have hv : ∀ {Γ : List PT} (ρ : Env Γ),
          (prfV (Γ := B 32 :: Γ) .zero).eval (.cons y ρ) = y := fun _ => rfl
      rw [hL (prfV .zero) (.cons y ρ₁), hL (prfV .zero) (.cons y ρ₂), hv ρ₁, hv ρ₂]
  dsimp only [sameSaltKeyE, bytesBeq, Expr.eval]
  rw [hSalt ha, hSalt hb]

private theorem fgM5RecvSomeBody_elim {P : Primitives} (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Δ₁ Δ₂ : List PT}
    {sim₁ : Var Δ₁ fgSimTy} {saux₁ : Var Δ₁ sessAuxLegTy} {st₁ : Var Δ₁ authStateTy}
    {msg₁ : Var Δ₁ preKeyMsgTy} {kjo₁ : Var Δ₁ (.prod .nat (.prod .nat .nat))}
    {kc₁ : Var Δ₁ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))}
    {ad₁ : Var Δ₁ (B 8318)} {s₁ : Var Δ₁ idealAuthSessionTy}
    {ikA₁ ephA₁ : Var Δ₁ (B 32)}
    {sim₂ : Var Δ₂ fgSimTy} {saux₂ : Var Δ₂ sessAuxLegTy} {st₂ : Var Δ₂ authStateTy}
    {msg₂ : Var Δ₂ preKeyMsgTy} {kjo₂ : Var Δ₂ (.prod .nat (.prod .nat .nat))}
    {kc₂ : Var Δ₂ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))}
    {ad₂ : Var Δ₂ (B 8318)} {s₂ : Var Δ₂ idealAuthSessionTy}
    {hdr₂ : Var Δ₂ handshakeHdrTy}
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hSim : ρ₁.get sim₁ = ρ₂.get sim₂) (hSaux : ρ₁.get saux₁ = ρ₂.get saux₂)
    (hSt : ρ₁.get st₁ = ρ₂.get st₂) (hMsg : ρ₁.get msg₁ = ρ₂.get msg₂)
    (hKjo : ρ₁.get kjo₁ = ρ₂.get kjo₂) (hKc : ρ₁.get kc₁ = ρ₂.get kc₂)
    (hAd : ρ₁.get ad₁ = ρ₂.get ad₂) (hS : ρ₁.get s₁ = ρ₂.get s₂)
    (hIkA : ρ₁.get ikA₁ = (ρ₂.get hdr₂).1) (hEphA : ρ₁.get ephA₁ = (ρ₂.get msg₂).2.1) :
    simG P ((fgM5RecvSomeBody F opk sim₁ saux₁ st₁ msg₁ kjo₁ kc₁ ad₁ s₁
        (fun {_ _} => v ephA₁)
        (fun {_ _} => Comp.liftChal (C := gapDhDdhOracle)
          (findHonestHC S F.K_on st₁ (v ikA₁)))).eval ρ₁) =
      simG P ((fgM5RecvSomeBody F opk sim₂ saux₂ st₂ msg₂ kjo₂ kc₂ ad₂ s₂
        (fun {_ _} => pmEphAPk (v msg₂))
        (fun {_ _} => Comp.liftChal (C := gapDhDdhOracle)
          (findHonestC S F.K_on st₂ (hdIkAPk (v hdr₂))))).eval ρ₂) := by
  dsimp only [fgM5RecvSomeBody]
  refine sim_bindV_queryPrimC (by simp only [v_eval_refl, Expr.eval, hEphA]) fun p1 =>
    sim_bindV_queryPrimC
      (by simp only [iasEphAPk, v_eval_cons, v_eval_refl, Expr.eval, hS]) fun p2 =>
    sim_iteC_eq_diff' rfl
      (sim_ret_eq (by simp only [aNone, v_eval_cons, v_eval_refl, Expr.eval, hSim, hSaux])) <|
    sim_bindV_queryPrimC
      (by simp only [iasDrKey, v_eval_cons, v_eval_refl, Expr.eval, hS, hMsg]) fun spqr? =>
    sim_caseOptV_eq_diff rfl
      (sim_ret_eq (by simp only [aNone, v_eval_cons, v_eval_refl, Expr.eval, hSim, hSaux])) fun spqr =>
    sim_iteC_eq_diff' ?_ ?_
      (sim_ret_eq (by simp only [aNone, v_eval_cons, v_eval_refl, Expr.eval, hSim, hSaux]))
  · dsimp only [Expr.eval]
    refine congrArg₂ (· && ·) (congrArg₂ (· && ·)
      (sameSaltKeyE_eval_congr rfl (by simp only [iasSpqrSalt?, v_eval_cons, v_eval_refl, Expr.eval, hS]))
      (by simp only [iasAdG, eval_bytesBeq, v_eval_cons, v_eval_refl, Expr.eval, hS, hAd]))
      (by simp only [iasAeadCtG, pmAeadCt, eval_bytesBeq, v_eval_cons, v_eval_refl, Expr.eval, hS, hMsg])
  · refine sim_bindV_eq_diff (findHonestHC_gdh_elim P S F.K_on _ _ _ _ _ _
      (by simp only [v_eval_cons, v_eval_refl, hSt])
      (by simp only [v_eval_cons, v_eval_refl, Expr.eval, hIkA])) fun sp =>
    sim_letV_eq_diff' (recvStUpd_eval_congr F opk
      (by simp only [v_eval_cons, v_eval_refl, hSt])
      (by simp only [v_eval_cons, v_eval_refl, hKjo])
      (by simp only [v_eval_cons, v_eval_refl, hKc])) fun st' => sim_ret_eq ?_
    have hWiden : ∀ {Γ₁ Γ₂ : List PT} {s₁ : E Γ₁ idealAuthSessionTy} {s₂ : E Γ₂ idealAuthSessionTy}
        {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}, s₁.eval ρ₁ = s₂.eval ρ₂ →
        (iasMsgPlainWireG s₁).eval ρ₁ = (iasMsgPlainWireG s₂).eval ρ₂ := by
      intro Γ₁ Γ₂ s₁ s₂ ρ₁ ρ₂ hs
      have hL : ∀ {Γ : List PT} (e : E Γ (B authMaxMsgLen)) (ρ : Env Γ),
          (widenB authMaxMsgLen 4096 e).eval ρ =
            (widenB authMaxMsgLen 4096 (.litBytes _ (e.eval ρ))).eval .nil :=
        fun _ _ => rfl
      have hP : (AuthGapDhKRecv.iasMsgPlainG s₁).eval ρ₁ = (AuthGapDhKRecv.iasMsgPlainG s₂).eval ρ₂ := by
        simp only [AuthGapDhKRecv.iasMsgPlainG, Expr.eval, hs]
      exact (hL _ ρ₁).trans
        ((congrArg (fun b => (widenB authMaxMsgLen 4096 (.litBytes _ b)).eval .nil) hP).trans
          (hL _ ρ₂).symm)
    simp only [eCaseOpt, aRecvUnfresh, aRecvHonest, iasDrKey, iasRk1, iasCk1_1,
      v_eval_cons, v_eval_refl, ckx_get_zero, Expr.eval, hS, hSim, hSaux]
    rw [hWiden (s₁ := v s₁) (s₂ := v s₂)
      (ρ₂ := .cons st' (.cons sp (.cons spqr (.cons spqr? (.cons p2 (.cons p1 ρ₂))))))
      (by simp only [v_eval_cons, v_eval_refl, hS])]

private theorem sim_bindV_pow8_L {P : Primitives} {Γ₁ Γ₂ : List PT} {α : PT}
    {e : E Γ₁ (B 32)} {k : Var (B 32 :: Γ₁) (B 32) → CG (B 32 :: Γ₁) α} {c₂ : CG Γ₂ α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hk : simG P ((k .zero).eval (.cons (P.pow8 (e.eval ρ₁)) ρ₁)) = simG P (c₂.eval ρ₂)) :
    simG P ((bindV (.queryPrimC (C := gapDhDdhOracle) .pow8 e) k).eval ρ₁) = simG P (c₂.eval ρ₂) :=
  (bindV_pow8_gdh P e k ρ₁).trans hk

private theorem fgM5RecvShadowC_elim {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sim : Var Γ₁ fgSimTy) (saux : Var Γ₂ sessAuxLegTy)
    (extra : Var Γ₃ m5RecvExtraTy) (x : Var Γ₄ recvQTy) (ρ : Env Δ) :
    simG P ((fgM5RecvShadowCH S F opk sim saux extra x).eval ρ) =
      simG P ((fgM5RecvShadowC S F opk sim saux extra x).eval ρ) := by
  unfold fgM5RecvShadowCH fgM5RecvShadowC
  refine sim_letV_eq_diff' rfl fun st => sim_letV_eq_diff' rfl fun pows =>
    sim_letV_eq_diff' rfl fun msg => sim_letV_eq_diff' rfl fun hdr' =>
    sim_letV_eq_diff' rfl fun kjo => sim_iteC_eq_diff rfl (fun _ => sim_ret_eq rfl) fun hNot => ?_
  have hLens : hdr'.1.length = 32 ∧ hdr'.2.1.length = 32 ∧ msg.2.1.length = 32 := by
    simp only [Expr.eval, eval_bytesLen, hdIkAPk, hdEkAPk, pmEphAPk, natEq,
      v_eval_cons, v_zero_eval, Bool.not_eq_false', Bool.and_eq_true] at hNot
    exact ⟨of_decide_eq_true hNot.1.1.2, of_decide_eq_true hNot.1.2, of_decide_eq_true hNot.2⟩
  clear hNot
  refine sim_letV_L_bytesTake hdr'.1 rfl hLens.1 <|
    sim_letV_L_bytesTake hdr'.2.1 rfl hLens.2.1 <|
    sim_letV_L_bytesTake msg.2.1 rfl hLens.2.2 <|
    sim_iteC_eq_diff' (eAny_eval_congr (by
      cases opk
      · rfl
      · rfl) fun _ => rfl) (sim_ret_eq rfl) ?_
  refine sim_bindV_eq_diff (koskSenderOkPowsHC_elim P S F.K_on _ _ _ _ _ _ _ _ rfl rfl rfl) fun _ =>
    sim_iteC_eq_diff' rfl (sim_ret_eq rfl) <|
    sim_caseOptV_eq_diff (eFind_eval_congr rfl fun _ => rfl) (sim_ret_eq rfl) fun _ =>
    sim_caseOptV_eq_diff (eFind_eval_congr rfl fun _ => rfl) (sim_ret_eq rfl) fun _ =>
    sim_bindV_eq_diff ?_ fun _ => ?_
  · cases opk
    · exact sim_ret_eq rfl
    · simp only [↓reduceIte]
      exact sim_caseOptV_eq_diff (eFind_eval_congr rfl fun _ => rfl)
        (sim_ret_eq rfl) fun _ => sim_ret_eq rfl
  refine sim_caseOptV_eq_diff rfl (sim_ret_eq rfl) fun _ =>
    sim_letV_eq_diff' (kyberCheckE_eval_congr F.K_on rfl rfl) fun _ =>
    sim_bindV_queryPrimC rfl fun _ => sim_bindV_queryPrimC rfl fun _ =>
    sim_iteC_eq_diff' rfl (sim_ret_eq rfl) ?_
  refine sim_bindV_kemDecaps_caseOpt hP hdr'.2.2.2.2.2 rfl rfl rfl (sim_ret_eq rfl) fun ss hKem1568 =>
    sim_bindV_eq_diff (congrArg _ (twoSideOptC_eval_congr rfl)) fun _ =>
    sim_letV_eq_diff' rfl fun _ => sim_letV_eq_diff' rfl fun _ =>
    sim_letV_eq_diff' rfl fun ikBPk => sim_letV_eq_diff' rfl fun spkBPk =>
    sim_letV_eq_diff' rfl fun opkBPk? => sim_letV_eq_diff' rfl fun _ => ?_
  refine sim_bindV_pow8_L <| sim_bindV_pow8_L <| sim_bindV_pow8_L <|
    sim_bindV_caseOpt_pow8_L opkBPk? rfl <| sim_bindV_pow8_L <|
    sim_letV_L true (by
      dsimp only [natEq, Expr.eval]
      rw [eval_bytesLen]
      exact decide_eq_true hKem1568) <|
    sim_letV_L_bytesTake hdr'.2.2.2.2.2 rfl hKem1568 ?_
  refine sim_bindV_eq_diff (matchIdeal_findMV_elim P (min F.K_on S.N_send_tot)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) fun _ =>
    sim_letV_eq_diff' (firstMsgADE_eval_congr rfl rfl rfl rfl) fun _ =>
    sim_caseOptV_eq_diff rfl ?_ fun _ => ?_
  · refine fgM5RecvNoneBody_elim S F opk
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  · refine fgM5RecvSomeBody_elim S F opk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rfl

private theorem fgM5RecvShadowB_elim {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (ρ : Env [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy))]) :
    simG P ((fgM5RecvShadowBH S F opk).eval ρ) =
      simG P ((fgM5RecvShadowB S F opk).eval ρ) := by
  unfold fgM5RecvShadowBH fgM5RecvShadowB
  refine sim_letV_eq_diff' rfl fun sim => sim_letV_eq_diff' rfl fun saux =>
    sim_letV_eq_diff' rfl fun extra => sim_letV_eq_diff' rfl fun x =>
    sim_letV_eq_diff' rfl fun hdr => ?_
  refine sim_letV_eq_diff' ?_ fun simR =>
    fgM5RecvShadowC_elim hP S F opk _ _ _ _ _
  dsimp only [fsUpd, Expr.eval, natEq, hdIkAPk, hdEkAPk, v_eval_cons, v_zero_eval]
  simp only [eval_bytesLen, eval_bytesTakeK, PNat.val_ofNat, Expr.eval, v_zero_eval]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))))
  dsimp only []
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    rw [List.take_of_length_le (of_decide_eq_true h.1).le,
      List.take_of_length_le (of_decide_eq_true h.2).le]
  · simp [h]

private theorem fgM5RecvSome_scrub_and_pres {P : Primitives} (S : Setup) (F : AuthKindFuels)
    (opk : Bool) {Δ : List PT} {m : List ScrubMask} {ρ₁ ρ₂ : Env Δ}
    {sim : Var Δ fgSimTy} {saux : Var Δ sessAuxLegTy} {st : Var Δ authStateTy}
    {msg : Var Δ preKeyMsgTy} {kjo : Var Δ (.prod .nat (.prod .nat .nat))}
    {kc : Var Δ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))}
    {ad : Var Δ (B 8318)} {s : Var Δ idealAuthSessionTy} {hdr : Var Δ handshakeHdrTy}
    (hEnv : EnvRel m ρ₁ ρ₂)
    (hSim : AuthSimFullInv P (ρ₂.get sim))
    (hSess : ∀ se ∈ (ρ₂.get saux).2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true)
    (hSt : AuthBaseStInv P (ρ₂.get st)) :
    let body := fgM5RecvSomeBody F opk sim saux st msg kjo kc ad s
      (fun {_ _} => pmEphAPk (v msg))
      (fun {_ _} => Comp.liftChal (C := gapDhDdhOracle) (findHonestC S F.K_on st (hdIkAPk (v hdr))))
    compMapOk midSimMask m body = true →
    ScrubAndSupp scrubSessOut (SessFullInv P) (simG P (body.eval ρ₁)) (simG P (body.eval ρ₂)) := by
  intro body hOk
  refine scrubAndSupp_of_raw_compRetInLast (hEnv.comp_map_eval eq_midSim_of_mask _ hOk) ?_
  dsimp only [body, fgM5RecvSomeBody, letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC,
    CompRetInLast]
  repeat' first | refine ⟨⟨⟨hSim, hSess⟩⟩, ?_⟩ | apply And.intro | intro _
  · rename_i st' hst'
    simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hst'
    subst hst'
    exact ⟨⟨⟨⟨authBaseStInv_recvUpd F opk hSt, hSim.1.2⟩, hSim.2.1, hSim.2.2⟩, hSess⟩⟩
  · exact ⟨⟨hSim, hSess⟩⟩

private theorem fgM5RecvShadowB_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (sim : fgSimTy.denote) (saux : sessAuxLegTy.denote) (extra : m5RecvExtraTy.denote)
    (x : recvQTy.denote) (hSim : AuthSimFullInv P sim)
    (hSess : ∀ se ∈ saux.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    ScrubAndSupp scrubSessOut (SessFullInv P)
      (simG P ((fgM5RecvShadowB S F opk).eval
        (Env.cons (t := .prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy)))
          (scrubSim sim, (saux, (extra, x))) .nil)))
      (simG P ((fgM5RecvShadowB S F opk).eval
        (Env.cons (t := .prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy)))
          (sim, (saux, (extra, x))) .nil))) := by
  let inpTy : PT := .prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy))
  have hEnv0 : EnvRel [.pair simMask .eq]
      (Env.cons (t := inpTy) (scrubSim sim, (saux, (extra, x))) .nil)
      (Env.cons (t := inpTy) (sim, (saux, (extra, x))) .nil) :=
    EnvRel.nil.cons ⟨simMask_rel_scrub sim, rfl⟩
  unfold fgM5RecvShadowB
  refine sas_letV (scrubSim sim) sim rfl rfl <| sas_letV saux saux rfl rfl <|
    sas_letV extra extra rfl rfl <| sas_letV x x rfl rfl ?_
  have hEnv := (((hEnv0.cons (simMask_rel_scrub sim)).cons_eq saux).cons_eq extra).cons_eq x
  refine scrubAndSupp_sasStepN eq_midSim_of_mask (SessFullInv P) 1 _ _ hEnv rfl ?_
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, SasGoal, CompRetInLast]
  intro _ hEnv
  refine scrubAndSupp_letV_mask hEnv scrubSessOut (SessFullInv P) simMask rfl
    fun _ simR hEnv hsimR => ?_
  have hSimR : AuthSimFullInv P simR :=
    authSimFullInv_of_eq_fields hSim (hsimR ▸ rfl) (hsimR ▸ rfl) (hsimR ▸ rfl) (hsimR ▸ rfl)
  clear hsimR
  unfold fgM5RecvShadowC
  refine scrubAndSupp_letV_mask hEnv scrubSessOut (SessFullInv P) .eq rfl
    fun _ st hEnv hst => ?_
  have hStEq : st = simR.1 := hst
  subst hStEq
  refine scrubAndSupp_sasStepN eq_midSim_of_mask (SessFullInv P) 27 _ _ hEnv (by
    cases opk
    · rfl
    · rfl) ?_
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, SasGoal, CompRetInLast,
    SessFullInv, Expr.eval, v_eval_cons, v_zero_eval]
  repeat' first | refine ⟨⟨⟨hSimR, hSess⟩⟩, ?_⟩ | intro _
  rename_i hEnv
  refine scrubAndSupp_caseOptV hEnv scrubSessOut (SessFullInv P)
    (hEnv.expr_eval _ rfl) ?_ fun s hEnv => ?_
  · refine scrubAndSupp_sasStepN eq_midSim_of_mask (SessFullInv P) 4 _ _ hEnv rfl ?_
    dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, SasGoal, CompRetInLast]
    repeat' intro _
    rename_i hEnv
    refine scrubAndSupp_bindV hEnv scrubSessOut (SessFullInv P)
      (hEnv.comp_eval _ rfl) fun dkL hdkL hEnv => ?_
    obtain ⟨hdrRk32, hdrFgL⟩ : dkL.1.1.length = 32 ∧ ∀ e ∈ dkL.2.1, e.2.2.2.2.2.1.length = 32 :=
      patchWithShadowC_supp_rk32 F.K_ro _ _ _ _ _
        (by
          dsimp only [fsL, Expr.eval, v_eval_cons, v_zero_eval]
          exact hSimR.2.1) hdkL
    refine scrubAndSupp_bindV hEnv scrubSessOut (SessFullInv P)
      (hEnv.comp_eval _ rfl) fun posR hposR hEnv => ?_
    have hposR32 := twoSideC_supp_posIs32 hP _ _ hposR
    refine scrubAndSupp_rootPatch_env hEnv F.K_ro scrubSessOut (SessFullInv P)
      rfl rfl rfl rfl rfl hdrRk32 hposR32 hSimR.2.2 hSess fun rkOut hEnv hNewCanon hNewSess => ?_
    refine scrubAndSupp_letV_mask hEnv scrubSessOut (SessFullInv P) simMask rfl
      fun _ simP hEnv hsimP => ?_
    have hSimP : AuthSimFullInv P simP := by
      rw [hsimP]
      exact ⟨hSimR.1, hdrFgL, hNewCanon⟩
    clear hsimP
    refine scrubAndSupp_letV_mask hEnv scrubSessOut (SessFullInv P) .eq rfl
      fun _ sauxP hEnv hsauxP => ?_
    have hSessP : ∀ se ∈ sauxP.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true :=
      hsauxP ▸ hNewSess
    clear hsauxP
    refine scrubAndSupp_of_raw_compRetInLast
      (by
        cases opk
        · exact hEnv.comp_map_eval eq_midSim_of_mask _ rfl
        · exact hEnv.comp_map_eval eq_midSim_of_mask _ rfl) ?_
    dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, CompRetInLast]
    repeat' first | refine ⟨⟨⟨hSimP, hSessP⟩⟩, ?_⟩ | intro _
    rename_i st' hst'
    simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hst'
    subst hst'
    exact ⟨⟨⟨⟨authBaseStInv_recvUpd F opk hSimR.1.1, hSimP.1.2⟩, hSimP.2.1, hSimP.2.2⟩, hSessP⟩⟩
  · exact fgM5RecvSome_scrub_and_pres S F opk hEnv hSimR hSess hSimR.1.1 (by
      cases opk
      · rfl
      · rfl)

/-! ## 5. Atomic arm wrappers, init/finish invariants, and `a1g2RecvKindProgH_elim` -/

private theorem a1gRecvLiftA1gArm_step {qTy : Ty pqAtomicSig} (P : Primitives)
    (armH arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (qv : qTy.denote) (se : a1g2RecvShadowStTy.denote) (q : authQueryAtomicTy.denote)
    (hArm : AuthCoinDropRel (simA P (armH.eval (.cons qv (.cons (scrubA1gSt se.1) (.cons q .nil)))))
        (Prod.map id scrubA1gSt <$> simA P (arm.eval (.cons qv (.cons se.1 (.cons q .nil))))) ∧
      ∀ p ∈ support (simA P (arm.eval (.cons qv (.cons se.1 (.cons q .nil))))),
        A1gFullShadowInv P p.2) :
    AuthCoinDropRel
        (simA P ((a1gRecvLiftA1gArm armH).eval (.cons qv (.cons (scrubA1gRecvSt se) (.cons q .nil)))))
        (Prod.map id scrubA1gRecvSt <$>
          simA P ((a1gRecvLiftA1gArm arm).eval (.cons qv (.cons se (.cons q .nil))))) ∧
      ∀ p ∈ support (simA P ((a1gRecvLiftA1gArm arm).eval (.cons qv (.cons se (.cons q .nil))))),
        A1gRecvFullInv P p.2 := by
  have hEv : ∀ (a : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
      (s : a1g2ShadowStTy.denote) (e : (embedTy m5RecvExtraTy).denote),
      (a1gRecvLiftA1gArm a).eval (.cons qv (.cons (s, e) (.cons q .nil))) =
        (fun p => (p.1, (p.2, e))) <$> a.eval (.cons qv (.cons s (.cons q .nil))) :=
    fun a s e => by
      dsimp only [a1gRecvLiftA1gArm, Comp.eval, Expr.eval, Expr.v0, Expr.v1]
      simp only [Env.get, pure_bind]
      rw [compRename_eval a (liftA1gArmRen (a := qTy) (b := a1g2ShadowStTy)
            (c := a1g2RecvShadowStTy) (d := authQueryAtomicTy))
          (.cons qv (.cons s (.cons q .nil)))
          (.cons s (.cons qv (.cons ((s, e) : a1g2RecvShadowStTy.denote) (.cons q .nil))))
          (fun {_} vr => by
            cases vr with
            | zero => rfl
            | succ vr => cases vr with
              | zero => rfl
              | succ vr =>
                cases vr with
                | zero => rfl
                | succ vr => nomatch vr),
        map_eq_bind_pure_comp]
      rfl
  rcases se with ⟨s, e⟩
  dsimp only [scrubA1gRecvSt]
  rw [hEv armH (scrubA1gSt s) e, hEv arm s e, simulateQ_map, simulateQ_map]
  refine ⟨?_, fun p hp => ?_⟩
  · simpa only [Functor.map_map, Function.comp_def, Prod.map, id_eq, scrubA1gRecvSt] using
      hArm.1.map (fun p : (Ty.prod authRespAtomicTy a1g2ShadowStTy).denote => (p.1, (p.2, e)))
  · obtain ⟨p0, hp0, rfl⟩ := (mem_support_map_iff' _ _).mp hp
    exact hArm.2 p0 hp0

private abbrev recvLegInp {qTy : PT} (se : a1g2RecvShadowStTy.denote) (qv : (embedTy qTy).denote) :
    (Ty.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy qTy))).denote :=
  (projVal fgSimTy se.1.1.1.2,
    (projVal sessAuxLegTy (se.1.2.1, (se.1.2.2.1, (se.1.2.2.2.2.1, se.1.2.2.2.2.2.1))),
      (projVal m5RecvExtraTy se.2, projVal qTy qv)))

private abbrev recvLegInpScrub {qTy : PT} (se : a1g2RecvShadowStTy.denote) (qv : (embedTy qTy).denote) :
    (Ty.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy qTy))).denote :=
  (scrubSim (projVal fgSimTy se.1.1.1.2), (recvLegInp se qv).2)

private theorem a1gRecvArm_leg_step {P : Primitives} {qTy restTy : PT} (F : AuthKindFuels)
    (legH legC : CG [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy qTy))]
      (.prod authRespTy (.prod fgSimTy restTy)))
    (sauxOutE : Expr pqAtomicOps
      [embedTy (.prod authRespTy (.prod fgSimTy restTy)), embedTy qTy,
       a1g2RecvShadowStTy, authQueryAtomicTy] (embedTy sessAuxLegTy))
    (extraOutE : Expr pqAtomicOps
      [embedTy (.prod authRespTy (.prod fgSimTy restTy)), embedTy qTy,
       a1g2RecvShadowStTy, authQueryAtomicTy] (embedTy m5RecvExtraTy))
    (getSaux : restTy.denote → sessAuxLegTy.denote)
    (qv : (embedTy qTy).denote) (se : a1g2RecvShadowStTy.denote) (q : authQueryAtomicTy.denote)
    (hInv : A1gRecvFullInv P se)
    (hDrop : AuthCoinDropRel
      (simG P (legH.eval (.cons (recvLegInpScrub se qv) .nil)))
      (simG P (legC.eval (.cons (recvLegInpScrub se qv) .nil))))
    (hSS : ScrubAndSupp (fun r => (r.1, (scrubSim r.2.1, r.2.2)))
      (fun r => AuthSimFullInv P r.2.1 ∧
        ∀ s ∈ (getSaux r.2.2).2.2.1, s.2.1.length = 32 ∧ posIs32 s.2.2.1 = true)
      (simG P (legC.eval (.cons (recvLegInpScrub se qv) .nil)))
      (simG P (legC.eval (.cons (recvLegInp se qv) .nil))))
    (hSauxScrub : ∀ w,
      sauxOutE.eval (.cons (w.1, (scrubSimAtom w.2.1, w.2.2))
          (.cons qv (.cons (scrubA1gRecvSt se) (.cons q .nil)))) =
        sauxOutE.eval (.cons w (.cons qv (.cons se (.cons q .nil)))))
    (hExtraScrub : ∀ w,
      extraOutE.eval (.cons (w.1, (scrubSimAtom w.2.1, w.2.2))
          (.cons qv (.cons (scrubA1gRecvSt se) (.cons q .nil)))) =
        extraOutE.eval (.cons w (.cons qv (.cons se (.cons q .nil)))))
    (hSauxVal : ∀ w,
      projVal sessAuxLegTy (sauxOutE.eval (.cons w (.cons qv (.cons se (.cons q .nil))))) =
        getSaux (projVal restTy w.2.2)) :
    let outTy : PT := .prod authRespTy (.prod fgSimTy restTy)
    let argE : Expr pqAtomicOps [embedTy qTy, a1g2RecvShadowStTy, authQueryAtomicTy]
        (embedTy (.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy qTy)))) :=
      .pair (.snd (.fst (.fst (.fst .v1))))
        (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))
    let wrapE : Expr pqAtomicOps [embedTy outTy, embedTy qTy, a1g2RecvShadowStTy, authQueryAtomicTy]
        (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
      .pair (.fst .v0) (.pair (.pair (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0)))
        (.snd (.fst (.fst .v2)))) (auxPutSessSliceE (.snd (.fst .v2)) sauxOutE)) extraOutE)
    let mkArm (leg : CG [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy qTy))] outTy) :
        Comp pqAtomicOps pqAuthSigAndDdhIface [embedTy qTy, a1g2RecvShadowStTy, authQueryAtomicTy]
          (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
      .ite (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
        (.ret (.pair aNoneAtomicE .v1)) (.bind (liftGdh1 leg argE) (.ret wrapE))
    AuthCoinDropRel (simA P ((mkArm legH).eval (.cons qv (.cons (scrubA1gRecvSt se) (.cons q .nil)))))
      (Prod.map id scrubA1gRecvSt <$>
        simA P ((mkArm legC).eval (.cons qv (.cons se (.cons q .nil))))) ∧
    ∀ p ∈ support (simA P ((mkArm legC).eval (.cons qv (.cons se (.cons q .nil))))),
      A1gRecvFullInv P p.2 := by
  intro outTy argE wrapE mkArm
  rcases se with ⟨⟨⟨⟨pa, simA0⟩, sigB⟩, aux⟩, extraA⟩
  set se0 : a1g2RecvShadowStTy.denote := ((((pa, simA0), sigB), aux), extraA)
  dsimp only [mkArm]
  rw [comp_ite_eval, comp_ite_eval,
    a1gHaltGuard2E_scrub_eq F.K_on _ _ (.cons qv (.cons (scrubA1gRecvSt se0) (.cons q .nil)))
      (.cons qv (.cons se0 (.cons q .nil))) rfl rfl]
  split_ifs
  · rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [Expr.eval, Expr.v1, Env.get, Prod.map, id_eq]
      exact .refl _
    · rw [support_pure, Set.mem_singleton_iff] at hp
      exact hp ▸ hInv
  · rw [comp_bind_eval, comp_bind_eval, simulateQ_bind, simulateQ_bind]
    have ⟨hRel, hSupp⟩ := liftGdh1_rel_and_supp (P := P) (cH := legH) (c := legC) argE
      (.cons qv (.cons (scrubA1gRecvSt se0) (.cons q .nil)))
      (.cons qv (.cons se0 (.cons q .nil))) (recvLegInpScrub se0 qv) (recvLegInp se0 qv)
      (fun r => (r.1, (scrubSim r.2.1, r.2.2))) (fun w => (w.1, (scrubSimAtom w.2.1, w.2.2)))
      (fun r => AuthSimFullInv P r.2.1 ∧
        ∀ s ∈ (getSaux r.2.2).2.2.1, s.2.1.length = 32 ∧ posIs32 s.2.2.1 = true)
      (by
        change (projVal fgSimTy (scrubSimAtom simA0), _) = _
        rw [projVal_scrubSimAtom]
        rfl)
      rfl
      (fun r => congrArg (fun s => (embedVal authRespTy r.1, (s, embedVal restTy r.2.2)))
        (scrubSimAtom_embedVal r.2.1).symm)
      hDrop hSS
    refine ⟨.trans _ _ _ (hRel.bind_left _) (.of_eq ?_), fun p hp => ?_⟩
    · simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
        comp_ret_eval, simulateQ_pure]
      refine bind_congr_eq rfl fun w => congrArg pure ?_
      dsimp only [wrapE, Expr.eval, Expr.v0, Expr.v2, Prod.map, id_eq]
      rw [auxPutSessSliceE_eval, auxPutSessSliceE_eval, hSauxScrub w, hExtraScrub w]
      simp only [Expr.eval, Env.get, scrubA1gRecvSt, scrubA1gSt, se0]
    · rw [mem_support_bind_iff] at hp
      obtain ⟨w, hw, hp⟩ := hp
      rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      obtain ⟨hSim', hSess'⟩ := hSupp w hw
      refine ⟨hInv.1, hSim', ?_⟩
      dsimp only [wrapE, Expr.eval, Expr.v0, Expr.v2]
      rw [auxPutSessSliceE_eval]
      change ∀ s ∈ (projVal sessAuxLegTy (sauxOutE.eval _)).2.2.1, _
      rw [hSauxVal w]
      exact hSess'

attribute [local irreducible] liftGdh1 a1gHaltGuard2E auxSessSliceE auxPutSessSliceE
  fgM5RecvSendShadowLegCH fgM5RecvSendShadowLegC fgM5RecvShadowBH fgM5RecvShadowB

private theorem a1g2RecvKindHandleH_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (b : QueryBudget) (se : a1g2RecvShadowStTy.denote) (t : AuthQuery S)
    (hInv : A1gRecvFullInv P se) :
    AuthCoinDropRel
        (simA P ((a1g2RecvKindHandleH S b).eval
          (.cons (scrubA1gRecvSt se) (.cons ((authCodec S).qenc t) .nil))))
        (Prod.map id scrubA1gRecvSt <$> simA P ((a1g2RecvKindHandle S b).eval
          (.cons se (.cons ((authCodec S).qenc t) .nil)))) ∧
      ∀ p ∈ support (simA P ((a1g2RecvKindHandle S b).eval
          (.cons se (.cons ((authCodec S).qenc t) .nil)))),
        A1gRecvFullInv P p.2 := by
  dsimp only [a1g2RecvKindHandleH, a1g2RecvKindHandle]
  rw [dispatchAuthQ_eval_qenc .v1 _ t rfl, dispatchAuthQ_eval_qenc .v1 _ t rfl,
    dispatchAuthQEval_match, dispatchAuthQEval_match]
  cases t with
  | initPrin _ => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_initPrin_step_q P _ _ se.1 _ hInv)
  | corruptIK _ => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_corrupt_step_q P _ _ se.1 _ hInv)
  | genSPK _ _ => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_genSPK_step_q hP _ _ se.1 _ hInv)
  | genOPK _ _ _ => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_genOPK_step_q P _ _ se.1 _ hInv)
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      unfold a1gRecvArm_sendH a1gRecvArm_send
      exact a1gRecvArm_leg_step _ (fgM5RecvSendShadowLegCH S _ _) (fgM5RecvSendShadowLegC S _ _)
        (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))) Prod.fst _ se _ hInv
        (fgM5RecvSendShadowLeg_coinDrop hP S _ _ _ (authSimBaseInv_scrubSim hInv.2.1.1))
        (fgM5RecvSendShadowLegC_scrub_and_pres hP S _ _ _ _ _ _ hInv.2.1 hInv.2.2)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      unfold a1gRecvArm_recvH a1gRecvArm_recv
      exact a1gRecvArm_leg_step _ (fgM5RecvShadowBH S _ _) (fgM5RecvShadowB S _ _)
        (.snd (.snd .v0)) (.snd .v2) id _ se _ hInv
        (.of_eq (fgM5RecvShadowB_elim hP S _ _ _))
        (fgM5RecvShadowB_scrub_and_pres hP S _ _ _ _ _ _ hInv.2.1 hInv.2.2)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | roQuery _ => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_ro_step_q P _ _ se.1 _ hInv)
  | roRootQuery _ _ => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_roRoot_step_q hP _ _ se.1 _ hInv)
  | revealDhSecrets => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_revealDh_step_q P _ _ se.1 _ hInv)
  | registerKey _ => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_register_step_q P _ _ se.1 _ hInv)

private theorem a1g2RecvKindInit_inv (P : Primitives) (S : Setup) (b : QueryBudget)
    (x : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (hUV : (∃ u, x.1 = P.x25519Base u) ∧ (∃ v, x.2 = P.x25519Base v))
    (as : (Ty.prod .unit a1g2RecvShadowStTy).denote)
    (has : as ∈ support (simA P ((a1g2RecvKindInit S b).eval (.cons x .nil)))) :
    A1gRecvFullInv P as.2 ∧ scrubA1gRecvSt as.2 = as.2 := by
  dsimp only [a1g2RecvKindInit] at has
  obtain ⟨rL, hrL, rfl⟩ := mem_init_mapComp (a1g2RecvInitDsl S b.q_total) _ has
  unfold a1g2RecvInitDsl fgInitRecv2Dsl at hrL
  rw [bindV_eval_eq, liftGdhComp_eval, mem_support_bind_iff] at hrL
  obtain ⟨r1, hr1, hrL⟩ := hrL
  rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hrL
  have hr1' := mem_support_liftGdhToSign hr1
  rw [bindV_eval_eq, mem_support_bind_iff] at hr1'
  obtain ⟨role, _, hr1'⟩ := hr1'
  rw [bindV_eval_eq, mem_support_bind_iff] at hr1'
  obtain ⟨spk?, _, hr1'⟩ := hr1'
  rw [bindV_eval_eq, mem_support_bind_iff] at hr1'
  obtain ⟨secb, _, hr1'⟩ := hr1'
  rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr1'
  obtain ⟨hInv, hScrub⟩ := a1gShadowSt_init_inv P x hUV rL.2.1.1 rL.2.1.2 rL.2.2 secb
    (by
      rw [hrL, hr1']
      exact ⟨rfl, rfl⟩)
    (by
      rw [hrL, hr1']
      rfl)
  exact ⟨hInv, Prod.ext hScrub rfl⟩

/-- **Advantage side** (`a1g2Recv` / Audit-M5 Arm 4): `AuthCoinDropRel` after pure primitive
elimination on challenger base-point inputs. -/
theorem a1g2RecvKindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (A : (Ty.unit : Ty pqAtomicSig).denote → OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (hUV : (∃ u, x.1 = P.x25519Base u) ∧ (∃ v, x.2 = P.x25519Base v)) :
    AuthCoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) ((a1g2RecvKindProgH S b).eval A x))
      (simulateQ (primElimL sigAndDdhSpec P) ((a1g2RecvKindProg S b).eval A x)) :=
  costedReduction_auth_elim_scrub S P (a1g2RecvKindInit S b) (a1g2RecvKindHandleH S b)
    (a1g2RecvKindHandle S b) (a1g2RecvKindFinish S b) scrubA1gRecvSt (A1gRecvFullInv P) A x
    (a1g2RecvKindInit_inv P S b x hUV) (a1g2RecvKindHandleH_step hP S b) fun se bOut => by
      unfold a1g2RecvKindFinish
      rw [liftGdh1_eval, liftGdh1_eval]
      dsimp only [Expr.eval, Expr.v0, Env.get, scrubA1gRecvSt, scrubA1gSt]
      refine congrArg (fun m => embedVal _ <$> liftGdhToSign m) ?_
      change (fgExtractM5RecvK S _).eval
          (.cons ((projVal a1gParams2Ty se.1.1.1.1, projVal fgSimTy (scrubSimAtom se.1.1.1.2)),
            projVal (.list (.prod .nat (B 32))) se.2.2) .nil) = _
      rw [projVal_scrubSimAtom]
      exact (EnvRel.nil.cons (k := .pair (.pair .eq simMask) .eq)
        (show (ScrubMask.pair (.pair .eq simMask) .eq).Rel
            (τ := .prod (.prod a1gParams2Ty fgSimTy) (.list (.prod .nat (B 32))))
            ((projVal a1gParams2Ty se.1.1.1.1, scrubSim (projVal fgSimTy se.1.1.1.2)),
              projVal (.list (.prod .nat (B 32))) se.2.2)
            ((projVal a1gParams2Ty se.1.1.1.1, projVal fgSimTy se.1.1.1.2),
              projVal (.list (.prod .nat (B 32))) se.2.2) from
          ⟨⟨rfl, simMask_rel_scrub _⟩, rfl⟩)).comp_eval (fgExtractM5RecvK S _) rfl

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHRefine
