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
between `a1g2RecvKindProgH` and `a1g2RecvKindProg` on challenger base-point inputs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Bytes Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec Setup
  QueryBudget AuthQuery authSpec sigAndDdhSpec gapDhOracleSpec xeddsaVerifyRef)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface pqChalIface
  gapDhDdhOracle B PTag PSamp)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security.FgGapDh1Key (liftGdhToSign)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authRespTy preKeyBundleTy handshakeHdrTy
  fgPatchEntryTy sessionIdTy authSessionEntryTy drKeyTy fgPosTy opkEntryTy preKeyMsgTy principalEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (idealAuthSessionTy iasIkAPk
  iasPeerIkPk iasPeerSpkPk iasPeerOpkPk? iasEkAPk iasPeerPqspkPk iasKemCt
  matchIdealAuthHandshakeC sameSaltKeyE saltBytesE iasMk)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp liftGdhToSign_bind)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v letV bindV caseOptV findMV anyMV eAny eFind eMap eCaseOpt eLet eLet2
  natEq nat2Eq nat3Eq sidEq optU32Eq isSomeE sendGuardE encEC encKEM
  stPrin stSpks stOpks stSess stUsedS stUsedO stUsedN stKyb stSecb stUpd
  peIkAPk peSecIKA0 peCorrupted sbSpkPk sbSpkSk sbPqspkPk sbPqspkSk oeOpkPk oeOpkSk oeConsumed oeUpd
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdIkAPk hdEkAPk hdKemCt pmHdr pmEphAPk pa2U pa2V hdMk seMk
  fgSimTy sendQTy recvQTy a1gParams2Ty rootEntryTy patchKeyTy respRecTy
  fsBase fsL fsRootL fsRaw fsLog fsResp fsPows fsUpd
  twoSideC twoSideOptC mkSecretPosC lookupSpkSkC
  koskSenderOkPowsC koskBundleOkPowsC koskBundleOkPowsHC
  findHonestC findHonestHC resolveSigPkC resolveSigPkHC isAdvPowsC
  isGameSpkC isGameOpkC entryMatchesC ddhEqC ddhEqOptC kyberCheckE firstMsgADE optFst optSnd
  logScan2C findMap2C respCand2C bytesEmpty foldMV mapMV
  pkP1 pkP2 pkP3 pkP4 pkSs feP1 feP2 feP3 feP4 feSs
  emptySimE emptyAuthStE aNone)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedVal_projVal projVal_embedVal embedEnv
  compRename compRename_eval mapComp mapComp_eval comp_queries_zero_of_zero tlAuthSigDdh)
open Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primVal primElim0 primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine
  (simulateQ_findML simulateQ_anyML)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine
  (findHonest_elim koskBundleOkPows_elim resolveSigPk_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  sessAuxLegTy fgAuthShadowAuxTy a1g2ShadowStTy seqFgEntryTy seqRootEntryTy
  auxSessSliceE auxPutSessSliceE liftGdh1
  a1gHaltGuard2E patchWithShadowC rootPatchWithShadowC
  a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK
  a1gArm_roQuery a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  sendBundleOkB5E a1gArm_genSPKH a1gArm_roRootQueryH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine (
  coinImplX AuthCoinDropRel embedPrim_elim liftGdhToSign_elim liftGdh1_eval
  mem_support_liftGdhToSign
  AuthBaseStInv AuthSimBaseInv AuthParamsBaseInv AuthSimFullInv A1gFullShadowInv
  findHonestC_primElim0 resolveSigPkC_primElimL koskBundleOkPowsC_primElimL
  mem_mapCompC
  posIs32 scrubRootEntry scrubSim scrubSimAtom scrubA1gSt
  projVal_scrubSimAtom scrubSimAtom_embedVal scrubSim_emptySimE
  twoSideC_supp_posIs32 patchWithShadowC_supp_rk32 rootPatchWithShadowC_scrub_and_supp
  a1gHaltGuard2E_scrub_eq
  a1gArm_initPrin_step_q a1gArm_corrupt_step_q a1gArm_genSPK_step_q a1gArm_genOPK_step_q
  a1gArm_ro_step_q a1gArm_roRoot_step_q a1gArm_revealDh_step_q a1gArm_register_step_q
  costedReduction_auth_elim_scrub)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv (
  m5RecvExtraTy a1g2RecvShadowStTy liftA1gArmRen a1gRecvLiftA1gArm sampleMsgKeys80GdhC
  checkBundleProvExactGdhC checkBundleSpkHonIdealGdhC initSendRecDh1CandK
  fgInitRecv2Dsl a1g2RecvInitDsl
  fgM5RecvSendShadowC fgM5RecvSendShadowLegC fgM5RecvShadowC fgM5RecvShadowB
  fgExtractM5RecvK
  a1gRecvArm_send a1gRecvArm_recv a1g2RecvKindInit a1g2RecvKindHandle a1g2RecvKindFinish
  a1g2RecvKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH (
  clampBundleB5E koskSenderOkPowsHC checkBundleProvExactGdhCH checkBundleSpkHonIdealGdhCH
  matchIdealAuthHandshakePreC
  fgM5RecvSendShadowCH fgM5RecvSendShadowLegCH fgM5RecvShadowCH fgM5RecvShadowBH
  a1gRecvArm_sendH a1gRecvArm_recvH a1g2RecvKindHandleH a1g2RecvKindProgH)

/-! ## 1. State scrubbing, invariant, and `CoinDropSupp` combinators -/

private abbrev PT := Ty pqSig
private abbrev E (Γ : List PT) (t : PT) := Expr pqxdhOps Γ t
private abbrev CG (Γ : List PT) (t : PT) := Comp pqxdhOps pqGapDhIface Γ t
local macro "simG" P:term:max m:term:max : term => `(simulateQ (primElimL gapDhOracleSpec $P) $m)
local macro "sim0" P:term:max m:term:max : term => `(simulateQ (primElim0 $P) $m)
private abbrev AuthSpecC : OracleSpec SignalPqxdh.Costed.sigAndDdhOracle.ι :=
  SignalPqxdh.Costed.sigAndDdhOracle.spec
local macro "simA" P:term:max m:term:max : term => `(simulateQ (primElimL AuthSpecC $P) $m)

private abbrev scrubA1gRecvSt (s : a1g2RecvShadowStTy.denote) : a1g2RecvShadowStTy.denote := (scrubA1gSt s.1, s.2)
private abbrev A1gRecvFullInv (P : Primitives) (s : a1g2RecvShadowStTy.denote) : Prop := A1gFullShadowInv P s.1
private abbrev AuxLegRootInv (saux : sessAuxLegTy.denote) : Prop :=
  ∀ se ∈ saux.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true
private def scrubSendOut (r : (Ty.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))).denote) :
    (Ty.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))).denote :=
  (r.1, (scrubSim r.2.1, r.2.2))
private def scrubRecvOut (r : (Ty.prod authRespTy (.prod fgSimTy sessAuxLegTy)).denote) :
    (Ty.prod authRespTy (.prod fgSimTy sessAuxLegTy)).denote :=
  (r.1, (scrubSim r.2.1, r.2.2))

private structure CoinDropSupp {α β : Type} (f : α → β) (Q : α → Prop)
    (m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) β)
    (m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) α) : Prop where
  rel : AuthCoinDropRel m₁ (f <$> m₂)
  supp : ∀ a ∈ support m₂, Q a

private theorem cds_ret {P : Primitives} {α β : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ β} {e₂ : E Γ₂ α} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hb : e₁.eval ρ₁ = f (e₂.eval ρ₂)) (hQ : Q (e₂.eval ρ₂)) :
    CoinDropSupp f Q (simG P ((Comp.ret (I := pqGapDhIface) e₁).eval ρ₁))
      (simG P ((Comp.ret (I := pqGapDhIface) e₂).eval ρ₂)) := by
  dsimp only [Comp.eval]; rw [simulateQ_pure, simulateQ_pure]
  exact ⟨.of_eq (by rw [hb, map_pure]), fun x hx => by rw [mem_support_pure_iff] at hx; subst hx; exact hQ⟩

private theorem cds_retR {P : Primitives} {α : PT} {β : Type} {f : α.denote → β} {Q : α.denote → Prop}
    {Γ₂ : List PT} {b₀ : β} {e₂ : E Γ₂ α} {ρ₂ : Env Γ₂} (hb : b₀ = f (e₂.eval ρ₂)) (hQ : Q (e₂.eval ρ₂)) :
    CoinDropSupp f Q (pure b₀) (simG P ((Comp.ret (I := pqGapDhIface) e₂).eval ρ₂)) := by
  dsimp only [Comp.eval]; rw [simulateQ_pure]
  exact ⟨.of_eq (by rw [hb, map_pure]), fun x hx => by rw [mem_support_pure_iff] at hx; subst hx; exact hQ⟩

private theorem cds_ret_eval {P : Primitives} {α β : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ β} {e₂ : E Γ₂ α} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (a₀ : α.denote)
    (h₁ : e₁.eval ρ₁ = f a₀) (h₂ : e₂.eval ρ₂ = a₀) (hQ : Q a₀) :
    CoinDropSupp f Q (simG P ((Comp.ret (I := pqGapDhIface) e₁).eval ρ₁))
      (simG P ((Comp.ret (I := pqGapDhIface) e₂).eval ρ₂)) := by rw [← h₂] at h₁ hQ; exact cds_ret h₁ hQ

private theorem cds_retL_pure {P : Primitives} {β : PT} {α : Type} {f : α → β.denote} {Q : α → Prop}
    {Γ₁ : List PT} {e₁ : E Γ₁ β} {ρ₁ : Env Γ₁} {m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) α}
    (v₁ : β.denote) (h₁ : e₁.eval ρ₁ = v₁) (hk : CoinDropSupp f Q (pure v₁) m₂) :
    CoinDropSupp f Q (simG P ((Comp.ret (I := pqGapDhIface) e₁).eval ρ₁)) m₂ := by
  dsimp only [Comp.eval]; rw [simulateQ_pure, h₁]; exact hk

private theorem cds_letV_diff {P : Primitives} {α β t : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ t} {e₂ : E Γ₂ t}
    {k₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) β} {k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (v₁ v₂ : t.denote) (h₁ : e₁.eval ρ₁ = v₁) (h₂ : e₂.eval ρ₂ = v₂)
    (hk : CoinDropSupp f Q (simG P ((k₁ .zero).eval (.cons v₁ ρ₁))) (simG P ((k₂ .zero).eval (.cons v₂ ρ₂)))) :
    CoinDropSupp f Q (simG P ((letV e₁ k₁).eval ρ₁)) (simG P ((letV e₂ k₂).eval ρ₂)) := by
  dsimp only [letV, Comp.letC, Comp.eval]; rw [pure_bind, pure_bind, h₁, h₂]; exact hk

private theorem cds_letV {P : Primitives} {α β t : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ t} {e₂ : E Γ₂ t}
    {k₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) β} {k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (v0 : t.denote) (h₁ : e₁.eval ρ₁ = v0) (h₂ : e₂.eval ρ₂ = v0)
    (hk : CoinDropSupp f Q (simG P ((k₁ .zero).eval (.cons v0 ρ₁))) (simG P ((k₂ .zero).eval (.cons v0 ρ₂)))) :
    CoinDropSupp f Q (simG P ((letV e₁ k₁).eval ρ₁)) (simG P ((letV e₂ k₂).eval ρ₂)) :=
  cds_letV_diff v0 v0 h₁ h₂ hk

private theorem cds_letV_eq {P : Primitives} {α β t : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ t} {e₂ : E Γ₂ t}
    {k₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) β} {k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (h : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ v0, v0 = e₂.eval ρ₂ → CoinDropSupp f Q (simG P ((k₁ .zero).eval (.cons v0 ρ₁))) (simG P ((k₂ .zero).eval
        (.cons v0 ρ₂)))) :
    CoinDropSupp f Q (simG P ((letV e₁ k₁).eval ρ₁)) (simG P ((letV e₂ k₂).eval ρ₂)) :=
  cds_letV (e₂.eval ρ₂) h rfl (hk (e₂.eval ρ₂) rfl)

private theorem cds_letV_L {P : Primitives} {β t : PT} {α : Type} {f : α → β.denote} {Q : α → Prop}
    {Γ₁ : List PT} {e₁ : E Γ₁ t} {k₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) β}
    {ρ₁ : Env Γ₁} {m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) α} (v₁ : t.denote) (h₁ : e₁.eval ρ₁ = v₁)
    (hk : CoinDropSupp f Q (simG P ((k₁ .zero).eval (.cons v₁ ρ₁))) m₂) :
    CoinDropSupp f Q (simG P ((letV e₁ k₁).eval ρ₁)) m₂ := by
  dsimp only [letV, Comp.letC, Comp.eval]; rw [pure_bind, h₁]; exact hk

private theorem cds_letV_R {P : Primitives} {α t : PT} {β : Type} {f : α.denote → β} {Q : α.denote → Prop}
    {Γ₂ : List PT} {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) β} {e₂ : E Γ₂ t}
    {k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α} {ρ₂ : Env Γ₂} (v₂ : t.denote) (h₂ : e₂.eval ρ₂ = v₂)
    (hk : CoinDropSupp f Q m₁ (simG P ((k₂ .zero).eval (.cons v₂ ρ₂)))) :
    CoinDropSupp f Q m₁ (simG P ((letV e₂ k₂).eval ρ₂)) := by
  dsimp only [letV, Comp.letC, Comp.eval]; rw [pure_bind, h₂]; exact hk

private theorem cds_letV_R_var {P : Primitives} {α t : PT} {β : Type} {f : α.denote → β} {Q : α.denote → Prop}
    {Γ₂ : List PT} {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) β} {e₂ : E Γ₂ t}
    {k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α} {ρ₂ : Env Γ₂}
    (hk : ∀ v₂ : t.denote, CoinDropSupp f Q m₁ (simG P ((k₂ .zero).eval (.cons v₂ ρ₂)))) :
    CoinDropSupp f Q m₁ (simG P ((letV e₂ k₂).eval ρ₂)) := cds_letV_R (e₂.eval ρ₂) rfl (hk _)

private theorem cds_bindV_map {P : Primitives} {α β t : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} (g : t.denote → t.denote) {c₁ : CG Γ₁ t} {c₂ : CG Γ₂ t}
    {k₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) β} {k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (hc : simG P (c₁.eval ρ₁) = g <$> simG P (c₂.eval ρ₂))
    (hk : ∀ a ∈ support (simG P (c₂.eval ρ₂)),
      CoinDropSupp f Q (simG P ((k₁ .zero).eval (.cons (g a) ρ₁))) (simG P ((k₂ .zero).eval (.cons a ρ₂)))) :
    CoinDropSupp f Q (simG P ((bindV c₁ k₁).eval ρ₁)) (simG P ((bindV c₂ k₂).eval ρ₂)) := by
  dsimp only [bindV, Comp.eval]; rw [simulateQ_bind, simulateQ_bind, hc, map_eq_bind_pure_comp, bind_assoc]
  refine ⟨by rw [map_bind]; exact .bind _ _ _ fun a ha => by simpa only [Function.comp_def, pure_bind] using (hk a ha).rel,
    fun x hx => by rw [mem_support_bind_iff] at hx; obtain ⟨a, ha, hx⟩ := hx; exact (hk a ha).supp x hx⟩

private theorem cds_bindV {P : Primitives} {α β t : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {c₁ : CG Γ₁ t} {c₂ : CG Γ₂ t}
    {k₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) β} {k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (hc : simG P (c₁.eval ρ₁) = simG P (c₂.eval ρ₂))
    (hk : ∀ a ∈ support (simG P (c₂.eval ρ₂)),
      CoinDropSupp f Q (simG P ((k₁ .zero).eval (.cons a ρ₁))) (simG P ((k₂ .zero).eval (.cons a ρ₂)))) :
    CoinDropSupp f Q (simG P ((bindV c₁ k₁).eval ρ₁)) (simG P ((bindV c₂ k₂).eval ρ₂)) :=
  cds_bindV_map id (by rw [id_map]; exact hc) hk

private theorem cds_bindV_pureL {P : Primitives} {β t : PT} {α : Type} {f : α → β.denote} {Q : α → Prop}
    {Γ₁ : List PT} {c₁ : CG Γ₁ t} {k₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) β}
    {ρ₁ : Env Γ₁} {m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) α} (v0 : t.denote)
    (hc₁ : simG P (c₁.eval ρ₁) = pure v0) (hk : CoinDropSupp f Q (simG P ((k₁ .zero).eval (.cons v0 ρ₁))) m₂) :
    CoinDropSupp f Q (simG P ((bindV c₁ k₁).eval ρ₁)) m₂ := by
  dsimp only [bindV, Comp.eval]; rw [simulateQ_bind, hc₁, pure_bind]; exact hk

private theorem cds_bindV_pureR {P : Primitives} {α t : PT} {β : Type} {f : α.denote → β} {Q : α.denote → Prop}
    {Γ₂ : List PT} {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) β} {c₂ : CG Γ₂ t}
    {k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α} {ρ₂ : Env Γ₂} (v0 : t.denote)
    (hc₂ : simG P (c₂.eval ρ₂) = pure v0) (hk : CoinDropSupp f Q m₁ (simG P ((k₂ .zero).eval (.cons v0 ρ₂)))) :
    CoinDropSupp f Q m₁ (simG P ((bindV c₂ k₂).eval ρ₂)) := by
  dsimp only [bindV, Comp.eval]; rw [simulateQ_bind, hc₂, pure_bind]; exact hk

private theorem cds_bindV_pure_var {P : Primitives} {α β t : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {c₁ : CG Γ₁ t} {c₂ : CG Γ₂ t}
    {k₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) β} {k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {v0 : t.denote}
    (hc₁ : simG P (c₁.eval ρ₁) = pure v0) (hc₂ : simG P (c₂.eval ρ₂) = pure v0)
    (hk : ∀ v : t.denote, CoinDropSupp f Q (simG P ((k₁ .zero).eval (.cons v ρ₁))) (simG P ((k₂ .zero).eval
        (.cons v ρ₂)))) :
    CoinDropSupp f Q (simG P ((bindV c₁ k₁).eval ρ₁)) (simG P ((bindV c₂ k₂).eval ρ₂)) :=
  cds_bindV_pureL v0 hc₁ (cds_bindV_pureR v0 hc₂ (hk v0))

private theorem cds_iteC {P : Primitives} {α β : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {b₁ : E Γ₁ .bool} {b₂ : E Γ₂ .bool} {t₁ e₁ : CG Γ₁ β} {t₂ e₂ : CG Γ₂ α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (b : Bool) (h₁ : b₁.eval ρ₁ = b) (h₂ : b₂.eval ρ₂ = b)
    (ht : b = true → CoinDropSupp f Q (simG P (t₁.eval ρ₁)) (simG P (t₂.eval ρ₂)))
    (he : b = false → CoinDropSupp f Q (simG P (e₁.eval ρ₁)) (simG P (e₂.eval ρ₂))) :
    CoinDropSupp f Q (simG P ((Comp.iteC b₁ t₁ e₁).eval ρ₁)) (simG P ((Comp.iteC b₂ t₂ e₂).eval ρ₂)) := by
  dsimp only [Comp.iteC, Comp.eval]; rw [h₁,
      h₂]; cases b with | true => simpa using ht rfl | false => simpa using he rfl

private theorem cds_iteC_eq {P : Primitives} {α β : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {b₁ : E Γ₁ .bool} {b₂ : E Γ₂ .bool} {t₁ e₁ : CG Γ₁ β} {t₂ e₂ : CG Γ₂ α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (h : b₁.eval ρ₁ = b₂.eval ρ₂)
    (ht : b₂.eval ρ₂ = true → CoinDropSupp f Q (simG P (t₁.eval ρ₁)) (simG P (t₂.eval ρ₂)))
    (he : b₂.eval ρ₂ = false → CoinDropSupp f Q (simG P (e₁.eval ρ₁)) (simG P (e₂.eval ρ₂))) :
    CoinDropSupp f Q (simG P ((Comp.iteC b₁ t₁ e₁).eval ρ₁)) (simG P ((Comp.iteC b₂ t₂ e₂).eval ρ₂)) :=
  cds_iteC (b₂.eval ρ₂) h rfl ht he

private theorem cds_iteC_L {P : Primitives} {β : PT} {α : Type} {f : α → β.denote} {Q : α → Prop}
    {Γ₁ : List PT} {b₁ : E Γ₁ .bool} {t₁ e₁ : CG Γ₁ β} {ρ₁ : Env Γ₁}
    {m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) α}
    (ht : b₁.eval ρ₁ = true → CoinDropSupp f Q (simG P (t₁.eval ρ₁)) m₂)
    (he : b₁.eval ρ₁ = false → CoinDropSupp f Q (simG P (e₁.eval ρ₁)) m₂) :
    CoinDropSupp f Q (simG P ((Comp.iteC b₁ t₁ e₁).eval ρ₁)) m₂ := by
  dsimp only [Comp.iteC, Comp.eval]; cases hb : b₁.eval ρ₁ with | true => simpa using ht hb | false => simpa using he hb

private theorem cds_iteC_R {P : Primitives} {α : PT} {β : Type} {f : α.denote → β} {Q : α.denote → Prop}
    {Γ₂ : List PT} {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) β} {b₂ : E Γ₂ .bool}
    {t₂ e₂ : CG Γ₂ α} {ρ₂ : Env Γ₂}
    (ht : b₂.eval ρ₂ = true → CoinDropSupp f Q m₁ (simG P (t₂.eval ρ₂)))
    (he : b₂.eval ρ₂ = false → CoinDropSupp f Q m₁ (simG P (e₂.eval ρ₂))) :
    CoinDropSupp f Q m₁ (simG P ((Comp.iteC b₂ t₂ e₂).eval ρ₂)) := by
  dsimp only [Comp.iteC, Comp.eval]; cases hb : b₂.eval ρ₂ with | true => simpa using ht hb | false => simpa using he hb

private theorem cds_caseOptV {P : Primitives} {α β t : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {o₁ : E Γ₁ (.opt t)} {o₂ : E Γ₂ (.opt t)}
    {n₁ : CG Γ₁ β} {s₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) β}
    {n₂ : CG Γ₂ α} {s₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (o : Option t.denote) (h₁ : o₁.eval ρ₁ = o) (h₂ : o₂.eval ρ₂ = o)
    (hn : o = none → CoinDropSupp f Q (simG P (n₁.eval ρ₁)) (simG P (n₂.eval ρ₂)))
    (hs : ∀ a, o = some a → CoinDropSupp f Q (simG P ((s₁ .zero).eval (.cons a ρ₁))) (simG P ((s₂ .zero).eval
        (.cons a ρ₂)))) :
    CoinDropSupp f Q (simG P ((caseOptV o₁ n₁ s₁).eval ρ₁)) (simG P ((caseOptV o₂ n₂ s₂).eval ρ₂)) := by
  dsimp only [caseOptV, Comp.caseOptC, Comp.eval]; rw [h₁,
      h₂]; cases o with | none => exact hn rfl | some a => exact hs a rfl

private theorem cds_caseOptV_eq {P : Primitives} {α β t : PT} {f : α.denote → β.denote} {Q : α.denote → Prop}
    {Γ₁ Γ₂ : List PT} {o₁ : E Γ₁ (.opt t)} {o₂ : E Γ₂ (.opt t)}
    {n₁ : CG Γ₁ β} {s₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) β}
    {n₂ : CG Γ₂ α} {s₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (h : o₁.eval ρ₁ = o₂.eval ρ₂)
    (hn : o₂.eval ρ₂ = none → CoinDropSupp f Q (simG P (n₁.eval ρ₁)) (simG P (n₂.eval ρ₂)))
    (hs : ∀ a, o₂.eval ρ₂ = some a → CoinDropSupp f Q (simG P ((s₁ .zero).eval (.cons a ρ₁))) (simG P ((s₂ .zero).eval
        (.cons a ρ₂)))) :
    CoinDropSupp f Q (simG P ((caseOptV o₁ n₁ s₁).eval ρ₁)) (simG P ((caseOptV o₂ n₂ s₂).eval ρ₂)) :=
  cds_caseOptV (o₂.eval ρ₂) h rfl hn hs

private theorem cds_caseOptV_R {P : Primitives} {α t : PT} {β : Type} {f : α.denote → β} {Q : α.denote → Prop}
    {Γ₂ : List PT} {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) β} {o₂ : E Γ₂ (.opt t)}
    {n₂ : CG Γ₂ α} {s₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α} {ρ₂ : Env Γ₂}
    (hn : o₂.eval ρ₂ = none → CoinDropSupp f Q m₁ (simG P (n₂.eval ρ₂)))
    (hs : ∀ a, o₂.eval ρ₂ = some a → CoinDropSupp f Q m₁ (simG P ((s₂ .zero).eval (.cons a ρ₂)))) :
    CoinDropSupp f Q m₁ (simG P ((caseOptV o₂ n₂ s₂).eval ρ₂)) := by
  dsimp only [caseOptV, Comp.caseOptC,
      Comp.eval]; cases ho : o₂.eval ρ₂ with | none => exact hn ho | some a => exact hs a ho

private theorem queryPrimC_gdh_elim (P : Primitives) {Γ : List PT} (g : PTag) (e : E Γ g.dom) (ρ : Env Γ) :
    simG P ((Comp.queryPrimC (C := gapDhDdhOracle) g e).eval ρ) = pure (g.dec (e.eval ρ) (primVal P (g.enc
        (e.eval ρ)))) := by
  simp [Comp.queryPrimC, Comp.eval, pqChalIface, primElimL]

private theorem queryPrimC_gdh_congr {P : Primitives} {Γ₁ Γ₂ : List PT} {g : PTag}
    {e₁ : E Γ₁ g.dom} {e₂ : E Γ₂ g.dom} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    simG P ((Comp.queryPrimC (C := gapDhDdhOracle) g e₁).eval ρ₁) = simG P ((Comp.queryPrimC
        (C := gapDhDdhOracle) g e₂).eval ρ₂) := by
  rw [queryPrimC_gdh_elim, queryPrimC_gdh_elim, he]

private theorem bindV_queryPrimC_gdh_elim (P : Primitives) {Γ : List PT} (g : PTag) (e : E Γ g.dom) {α : PT}
    (k : Var (g.cod :: Γ) g.cod → CG (g.cod :: Γ) α) (ρ : Env Γ) :
    simG P ((bindV (.queryPrimC (C := gapDhDdhOracle) g e) k).eval ρ) =
      simG P ((k .zero).eval (.cons (g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ)))) ρ)) := by
  change simG P ((Comp.queryPrimC (C := gapDhDdhOracle) g e).eval ρ >>= fun x => (k .zero).eval (.cons x ρ)) = _
  rw [simulateQ_bind, queryPrimC_gdh_elim, pure_bind]

private theorem bindV_pow8_gdh_elim (P : Primitives) {Γ : List PT} (e : E Γ (B 32)) {α : PT}
    (k : Var (B 32 :: Γ) (B 32) → CG (B 32 :: Γ) α) (ρ : Env Γ) :
    simG P ((bindV (.queryPrimC (C := gapDhDdhOracle) .pow8 e) k).eval ρ) =
      simG P ((k .zero).eval (.cons (P.pow8 (e.eval ρ)) ρ)) :=
  bindV_queryPrimC_gdh_elim P .pow8 e k ρ

private theorem bindV_pow8_prim0_elim (P : Primitives) {Γ : List PT} {β : PT} (e : E Γ (B 32))
    (k : Var (B 32 :: Γ) (B 32) → Comp pqxdhOps pqPrimIface (B 32 :: Γ) β) (ρ : Env Γ) :
    sim0 P ((_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim PTag.pow8 e) k).eval ρ) =
      sim0 P ((k .zero).eval (.cons (P.pow8 (e.eval ρ)) ρ)) := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, Comp.eval]
  rw [simulateQ_bind]; simp [pqPrimIface]; rfl

private theorem bindV_prim0_bind (P : Primitives) {Γ : List PT} {t β : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) (k : Var (t :: Γ) t → Comp pqxdhOps pqPrimIface (t :: Γ) β)
    (ρ : Env Γ) (a : t.denote) (hc : sim0 P (c.eval ρ) = pure a) :
    sim0 P ((_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV c k).eval ρ) = sim0 P ((k .zero).eval (.cons a ρ)) := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, Comp.eval]; rw [simulateQ_bind, hc, pure_bind]

private def optResp {α β : Type} (o : Option α) (n : β) (s : α → β) : β := match o with | none => n | some a => s a
private def aSendFreshVal (m : preKeyMsgTy.denote) : authRespTy.denote := .inr (.inr (.inr (.inr (.inr (.inl m)))))
private def aSendUnfreshVal (dk : drKeyTy.denote) (rk ck : Bytes) (m : preKeyMsgTy.denote) : authRespTy.denote :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, (rk, (ck, m)))))))))
private def aRecvHonestVal : authRespTy.denote := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
private def aRecvUnfreshVal (dk : drKeyTy.denote) (rk ck pt : Bytes) : authRespTy.denote :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, (rk, (ck, pt)))))))))))

private theorem eCaseOpt_eval_eq_optResp {t u : PT} {Γ : List PT} (o : E Γ (.opt t)) (n : E Γ u)
    (s : Var (t :: Γ) t → E (t :: Γ) u) (ρ : Env Γ) (vo : Option t.denote) (vn : u.denote) (vs : t.denote → u.denote)
    (ho : o.eval ρ = vo) (hn : n.eval ρ = vn) (hs : ∀ x, (s .zero).eval (.cons x ρ) = vs x) :
    (eCaseOpt o n s).eval ρ = optResp vo vn vs := by
  dsimp only [eCaseOpt, Expr.eval, optResp]; rw [ho]; cases vo with | none => exact hn | some x => exact hs x

private theorem caseOptV_eval_congr {Γ₁ Γ₂ : List PT} {α β : PT}
    (o₁ : E Γ₁ (.opt α)) (n₁ : CG Γ₁ β) (s₁ : Var (α :: Γ₁) α → CG (α :: Γ₁) β) (ρ₁ : Env Γ₁)
    (o₂ : E Γ₂ (.opt α)) (n₂ : CG Γ₂ β) (s₂ : Var (α :: Γ₂) α → CG (α :: Γ₂) β) (ρ₂ : Env Γ₂)
    (ho : o₁.eval ρ₁ = o₂.eval ρ₂) (hn : n₁.eval ρ₁ = n₂.eval ρ₂)
    (hs : ∀ a, (s₁ .zero).eval (.cons a ρ₁) = (s₂ .zero).eval (.cons a ρ₂)) :
    (caseOptV o₁ n₁ s₁).eval ρ₁ = (caseOptV o₂ n₂ s₂).eval ρ₂ := by
  dsimp only [caseOptV, Comp.caseOptC,
      Comp.eval]; rw [ho]; cases o₂.eval ρ₂ with | none => exact hn | some a => exact hs a

private theorem caseOptV_gdh_congr {P : Primitives} {Γ₁ Γ₂ : List PT} {α β : PT}
    (o₁ : E Γ₁ (.opt α)) (n₁ : CG Γ₁ β) (s₁ : Var (α :: Γ₁) α → CG (α :: Γ₁) β) (ρ₁ : Env Γ₁)
    (o₂ : E Γ₂ (.opt α)) (n₂ : CG Γ₂ β) (s₂ : Var (α :: Γ₂) α → CG (α :: Γ₂) β) (ρ₂ : Env Γ₂)
    (ho : o₁.eval ρ₁ = o₂.eval ρ₂) (hn : simG P (n₁.eval ρ₁) = simG P (n₂.eval ρ₂))
    (hs : ∀ a, simG P ((s₁ .zero).eval (.cons a ρ₁)) = simG P ((s₂ .zero).eval (.cons a ρ₂))) :
    simG P ((caseOptV o₁ n₁ s₁).eval ρ₁) = simG P ((caseOptV o₂ n₂ s₂).eval ρ₂) := by
  dsimp only [caseOptV, Comp.caseOptC,
      Comp.eval]; rw [ho]; cases o₂.eval ρ₂ with | none => exact hn | some a => exact hs a

private theorem letV_eval_gdh_congr {P : Primitives} {t u : PT} {Γ₁ Γ₂ : List PT}
    (e₁ : E Γ₁ t) (k₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) u) (ρ₁ : Env Γ₁)
    (e₂ : E Γ₂ t) (k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) u) (ρ₂ : Env Γ₂) (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : simG P ((k₁ .zero).eval (.cons (e₂.eval ρ₂) ρ₁)) = simG P ((k₂ .zero).eval (.cons (e₂.eval ρ₂) ρ₂))) :
    simG P ((letV e₁ k₁).eval ρ₁) = simG P ((letV e₂ k₂).eval ρ₂) := by
  dsimp only [letV, Comp.letC, Comp.eval]; rw [pure_bind, pure_bind, he]; exact hk

private theorem eval_val {α : PT} {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ α} {e₂ : E Γ₂ α} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (w : α.denote) (h₁ : e₁.eval ρ₁ = w) (h₂ : e₂.eval ρ₂ = w) : e₁.eval ρ₁ = e₂.eval ρ₂ := h₁.trans h₂.symm

private theorem letV_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {t α : PT}
    (e : E Γ t) (k : Var (t :: Γ) t → Comp pqxdhOps I (t :: Γ) α) (ρ : Env Γ) :
    (letV e k).eval ρ = (k .zero).eval (.cons
        (e.eval ρ) ρ) := by dsimp only [letV, Comp.letC, Comp.eval]; rw [pure_bind]

private theorem caseOptV_eval_some {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {t α : PT}
    (o : E Γ (.opt t)) (n : Comp pqxdhOps I Γ α) (s : Var (t :: Γ) t → Comp pqxdhOps I (t :: Γ) α) (ρ : Env Γ)
    (a : t.denote) (ho : o.eval ρ = some a) : (caseOptV o n s).eval ρ = (s .zero).eval (.cons a ρ) := by
  dsimp only [caseOptV, Comp.caseOptC, Comp.eval]; rw [ho]

private theorem eAny_eval_congr {t : PT} {Γ₁ Γ₂ : List PT} (K : ℕ) (l₁ : E Γ₁ (.list t)) (l₂ : E Γ₂ (.list t))
    (p₁ : Var (t :: Γ₁) t → E (t :: Γ₁) .bool) (p₂ : Var (t :: Γ₂) t → E (t :: Γ₂) .bool)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (hl : l₁.eval ρ₁ = l₂.eval ρ₂)
    (hp : ∀ x, (p₁ .zero).eval (.cons x ρ₁) = (p₂ .zero).eval (.cons x ρ₂)) :
    (eAny K l₁ p₁).eval ρ₁ = (eAny K l₂ p₂).eval ρ₂ := by dsimp only [eAny, Expr.eval]; rw [hl, funext hp]

private theorem eFind_eval_congr {t : PT} {Γ₁ Γ₂ : List PT} (K : ℕ) (l₁ : E Γ₁ (.list t)) (l₂ : E Γ₂ (.list t))
    (p₁ : Var (t :: Γ₁) t → E (t :: Γ₁) .bool) (p₂ : Var (t :: Γ₂) t → E (t :: Γ₂) .bool)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (hl : l₁.eval ρ₁ = l₂.eval ρ₂)
    (hp : ∀ x, (p₁ .zero).eval (.cons x ρ₁) = (p₂ .zero).eval (.cons x ρ₂)) :
    (eFind K l₁ p₁).eval ρ₁ = (eFind K l₂ p₂).eval ρ₂ := by dsimp only [eFind, Expr.eval]; rw [hl, funext hp]

private theorem eMap_eval_congr {t u : PT} {Γ₁ Γ₂ : List PT} (K : ℕ) (l₁ : E Γ₁ (.list t)) (l₂ : E Γ₂ (.list t))
    (f₁ : Var (t :: Γ₁) t → E (t :: Γ₁) u) (f₂ : Var (t :: Γ₂) t → E (t :: Γ₂) u)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (hl : l₁.eval ρ₁ = l₂.eval ρ₂)
    (hf : ∀ x, (f₁ .zero).eval (.cons x ρ₁) = (f₂ .zero).eval (.cons x ρ₂)) :
    (eMap K l₁ f₁).eval ρ₁ = (eMap K l₂ f₂).eval ρ₂ := by dsimp only [eMap, Expr.eval]; rw [hl, funext hf]

private theorem eCaseOpt_eval_congr {t u : PT} {Γ₁ Γ₂ : List PT} (o₁ : E Γ₁ (.opt t)) (o₂ : E Γ₂ (.opt t))
    (n₁ : E Γ₁ u) (n₂ : E Γ₂ u) (s₁ : Var (t :: Γ₁) t → E (t :: Γ₁) u) (s₂ : Var (t :: Γ₂) t → E (t :: Γ₂) u)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (ho : o₁.eval ρ₁ = o₂.eval ρ₂) (hn : n₁.eval ρ₁ = n₂.eval ρ₂)
    (hs : ∀ x, (s₁ .zero).eval (.cons x ρ₁) = (s₂ .zero).eval (.cons x ρ₂)) :
    (eCaseOpt o₁ n₁ s₁).eval ρ₁ = (eCaseOpt o₂ n₂ s₂).eval ρ₂ := by
  dsimp only [eCaseOpt, Expr.eval]; rw [ho]; cases o₂.eval ρ₂ with | none => exact hn | some x => exact hs x

private theorem sidEq_eval_congr {Γ₁ Γ₂ : List PT} (a₁ b₁ : E Γ₁ sessionIdTy) (a₂ b₂ : E Γ₂ sessionIdTy)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (ha : a₁.eval ρ₁ = a₂.eval ρ₂) (hb : b₁.eval ρ₁ = b₂.eval ρ₂) :
    (sidEq a₁ b₁).eval ρ₁ = (sidEq a₂ b₂).eval ρ₂ := by
  unfold sidEq eLet2 eLet; dsimp only [Expr.eval]; rw [ha, hb]
  rcases a₂.eval ρ₂ with _ | _ | _ | _ <;> rcases b₂.eval ρ₂ with _ | _ | _ | _ <;> rfl

private theorem optU32Eq_eval_congr {Γ₁ Γ₂ : List PT} (a₁ b₁ : E Γ₁ (.opt .u32)) (a₂ b₂ : E Γ₂ (.opt .u32))
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (ha : a₁.eval ρ₁ = a₂.eval ρ₂) (hb : b₁.eval ρ₁ = b₂.eval ρ₂) :
    (optU32Eq a₁ b₁).eval ρ₁ = (optU32Eq a₂ b₂).eval ρ₂ := by
  unfold optU32Eq eLet2 eLet; dsimp only [Expr.eval]; rw [ha, hb]
  cases a₂.eval ρ₂ <;> cases b₂.eval ρ₂ <;> rfl

private theorem sameSaltKeyE_eval_congr {Γ₁ Γ₂ : List PT} (a₁ b₁ : E Γ₁ (.opt (B 32))) (a₂ b₂ : E Γ₂ (.opt (B 32)))
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (ha : a₁.eval ρ₁ = a₂.eval ρ₂) (hb : b₁.eval ρ₁ = b₂.eval ρ₂) :
    (sameSaltKeyE a₁ b₁).eval ρ₁ = (sameSaltKeyE a₂ b₂).eval ρ₂ := by
  have hS : ∀ {E₁ E₂ : List PT} (x₁ : E E₁ (.opt (B 32))) (x₂ : E E₂ (.opt (B 32))) (r₁ : Env E₁) (r₂ : Env E₂),
      x₁.eval r₁ = x₂.eval r₂ → (saltBytesE x₁).eval r₁ = (saltBytesE x₂).eval r₂ := fun x₁ x₂ r₁ r₂ hx => by
    dsimp only [saltBytesE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
        Expr.eval]; rw [hx]; cases x₂.eval r₂ <;> rfl
  exact congrArg₂ (· == ·) (hS a₁ a₂ ρ₁ ρ₂ ha) (hS b₁ b₂ ρ₁ ρ₂ hb)

private theorem kyberCheckE_eval_congr (K : ℕ) {Γ₁ Γ₂ : List PT}
    (l₁ : E Γ₁ (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))) (k₁ : E Γ₁ (.prod .nat (.prod .u32 (.prod .u32
        (B 32))))) (ρ₁ : Env Γ₁)
    (l₂ : E Γ₂ (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))) (k₂ : E Γ₂ (.prod .nat (.prod .u32 (.prod .u32
        (B 32))))) (ρ₂ : Env Γ₂)
    (hl : l₁.eval ρ₁ = l₂.eval ρ₂) (hk : k₁.eval ρ₁ = k₂.eval ρ₂) :
    (kyberCheckE K l₁ k₁).eval ρ₁ = (kyberCheckE K l₂ k₂).eval ρ₂ := by
  have hLet : ∀ {t u : PT} {Γ : List PT} (e : E Γ t) (f : Var (t :: Γ) t → E (t :: Γ) u) (ρ : Env Γ) (v0 : t.denote),
      e.eval ρ = v0 → (eLet e f).eval ρ = (f .zero).eval (.cons v0 ρ) :=
        fun e f ρ v0 h => by dsimp only [eLet, Expr.eval]; rw [h]
  unfold kyberCheckE eLet2
  rw [hLet (l₁.pair k₁) _ ρ₁ (l₂.eval ρ₂, k₂.eval ρ₂) (by dsimp only [Expr.eval]; rw [hl, hk]),
    hLet (l₂.pair k₂) _ ρ₂ (l₂.eval ρ₂, k₂.eval ρ₂) rfl,
    hLet (.fst (v .zero)) _ _ (l₂.eval ρ₂) rfl, hLet (.fst (v .zero)) _ _ (l₂.eval ρ₂) rfl,
    hLet (.snd (v .zero)) _ _ (k₂.eval ρ₂) rfl, hLet (.snd (v .zero)) _ _ (k₂.eval ρ₂) rfl]
  dsimp only [Expr.eval]
  rw [eAny_eval_congr K _ _ _ _ _ _ rfl fun _ => rfl]; rfl

private theorem boolOr_eval_congr {Γ₁ Γ₂ : List PT} {a₁ b₁ : E Γ₁ .bool} {a₂ b₂ : E Γ₂ .bool}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (ha : a₁.eval ρ₁ = a₂.eval ρ₂) (hb : b₁.eval ρ₁ = b₂.eval ρ₂) :
    (a₁.boolOr b₁).eval ρ₁ = (a₂.boolOr b₂).eval ρ₂ := by dsimp only [Expr.eval]; rw [ha, hb]

private theorem boolAnd_eval_congr {Γ₁ Γ₂ : List PT} {a₁ b₁ : E Γ₁ .bool} {a₂ b₂ : E Γ₂ .bool}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (ha : a₁.eval ρ₁ = a₂.eval ρ₂) (hb : b₁.eval ρ₁ = b₂.eval ρ₂) :
    (a₁.boolAnd b₁).eval ρ₁ = (a₂.boolAnd b₂).eval ρ₂ := by dsimp only [Expr.eval]; rw [ha, hb]

private theorem caseOptV_eval_none {t u : PT} {Γ : List PT} (o : E Γ (.opt t)) (kn : CG Γ u)
    (ks : Var (t :: Γ) t → CG (t :: Γ) u) (ρ : Env Γ) (h : o.eval ρ = none) :
    (caseOptV o kn ks).eval ρ = kn.eval ρ := by dsimp only [caseOptV, Comp.caseOptC, Comp.eval]; rw [h]

private theorem isSomeE_eval_congr {t : PT} {Γ₁ Γ₂ : List PT} (o₁ : E Γ₁ (.opt t)) (o₂ : E Γ₂ (.opt t))
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (ho : o₁.eval ρ₁ = o₂.eval ρ₂) : (isSomeE o₁).eval ρ₁ = (isSomeE o₂).eval ρ₂ := by
  dsimp only [isSomeE, Expr.eval]; rw [ho]

private theorem bindV_resolveSigPkC_pureR (P : Primitives) (S : Setup) (K : ℕ) {Γ₁ Δ : List PT}
    (st : Var Γ₁ authStateTy) [Ext Γ₁ Δ] (ik : E Δ (B 32)) (ρ : Env Δ) {β : PT}
    (k : Var (B 32 :: Δ) (B 32) → CG (B 32 :: Δ) β) (a₀ : β.denote)
    (hk : ∀ spkVal, simG P ((k .zero).eval (.cons spkVal ρ)) = pure a₀) :
    simG P ((bindV (Comp.liftChal (C := gapDhDdhOracle) (resolveSigPkC S K st ik)) k).eval ρ) = pure a₀ := by
  dsimp only [bindV, Comp.eval]; rw [simulateQ_bind]
  obtain ⟨spkVal, hSpkEval⟩ := resolveSigPkC_primElimL P S K st ik ρ; rw [hSpkEval, pure_bind]; exact hk spkVal

private theorem cds_bindV_koskR {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (K : ℕ)
    {α : PT} {β : Type} {f : α.denote → β} {Q : α.denote → Prop} {Γ₁ Γ₂ Γ₃ Δ₂ : List PT}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) β} {st : Var Γ₁ authStateTy}
    {pows : Var Γ₂ (.list (.prod (B 32) (B 32)))} {bu : Var Γ₃ preKeyBundleTy}
    [Ext Γ₁ Δ₂] [Ext Γ₂ Δ₂] [Ext Γ₃ Δ₂] {k₂ : Var (.bool :: Δ₂) .bool → CG (.bool :: Δ₂) α} {ρ₂ : Env Δ₂}
    (hSt : AuthBaseStInv P ((v st).eval ρ₂)) (hPows : ∀ wp ∈ (v pows).eval ρ₂, ∃ sk, wp.2 = P.pow8 (P.x25519Base sk))
    (hk : ∀ ok : Bool, (ok = true → ((v bu).eval ρ₂).1.length = 32 ∧ ((v bu).eval ρ₂).2.2.1.length = 32 ∧
        ∀ o, ((v bu).eval ρ₂).2.2.2.2.1 = some o → o.2.length = 32) →
      CoinDropSupp f Q m₁ (simG P ((k₂ .zero).eval (.cons ok ρ₂)))) :
    CoinDropSupp f Q m₁ (simG P ((bindV (Comp.liftChal (C := gapDhDdhOracle)
        (koskBundleOkPowsC S K st pows bu)) k₂).eval ρ₂)) := by
  obtain ⟨ok, hEval, hLen⟩ := koskBundleOkPowsC_primElimL hP S K st pows bu ρ₂ hSt hPows
  exact cds_bindV_pureR ok hEval (hk ok hLen)

private theorem firstMsgADE_eval_congr {Γ₁ Γ₂ : List PT}
    (a₁ b₁ c₁ : E Γ₁ (B 32)) (d₁ : E Γ₁ _) (ρ₁ : Env Γ₁) (a₂ b₂ c₂ : E Γ₂ (B 32)) (d₂ : E Γ₂ _) (ρ₂ : Env Γ₂)
    (ha : a₁.eval ρ₁ = a₂.eval ρ₂) (hb : b₁.eval ρ₁ = b₂.eval ρ₂) (hc : c₁.eval ρ₁ = c₂.eval ρ₂) (hd : d₁.eval ρ₁ = d₂.eval ρ₂) :
    (firstMsgADE a₁ b₁ c₁ d₁).eval ρ₁ = (firstMsgADE a₂ b₂ c₂ d₂).eval ρ₂ := by
  have hLit : ∀ {Γ : List PT} (a b c : E Γ (B 32)) (d : E Γ _) (ρ : Env Γ),
      (firstMsgADE a b c d).eval ρ = (firstMsgADE (.litBytes 32 (a.eval ρ)) (.litBytes 32 (b.eval ρ)) (.litBytes 32
          (c.eval ρ)) (.litBytes _ (d.eval ρ))).eval .nil :=
    fun _ _ _ _ _ => rfl
  rw [hLit a₁ b₁ c₁ d₁ ρ₁, hLit a₂ b₂ c₂ d₂ ρ₂, ha, hb, hc, hd]

private theorem optFst_eval_val {t u : PT} {Γ : List PT} (o : E Γ (.opt (.prod t u))) (ρ : Env Γ)
    (vo : Option (t.denote × u.denote)) (ho : o.eval ρ = vo) : (optFst o).eval ρ = vo.map Prod.fst := by
  dsimp only [optFst, eCaseOpt, Expr.eval]; rw [ho]; cases vo <;> rfl

private theorem optSnd_eval_val {t u : PT} {Γ : List PT} (o : E Γ (.opt (.prod t u))) (ρ : Env Γ)
    (vo : Option (t.denote × u.denote)) (ho : o.eval ρ = vo) : (optSnd o).eval ρ = vo.map Prod.snd := by
  dsimp only [optSnd, eCaseOpt, Expr.eval]; rw [ho]; cases vo <;> rfl

private theorem hdMk_eval_opk {Γ : List PT} {ikA ekA : E Γ (B 32)} {spkId pqspkId : E Γ .u32}
    {opkId? : E Γ (.opt .u32)} {kemCt : E Γ (B 1568)} {ρ : Env Γ} {vopk : Option UInt32}
    (h4 : opkId?.eval ρ = vopk) :
    (hdMk ikA ekA spkId opkId? pqspkId kemCt).eval ρ =
      (ikA.eval ρ, (ekA.eval ρ, (spkId.eval ρ, (vopk, (pqspkId.eval ρ, kemCt.eval ρ))))) := by
  dsimp only [hdMk, Expr.eval]; rw [h4]

private theorem seMk_eval_opk {Γ : List PT} {sid : E Γ sessionIdTy} {ik spk ekSk ephSk : E Γ (B 32)}
    {opk? : E Γ (.opt (B 32))} {pqspk : E Γ (B 1568)} {b1 b2 b3 b4 b5 : E Γ .bool} {ρ : Env Γ} {vopk : Option Bytes}
    (h4 : opk?.eval ρ = vopk) :
    (seMk sid ik spk opk? pqspk b1 b2 b3 ekSk ephSk b4 b5).eval ρ =
      (sid.eval ρ, (ik.eval ρ, (spk.eval ρ, (vopk, (pqspk.eval ρ, (b1.eval ρ, (b2.eval ρ, (b3.eval ρ, (ekSk.eval ρ,
          (ephSk.eval ρ, (b4.eval ρ, b5.eval ρ))))))))))) := by
  dsimp only [seMk, Expr.eval]; rw [h4]

private theorem iasMk_eval_opk {Γ : List PT} {sid : E Γ sessionIdTy} {ikA pIk pSpk ekA ephA rk1 ck10 mkSeed ck11 : E Γ (B 32)}
    {pOpk? salt : E Γ (.opt (B 32))} {pPqspk kemCt : E Γ (B 1568)} {spqrInit ad ct msgPlain : E Γ (B _)}
    {drKey : E Γ drKeyTy} {mk : E Γ _root_.SignalPqxdh.LegacyCosted.msgKeysT} {ρ : Env Γ} {vpOpk : Option Bytes}
    (h5 : pOpk?.eval ρ = vpOpk) :
    (iasMk sid ikA pIk pSpk pOpk? ekA pPqspk kemCt ephA salt spqrInit ad ct msgPlain drKey rk1 ck10 mkSeed ck11 mk).eval ρ =
      (sid.eval ρ, (ikA.eval ρ, (pIk.eval ρ, (pSpk.eval ρ, (vpOpk, (ekA.eval ρ, (pPqspk.eval ρ, (kemCt.eval ρ,
          (ephA.eval ρ, (salt.eval ρ,
        (spqrInit.eval ρ, (ad.eval ρ, (ct.eval ρ, (msgPlain.eval ρ, (drKey.eval ρ, (rk1.eval ρ, (ck10.eval ρ,
            (mkSeed.eval ρ, (ck11.eval ρ, mk.eval ρ))))))))))))))))))) := by
  dsimp only [iasMk, Expr.eval]; rw [h5]

private theorem eval_pair_eq {Γ : List PT} {a b : PT} (e₁ : E Γ a) (e₂ : E Γ b) (ρ : Env Γ)
    {v₁ : a.denote} {v₂ : b.denote} (h₁ : e₁.eval ρ = v₁) (h₂ : e₂.eval ρ = v₂) : (Expr.pair e₁ e₂).eval ρ = (v₁, v₂) :=
  Prod.ext h₁ h₂

private theorem stUpd_sess_usedS_eval {Γ : List PT} (stE : E Γ authStateTy)
    (sessE : E Γ (.list authSessionEntryTy)) (usedSE : E Γ (.list sessionIdTy)) (ρ : Env Γ)
    (s0 : authStateTy.denote) (ss0 : List authSessionEntryTy.denote) (us0 : List sessionIdTy.denote)
    (hs : stE.eval ρ = s0) (hss : sessE.eval ρ = ss0) (hus : usedSE.eval ρ = us0) :
    (stUpd stE (sess := sessE) (usedS := usedSE)).eval ρ =
      (s0.1, (s0.2.1, (s0.2.2.1, (s0.2.2.2.1, (s0.2.2.2.2.1, (ss0, (us0, s0.2.2.2.2.2.2.2))))))) := by
  rcases s0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; dsimp only [Expr.eval]; rw [hs, hss, hus]

private theorem fsUpd_base_eval {Γ : List PT} (simE : E Γ fgSimTy) (baseE : E Γ authStateTy) (ρ : Env Γ)
    (s0 : fgSimTy.denote) (b0 : authStateTy.denote) (hs : simE.eval ρ = s0) (hb : baseE.eval ρ = b0) :
    (fsUpd simE (base := baseE)).eval ρ = (b0,
        s0.2) := by rcases s0 with ⟨_, _, _, _, _, _, _⟩; dsimp only [Expr.eval]; rw [hs, hb]

private theorem fsUpd_base_fg_root_eval {Γ : List PT} (simE : E Γ fgSimTy) (baseE : E Γ authStateTy)
    (fgE : E Γ (.list fgPatchEntryTy)) (rootE : E Γ (.list rootEntryTy)) (ρ : Env Γ)
    (s0 : fgSimTy.denote) (b0 : authStateTy.denote) (fg0 : List fgPatchEntryTy.denote) (r0 : List rootEntryTy.denote)
    (hs : simE.eval ρ = s0) (hb : baseE.eval ρ = b0) (hf : fgE.eval ρ = fg0) (hr : rootE.eval ρ = r0) :
    (fsUpd simE (base := baseE) (fgL := fgE) (rootL := rootE)).eval ρ = (b0, (fg0, (r0, s0.2.2.2))) := by
  rcases s0 with ⟨_, _, _, _, _, _, _⟩; dsimp only [Expr.eval]; rw [hs, hb, hf, hr]

private theorem fsUpd_fg_root_eval {Γ : List PT} (simE : E Γ fgSimTy)
    (fgE : E Γ (.list fgPatchEntryTy)) (rootE : E Γ (.list rootEntryTy)) (ρ : Env Γ)
    (s0 : fgSimTy.denote) (fg0 : List fgPatchEntryTy.denote) (r0 : List rootEntryTy.denote)
    (hs : simE.eval ρ = s0) (hf : fgE.eval ρ = fg0) (hr : rootE.eval ρ = r0) :
    (fsUpd simE (fgL := fgE) (rootL := rootE)).eval ρ = (s0.1, (fg0, (r0, s0.2.2.2))) := by
  rcases s0 with ⟨_, _, _, _, _, _, _⟩; dsimp only [Expr.eval]; rw [hs, hf, hr]

private theorem sampleBytes32C_gdh_elim (P : Primitives) {Γ : List PT} (ρ : Env Γ) :
    simG P ((Comp.sampleBytes32C (C := gapDhDdhOracle)).eval ρ) =
      simulateQ (coinImplX gapDhOracleSpec) (pqPrimIface.smp.samp PSamp.bytes32 ()) := by
  simp only [Comp.sampleBytes32C, Comp.eval, Expr.eval]
  change simG P (simulateQ (pqChalIface gapDhDdhOracle).fwdU (pqPrimIface.smp.samp PSamp.bytes32 ())) = _
  generalize pqPrimIface.smp.samp PSamp.bytes32 () = u
  induction u using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind n k ih =>
    simp only [simulateQ_bind, pqChalIface, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, coinImplX]
    exact congrArg _ (funext ih)

private theorem cds_dropCoin4R {P : Primitives} {α : PT} {β : Type} {f : α.denote → β} {Q : α.denote → Prop}
    {Γ₂ : List PT} {b₀ : β} {a₀ : α.denote} (hb : b₀ = f a₀) (hQ : Q a₀)
    {k : Var (B 32 :: Γ₂) (B 32) → Var (B 32 :: B 32 :: Γ₂) (B 32) →
         Var (B 32 :: B 32 :: B 32 :: Γ₂) (B 32) → Var (B 32 :: B 32 :: B 32 :: B 32 :: Γ₂) (B 32) →
         CG (B 32 :: B 32 :: B 32 :: B 32 :: Γ₂) α} {ρ₂ : Env Γ₂}
    (hk : ∀ c1 c2 c3 c4 : Bytes, simG P ((k .zero .zero .zero .zero).eval (.cons c4 (.cons c3 (.cons c2
        (.cons c1 ρ₂))))) = pure a₀) :
    CoinDropSupp f Q (pure b₀)
      (simG P ((bindV .sampleBytes32C fun a₁ => bindV .sampleBytes32C fun a₂ =>
        bindV .sampleBytes32C fun a₃ => bindV .sampleBytes32C fun a₄ => k a₁ a₂ a₃ a₄).eval ρ₂)) := by
  have hDrop : ∀ {Δ : List PT} (k' : Var (B 32 :: Δ) (B 32) → CG (B 32 :: Δ) α) {ρ : Env Δ}
      {m : OracleComp (PrimBaseSpec + gapDhOracleSpec) α.denote},
      (∀ c : Bytes, simG P ((k' .zero).eval (.cons c ρ)) = m) →
      simG P ((bindV .sampleBytes32C k').eval ρ) = simulateQ (coinImplX gapDhOracleSpec) (pqPrimIface.smp.samp PSamp.bytes32 ()) >>= fun _ => m := by
    intro Δ k' ρ m hk'
    change simG P ((Comp.sampleBytes32C (C := gapDhDdhOracle)).eval ρ >>= fun c => (k' .zero).eval (.cons c ρ)) = _
    rw [simulateQ_bind, sampleBytes32C_gdh_elim]; exact congrArg (_ >>= ·) (funext hk')
  rw [hDrop _ fun c1 => hDrop _ fun c2 => hDrop _ fun c3 => hDrop _ fun c4 => hk c1 c2 c3 c4, hb]
  refine ⟨by simp only [map_bind, map_pure]; exact .dropUnif _ _ _ (.dropUnif _ _ _ (.dropUnif _ _ _ (.dropUnif _ _ _ (.refl _)))),
    fun r hr => by simp only [mem_support_bind_iff, mem_support_pure_iff] at hr; rcases hr with ⟨_, _, _, _, _, _, _, _, rfl⟩; exact hQ⟩

private theorem sigVerify_len_64 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk msg sig : Bytes} (hv : P.sigVerify pk msg sig = true) : sig.length = 64 := by
  rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv; unfold xeddsaVerifyRef at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv; split_ifs at hv with hif; exact hif.1.2

private theorem liftGdhToSign_coinDrop {α : Type} {m₁ m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) α}
    (hr : AuthCoinDropRel m₁ m₂) : AuthCoinDropRel (liftGdhToSign m₁) (liftGdhToSign m₂) := by
  induction hr with
  | refl m => exact .refl _
  | dropUnif u m₁ m₂ _ ih =>
    rw [liftGdhToSign_bind]
    have hCoin : liftGdhToSign (simulateQ (coinImplX gapDhOracleSpec) u) = simulateQ (coinImplX sigAndDdhSpec) u := by
      induction u using OracleComp.inductionOn with
      | pure a => simp [liftGdhToSign]
      | query_bind n mx ihu =>
        simp only [simulateQ_bind, simulateQ_query, coinImplX, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, liftGdhToSign_bind]
        exact congrArg (_ >>= ·) (funext ihu)
    rw [hCoin]; exact .dropUnif u _ _ ih
  | bind c k₁ k₂ _ ih =>
    rw [liftGdhToSign_bind, liftGdhToSign_bind]; exact .bind _ _ _ fun x hx => ih x (mem_support_liftGdhToSign hx)
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private theorem mem_support_map_iff' {ι : Type} {Sp : OracleSpec ι} {α β : Type} (f : α →
  β) (m : OracleComp Sp α) (y : β) :
    y ∈ support (f <$> m) ↔ ∃ x ∈ support m, f x = y := by
  rw [map_eq_bind_pure_comp, mem_support_bind_iff]; simp [eq_comm]

private theorem sendBundleOkB5E_lens {Γ : List PT} (opk : Bool) (buE : E Γ preKeyBundleTy) (ρ : Env Γ)
    (hSG : (if opk then !Option.isSome (buE.eval ρ).2.2.2.2.1 else Option.isSome (buE.eval ρ).2.2.2.2.1) = false)
    (hB5 : (sendBundleOkB5E opk buE).eval ρ = true) :
    (buE.eval ρ).1.length = 32 ∧ (buE.eval ρ).2.2.1.length = 32 ∧ (buE.eval ρ).2.2.2.1.length = 64 ∧
    (buE.eval ρ).2.2.2.2.2.2.1.length = 1568 ∧ (buE.eval ρ).2.2.2.2.2.2.2.length = 64 ∧
    (∀ o, (buE.eval ρ).2.2.2.2.1 = some o → o.2.length = 32) := by
  dsimp only [sendBundleOkB5E, buIkB, buSpkB, buSpkSig, buPqspkB, buPqspkSig, buOpkB,
    eCaseOpt, natEq, Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.zero] at hB5
  simp only [Bool.and_eq_true] at hB5
  obtain ⟨⟨⟨⟨⟨hik, hspk⟩, hopk⟩, hpq⟩, hssig⟩, hpqsig⟩ := hB5
  refine ⟨of_decide_eq_true hik, of_decide_eq_true hspk, of_decide_eq_true hssig,
    of_decide_eq_true hpq, of_decide_eq_true hpqsig, fun o ho => ?_⟩
  cases opk with | false => simp [ho] at hSG | true => simp only [↓reduceIte, ho, Expr.eval] at hopk; exact of_decide_eq_true hopk

private theorem eval_bytesTakeK {Γ : List PT} {w : ℕ+} (k : ℕ+) (e : E Γ (B w)) (ρ : Env Γ) :
    (Expr.bytesTakeK k e).eval ρ = (e.eval ρ).take k.val := rfl

private theorem clampBundleB5E_eval_of_lens {Γ : List PT} (buE : E Γ preKeyBundleTy) (ρ : Env Γ) (bu : preKeyBundleTy.denote)
    (hbu : buE.eval ρ = bu)
    (hLens : bu.1.length = 32 ∧ bu.2.2.1.length = 32 ∧ bu.2.2.2.1.length = 64 ∧
      bu.2.2.2.2.2.2.1.length = 1568 ∧ bu.2.2.2.2.2.2.2.length = 64 ∧ (∀ o, bu.2.2.2.2.1 = some o → o.2.length = 32)) :
    (clampBundleB5E buE).eval ρ = bu := by
  obtain ⟨hik', hspk', hssig', hpq', hpqsig', hopk'⟩ := hLens
  dsimp only [clampBundleB5E, buMk, buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, eCaseOpt]
  simp only [Expr.eval, eval_bytesTakeK, PNat.val_ofNat, v, Var.vz, hbu]
  rcases bu with ⟨ik, spkId, spk, spkSig, opk?, pqspkId, pqspk, pqspkSig⟩
  dsimp only at hik' hspk' hssig' hpq' hpqsig' hopk' ⊢
  rw [List.take_of_length_le hik'.le, List.take_of_length_le hspk'.le, List.take_of_length_le hssig'.le,
    List.take_of_length_le hpq'.le, List.take_of_length_le hpqsig'.le]
  cases opk? with
  | none => rfl
  | some o =>
    have ho32 := hopk' o rfl; rcases o with ⟨oid, opkPk⟩
    change (ik, spkId, spk, spkSig, some (oid, List.take 32 opkPk), pqspkId, pqspk, pqspkSig) =
      (ik, spkId, spk, spkSig, some (oid, opkPk), pqspkId, pqspk, pqspkSig)
    rw [List.take_of_length_le ho32.le]

/-! ## 2. Congruence & hoisted-helper primitive-elimination lemmas -/

private theorem query_eval_congr_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ₁ Γ₂ : List PT}
    (g : I.Tag) (e₁ : E Γ₁ (I.dom g)) (e₂ : E Γ₂ (I.dom g)) (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (h : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (Comp.query g e₁).eval ρ₁ = (Comp.query g e₂).eval ρ₂ := by dsimp only [Comp.eval]; rw [h]

private theorem queryPrim_eval_congr {Γ₁ Γ₂ : List PT} (g : PTag) (e₁ : E Γ₁ g.dom) (e₂ : E Γ₂ g.dom)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (h : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (Comp.queryPrim g e₁).eval ρ₁ = (Comp.queryPrim g e₂).eval ρ₂ :=
  query_eval_congr_gen (I := pqPrimIface) g e₁ e₂ ρ₁ ρ₂ h

private theorem queryPrimC_eval_congr {Γ₁ Γ₂ : List PT} (g : PTag) (e₁ : E Γ₁ g.dom) (e₂ : E Γ₂ g.dom)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (h : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (Comp.queryPrimC (C := gapDhDdhOracle) g e₁).eval ρ₁ = (Comp.queryPrimC (C := gapDhDdhOracle) g e₂).eval ρ₂ :=
  query_eval_congr_gen (I := pqGapDhIface) (.inl g) e₁ e₂ ρ₁ ρ₂ h

private theorem twoSideC_eval_congr {Γ₁ Γ₂ : List PT} (e₁ : E Γ₁ _) (e₂ : E Γ₂ _) (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (h : e₁.eval ρ₁ = e₂.eval ρ₂) : (twoSideC e₁).eval ρ₁ = (twoSideC e₂).eval ρ₂ := by
  unfold twoSideC; dsimp only [letV, Comp.letC, Comp.eval, pure_bind]; rw [h]; rfl

private theorem twoSideOptC_eval_congr {Γ₁ Γ₂ : List PT} (e₁ : E Γ₁ _) (e₂ : E Γ₂ _) (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (h : e₁.eval ρ₁ = e₂.eval ρ₂) : (twoSideOptC e₁).eval ρ₁ = (twoSideOptC e₂).eval ρ₂ := by
  unfold twoSideOptC; dsimp only [caseOptV, Comp.caseOptC, Comp.eval]; rw [h]
  cases e₂.eval ρ₂ with | none => rfl | some x => dsimp only [bindV, Comp.eval]; rw [twoSideC_eval_congr _ _ _ _ rfl]; rfl

private theorem mkSecretPosC_eval_congr {Γ₁ Γ₂ : List PT} (e₁ : E Γ₁ (B 32)) (e₂ : E Γ₂ (B 32))
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (h : e₁.eval ρ₁ = e₂.eval ρ₂) : (mkSecretPosC e₁).eval ρ₁ = (mkSecretPosC e₂).eval ρ₂ := by
  unfold mkSecretPosC; dsimp only [letV, Comp.letC, Comp.eval]; rw [pure_bind, pure_bind, h]; rfl

private theorem mkSecretPosC_elim_posIs32 (P : Primitives) {Γ : List PT} (e : E Γ (B 32)) (ρ : Env Γ)
    (h32 : (e.eval ρ).length = 32) {p : fgPosTy.denote} (hp : p ∈ support (simG P ((mkSecretPosC e).eval ρ))) :
    posIs32 p = true := by
  unfold mkSecretPosC at hp; dsimp only [letV, bindV, Comp.letC, Comp.eval] at hp
  rw [pure_bind, simulateQ_bind, queryPrimC_gdh_elim, pure_bind, simulateQ_pure, mem_support_pure_iff] at hp
  subst hp; exact decide_eq_true h32

private theorem lookupSpkSkC_eval_congr (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₁' Γ₂' Δ₁ Δ₂ : List PT}
    (st₁ : Var Γ₁ authStateTy) (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32)))) [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] (pk₁ : E Δ₁
        (B 32)) (ρ₁ : Env Δ₁)
    (st₂ : Var Γ₁' authStateTy) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32)))) [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] (pk₂ : E Δ₂
        (B 32)) (ρ₂ : Env Δ₂)
    (hst : (v st₁).eval ρ₁ = (v st₂).eval ρ₂) (hpows : (v pows₁).eval ρ₁ =
        (v pows₂).eval ρ₂) (hpk : pk₁.eval ρ₁ = pk₂.eval ρ₂) :
    (lookupSpkSkC S K st₁ pows₁ pk₁).eval ρ₁ = (lookupSpkSkC S K st₂ pows₂ pk₂).eval ρ₂ := by
  unfold lookupSpkSkC; dsimp only [bindV, Comp.eval]
  rw [queryPrim_eval_congr PTag.pow8 pk₁ pk₂ ρ₁ ρ₂ hpk]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  dsimp only [findMV, Comp.findBoundedM, Comp.eval, stSpks, Expr.eval, Env.get, v, Var.vz, Var.vs]
  have h1 : (Env.cons w ρ₁).get (Ext.wk st₁) = (Env.cons w ρ₂).get (Ext.wk st₂) := hst
  rw [h1]; refine congrArg (_ >>= ·) (funext fun f => congrArg pure ?_)
  exact eCaseOpt_eval_congr _ _ _ _ _ _ _ _ rfl
    (eCaseOpt_eval_congr _ _ _ _ _ _ _ _
        (eFind_eval_congr K _ _ _ _ _ _ hpows fun _ => rfl) rfl fun _ => rfl) fun _ => rfl

private theorem patchWithShadowC_eval_congr (K_ro : ℕ) {Γ₁ Γ₂ Δ₁ Δ₂ : List PT}
    (pk₁ : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ₁] (fgL₁ fgSess₁ fgCtr₁ : E Δ₁ _) (ρ₁ : Env Δ₁)
    (pk₂ : Var Γ₂ patchKeyTy) [Ext Γ₂ Δ₂] (fgL₂ fgSess₂ fgCtr₂ : E Δ₂ _) (ρ₂ : Env Δ₂)
    (hpk : (v pk₁).eval ρ₁ = (v pk₂).eval ρ₂) (hL : fgL₁.eval ρ₁ = fgL₂.eval ρ₂)
    (hS : fgSess₁.eval ρ₁ = fgSess₂.eval ρ₂) (hC : fgCtr₁.eval ρ₁ = fgCtr₂.eval ρ₂) :
    (patchWithShadowC K_ro pk₁ fgL₁ fgSess₁ fgCtr₁).eval ρ₁ = (patchWithShadowC K_ro pk₂ fgL₂ fgSess₂ fgCtr₂).eval ρ₂ := by
  unfold patchWithShadowC; dsimp only [letV, Comp.letC, Comp.eval, Expr.eval]; rw [pure_bind, pure_bind, hL, hS, hC]
  let stTy : PT := .prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat)
  set st0 : stTy.denote := (fgL₂.eval ρ₂, (fgSess₂.eval ρ₂, fgCtr₂.eval ρ₂))
  dsimp only [bindV, findMV, Comp.findBoundedM, Comp.eval, Expr.eval, Env.get, v, Var.vz, Var.vs]
  have hMatch : ∀ (e : fgPatchEntryTy.denote),
      (entryMatchesC pk₁ (.vz : Var (fgPatchEntryTy :: stTy :: Δ₁) fgPatchEntryTy)).eval (.cons
          (t := fgPatchEntryTy) e (.cons (t := stTy) st0 ρ₁)) =
      (entryMatchesC pk₂ (.vz : Var (fgPatchEntryTy :: stTy :: Δ₂) fgPatchEntryTy)).eval (.cons
          (t := fgPatchEntryTy) e (.cons (t := stTy) st0 ρ₂)) := by
    intro e; unfold entryMatchesC
    dsimp only [bindV, Comp.iteC, Comp.eval, Expr.eval, Env.get, v, Var.vz, Var.vs, pkP1, pkP2, pkP3, pkP4, pkSs,
        feP1, feP2, feP3, feP4, feSs]
    change (if ((v pk₁).eval ρ₁).2.2.2.2 != e.2.2.2.2.1 then _ else _) = (if
        ((v pk₂).eval ρ₂).2.2.2.2 != e.2.2.2.2.1 then _ else _)
    rw [hpk]; split_ifs
    · rfl
    · have hddh : ∀ {A B : List PT} (x₁ y₁ : E A _) (r₁ : Env A) (x₂ y₂ : E B _) (r₂ : Env B),
          x₁.eval r₁ = x₂.eval r₂ → y₁.eval r₁ = y₂.eval r₂ → (ddhEqC x₁ y₁).eval r₁ = (ddhEqC x₂ y₂).eval r₂ :=
        fun x₁ y₁ r₁ x₂ y₂ r₂ hx hy => by unfold ddhEqC; dsimp only [letV, Comp.letC, Comp.eval, Expr.eval]; rw [pure_bind, pure_bind, hx, hy]; rfl
      have hddhOpt : ∀ {A B : List PT} (x₁ y₁ : E A _) (r₁ : Env A) (x₂ y₂ : E B _) (r₂ : Env B),
          x₁.eval r₁ = x₂.eval r₂ → y₁.eval r₁ = y₂.eval r₂ → (ddhEqOptC x₁ y₁).eval r₁ = (ddhEqOptC x₂ y₂).eval r₂ :=
        fun x₁ y₁ r₁ x₂ y₂ r₂ hx hy => by unfold ddhEqOptC; dsimp only [letV, Comp.letC, Comp.eval, Expr.eval]; rw [pure_bind, pure_bind, hx, hy]; rfl
      exact congrArg₂ (· >>= ·) (hddh _ _ _ _ _ _ (congrArg Prod.fst hpk) rfl) (funext fun _ =>
        congrArg₂ (· >>= ·) (hddh _ _ _ _ _ _ (congrArg (fun p => p.2.1) hpk) rfl) (funext fun _ =>
          congrArg₂ (· >>= ·) (hddh _ _ _ _ _ _ (congrArg (fun p => p.2.2.1) hpk) rfl) (funext fun _ =>
            congrArg₂ (· >>= ·) (hddhOpt _ _ _ _ _ _ (congrArg (fun p => p.2.2.2.1) hpk) rfl) (funext fun _ => rfl))))
  rw [funext hMatch]; refine congrArg (_ >>= ·) (funext fun f => ?_)
  dsimp only [caseOptV, Comp.caseOptC, Comp.eval]; cases f with
  | some _ => rfl
  | none =>
    refine congrArg (_ >>= ·) (funext fun dk => ?_); rw [pure_bind, pure_bind]
    refine congrArg (fun (x : fgPatchEntryTy.denote) =>
      (pure (dk, (x :: st0.1, ((st0.2.2, x) :: st0.2.1, st0.2.2 + 1))) : OracleComp
          (PrimBaseSpec + gapDhDdhOracle.spec) _)) ?_
    change (((v pk₁).eval ρ₁).1, (((v pk₁).eval ρ₁).2.1, (((v pk₁).eval ρ₁).2.2.1, (((v pk₁).eval ρ₁).2.2.2.1,
        (((v pk₁).eval ρ₁).2.2.2.2, dk))))) = _
    rw [hpk]; rfl

private theorem findHonestHC_primElim0_local (P : Primitives) (S : Setup) (K : ℕ) {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    (st₁ : Var Γ₁ authStateTy) [Ext Γ₁ Δ₁] (ik₁ : E Δ₁ (B 32)) (ρ₁ : Env Δ₁)
    (st₂ : Var Γ₂ authStateTy) [Ext Γ₂ Δ₂] (ik₂ : E Δ₂ (B 32)) (ρ₂ : Env Δ₂)
    (hst : (v st₁).eval ρ₁ = (v st₂).eval ρ₂) (hik : ik₁.eval ρ₁ = ik₂.eval ρ₂) :
    sim0 P ((findHonestHC S K st₁ ik₁).eval ρ₁) =
      pure (((v st₂).eval ρ₂).2.2.1.take (min K S.N_dh) |>.find? fun e => P.pow8 (ik₂.eval ρ₂) == P.pow8 e.2.2.1) := by
  rw [findHonest_elim S K P st₁ ik₁ ρ₁, findHonestC_primElim0 P S K st₁ ik₁ ρ₁, hst, hik]

private theorem findHonestHC_gdh_elim (P : Primitives) (S : Setup) (K : ℕ) {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    (st₁ : Var Γ₁ authStateTy) [Ext Γ₁ Δ₁] (ik₁ : E Δ₁ (B 32)) (ρ₁ : Env Δ₁)
    (st₂ : Var Γ₂ authStateTy) [Ext Γ₂ Δ₂] (ik₂ : E Δ₂ (B 32)) (ρ₂ : Env Δ₂)
    (hst : (v st₁).eval ρ₁ = (v st₂).eval ρ₂) (hik : ik₁.eval ρ₁ = ik₂.eval ρ₂) :
    simG P ((Comp.liftChal (C := gapDhDdhOracle) (findHonestHC S K st₁ ik₁)).eval ρ₁) =
      pure (((v st₂).eval ρ₂).2.2.1.take (min K S.N_dh) |>.find? fun e => P.pow8 (ik₂.eval ρ₂) == P.pow8 e.2.2.1) := by
  rw [Comp.eval_liftChal, embedPrim_elim, findHonestHC_primElim0_local P S K st₁ ik₁ ρ₁ st₂ ik₂ ρ₂ hst hik]
  simp [_root_.SignalPqxdh.Security.embedPrim]

private theorem findHonestC_gdh_elim (P : Primitives) (S : Setup) (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (ik : E Δ (B 32)) (ρ : Env Δ) :
    simG P ((Comp.liftChal (C := gapDhDdhOracle) (findHonestC S K st ik)).eval ρ) =
      pure (((v st).eval ρ).2.2.1.take (min K S.N_dh) |>.find? fun e => P.pow8 (ik.eval ρ) == P.pow8 e.2.2.1) := by
  rw [Comp.eval_liftChal, embedPrim_elim, findHonestC_primElim0 P S K st ik ρ]
  simp [_root_.SignalPqxdh.Security.embedPrim]

private theorem isAdvPowsC_eval_congr (K : ℕ) {Γ₂ Γ₂' E₁ E₂ : List PT}
    (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32)))) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32))))
    [Ext Γ₂ E₁] [Ext Γ₂' E₂] (r₁ : Env E₁) (r₂ : Env E₂) (e₁ : E E₁ (B 32)) (e₂ : E E₂ (B 32))
    (hp : (v pows₁).eval r₁ = (v pows₂).eval r₂) (he : e₁.eval r₁ = e₂.eval r₂) :
    (isAdvPowsC K pows₁ e₁).eval r₁ = (isAdvPowsC K pows₂ e₂).eval r₂ := by
  unfold isAdvPowsC; dsimp only [bindV, Comp.eval]
  rw [queryPrim_eval_congr PTag.pow8 e₁ e₂ r₁ r₂ he]
  exact congrArg (_ >>= ·) (funext fun w => by
    change pure ((List.take K ((v pows₁).eval r₁)).any fun x => x.2 == w) = pure ((List.take K
        ((v pows₂).eval r₂)).any fun x => x.2 == w); rw [hp])

private theorem koskBundleOkPowsHC_gdh_elim (P : Primitives) (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List PT}
    (st₁ : Var Γ₁ authStateTy) (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32)))) (bu₁ : Var Γ₃ preKeyBundleTy)
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] (ρ₁ : Env Δ₁)
    (st₂ : Var Γ₁' authStateTy) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32)))) (bu₂ : Var Γ₃' preKeyBundleTy)
    [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂] (ρ₂ : Env Δ₂)
    (hst : (v st₁).eval ρ₁ = (v st₂).eval ρ₂) (hpows : (v pows₁).eval ρ₁ = (v pows₂).eval ρ₂) (hbu : (v bu₁).eval ρ₁ =
        (v bu₂).eval ρ₂) :
    simG P ((Comp.liftChal (C := gapDhDdhOracle) (koskBundleOkPowsHC S K st₁ pows₁ bu₁)).eval ρ₁) =
      simG P ((Comp.liftChal (C := gapDhDdhOracle) (koskBundleOkPowsC S K st₂ pows₂ bu₂)).eval ρ₂) := by
  rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim]; congr 1
  rw [koskBundleOkPows_elim S K P st₁ pows₁ bu₁ ρ₁]; unfold koskBundleOkPowsC; dsimp only [bindV, Comp.eval]
  have hPow2Eq : ∀ {α : Type} {f₁ f₂ : α → OracleComp PrimBaseSpec Bool} {l₁ l₂ : List α}, l₁ = l₂ → (∀ b,
      f₁ b = f₂ b) →
      _root_.ReductionDsl.anyML f₁ l₁ = _root_.ReductionDsl.anyML f₂ l₂ := fun hl hf => by rw [hl, funext hf]
  have hFH : sim0 P ((findHonestC S K st₁ (buIkB (v bu₁))).eval ρ₁) = sim0 P ((findHonestC S K st₂ (buIkB
      (v bu₂))).eval ρ₂) := by
    rw [findHonestC_primElim0 P S K st₁ _ ρ₁, findHonestC_primElim0 P S K st₂ _ ρ₂, hst]
    dsimp only [buIkB, Expr.eval]
    rw [hbu]
  rw [simulateQ_bind, simulateQ_bind, hFH]; refine congrArg (_ >>= ·) (funext fun f => ?_)
  rw [simulateQ_bind, simulateQ_bind, isAdvPowsC_eval_congr K pows₁ pows₂ (.cons f ρ₁) (.cons f ρ₂) (buIkB
      (v bu₁)) (buIkB (v bu₂))
    (by dsimp only [v, Expr.eval, Env.get, Ext.step_wk]; exact hpows) (by dsimp only [buIkB, v, Expr.eval, Env.get, Ext.step_wk]; exact congrArg Prod.fst hbu)]
  refine congrArg (_ >>= ·) (funext fun idA => ?_)
  have hGameSpk : (isGameSpkC S K st₁ (buSpkB (v bu₁))).eval (.cons idA (.cons f ρ₁)) = (isGameSpkC S K st₂ (buSpkB
      (v bu₂))).eval (.cons idA (.cons f ρ₂)) := by
    unfold isGameSpkC; rw [letV_eval_eq, letV_eval_eq, show (buSpkB (v bu₁)).eval (.cons idA (.cons f ρ₁)) = (buSpkB
        (v bu₂)).eval (.cons idA (.cons f ρ₂)) from congrArg (fun p => p.2.2.1) hbu]
    dsimp only [anyMV, Comp.anyBoundedM, Comp.eval]
    exact hPow2Eq (congrArg (fun x => List.take (min K S.N_dh) x.2.2.2.1) hst) fun _ =>
      congrArg₂ (· >>= ·) (queryPrim_eval_congr PTag.pow8 _ _ _ _ rfl) (funext fun _ =>
        congrArg₂ (· >>= ·) (queryPrim_eval_congr PTag.pow8 _ _ _ _ rfl) (funext fun _ => rfl))
  rw [simulateQ_bind, simulateQ_bind, hGameSpk]; refine congrArg (_ >>= ·) (funext fun gS => ?_)
  rw [simulateQ_bind, simulateQ_bind, isAdvPowsC_eval_congr K pows₁ pows₂ (.cons gS (.cons idA
      (.cons f ρ₁))) (.cons gS (.cons idA (.cons f ρ₂))) (buSpkB (v bu₁)) (buSpkB (v bu₂))
    (by dsimp only [v, Expr.eval, Env.get, Ext.step_wk]; exact hpows) (by dsimp only [buSpkB, v, Expr.eval, Env.get, Ext.step_wk]; exact congrArg (fun p => p.2.2.1) hbu)]
  refine congrArg (_ >>= ·) (funext fun aS => ?_); dsimp only [caseOptV, Comp.caseOptC, Comp.eval]
  rw [show (buOpkB (v bu₁)).eval (.cons aS (.cons gS (.cons idA (.cons f ρ₁)))) = (buOpkB (v bu₂)).eval (.cons aS
      (.cons gS (.cons idA (.cons f ρ₂)))) from congrArg (fun p => p.2.2.2.2.1) hbu]
  cases (buOpkB (v bu₂)).eval (.cons aS (.cons gS (.cons idA (.cons f ρ₂)))) with
  | none => rfl
  | some o =>
    dsimp only [bindV, Comp.eval]; let fTy : PT := .opt (.prod .nat principalEntryTy)
    have hgO : (isGameOpkC S K st₁ (.snd (v (Var.vz : Var (.prod .u32 (B 32) :: .bool :: .bool :: .bool :: fTy :: Δ₁)
        (.prod .u32 (B 32)))))).eval (.cons o (.cons aS (.cons gS (.cons idA (.cons (t := fTy) f ρ₁))))) =
        (isGameOpkC S K st₂ (.snd (v (Var.vz : Var (.prod .u32 (B 32) :: .bool :: .bool :: .bool :: fTy :: Δ₂)
            (.prod .u32 (B 32)))))).eval (.cons o (.cons aS (.cons gS (.cons idA (.cons (t := fTy) f ρ₂))))) := by
      unfold isGameOpkC; rw [letV_eval_eq, letV_eval_eq]; dsimp only [anyMV, Comp.anyBoundedM, Comp.eval]
      exact hPow2Eq (congrArg (fun x => List.take (min K S.N_dh) x.2.2.2.2.1) hst) fun _ =>
        congrArg₂ (· >>= ·) (queryPrim_eval_congr PTag.pow8 _ _ _ _ rfl) (funext fun _ =>
          congrArg₂ (· >>= ·) (queryPrim_eval_congr PTag.pow8 _ _ _ _ rfl) (funext fun _ => rfl))
    rw [simulateQ_bind, simulateQ_bind, hgO]; refine congrArg (_ >>= ·) (funext fun gO => ?_)
    rw [simulateQ_bind, simulateQ_bind, isAdvPowsC_eval_congr K pows₁ pows₂
      (.cons gO (.cons o (.cons aS (.cons gS (.cons idA (.cons (t := fTy) f ρ₁))))))
      (.cons gO (.cons o (.cons aS (.cons gS (.cons idA (.cons (t := fTy) f ρ₂))))))
      (.snd (v (Var.vz : Var (.prod .u32 (B 32) :: .bool :: .bool :: .bool :: fTy :: Δ₁) (.prod .u32 (B 32)))))
      (.snd (v (Var.vz : Var (.prod .u32 (B 32) :: .bool :: .bool :: .bool :: fTy :: Δ₂) (.prod .u32 (B 32)))))
      (by dsimp only [v, Expr.eval, Env.get, Ext.step_wk]; exact hpows) rfl]
    exact congrArg (_ >>= ·) (funext fun _ => rfl)

private theorem resolveSigPkHC_gdh_elim (P : Primitives) (S : Setup) (K : ℕ) {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    (st₁ : Var Γ₁ authStateTy) [Ext Γ₁ Δ₁] (ik₁ : E Δ₁ (B 32)) (ρ₁ : Env Δ₁)
    (st₂ : Var Γ₂ authStateTy) [Ext Γ₂ Δ₂] (ik₂ : E Δ₂ (B 32)) (ρ₂ : Env Δ₂)
    (hst : (v st₁).eval ρ₁ = (v st₂).eval ρ₂) (hik : ik₁.eval ρ₁ = ik₂.eval ρ₂) :
    simG P ((Comp.liftChal (C := gapDhDdhOracle) (resolveSigPkHC S K st₁ ik₁)).eval ρ₁) =
      simG P ((Comp.liftChal (C := gapDhDdhOracle) (resolveSigPkC S K st₂ ik₂)).eval ρ₂) := by
  rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim]; congr 1
  rw [resolveSigPk_elim S K P st₁ ik₁ ρ₁]
  unfold resolveSigPkC
  rw [letV_eval_eq, letV_eval_eq]
  dsimp only [bindV, Comp.eval]
  rw [simulateQ_bind, simulateQ_bind, findHonestC_primElim0 P S K st₁ _ (.cons (ik₁.eval ρ₁) ρ₁),
    findHonestC_primElim0 P S K st₂ _ (.cons (ik₂.eval ρ₂) ρ₂), pure_bind, pure_bind]
  have hf : ((((v st₁).eval (.cons (ik₁.eval ρ₁) ρ₁)).2.2.1.take (min K S.N_dh)).find? fun e => P.pow8 ((v
      (Var.vz : Var (B 32 :: Δ₁) (B 32))).eval (.cons (ik₁.eval ρ₁) ρ₁)) == P.pow8 e.2.2.1) =
      ((((v st₂).eval (.cons (ik₂.eval ρ₂) ρ₂)).2.2.1.take (min K S.N_dh)).find? fun e => P.pow8 ((v (Var.vz : Var
          (B 32 :: Δ₂) (B 32))).eval (.cons (ik₂.eval ρ₂) ρ₂)) == P.pow8 e.2.2.1) := by
    change ((((v st₁).eval ρ₁).2.2.1.take (min K S.N_dh)).find? fun e => P.pow8 (ik₁.eval ρ₁) == P.pow8 e.2.2.1) =
      ((((v st₂).eval ρ₂).2.2.1.take (min K S.N_dh)).find? fun e => P.pow8 (ik₂.eval ρ₂) == P.pow8 e.2.2.1)
    rw [hst, hik]
  rw [hf, hik]; cases ((((v st₂).eval (.cons (ik₂.eval ρ₂) ρ₂)).2.2.1.take (min K S.N_dh)).find? _) <;> rfl

private theorem koskSenderOkPowsHC_elim (P : Primitives) (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List PT}
    (st₁ : Var Γ₁ authStateTy) (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32)))) [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] (ik₁ : E Δ₁
        (B 32)) (ρ₁ : Env Δ₁)
    (st₂ : Var Γ₁' authStateTy) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32)))) [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] (ik₂ : E Δ₂
        (B 32)) (ρ₂ : Env Δ₂)
    (hst : (v st₁).eval ρ₁ = (v st₂).eval ρ₂) (hpows : (v pows₁).eval ρ₁ =
        (v pows₂).eval ρ₂) (hik : ik₁.eval ρ₁ = ik₂.eval ρ₂) :
    simG P ((Comp.liftChal (C := gapDhDdhOracle) (koskSenderOkPowsHC S K st₁ pows₁ ik₁)).eval ρ₁) =
      simG P ((Comp.liftChal (C := gapDhDdhOracle) (koskSenderOkPowsC S K st₂ pows₂ ik₂)).eval ρ₂) := by
  rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim]; congr 1
  unfold koskSenderOkPowsHC koskSenderOkPowsC; rw [letV_eval_eq, letV_eval_eq]; dsimp only [bindV, Comp.eval]
  rw [simulateQ_bind, simulateQ_bind,
    findHonestHC_primElim0_local P S K st₁ (v (Var.vz : Var (B 32 :: Δ₁) (B 32))) (.cons (ik₁.eval ρ₁) ρ₁)
      st₂ (v (Var.vz : Var (B 32 :: Δ₂) (B 32))) (.cons (ik₂.eval ρ₂) ρ₂)
      (by dsimp only [v, Expr.eval, Env.get, Ext.step_wk]; exact hst) (by dsimp only [Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.zero]; exact hik),
    findHonestC_primElim0 P S K st₂ (v (Var.vz : Var (B 32 :: Δ₂) (B 32))) (.cons (ik₂.eval ρ₂) ρ₂),
    pure_bind, pure_bind, simulateQ_bind, simulateQ_bind]
  let fTy : PT := .opt (.prod .nat principalEntryTy)
  rw [isAdvPowsC_eval_congr K pows₁ pows₂ (.cons (t := fTy) _ (.cons (ik₁.eval ρ₁) ρ₁)) (.cons (t := fTy) _ (.cons
      (ik₂.eval ρ₂) ρ₂))
    (v (Var.zero : Var (B 32 :: Δ₁) (B 32))) (v (Var.zero : Var (B 32 :: Δ₂) (B 32)))
    (by simp only [v, Expr.eval, Env.get, Ext.step_wk]; exact hpows) (by simp only [v, Expr.eval, Env.get, Ext.step_wk]; exact hik)]
  exact congrArg (_ >>= ·) (funext fun _ => rfl)

private theorem checkBundleProvExactGdhCH_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List PT}
    (st₁ : Var Γ₁ authStateTy) (bu₁ : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] (ρ₁ : Env Δ₁)
    (st₂ : Var Γ₁' authStateTy) (bu₂ : Var Γ₂' preKeyBundleTy) [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] (ρ₂ : Env Δ₂)
    (hst : (v st₁).eval ρ₁ = (v st₂).eval ρ₂) (hbu : (v bu₁).eval ρ₁ = (v bu₂).eval ρ₂) :
    simG P ((checkBundleProvExactGdhCH S F st₁ bu₁).eval ρ₁) = simG P ((checkBundleProvExactGdhC S F st₂ bu₂).eval ρ₂) := by
  unfold checkBundleProvExactGdhCH checkBundleProvExactGdhC; dsimp only [bindV, Comp.eval]
  rw [simulateQ_bind, simulateQ_bind,
    findHonestHC_gdh_elim P S F.K_on st₁ (buIkB (v bu₁)) ρ₁ st₂ (buIkB (v bu₂)) ρ₂ hst (by dsimp only [buIkB, Expr.eval]; exact congrArg Prod.fst hbu),
    findHonestC_gdh_elim P S F.K_on st₂ (buIkB (v bu₂)) ρ₂, pure_bind, pure_bind]
  generalize (((v st₂).eval ρ₂).2.2.1.take (min F.K_on S.N_dh) |>.find? _) = f
  cases f with
  | none => rfl
  | some p =>
    rw [caseOptV_eval_some _ _ _ _ p rfl, caseOptV_eval_some _ _ _ _ p rfl]
    refine letV_eval_gdh_congr _ _ _ _ _ _ rfl (letV_eval_gdh_congr _ _ _ _ _ _ (by
        change ((((v st₁).eval ρ₁).2.2.2.1.take F.K_on).any fun b => decide (b.1.1 = p.1) && (b.2.2.1 == ((v bu₁).eval ρ₁).2.2.1)) =
          ((((v st₂).eval ρ₂).2.2.2.1.take F.K_on).any fun b => decide (b.1.1 = p.1) && (b.2.2.1 == ((v bu₂).eval ρ₂).2.2.1)); rw [hst, hbu])
      (letV_eval_gdh_congr _ _ _ _ _ _ (by
        change ((((v st₁).eval ρ₁).2.2.2.1.take F.K_on).any fun b => decide (b.1.1 = p.1) && (b.2.2.2.2.2.1 == ((v bu₁).eval ρ₁).2.2.2.2.2.2.1)) =
          ((((v st₂).eval ρ₂).2.2.2.1.take F.K_on).any fun b => decide (b.1.1 = p.1) && (b.2.2.2.2.2.1 == ((v bu₂).eval ρ₂).2.2.2.2.2.2.1)); rw [hst, hbu]) ?_))
    dsimp only [bindV, Comp.eval]; rw [simulateQ_bind, simulateQ_bind]
    refine congrArg₂ (· >>= ·) (caseOptV_gdh_congr _ _ _ _ _ _ _ _ (congrArg (fun p => p.2.2.2.2.1) hbu) rfl fun o => ?_) (funext fun _ => rfl)
    dsimp only [bindV, anyMV, Comp.anyBoundedM, Comp.eval]
    rw [simulateQ_bind, queryPrimC_gdh_elim, pure_bind, simulateQ_anyML, simulateQ_anyML]
    change _root_.ReductionDsl.anyML _ (List.take F.M_dh ((v st₁).eval ρ₁).2.2.2.2.1) = _root_.ReductionDsl.anyML _ (List.take F.M_dh ((v st₂).eval ρ₂).2.2.2.2.1)
    rw [hst]; refine congrArg (fun g => _root_.ReductionDsl.anyML g _) (funext fun e => ?_)
    rw [simulateQ_bind, queryPrimC_gdh_elim, pure_bind, simulateQ_pure,
      simulateQ_bind, queryPrimC_gdh_elim, pure_bind, simulateQ_bind, queryPrimC_gdh_elim, pure_bind, simulateQ_pure]; rfl

private theorem checkBundleSpkHonIdealGdhCH_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List PT}
    (st₁ : Var Γ₁ authStateTy) (bu₁ : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] (ρ₁ : Env Δ₁)
    (st₂ : Var Γ₁' authStateTy) (bu₂ : Var Γ₂' preKeyBundleTy) [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] (ρ₂ : Env Δ₂)
    (hst : (v st₁).eval ρ₁ = (v st₂).eval ρ₂) (hbu : (v bu₁).eval ρ₁ = (v bu₂).eval ρ₂) :
    simG P ((checkBundleSpkHonIdealGdhCH S F st₁ bu₁).eval ρ₁) = simG P ((checkBundleSpkHonIdealGdhC S F st₂ bu₂).eval ρ₂) := by
  unfold checkBundleSpkHonIdealGdhCH checkBundleSpkHonIdealGdhC; dsimp only [bindV, Comp.eval]
  rw [simulateQ_bind, simulateQ_bind,
    findHonestHC_gdh_elim P S F.K_on st₁ (buIkB (v bu₁)) ρ₁ st₂ (buIkB (v bu₂)) ρ₂ hst (by dsimp only [buIkB, Expr.eval]; exact congrArg Prod.fst hbu),
    findHonestC_gdh_elim P S F.K_on st₂ (buIkB (v bu₂)) ρ₂, pure_bind, pure_bind]
  generalize (((v st₂).eval ρ₂).2.2.1.take (min F.K_on S.N_dh) |>.find? _) = f
  cases f with
  | none => rfl
  | some p =>
    rw [caseOptV_eval_some _ _ _ _ p rfl, caseOptV_eval_some _ _ _ _ p rfl,
      letV_eval_eq, letV_eval_eq, letV_eval_eq, letV_eval_eq]
    dsimp only [bindV, anyMV, Comp.anyBoundedM, Comp.eval]
    rw [simulateQ_bind, queryPrimC_gdh_elim, pure_bind, simulateQ_anyML, simulateQ_anyML]
    change _root_.ReductionDsl.anyML _ (List.take F.M_dh
        ((v st₁).eval ρ₁).2.2.2.1) = _root_.ReductionDsl.anyML _ (List.take F.M_dh ((v st₂).eval ρ₂).2.2.2.1)
    rw [hst]; refine congrArg (fun g => _root_.ReductionDsl.anyML g _) (funext fun b => ?_)
    rw [simulateQ_bind, queryPrimC_gdh_elim, pure_bind, simulateQ_pure,
      simulateQ_bind, queryPrimC_gdh_elim, pure_bind, simulateQ_bind, queryPrimC_gdh_elim, pure_bind, simulateQ_pure]
    dsimp only [Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.zero, natEq, peCorrupted, sbSpkPk, buSpkB, primVal,
        PTag.enc, PTag.dec]
    change (pure (decide (b.1.1 = p.1) && if (p.2.2.2.2.2 && (P.pow8 b.2.2.1 == P.pow8
        ((v bu₁).eval ρ₁).2.2.1)) = true then true
      else (b.2.2.1 == ((v bu₁).eval ρ₁).2.2.1)) : OracleComp (PrimBaseSpec + gapDhOracleSpec) Bool) =
      pure (decide (b.1.1 = p.1) && if (p.2.2.2.2.2 && (P.pow8 b.2.2.1 == P.pow8
          ((v bu₂).eval ρ₂).2.2.1)) = true then true
      else (b.2.2.1 == ((v bu₂).eval ρ₂).2.2.1))
    rw [hbu]

private theorem cds_bindV_patch {P : Primitives} {α β : PT} {f : α.denote → β.denote} {Q : α.denote → Prop} (K_ro : ℕ)
    {Γ₁ Γ₂ Δ₁ Δ₂ : List PT} {pk₁ : Var Γ₁ patchKeyTy} [Ext Γ₁ Δ₁]
    {fgL₁ : E Δ₁ (.list fgPatchEntryTy)} {fgSess₁ : E Δ₁ (.list seqFgEntryTy)} {fgCtr₁ : E Δ₁ .nat} {ρ₁ : Env Δ₁}
    {pk₂ : Var Γ₂ patchKeyTy} [Ext Γ₂ Δ₂]
    {fgL₂ : E Δ₂ (.list fgPatchEntryTy)} {fgSess₂ : E Δ₂ (.list seqFgEntryTy)} {fgCtr₂ : E Δ₂ .nat} {ρ₂ : Env Δ₂}
    {k₁ : Var (.prod drKeyTy (.prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat)) :: Δ₁) _ → CG _ β}
    {k₂ : Var (.prod drKeyTy (.prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat)) :: Δ₂) _ → CG _ α}
    (hpk : (v pk₁).eval ρ₁ = (v pk₂).eval ρ₂) (hL : fgL₁.eval ρ₁ = fgL₂.eval ρ₂)
    (hS : fgSess₁.eval ρ₁ = fgSess₂.eval ρ₂) (hC : fgCtr₁.eval ρ₁ = fgCtr₂.eval ρ₂)
    (hFgL : ∀ e ∈ fgL₂.eval ρ₂, e.2.2.2.2.2.1.length = 32)
    (hk : ∀ dk, dk.1.1.length = 32 → (∀ e ∈ dk.2.1, e.2.2.2.2.2.1.length = 32) →
      CoinDropSupp f Q (simG P ((k₁ .zero).eval (.cons dk ρ₁))) (simG P ((k₂ .zero).eval (.cons dk ρ₂)))) :
    CoinDropSupp f Q (simG P ((bindV (patchWithShadowC K_ro pk₁ fgL₁ fgSess₁ fgCtr₁) k₁).eval ρ₁))
      (simG P ((bindV (patchWithShadowC K_ro pk₂ fgL₂ fgSess₂ fgCtr₂) k₂).eval ρ₂)) :=
  cds_bindV (congrArg _
      (patchWithShadowC_eval_congr K_ro pk₁ fgL₁ fgSess₁ fgCtr₁ ρ₁ pk₂ fgL₂ fgSess₂ fgCtr₂ ρ₂ hpk hL hS hC))
    fun dk hdk => let ⟨hRk, hNew⟩ := patchWithShadowC_supp_rk32 K_ro pk₂ fgL₂ fgSess₂ fgCtr₂ ρ₂ hFgL hdk; hk dk hRk hNew

private theorem cds_bindV_rootPatch {P : Primitives} {α β : PT} {f : α.denote → β.denote} {Q : α.denote → Prop} (K_ro : ℕ)
    {Δ₁ Δ₂ : List PT} {rkE₁ : E Δ₁ (B 32)} {posE₁ : E Δ₁ fgPosTy}
    {rootLE₁ : E Δ₁ (.list rootEntryTy)} {rootSessE₁ : E Δ₁ (.list seqRootEntryTy)} {rootCtrE₁ : E Δ₁ .nat} {ρ₁ : Env Δ₁}
    {rkE₂ : E Δ₂ (B 32)} {posE₂ : E Δ₂ fgPosTy}
    {rootLE₂ : E Δ₂ (.list rootEntryTy)} {rootSessE₂ : E Δ₂ (.list seqRootEntryTy)} {rootCtrE₂ : E Δ₂ .nat} {ρ₂ : Env Δ₂}
    {k₁ : Var (.prod (.prod (B 32) (B 32)) (.prod (.list rootEntryTy) (.prod (.list seqRootEntryTy) .nat)) :: Δ₁) _ → CG _ β}
    {k₂ : Var (.prod (.prod (B 32) (B 32)) (.prod (.list rootEntryTy) (.prod (.list seqRootEntryTy) .nat)) :: Δ₂) _ → CG _ α}
    (hrkEq : rkE₁.eval ρ₁ = rkE₂.eval ρ₂) (hposEq : posE₁.eval ρ₁ = posE₂.eval ρ₂)
    (hrootLEq : rootLE₁.eval ρ₁ = (rootLE₂.eval ρ₂).map scrubRootEntry)
    (hsessEq : rootSessE₁.eval ρ₁ = rootSessE₂.eval ρ₂) (hctrEq : rootCtrE₁.eval ρ₁ = rootCtrE₂.eval ρ₂)
    (hrk32 : (rkE₂.eval ρ₂).length = 32) (hpos32 : posIs32 (posE₂.eval ρ₂) = true)
    (hCanon : ∀ e ∈ rootLE₂.eval ρ₂, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (hSess : ∀ se ∈ rootSessE₂.eval ρ₂, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true)
    (hk : ∀ rkOut, (∀ e ∈ rkOut.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32) →
      (∀ se ∈ rkOut.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) →
      CoinDropSupp f Q (simG P ((k₁ .zero).eval (.cons (rkOut.1, (rkOut.2.1.map scrubRootEntry, rkOut.2.2)) ρ₁)))
        (simG P ((k₂ .zero).eval (.cons rkOut ρ₂)))) :
    CoinDropSupp f Q (simG P ((bindV (rootPatchWithShadowC K_ro rkE₁ posE₁ rootLE₁ rootSessE₁ rootCtrE₁) k₁).eval ρ₁))
      (simG P ((bindV (rootPatchWithShadowC K_ro rkE₂ posE₂ rootLE₂ rootSessE₂ rootCtrE₂) k₂).eval ρ₂)) := by
  have hRoot := rootPatchWithShadowC_scrub_and_supp (P := P) K_ro rkE₁ posE₁ rootLE₁ rootSessE₁ rootCtrE₁ ρ₁
    rkE₂ posE₂ rootLE₂ rootSessE₂ rootCtrE₂ ρ₂ hrkEq hposEq hrootLEq hsessEq hctrEq hrk32 hpos32 hCanon hSess
  exact cds_bindV_map (fun (r : (Ty.prod (.prod (B 32) (B 32)) (.prod (.list rootEntryTy) (.prod
      (.list seqRootEntryTy) .nat))).denote) =>
      (r.1, (r.2.1.map scrubRootEntry, r.2.2))) hRoot.1 fun rkOut hrkOut =>
    let ⟨hNewCanon, hNewSess⟩ := hRoot.2 rkOut hrkOut; hk rkOut hNewCanon hNewSess

/-! ## 3. `fgM5RecvSendShadowLegCH` vs `fgM5RecvSendShadowLegC` -/

set_option maxHeartbeats 2000000 in
private theorem fgM5RecvSendShadowLeg_coinDrop_scrub {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (sim : fgSimTy.denote) (saux : sessAuxLegTy.denote) (extra : m5RecvExtraTy.denote) (x : sendQTy.denote)
    (hSim : AuthSimFullInv P sim) (hAux : AuxLegRootInv saux) :
    CoinDropSupp scrubSendOut (fun r => AuthSimFullInv P r.2.1 ∧ AuxLegRootInv r.2.2.1)
      (simG P ((fgM5RecvSendShadowLegCH S F opk).eval (.cons (scrubSim sim, (saux, (extra, x))) .nil)))
      (simG P ((fgM5RecvSendShadowLegC S F opk).eval (.cons (sim, (saux, (extra, x))) .nil))) := by
  rcases sim with ⟨st0, fgL0, rootL0, raw0, log0, resp0, pows0⟩
  rcases saux with ⟨fgSess0, fgCtr0, rootSess0, rootCtr0⟩
  set sim2 : fgSimTy.denote := (st0, (fgL0, (rootL0, (raw0, (log0, (resp0, pows0))))))
  set sim1 : fgSimTy.denote := (st0, (fgL0, (rootL0.map scrubRootEntry, (raw0, (log0, (resp0, pows0))))))
  set saux0 : sessAuxLegTy.denote := (fgSess0, (fgCtr0, (rootSess0, rootCtr0)))
  set bu0 := x.2.2.1
  set sid0 : sessionIdTy.denote := if opk then .inl (x.1, x.2.1) else .inr (.inl (x.1, x.2.1))
  unfold fgM5RecvSendShadowLegCH fgM5RecvSendShadowLegC fgM5RecvSendShadowCH fgM5RecvSendShadowC
  refine cds_letV_diff sim1 sim2 rfl rfl ?_
  refine cds_letV saux0 rfl rfl ?_
  refine cds_letV extra rfl rfl ?_
  refine cds_letV x rfl rfl ?_
  refine cds_letV_R st0 rfl ?_
  refine cds_letV_R pows0 rfl ?_
  refine cds_letV_R x.1 rfl ?_
  refine cds_letV_R x.2.1 rfl ?_
  refine cds_letV_R bu0 rfl ?_; refine cds_letV_R x.2.2.2.1 rfl ?_; refine cds_letV_R x.2.2.2.2 rfl ?_; refine cds_letV_R sid0 (by cases opk <;> rfl) ?_
  refine cds_iteC (if opk then !Option.isSome bu0.2.2.2.2.1 else Option.isSome bu0.2.2.2.2.1)
    (by cases opk <;> cases hOpt : x.2.2.1.2.2.2.2.1 <;> simp only [sendGuardE, isSomeE, buOpkB, Expr.eval, Env.get, Ext.wk, v, hOpt, ite_true, ite_false, Bool.false_eq_true, Option.isSome, Bool.not_true, Bool.not_false])
    (by cases opk <;> cases hOpt : x.2.2.1.2.2.2.2.1 <;> simp only [sendGuardE, isSomeE, buOpkB, Expr.eval, Env.get, Ext.wk, v, hOpt, ite_true, ite_false, Bool.false_eq_true, Option.isSome, Bool.not_true, Bool.not_false])
    (fun _ => cds_ret rfl ⟨hSim, hAux⟩) fun hSG' => ?_
  refine cds_iteC_L (fun hNotB5 => ?_) (fun hNotB5 => ?_)
  · refine cds_retL_pure _ rfl ?_; simp only [Expr.eval, Bool.not_eq_true'] at hNotB5
    refine cds_iteC_R (fun _ => cds_retR rfl ⟨hSim, hAux⟩) fun _ =>
      cds_iteC_R (fun _ => cds_retR rfl ⟨hSim, hAux⟩) fun _ =>
      cds_caseOptV_R (fun _ => cds_retR rfl ⟨hSim, hAux⟩) fun uE _ =>
      cds_bindV_pureR _ (findHonestC_gdh_elim P S F.K_on _ _ _) (cds_letV_R_var fun _ =>
      cds_iteC_R (fun _ => cds_retR rfl ⟨hSim, hAux⟩) fun _ =>
      cds_bindV_koskR hP S F.K_on hSim.1.1 hSim.1.2 fun ok hOkLen =>
      cds_iteC_R (fun _ => cds_retR rfl ⟨hSim, hAux⟩) fun hOkNot => ?_)
    have hOkTrue : ok = true := by
      dsimp only [Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.zero] at hOkNot; cases ok <;> simp_all
    obtain ⟨hIk32, hSpk32, hOpk32⟩ := hOkLen hOkTrue
    have hBad3 : bu0.2.2.2.2.2.2.1.length ≠ 1568 ∨ bu0.2.2.2.1.length ≠ 64 ∨ bu0.2.2.2.2.2.2.2.length ≠ 64 := by
      by_cases h1 : bu0.2.2.2.2.2.2.1.length = 1568; swap; exact Or.inl h1
      by_cases h2 : bu0.2.2.2.1.length = 64; swap; exact Or.inr (Or.inl h2)
      by_cases h3 : bu0.2.2.2.2.2.2.2.length = 64; swap; exact Or.inr (Or.inr h3)
      exfalso; dsimp only [bu0] at hIk32 hSpk32 hOpk32 h1 h2 h3 hSG'
      cases opk <;> cases hOpt : x.2.2.1.2.2.2.2.1
      · simp [sendBundleOkB5E, buIkB, buSpkB, buSpkSig, buPqspkB, buPqspkSig, natEq, Expr.eval, Ext.wk, v, h1, h2,
            h3] at hNotB5
        exact Bool.noConfusion ((hNotB5 (decide_eq_true hIk32)).symm.trans (decide_eq_true hSpk32))
      · simp [hOpt] at hSG'
      · simp [hOpt] at hSG'
      · have hO32 := hOpk32 _ hOpt
        simp [sendBundleOkB5E, buIkB, buSpkB, buSpkSig, buPqspkB, buPqspkSig, buOpkB, natEq, eCaseOpt, Expr.eval,
            Ext.wk, v, Var.vz, hOpt, h1, h2, h3, hO32] at hNotB5
        exact Bool.noConfusion ((hNotB5 (decide_eq_true hIk32)).symm.trans (decide_eq_true hSpk32))
    refine cds_dropCoin4R (α := .prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy)))
      (a₀ := (aNone.eval .nil, (sim2, (saux0, extra)))) rfl ⟨hSim, hAux⟩ fun ekSk coins ephSk spqrCoins => ?_
    refine bindV_resolveSigPkC_pureR P S F.K_on _ _ _ _ _ fun spkVal => ?_
    rw [bindV_queryPrimC_gdh_elim, bindV_queryPrimC_gdh_elim]
    let v1 := P.sigVerify spkVal (_root_.SignalPqxdh.TAG_EC_DJB :: bu0.2.2.1) bu0.2.2.2.1
    let v2 := P.sigVerify spkVal (_root_.SignalPqxdh.TAG_KYBER_1024 :: bu0.2.2.2.2.2.2.1) bu0.2.2.2.2.2.2.2
    dsimp only [Comp.iteC, Comp.eval]
    change simG P (if (!(v1 && v2)) = true then _ else _) = _
    by_cases hv : (v1 && v2) = true
    · rw [hv]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [Bool.and_eq_true] at hv
      have hpqNe : bu0.2.2.2.2.2.2.1.length ≠ 1568 :=
        hBad3.elim id fun h => h.elim (absurd (sigVerify_len_64 hP hv.1)) (absurd (sigVerify_len_64 hP hv.2))
      rw [bindV_queryPrimC_gdh_elim, caseOptV_eval_none _ _ _ _ (by
        change P.kemEncaps bu0.2.2.2.2.2.2.1 coins = none
        exact hP.kemEncaps_len_reject bu0.2.2.2.2.2.2.1 coins hpqNe)]
      dsimp only [Comp.eval]; rw [simulateQ_pure]; rfl
    · rw [Bool.eq_false_iff.mpr hv]; simp only [Bool.not_false, ↓reduceIte, simulateQ_pure]; rfl
  · simp only [Expr.eval, Bool.not_eq_false'] at hNotB5
    let topTy : PT := .prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy))
    let r1 : Env [sendQTy, m5RecvExtraTy, sessAuxLegTy, fgSimTy, topTy] :=
      .cons x (.cons extra (.cons saux0 (.cons sim1 (.cons (scrubSim sim2, (saux0, (extra, x))) .nil))))
    let buE : E [sendQTy, m5RecvExtraTy, sessAuxLegTy, fgSimTy, topTy] preKeyBundleTy :=
      .fst (.snd (.snd (v (Var.zero : Var [sendQTy, m5RecvExtraTy, sessAuxLegTy, fgSimTy, topTy] sendQTy))))
    have hLens := sendBundleOkB5E_lens opk buE r1
      (show (if opk then !Option.isSome (buE.eval r1).2.2.2.2.1 else Option.isSome
          (buE.eval r1).2.2.2.2.1) = false from hSG') hNotB5
    refine cds_letV_L st0 rfl (cds_letV_L pows0 rfl (cds_letV_L x.1 rfl (cds_letV_L x.2.1 rfl
      (cds_letV_L bu0 (clampBundleB5E_eval_of_lens _ _ bu0 rfl hLens) (cds_letV_L x.2.2.2.1 rfl
        (cds_letV_L x.2.2.2.2 rfl (cds_letV_L sid0 (by cases opk <;> rfl) ?_)))))))
    have hRet : ∀ {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ (.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy)))}
        {e₂ : E Γ₂ (.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy)))} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂},
        e₁.eval ρ₁ = (aNone.eval .nil, (sim1, (saux0, extra))) → e₂.eval ρ₂ = (aNone.eval .nil, (sim2, (saux0,
            extra))) →
        CoinDropSupp scrubSendOut (fun r => AuthSimFullInv P r.2.1 ∧ AuxLegRootInv r.2.2.1)
          (simG P ((Comp.ret (I := pqGapDhIface) e₁).eval ρ₁)) (simG P ((Comp.ret (I := pqGapDhIface) e₂).eval ρ₂)) :=
      fun h1 h2 => cds_ret_eval (aNone.eval .nil, (sim2, (saux0, extra))) h1 h2 ⟨hSim, hAux⟩
    refine cds_iteC (!(decide (x.2.2.2.1.length = x.2.2.2.2.length))) rfl rfl (fun _ => hRet rfl rfl) fun _ =>
      cds_iteC_eq (eAny_eval_congr F.K_on _ _ _ _ _ _ (eval_val st0.2.2.2.2.2.2.1 rfl rfl)
        fun e => sidEq_eval_congr _ _ _ _ _ _ (eval_val e rfl rfl) (eval_val sid0 rfl rfl)) (fun _ => hRet rfl rfl) fun _ =>
      cds_caseOptV_eq (eFind_eval_congr F.K_on _ _ _ _ _ _ (eval_val st0.2.2.1 rfl rfl) fun e => eval_val (decide
          (e.1 = x.1)) rfl rfl)
        (fun _ => hRet rfl rfl) fun uE _ =>
      cds_bindV_pure_var (findHonestHC_gdh_elim P S F.K_on _ _ _ _ _ _ (eval_val st0 rfl rfl) (eval_val bu0.1 rfl rfl))
        (findHonestC_gdh_elim P S F.K_on _ _ _) fun pp =>
      cds_letV_eq (eCaseOpt_eval_congr _ _ _ _ _ _ _ _ (eval_val pp rfl rfl)
          (eval_val false rfl rfl) fun p => eval_val (!p.2.2.2.2.2) rfl rfl) fun fresh _ =>
      cds_iteC ((!fresh) && !(x.2.2.2.1 == x.2.2.2.2)) rfl rfl (fun _ => hRet rfl rfl) fun _ =>
      cds_bindV (koskBundleOkPowsHC_gdh_elim P S F.K_on _ _ _ _ _ _ _ _ (eval_val st0 rfl rfl)
          (eval_val pows0 rfl rfl) (eval_val bu0 rfl rfl)) fun ok _ =>
      cds_iteC (!ok) rfl rfl (fun _ => hRet rfl rfl) fun _ =>
      cds_bindV rfl fun ekSk _ => cds_bindV rfl fun coins _ => cds_bindV rfl fun ephSk _ => cds_bindV rfl fun spqrCoins _ =>
      cds_bindV (resolveSigPkHC_gdh_elim P S F.K_on _ _ _ _ _ _ (eval_val st0 rfl rfl)
          (eval_val bu0.1 rfl rfl)) fun spk _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val (spk, (_root_.SignalPqxdh.TAG_EC_DJB :: bu0.2.2.1,
          bu0.2.2.2.1)) rfl rfl)) fun v1 _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val (spk, (_root_.SignalPqxdh.TAG_KYBER_1024 :: bu0.2.2.2.2.2.2.1,
          bu0.2.2.2.2.2.2.2)) rfl rfl)) fun v2 _ =>
      cds_iteC (!(v1 && v2)) rfl rfl (fun _ => hRet rfl rfl) fun _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val (bu0.2.2.2.2.2.2.1, coins) rfl rfl)) fun enc _ =>
      cds_caseOptV enc rfl rfl (fun _ => hRet rfl rfl) fun sc _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val ekSk rfl rfl)) fun ekPk _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val ephSk rfl rfl)) fun ephPk _ =>
      cds_bindV (checkBundleProvExactGdhCH_elim P S F _ _ _ _ _ _ (eval_val st0 rfl rfl)
          (eval_val bu0 rfl rfl)) fun prov _ =>
      cds_bindV (checkBundleSpkHonIdealGdhCH_elim P S F _ _ _ _ _ _ (eval_val st0 rfl rfl)
          (eval_val bu0 rfl rfl)) fun spkHonId _ =>
      cds_letV_eq (boolOr_eval_congr (eval_val fresh rfl rfl)
        (boolAnd_eval_congr (isSomeE_eval_congr _ _ _ _ (eval_val pp rfl rfl)) (eval_val
            (spkHonId && prov.2.2) rfl rfl))) fun isIdeal0 _ => ?_
    set msgPlain0 : Bytes := if fresh then (if st0.1 then x.2.2.2.2 else x.2.2.2.1) else x.2.2.2.1
    set se0 : authSessionEntryTy.denote := (sid0, (bu0.1, (bu0.2.2.1, (bu0.2.2.2.2.1.map Prod.snd, (bu0.2.2.2.2.2.2.1,
      (prov.1, (false, (prov.2.2, (ekSk, (ephSk, (fresh, fresh && !(x.2.2.2.1 == x.2.2.2.2))))))))))))
    let stUpd0 : authStateTy.denote :=
      (st0.1, (st0.2.1, (st0.2.2.1, (st0.2.2.2.1, (st0.2.2.2.2.1, (se0 :: st0.2.2.2.2.2.1, (sid0 :: st0.2.2.2.2.2.2.1,
          st0.2.2.2.2.2.2.2)))))))
    refine cds_letV msgPlain0 rfl rfl (cds_iteC isIdeal0 rfl rfl (fun _ => ?_) (fun _ => ?_))
    · refine cds_bindV rfl fun drKey _ => cds_bindV rfl fun rk1 _ => cds_bindV rfl fun ck10 _ =>
        cds_bindV rfl fun mkSeed _ => cds_bindV rfl fun ck11 _ =>
        cds_bindV (queryPrimC_gdh_congr (eval_val (drKey.2.2, spqrCoins) rfl rfl)) fun sp? _ =>
        cds_caseOptV sp? rfl rfl (fun _ => hRet rfl rfl) fun sp _ =>
        cds_bindV rfl fun mk _ =>
        cds_letV_eq (firstMsgADE_eval_congr _ _ _ _ _ _ _ _ _ _
          (eval_val uE.2.2.1 rfl rfl) (eval_val bu0.1 rfl rfl) (eval_val ephPk rfl rfl) (eval_val sp.2.2 rfl rfl)) fun ad0 _ =>
        cds_bindV (queryPrimC_gdh_congr (eval_val (mk, (ad0, msgPlain0)) rfl rfl)) fun ct _ => ?_
      set wm0 : preKeyMsgTy.denote := ((uE.2.2.1, (ekPk, (bu0.2.1, (bu0.2.2.2.2.1.map Prod.fst, (bu0.2.2.2.2.2.1,
          sc.2))))), (ephPk, (sp.2.2, ct)))
      set idealE0 : idealAuthSessionTy.denote := (sid0, (uE.2.2.1, (bu0.1, (bu0.2.2.1, (bu0.2.2.2.2.1.map Prod.snd,
          (ekPk, (bu0.2.2.2.2.2.2.1, (sc.2,
        (ephPk, (sp.2.1, (sp.2.2, (ad0, (ct, (msgPlain0, (drKey, (rk1, (ck10, (mkSeed, (ck11, mk)))))))))))))))))))
      let resp0' : authRespTy.denote := optResp pp (aSendUnfreshVal drKey rk1 ck11 wm0) (fun _ => aSendFreshVal wm0)
      exact cds_letV wm0 (eval_pair_eq _ _ _ (hdMk_eval_opk (optFst_eval_val _ _ bu0.2.2.2.2.1 rfl)) rfl)
        (eval_pair_eq _ _ _ (hdMk_eval_opk (optFst_eval_val _ _ bu0.2.2.2.2.1 rfl)) rfl)
        (cds_letV se0 (seMk_eval_opk (optSnd_eval_val _ _ bu0.2.2.2.2.1 rfl)) (seMk_eval_opk
            (optSnd_eval_val _ _ bu0.2.2.2.2.1 rfl))
          (cds_letV idealE0 (iasMk_eval_opk (optSnd_eval_val _ _ bu0.2.2.2.2.1 rfl)) (iasMk_eval_opk
              (optSnd_eval_val _ _ bu0.2.2.2.2.1 rfl))
            (cds_ret_eval (resp0', ((stUpd0, (fgL0, (rootL0, (raw0, (log0, (resp0, pows0)))))), (saux0,
                (idealE0 :: extra.1, extra.2))))
              (by dsimp only [scrubSendOut, scrubSim]; exact eval_pair_eq _ _ _ (eCaseOpt_eval_eq_optResp _ _ _ _ pp _ _ rfl rfl fun _ => rfl) (eval_pair_eq _ _ _ (fsUpd_base_eval _ _ _ sim1 stUpd0 rfl (stUpd_sess_usedS_eval _ _ _ _ st0 _ _ rfl rfl rfl)) rfl))
              (eval_pair_eq _ _ _ (eCaseOpt_eval_eq_optResp _ _ _ _ pp _ _ rfl rfl fun _ => rfl) (eval_pair_eq _ _ _
                  (fsUpd_base_eval _ _ _ sim2 stUpd0 rfl (stUpd_sess_usedS_eval _ _ _ _ st0 _ _ rfl rfl rfl)) rfl))
              ⟨⟨⟨hSim.1.1, hSim.1.2⟩, hSim.2.1, hSim.2.2⟩, hAux⟩)))
    · set sendRecs' : List (ℕ × Bytes) := (x.1, bu0.2.2.1) :: extra.2
      refine cds_letV sendRecs' rfl rfl
        (cds_bindV (congrArg _
            (by rw [Comp.eval_liftChal, Comp.eval_liftChal]; exact congrArg _ (lookupSpkSkC_eval_congr S F.K_on _ _ _ _ _ _ _ _ (eval_val st0 rfl rfl) (eval_val pows0 rfl rfl) (eval_val bu0.2.2.1 rfl rfl)))) fun spkSk _ =>
        cds_bindV (congrArg _ (twoSideC_eval_congr _ _ _ _ (eval_val (uE.2.1, (spkSk, (uE.2.2.1,
            bu0.2.2.1))) rfl rfl))) fun p1 _ =>
        cds_bindV (congrArg _ (twoSideC_eval_congr _ _ _ _ (eval_val (ekSk, ([], (ekPk, bu0.1))) rfl rfl))) fun p2 _ =>
        cds_bindV (congrArg _ (twoSideC_eval_congr _ _ _ _ (eval_val (ekSk, ([], (ekPk,
            bu0.2.2.1))) rfl rfl))) fun p3 _ =>
        cds_bindV (congrArg _ (twoSideOptC_eval_congr _ _ _ _ (eCaseOpt_eval_congr _ _ _ _ _ _ _ _
            (eval_val bu0.2.2.2.2.1 rfl rfl) (eval_val none rfl rfl) fun o => eval_val (some (ekSk, ([], (ekPk,
                o.2)))) rfl rfl))) fun p4 _ => ?_)
      set pk0 := (p1, (p2, (p3, (p4, sc.1))))
      refine cds_letV pk0 rfl rfl
        (cds_bindV_patch F.K_ro (eval_val pk0 rfl rfl) (eval_val fgL0 rfl rfl) (eval_val fgSess0 rfl rfl)
            (eval_val fgCtr0 rfl rfl) hSim.2.1 fun dr hdrRk32 hdrFgL =>
        cds_bindV (queryPrimC_gdh_congr (eval_val (ephSk, bu0.2.2.1) rfl rfl)) fun dhR hdhR => ?_)
      rw [queryPrimC_gdh_elim, mem_support_pure_iff] at hdhR
      refine cds_bindV (congrArg _ (mkSecretPosC_eval_congr _ _ _ _ (eval_val dhR rfl rfl))) fun posR hposR =>
        cds_bindV_rootPatch F.K_ro (eval_val dr.1.1 rfl rfl) (eval_val posR rfl rfl) rfl (eval_val rootSess0 rfl rfl) (eval_val rootCtr0 rfl rfl)
          hdrRk32 (mkSecretPosC_elim_posIs32 P _ _
              (by rw [hdhR]; exact hP.x25519_len _ _) hposR) hSim.2.2 hAux fun rkOut hNewCanon hNewSess =>
        cds_bindV (queryPrimC_gdh_congr (eval_val rkOut.1.2 rfl rfl)) fun mkSeed _ =>
        cds_bindV (queryPrimC_gdh_congr (eval_val rkOut.1.2 rfl rfl)) fun ck11 _ =>
        cds_bindV (queryPrimC_gdh_congr (eval_val (dr.1.2.2, spqrCoins) rfl rfl)) fun sp? _ =>
        cds_caseOptV sp? rfl rfl
          (fun _ => cds_ret_eval (aNone.eval .nil, ((st0, (dr.2.1, (rkOut.2.1, (raw0, (log0, (resp0, pows0)))))),
              ((dr.2.2.1, (dr.2.2.2, rkOut.2.2)), (extra.1, sendRecs'))))
            (by dsimp only [scrubSendOut, scrubSim]; exact eval_pair_eq _ _ _ rfl (eval_pair_eq _ _ _ (fsUpd_fg_root_eval _ _ _ _ sim1 dr.2.1 (rkOut.2.1.map scrubRootEntry) rfl rfl rfl) rfl))
            (eval_pair_eq _ _ _ rfl (eval_pair_eq _ _ _
                (fsUpd_fg_root_eval _ _ _ _ sim2 dr.2.1 rkOut.2.1 rfl rfl rfl) rfl))
            ⟨⟨hSim.1, hdrFgL, hNewCanon⟩, hNewSess⟩)
          fun sp _ =>
        cds_bindV (queryPrimC_gdh_congr (eval_val (mkSeed, sp.2.1) rfl rfl)) fun mk _ =>
        cds_letV_eq (firstMsgADE_eval_congr _ _ _ _ _ _ _ _ _ _ (eval_val uE.2.2.1 rfl rfl) (eval_val bu0.1 rfl rfl)
            (eval_val ephPk rfl rfl) (eval_val sp.2.2 rfl rfl)) fun ad0 _ =>
        cds_bindV (queryPrimC_gdh_congr (eval_val (mk, (ad0, msgPlain0)) rfl rfl)) fun ct _ => ?_
      set wm0 : preKeyMsgTy.denote := ((uE.2.2.1, (ekPk, (bu0.2.1, (bu0.2.2.2.2.1.map Prod.fst, (bu0.2.2.2.2.2.1,
          sc.2))))), (ephPk, (sp.2.2, ct)))
      let resp0' : authRespTy.denote := optResp pp (aSendUnfreshVal dr.1 rkOut.1.1 ck11 wm0) (fun _ => aSendFreshVal wm0)
      exact cds_letV wm0 (eval_pair_eq _ _ _ (hdMk_eval_opk (optFst_eval_val _ _ bu0.2.2.2.2.1 rfl)) rfl)
        (eval_pair_eq _ _ _ (hdMk_eval_opk (optFst_eval_val _ _ bu0.2.2.2.2.1 rfl)) rfl)
        (cds_letV se0 (seMk_eval_opk (optSnd_eval_val _ _ bu0.2.2.2.2.1 rfl)) (seMk_eval_opk
            (optSnd_eval_val _ _ bu0.2.2.2.2.1 rfl))
          (cds_ret_eval (resp0', ((stUpd0, (dr.2.1, (rkOut.2.1, (raw0, (log0, (resp0, pows0)))))), ((dr.2.2.1,
              (dr.2.2.2, rkOut.2.2)), (extra.1, sendRecs'))))
            (by dsimp only [scrubSendOut, scrubSim]; exact eval_pair_eq _ _ _ (eCaseOpt_eval_eq_optResp _ _ _ _ pp _ _ rfl rfl fun _ => rfl) (eval_pair_eq _ _ _ (fsUpd_base_fg_root_eval _ _ _ _ _ sim1 stUpd0 dr.2.1 (rkOut.2.1.map scrubRootEntry) rfl (stUpd_sess_usedS_eval _ _ _ _ st0 _ _ rfl rfl rfl) rfl rfl) rfl))
            (eval_pair_eq _ _ _ (eCaseOpt_eval_eq_optResp _ _ _ _ pp _ _ rfl rfl fun _ => rfl) (eval_pair_eq _ _ _
                (fsUpd_base_fg_root_eval _ _ _ _ _ sim2 stUpd0 dr.2.1 rkOut.2.1 rfl
                    (stUpd_sess_usedS_eval _ _ _ _ st0 _ _ rfl rfl rfl) rfl rfl) rfl))
            ⟨⟨⟨hSim.1.1, hSim.1.2⟩, hdrFgL, hNewCanon⟩, hNewSess⟩))

/-! ## 4. `fgM5RecvShadowBH` vs `fgM5RecvShadowB` -/

private theorem matchIdeal_findMV_elim (P : Primitives) (N : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ₁ Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Δ₂ : List PT}
    (pIk1 : Var Γ₁ (B 32)) (pPeerIk1 : Var Γ₂ (B 32)) (pSpk1 : Var Γ₃ (B 32))
    (pOpk1? : Var Γ₄ (.opt (B 32))) (pEk1 : Var Γ₅ (B 32))
    (pqspkB₁ : Var Γ₆ (B 1568)) (kemLenOk : Var Γ₇ .bool) (kemCt1568 : Var Γ₈ (B 1568))
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₄ Δ₁] [Ext Γ₅ Δ₁] [Ext Γ₆ Δ₁] [Ext Γ₇ Δ₁] [Ext Γ₈ Δ₁]
    (l₁ : E Δ₁ (.list idealAuthSessionTy)) (ρ₁ : Env Δ₁)
    (ikB₂ : Var Γ₁' (B 32)) (spkB₂ : Var Γ₂' (B 32)) (opkB₂? : Var Γ₃' (.opt (B 32)))
    (pqspkB₂ : Var Γ₄' (B 1568)) (hdr₂ : Var Γ₅' handshakeHdrTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁' Δ₂] [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂' Δ₂]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃' Δ₂] [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄' Δ₂]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅' Δ₂]
    (l₂ : E Δ₂ (.list idealAuthSessionTy)) (ρ₂ : Env Δ₂)
    (hL : l₁.eval ρ₁ = l₂.eval ρ₂)
    (hpIk : (v pIk1).eval ρ₁ = P.pow8 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v hdr₂ |>.eval ρ₂).1)
    (hpPeerIk : (v pPeerIk1).eval ρ₁ = P.pow8 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v ikB₂ |>.eval ρ₂))
    (hpSpk : (v pSpk1).eval ρ₁ = P.pow8 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v spkB₂ |>.eval ρ₂))
    (hpOpk : (v pOpk1?).eval ρ₁ = (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v opkB₂? |>.eval ρ₂).map P.pow8)
    (hpEk : (v pEk1).eval ρ₁ = P.pow8 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v hdr₂ |>.eval ρ₂).2.1)
    (hpqspk : (v pqspkB₁).eval ρ₁ = (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v pqspkB₂ |>.eval ρ₂))
    (hkemLen : (v kemLenOk).eval ρ₁ = true)
    (hkemCt : (v kemCt1568).eval ρ₁ = (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v hdr₂ |>.eval ρ₂).2.2.2.2.2) :
    simG P ((findMV N l₁ fun s => matchIdealAuthHandshakePreC pIk1 pPeerIk1 pSpk1 pOpk1? pEk1 pqspkB₁ kemLenOk kemCt1568 s).eval ρ₁) =
      simG P ((findMV N l₂ fun s => Comp.liftChal (C := gapDhDdhOracle) (matchIdealAuthHandshakeC ikB₂ spkB₂ opkB₂? pqspkB₂ hdr₂ s)).eval ρ₂) := by
  dsimp only [findMV, Comp.findBoundedM, Comp.eval]; rw [simulateQ_findML, simulateQ_findML, hL]
  refine congrArg (fun f => _root_.ReductionDsl.findML f ((l₂.eval ρ₂).take N)) (funext fun s => ?_)
  unfold matchIdealAuthHandshakePreC; rw [bindV_pow8_gdh_elim, bindV_pow8_gdh_elim, bindV_pow8_gdh_elim]
  change simG P ((caseOptV (v pOpk1?)
      (caseOptV (iasPeerOpkPk? (v (Var.vz : Var (idealAuthSessionTy :: Δ₁) idealAuthSessionTy))) (.ret (.litBool true)) fun _ => .ret (.litBool false))
      fun q1 => caseOptV (iasPeerOpkPk? (v (Var.vz : Var (idealAuthSessionTy :: Δ₁) idealAuthSessionTy))) (.ret (.litBool false)) fun pk2 =>
        bindV (.queryPrimC (C := gapDhDdhOracle) .pow8 (v pk2)) fun q2 => .ret (.bytesBeq (v q1) (v q2))).eval
    (.cons (t := B 32) (P.pow8 s.2.2.2.1) (.cons (t := B 32) (P.pow8 s.2.2.1) (.cons (t := B 32) (P.pow8 s.2.1) (.cons s ρ₁)))) >>= fun opkOk => _) = _
  rw [simulateQ_bind]
  let opkEq := match (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v opkB₂? |>.eval ρ₂), s.2.2.2.2.1 with
    | none, none => true | some pk1, some pk2 => P.pow8 pk1 == P.pow8 pk2 | _, _ => false
  have hOpkL : simG P ((caseOptV (v pOpk1?)
      (caseOptV (iasPeerOpkPk? (v (Var.vz : Var (idealAuthSessionTy :: Δ₁) idealAuthSessionTy))) (.ret
          (.litBool true)) fun _ => .ret (.litBool false))
      fun q1 => caseOptV (iasPeerOpkPk? (v (Var.vz : Var (idealAuthSessionTy :: Δ₁) idealAuthSessionTy))) (.ret
          (.litBool false)) fun pk2 =>
        bindV (.queryPrimC (C := gapDhDdhOracle) .pow8 (v pk2)) fun q2 => .ret (.bytesBeq (v q1) (v q2))).eval
    (.cons (t := B 32) (P.pow8 s.2.2.2.1) (.cons (t := B 32) (P.pow8 s.2.2.1) (.cons (t := B 32) (P.pow8 s.2.1)
        (.cons s ρ₁))))) = pure opkEq := by
    dsimp only [caseOptV, Comp.caseOptC, Comp.eval, opkEq]
    have hp1 : (v pOpk1?).eval (.cons (t := B 32) (P.pow8 s.2.2.2.1) (.cons (t := B 32) (P.pow8 s.2.2.1) (.cons
        (t := B 32) (P.pow8 s.2.1) (.cons s ρ₁)))) = (v pOpk1?).eval ρ₁ := rfl
    rw [hp1, hpOpk]
    cases (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v opkB₂? |>.eval ρ₂) with
    | none =>
      dsimp only [Option.map]
      rw [show (iasPeerOpkPk? (v (Var.vz : Var
          (idealAuthSessionTy :: Δ₁) idealAuthSessionTy))).eval _ = s.2.2.2.2.1 from rfl]
      cases s.2.2.2.2.1 <;> (rw [simulateQ_pure]; rfl)
    | some pk1 =>
      dsimp only [Option.map]; rw [show (iasPeerOpkPk? (v (Var.vz : Var (idealAuthSessionTy :: Δ₁) idealAuthSessionTy))).eval _ = s.2.2.2.2.1 from rfl]
      cases s.2.2.2.2.1 with | none => rw [simulateQ_pure]; rfl | some pk2 => rw [bindV_pow8_gdh_elim]; dsimp only [Comp.eval]; rw [simulateQ_pure]; rfl
  rw [hOpkL, pure_bind, bindV_pow8_gdh_elim]; dsimp only [Comp.eval]; rw [simulateQ_pure, Comp.eval_liftChal, embedPrim_elim]
  have hR : sim0 P ((matchIdealAuthHandshakeC ikB₂ spkB₂ opkB₂? pqspkB₂ hdr₂ (.vz : Var (idealAuthSessionTy :: Δ₂) idealAuthSessionTy)).eval (.cons s ρ₂)) =
      pure (((((((P.pow8 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v hdr₂ |>.eval ρ₂).1 == P.pow8 s.2.1) &&
        (P.pow8 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v ikB₂ |>.eval ρ₂) == P.pow8 s.2.2.1)) &&
        (P.pow8 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v spkB₂ |>.eval ρ₂) == P.pow8 s.2.2.2.1)) && opkEq) &&
        (P.pow8 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v hdr₂ |>.eval ρ₂).2.1 == P.pow8 s.2.2.2.2.2.1)) &&
        ((_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v pqspkB₂ |>.eval ρ₂) == s.2.2.2.2.2.2.1)) &&
        ((_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v hdr₂ |>.eval ρ₂).2.2.2.2.2 == s.2.2.2.2.2.2.2.1)) := by
    unfold matchIdealAuthHandshakeC
    rw [bindV_pow8_prim0_elim, bindV_pow8_prim0_elim, bindV_pow8_prim0_elim, bindV_pow8_prim0_elim,
        bindV_pow8_prim0_elim, bindV_pow8_prim0_elim]
    rw [bindV_prim0_bind P _ _ _ opkEq (by
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV, Comp.caseOptC, Comp.eval, opkEq]
      rw [show ∀ (a b c d e f : Bytes), (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v opkB₂?).eval (.cons (t := B 32) f (.cons (t := B 32) e (.cons (t := B 32) d (.cons (t := B 32) c (.cons (t := B 32) b (.cons (t := B 32) a (.cons s ρ₂))))))) = (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v opkB₂? |>.eval ρ₂) from fun _ _ _ _ _ _ => rfl]
      cases (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v opkB₂? |>.eval ρ₂) with
      | none =>
        rw [show ∀ (a b c d e f : Bytes), (iasPeerOpkPk? (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (.vz : Var (idealAuthSessionTy :: Δ₂) idealAuthSessionTy))).eval (.cons (t := B 32) f (.cons (t := B 32) e (.cons (t := B 32) d (.cons (t := B 32) c (.cons (t := B 32) b (.cons (t := B 32) a (.cons s ρ₂))))))) = s.2.2.2.2.1 from fun _ _ _ _ _ _ => rfl]
        cases s.2.2.2.2.1 <;> (dsimp only; rw [simulateQ_pure]; rfl)
      | some pk1 =>
        dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV, Comp.caseOptC, Comp.eval]
        rw [show ∀ (a b c d e f : Bytes), (iasPeerOpkPk? (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (.vz : Var (idealAuthSessionTy :: Δ₂) idealAuthSessionTy))).eval (.cons (t := B 32) pk1 (.cons (t := B 32) f (.cons (t := B 32) e (.cons (t := B 32) d (.cons (t := B 32) c (.cons (t := B 32) b (.cons (t := B 32) a (.cons s ρ₂)))))))) = s.2.2.2.2.1 from fun _ _ _ _ _ _ => rfl]
        cases s.2.2.2.2.1 with | none => dsimp only; rw [simulateQ_pure]; rfl | some pk2 => rw [bindV_pow8_prim0_elim, bindV_pow8_prim0_elim]; dsimp only [Comp.eval]; rw [simulateQ_pure]; rfl)]
    rw [bindV_pow8_prim0_elim, bindV_pow8_prim0_elim]; dsimp only [Comp.eval]; rw [simulateQ_pure]; rfl
  rw [hR]
  dsimp only [Expr.eval, Env.get, v, Var.vz, Var.vs, primVal, iasIkAPk, iasPeerIkPk, iasPeerSpkPk, iasEkAPk,
      iasPeerPqspkPk, iasKemCt, PTag.enc, PTag.dec]
  change pure (((((((((v pIk1).eval ρ₁ == P.pow8 s.2.1) && ((v pPeerIk1).eval ρ₁ == P.pow8 s.2.2.1)) && ((v pSpk1).eval ρ₁ == P.pow8 s.2.2.2.1)) && _) && ((v pEk1).eval ρ₁ == P.pow8 s.2.2.2.2.2.1)) && ((v pqspkB₁).eval ρ₁ == s.2.2.2.2.2.2.1)) && ((v kemLenOk).eval ρ₁ && ((v kemCt1568).eval ρ₁ == s.2.2.2.2.2.2.2.1)))) = _
  rw [hpIk, hpPeerIk, hpSpk, hpEk, hpqspk, hkemLen, hkemCt, Bool.true_and]; simp [_root_.SignalPqxdh.Security.embedPrim]

set_option maxHeartbeats 2000000 in
private theorem fgM5RecvShadowB_coinDrop_scrub {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (sim : fgSimTy.denote) (saux : sessAuxLegTy.denote) (extra : m5RecvExtraTy.denote) (x : recvQTy.denote)
    (hSim : AuthSimFullInv P sim) (hAux : AuxLegRootInv saux) :
    CoinDropSupp scrubRecvOut (fun r => AuthSimFullInv P r.2.1 ∧ AuxLegRootInv r.2.2)
      (simG P ((fgM5RecvShadowBH S F opk).eval (.cons (scrubSim sim, (saux, (extra, x))) .nil)))
      (simG P ((fgM5RecvShadowB S F opk).eval (.cons (sim, (saux, (extra, x))) .nil))) := by
  rcases sim with ⟨st0, fgL0, rootL0, raw0, log0, resp0, pows0⟩
  rcases saux with ⟨fgSess0, fgCtr0, rootSess0, rootCtr0⟩
  set sim2 : fgSimTy.denote := (st0, (fgL0, (rootL0, (raw0, (log0, (resp0, pows0))))))
  set sim1 : fgSimTy.denote := (st0, (fgL0, (rootL0.map scrubRootEntry, (raw0, (log0, (resp0, pows0))))))
  set saux0 : sessAuxLegTy.denote := (fgSess0, (fgCtr0, (rootSess0, rootCtr0)))
  set msg0 := x.2.2.2; set hdr0 := msg0.1
  set resp' : List ((ℕ × ℕ) × (Bytes × Bytes)) :=
    if (decide (hdr0.1.length = 32) && decide (hdr0.2.1.length = 32)) = true then ((x.1, x.2.1), (hdr0.1,
        hdr0.2.1)) :: resp0 else resp0
  have hRespTake : (if (decide (hdr0.1.length = 32) && decide (hdr0.2.1.length = 32)) = true
      then ((x.1, x.2.1), (hdr0.1.take 32, hdr0.2.1.take 32)) :: resp0 else resp0) = resp' := by
    dsimp only [resp']; split_ifs with h
    · simp only [Bool.and_eq_true] at h
      rw [List.take_of_length_le (of_decide_eq_true h.1).le, List.take_of_length_le (of_decide_eq_true h.2).le]
    · rfl
  set simR2 : fgSimTy.denote := (st0, (fgL0, (rootL0, (raw0, (log0, (resp', pows0))))))
  set simR1 : fgSimTy.denote := (st0, (fgL0, (rootL0.map scrubRootEntry, (raw0, (log0, (resp', pows0))))))
  unfold fgM5RecvShadowBH fgM5RecvShadowB fgM5RecvShadowCH fgM5RecvShadowC
  refine cds_letV_diff sim1 sim2 rfl rfl ?_; refine cds_letV saux0 rfl rfl ?_; refine cds_letV extra rfl rfl ?_
  refine cds_letV x rfl rfl ?_; refine cds_letV hdr0 rfl rfl ?_
  refine cds_letV_diff simR1 simR2 (by
    change (st0, (fgL0, (rootL0.map scrubRootEntry, (raw0, (log0,
      ((if (decide (hdr0.1.length = 32) && decide (hdr0.2.1.length = 32)) = true
        then ((x.1, x.2.1), (hdr0.1.take 32, hdr0.2.1.take 32)) :: resp0 else resp0), pows0)))))) = simR1
    rw [hRespTake]) rfl ?_
  refine cds_letV st0 rfl rfl ?_; refine cds_letV pows0 rfl rfl ?_; refine cds_letV msg0 rfl rfl ?_
  refine cds_letV hdr0 rfl rfl ?_; refine cds_letV (x.1, (x.2.1, x.2.2.1)) rfl rfl ?_
  have hRetR : ∀ {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ (.prod authRespTy (.prod fgSimTy sessAuxLegTy))}
      {e₂ : E Γ₂ (.prod authRespTy (.prod fgSimTy sessAuxLegTy))} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂},
      e₁.eval ρ₁ = (aNone.eval .nil, (simR1, saux0)) → e₂.eval ρ₂ = (aNone.eval .nil, (simR2, saux0)) →
      CoinDropSupp scrubRecvOut (fun r => AuthSimFullInv P r.2.1 ∧ AuxLegRootInv r.2.2)
        (simG P ((Comp.ret (I := pqGapDhIface) e₁).eval ρ₁)) (simG P ((Comp.ret (I := pqGapDhIface) e₂).eval ρ₂)) :=
    fun h1 h2 => cds_ret_eval (aNone.eval .nil, (simR2, saux0)) h1 h2 ⟨hSim, hAux⟩
  refine cds_iteC_eq (congrArg (!·) (congrArg₂ (· && ·) (congrArg₂ (· && ·) (congrArg₂ (· && ·)
      (congrArg₂ (· && ·) (congrArg₂ (· && ·) (eval_val (hdr0.2.2.1 == UInt32.ofNat x.2.1) rfl rfl) (eval_val
          (hdr0.2.2.2.2.1 == UInt32.ofNat x.2.1) rfl rfl))
        (optU32Eq_eval_congr _ _ _ _ _ _ (eval_val hdr0.2.2.2.1 rfl rfl)
            (by cases opk; exact eval_val none rfl rfl; exact eval_val (some (UInt32.ofNat x.2.2.1)) rfl rfl)))
      (eval_val (decide (hdr0.1.length = 32)) rfl rfl)) (eval_val (decide (hdr0.2.1.length = 32)) rfl rfl)) (eval_val
          (decide (msg0.2.1.length = 32)) rfl rfl)))
    (fun _ => hRetR rfl rfl) fun hGuard => ?_
  have hLens : hdr0.1.length = 32 ∧ hdr0.2.1.length = 32 ∧ msg0.2.1.length = 32 := by
    dsimp only [Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.vs, Var.zero, hdIkAPk, hdEkAPk, pmEphAPk, natEq] at hGuard
    simp only [Bool.not_eq_false', Bool.and_eq_true] at hGuard
    exact ⟨of_decide_eq_true hGuard.1.1.2, of_decide_eq_true hGuard.1.2, of_decide_eq_true hGuard.2⟩
  refine cds_letV_L hdr0.1 (by dsimp only [hdIkAPk, Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.zero]; rw [eval_bytesTakeK]; exact List.take_of_length_le hLens.1.le)
    (cds_letV_L hdr0.2.1
        (by dsimp only [hdEkAPk, Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.zero]; rw [eval_bytesTakeK]; exact List.take_of_length_le hLens.2.1.le)
    (cds_letV_L msg0.2.1
        (by dsimp only [pmEphAPk, Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.zero]; rw [eval_bytesTakeK]; exact List.take_of_length_le hLens.2.2.le)
    (cds_iteC_eq (eAny_eval_congr F.K_on _ _ _ _ _ _
        (by cases opk; exact eval_val st0.2.2.2.2.2.2.2.2.1 rfl rfl; exact eval_val st0.2.2.2.2.2.2.2.1 rfl rfl)
        fun e => eval_val (decide (e.1 = x.1) && (decide (e.2.1 = x.2.1) && decide
            (e.2.2 = x.2.2.1))) rfl rfl) (fun _ => hRetR rfl rfl) fun _ =>
    cds_bindV (koskSenderOkPowsHC_elim P S F.K_on _ _ _ _ _ _ _ _ (eval_val st0 rfl rfl) (eval_val pows0 rfl rfl)
        (eval_val hdr0.1 rfl rfl)) fun ok _ =>
    cds_iteC (!ok) rfl rfl (fun _ => hRetR rfl rfl) fun _ =>
    cds_caseOptV_eq (eFind_eval_congr F.K_on _ _ _ _ _ _ (eval_val st0.2.2.1 rfl rfl) fun e => eval_val (decide
        (e.1 = x.1)) rfl rfl) (fun _ => hRetR rfl rfl) fun kE _ =>
    cds_caseOptV_eq (eFind_eval_congr F.K_on _ _ _ _ _ _ (eval_val st0.2.2.2.1 rfl rfl) fun e => eval_val (decide
        (e.1.1 = x.1) && decide (e.1.2 = x.2.1)) rfl rfl) (fun _ => hRetR rfl rfl) fun bE _ =>
    cds_bindV (by
      cases opk
      · exact congrArg _ (congrArg pure (eval_val (some none) rfl rfl))
      · simp only [↓reduceIte]
        exact congrArg _ (caseOptV_eval_congr _ _ _ _ _ _ _ _
          (eFind_eval_congr F.K_on _ _ _ _ _ _ (eval_val st0.2.2.2.2.1 rfl rfl) fun e => eval_val (decide
              (e.1.1 = x.1) && (decide (e.1.2.1 = x.2.1) && decide (e.1.2.2 = x.2.2.1))) rfl rfl)
          (congrArg pure (eval_val none rfl rfl))
          fun oE => congrArg pure (eval_val (if oE.2.2.2 then none else some (some (oE.2.1,
              oE.2.2.1))) rfl rfl))) fun oChk _ =>
    cds_caseOptV oChk rfl rfl (fun _ => hRetR rfl rfl) fun oKey _ =>
    cds_letV_eq (kyberCheckE_eval_congr F.K_on _ _ _ _ _ _ (eval_val st0.2.2.2.2.2.2.2.2.2.1 rfl rfl) (eval_val (x.1,
        (hdr0.2.2.2.2.1, (hdr0.2.2.1, hdr0.2.1))) rfl rfl)) fun kc _ =>
    cds_bindV (queryPrimC_gdh_congr (eval_val hdr0.2.1 rfl rfl)) fun can _ =>
    cds_bindV (queryPrimC_gdh_congr (eval_val msg0.2.1 rfl rfl)) fun canE _ =>
    cds_iteC_eq (boolOr_eval_congr (boolOr_eval_congr (eval_val (!kc.1) rfl rfl) (eval_val (!can) rfl rfl)) (eval_val
        (!canE) rfl rfl)) (fun _ => hRetR rfl rfl) fun _ =>
    cds_bindV (queryPrimC_gdh_congr (eval_val (bE.2.2.2.2.1, hdr0.2.2.2.2.2) rfl rfl)) fun ss? hss? => ?_)))
  rw [queryPrimC_gdh_elim, mem_support_pure_iff] at hss?
  refine cds_caseOptV ss? rfl rfl (fun _ => hRetR rfl rfl) fun ss hssSome => ?_
  have hKem1568 : hdr0.2.2.2.2.2.length = 1568 := by
    by_contra hne; rw [hssSome] at hss?
    change some ss = P.kemDecaps bE.2.2.2.2.1 hdr0.2.2.2.2.2 at hss?
    rw [hP.kemDecaps_len_reject bE.2.2.2.2.1 hdr0.2.2.2.2.2 hne] at hss?; cases hss?
  have hBaseInvUpd : ∀ (st' : authStateTy.denote),
      st' = (if opk then (st0.1, (st0.2.1, (st0.2.2.1, (st0.2.2.2.1, ((st0.2.2.2.2.1.take F.K_on).map (fun e => if
          (decide (e.1.1 = x.1) && (decide (e.1.2.1 = x.2.1) && decide (e.1.2.2 = x.2.2.1))) = true then (e.1, (e.2.1,
              (e.2.2.1, true))) else e), (st0.2.2.2.2.2.1, (st0.2.2.2.2.2.2.1, ((x.1, (x.2.1,
                  x.2.2.1)) :: st0.2.2.2.2.2.2.2.1, (st0.2.2.2.2.2.2.2.2.1, (kc.2, st0.2.2.2.2.2.2.2.2.2.2))))))))))
        else (st0.1, (st0.2.1, (st0.2.2.1, (st0.2.2.2.1, (st0.2.2.2.2.1, (st0.2.2.2.2.2.1, (st0.2.2.2.2.2.2.1,
            (st0.2.2.2.2.2.2.2.1, ((x.1, (x.2.1, x.2.2.1)) :: st0.2.2.2.2.2.2.2.2.1, (kc.2,
                st0.2.2.2.2.2.2.2.2.2.2))))))))))) →
      AuthBaseStInv P st' := fun st' hst' => by
    rw [hst']; cases opk
    · exact hSim.1.1
    · refine ⟨hSim.1.1.1, hSim.1.1.2.1, fun kv hkv => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hkv
      split_ifs <;> exact hSim.1.1.2.2 e (List.mem_of_mem_take he)
  have hStUpdEq : ∀ {Γ₁ Γ₂ : List PT} {s₁ : E Γ₁ authStateTy} {s₂ : E Γ₂ authStateTy}
      {uO1 uN1 : E Γ₁ (.list (.prod .nat (.prod .nat .nat)))} {uO2 uN2 : E Γ₂ (.list (.prod .nat (.prod .nat .nat)))}
      {k1 : E Γ₁ (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))} {k2 : E Γ₂ (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))}
      {o1 : E Γ₁ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy))} {o2 : E Γ₂ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy))}
      {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂},
      s₁.eval ρ₁ = s₂.eval ρ₂ → uO1.eval ρ₁ = uO2.eval ρ₂ → uN1.eval ρ₁ = uN2.eval ρ₂ → k1.eval ρ₁ = k2.eval ρ₂ →
        o1.eval ρ₁ = o2.eval ρ₂ →
      (if opk then stUpd s₁ (opks := o1) (usedO := uO1) (kyb := k1) else stUpd s₁ (usedN := uN1) (kyb := k1)).eval ρ₁ =
        (if opk then stUpd s₂ (opks := o2) (usedO := uO2) (kyb := k2) else stUpd s₂ (usedN := uN2)
            (kyb := k2)).eval ρ₂ :=
    fun hs huO huN hk ho => by
      cases opk
      · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [Expr.eval]; rw [hs, hk, huN]
      · simp only [↓reduceIte]; dsimp only [Expr.eval]; rw [hs, hk, huO, ho]
  refine cds_bindV (congrArg _ (twoSideOptC_eval_congr _ _ _ _ (eCaseOpt_eval_congr _ _ _ _ _ _ _ _
      (eval_val oKey rfl rfl) (eval_val none rfl rfl) fun o => eval_val (some ([], (o.1, (hdr0.2.1,
          o.2)))) rfl rfl))) fun p4 _ =>
    cds_letV kE.2 rfl rfl (cds_letV bE.2 rfl rfl (cds_letV kE.2.2.1 rfl rfl (cds_letV bE.2.2.1 rfl rfl
    (cds_letV (oKey.map Prod.snd) (optSnd_eval_val _ _ oKey rfl) (optSnd_eval_val _ _ oKey rfl)
        (cds_letV bE.2.2.2.2.2.1 rfl rfl
    (cds_bindV_pureL (P.pow8 hdr0.1) (by rw [queryPrimC_gdh_elim]; rfl)
    (cds_bindV_pureL (P.pow8 kE.2.2.1) (by rw [queryPrimC_gdh_elim]; rfl)
    (cds_bindV_pureL (P.pow8 bE.2.2.1) (by rw [queryPrimC_gdh_elim]; rfl)
    (cds_bindV_pureL ((oKey.map Prod.snd).map P.pow8) (by
      cases oKey with
      | none => rfl
      | some o =>
        change simG P (((Comp.queryPrimC (C := gapDhDdhOracle) .pow8 (v (.vz : Var (B 32 :: _) (B 32)))).eval
            (.cons o.2 _)) >>= fun q1 => pure (some q1)) = pure (some (P.pow8 o.2))
        rw [simulateQ_bind, queryPrimC_gdh_elim, pure_bind, simulateQ_pure]; rfl)
    (cds_bindV_pureL (P.pow8 hdr0.2.1) (by rw [queryPrimC_gdh_elim]; rfl)
    (cds_letV_L true (by dsimp only [hdKemCt, natEq, Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.zero]; exact decide_eq_true hKem1568)
    (cds_letV_L hdr0.2.2.2.2.2
        (by dsimp only [hdKemCt, Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.zero]; rw [eval_bytesTakeK]; exact List.take_of_length_le hKem1568.le)
    (cds_bindV (matchIdeal_findMV_elim P (min F.K_on S.N_send_tot) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (eval_val extra.1 rfl rfl) rfl rfl rfl rfl rfl (eval_val bE.2.2.2.2.2.1 rfl rfl) rfl rfl) fun matched? _ =>
    cds_letV_eq (firstMsgADE_eval_congr _ _ _ _ _ _ _ _ _ _ (eval_val hdr0.1 rfl rfl) (eval_val kE.2.2.1 rfl rfl)
        (eval_val msg0.2.1 rfl rfl) (eval_val msg0.2.2.1 rfl rfl)) fun ad0 _ =>
    cds_caseOptV matched? rfl rfl (fun _ => ?_) (fun s _ => ?_))))))))))))))
  · refine cds_bindV (congrArg _ (twoSideC_eval_congr _ _ _ _ (eval_val ([], (bE.2.1, (hdr0.1,
        bE.2.2.1))) rfl rfl))) fun p1 _ =>
      cds_bindV (congrArg _ (twoSideC_eval_congr _ _ _ _ (eval_val ([], (kE.2.1, (hdr0.2.1,
          kE.2.2.1))) rfl rfl))) fun p2 _ =>
      cds_bindV (congrArg _ (twoSideC_eval_congr _ _ _ _ (eval_val ([], (bE.2.1, (hdr0.2.1,
          bE.2.2.1))) rfl rfl))) fun p3 _ => ?_
    set pk0 := (p1, (p2, (p3, (p4, ss))))
    refine cds_letV pk0 rfl rfl
      (cds_bindV_patch F.K_ro (eval_val pk0 rfl rfl) (eval_val fgL0 rfl rfl) (eval_val fgSess0 rfl rfl)
          (eval_val fgCtr0 rfl rfl) hSim.2.1 fun dkL hdkRk32 hdkFgL =>
      cds_bindV (congrArg _ (twoSideC_eval_congr _ _ _ _ (eval_val ([], (bE.2.1, (msg0.2.1,
          bE.2.2.1))) rfl rfl))) fun posR hposR =>
      cds_bindV_rootPatch F.K_ro (eval_val dkL.1.1 rfl rfl) (eval_val posR rfl rfl) rfl (eval_val rootSess0 rfl rfl) (eval_val rootCtr0 rfl rfl)
        hdkRk32 (twoSideC_supp_posIs32 hP _ _ hposR) hSim.2.2 hAux fun rkOut hNewCanon hNewSess => ?_)
    set simP2 : fgSimTy.denote := (st0, (dkL.2.1, (rkOut.2.1, (raw0, (log0, (resp', pows0))))))
    set simP1 : fgSimTy.denote := (st0, (dkL.2.1, (rkOut.2.1.map scrubRootEntry, (raw0, (log0, (resp', pows0))))))
    set sauxP : sessAuxLegTy.denote := (dkL.2.2.1, (dkL.2.2.2, rkOut.2.2))
    have hRetP : ∀ {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ (.prod authRespTy (.prod fgSimTy sessAuxLegTy))}
        {e₂ : E Γ₂ (.prod authRespTy (.prod fgSimTy sessAuxLegTy))} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂},
        e₁.eval ρ₁ = (aNone.eval .nil, (simP1, sauxP)) → e₂.eval ρ₂ = (aNone.eval .nil, (simP2, sauxP)) →
        CoinDropSupp scrubRecvOut (fun r => AuthSimFullInv P r.2.1 ∧ AuxLegRootInv r.2.2)
          (simG P ((Comp.ret (I := pqGapDhIface) e₁).eval ρ₁)) (simG P ((Comp.ret (I := pqGapDhIface) e₂).eval ρ₂)) :=
      fun h1 h2 => cds_ret_eval (aNone.eval .nil, (simP2, sauxP)) h1 h2 ⟨⟨hSim.1, hdkFgL, hNewCanon⟩, hNewSess⟩
    refine cds_letV_diff simP1 simP2 (fsUpd_fg_root_eval _ _ _ _ simR1 dkL.2.1
        (rkOut.2.1.map scrubRootEntry) rfl rfl rfl)
        (fsUpd_fg_root_eval _ _ _ _ simR2 dkL.2.1 rkOut.2.1 rfl rfl rfl)
      (cds_letV sauxP rfl rfl
      (cds_bindV_pure_var (findHonestHC_gdh_elim P S F.K_on _ _ _ _ _ _ (eval_val st0 rfl rfl)
          (eval_val hdr0.1 rfl rfl)) (findHonestC_gdh_elim P S F.K_on _ _ _) fun sp =>
      cds_iteC_eq (eCaseOpt_eval_congr _ _ _ _ _ _ _ _ (eval_val sp rfl rfl)
          (eval_val false rfl rfl) fun p => eval_val (!p.2.2.2.2.2) rfl rfl) (fun _ => hRetP rfl rfl) fun _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val rkOut.1.2 rfl rfl)) fun mkSeed _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val rkOut.1.2 rfl rfl)) fun ck11 _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val (dkL.1.2.2, msg0.2.2.1) rfl rfl)) fun spqr? _ =>
      cds_caseOptV spqr? rfl rfl (fun _ => hRetP rfl rfl) fun spqr _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val (mkSeed, spqr.2) rfl rfl)) fun mk _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val (mk, (ad0, msg0.2.2.2)) rfl rfl)) fun pt? _ =>
      cds_caseOptV pt? rfl rfl (fun _ => hRetP rfl rfl) fun pt _ =>
      cds_letV_eq (hStUpdEq (eval_val st0 rfl rfl) (eval_val ((x.1, (x.2.1, x.2.2.1)) :: st0.2.2.2.2.2.2.2.1) rfl rfl)
          (eval_val ((x.1, (x.2.1, x.2.2.1)) :: st0.2.2.2.2.2.2.2.2.1) rfl rfl) (eval_val kc.2 rfl rfl)
          (eMap_eval_congr F.K_on _ _ _ _ _ _ (eval_val st0.2.2.2.2.1 rfl rfl) fun e => eval_val (if (decide
              (e.1.1 = x.1) && (decide (e.1.2.1 = x.2.1) && decide (e.1.2.2 = x.2.2.1))) = true then (e.1, (e.2.1,
                  (e.2.2.1, true))) else e) rfl rfl)) fun st' hst' =>
      cds_ret_eval (optResp sp (aRecvUnfreshVal dkL.1 rkOut.1.1 ck11 pt) (fun _ => aRecvHonestVal), ((st', (dkL.2.1,
          (rkOut.2.1, (raw0, (log0, (resp', pows0)))))), sauxP))
        (by dsimp only [scrubRecvOut, scrubSim]; exact eval_pair_eq _ _ _ (eCaseOpt_eval_eq_optResp _ _ _ _ sp _ _ rfl rfl fun _ => rfl) (eval_pair_eq _ _ _ (fsUpd_base_eval _ _ _ simP1 st' rfl rfl) rfl))
        (eval_pair_eq _ _ _ (eCaseOpt_eval_eq_optResp _ _ _ _ sp _ _ rfl rfl fun _ => rfl) (eval_pair_eq _ _ _
            (fsUpd_base_eval _ _ _ simP2 st' rfl rfl) rfl))
        ⟨⟨⟨hBaseInvUpd st' (by rw [hst']; cases opk <;> rfl), hSim.1.2⟩, hdkFgL, hNewCanon⟩, hNewSess⟩))
  · refine cds_bindV (queryPrimC_gdh_congr (eval_val msg0.2.1 rfl rfl)) fun pEph1 _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val s.2.2.2.2.2.2.2.2.1 rfl rfl)) fun pEph2 _ =>
      cds_iteC (!(pEph1 == pEph2)) rfl rfl (fun _ => hRetR rfl rfl) fun _ =>
      cds_bindV (queryPrimC_gdh_congr (eval_val (s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2,
          msg0.2.2.1) rfl rfl)) fun spqr? _ =>
      cds_caseOptV spqr? rfl rfl (fun _ => hRetR rfl rfl) fun spqr _ =>
      cds_iteC_eq (congrArg₂ (· && ·) (congrArg₂ (· && ·) (sameSaltKeyE_eval_congr _ _ _ _ _ _
          (eval_val spqr.2 rfl rfl) (eval_val s.2.2.2.2.2.2.2.2.2.1 rfl rfl))
        (eval_val (ad0 == s.2.2.2.2.2.2.2.2.2.2.2.1) rfl rfl)) (eval_val
            (msg0.2.2.2 == s.2.2.2.2.2.2.2.2.2.2.2.2.1) rfl rfl))
        (fun _ =>
          cds_bindV_pure_var (findHonestHC_gdh_elim P S F.K_on _ _ _ _ _ _ (eval_val st0 rfl rfl)
              (eval_val hdr0.1 rfl rfl)) (findHonestC_gdh_elim P S F.K_on _ _ _) fun sp =>
          cds_letV_eq (hStUpdEq (eval_val st0 rfl rfl) (eval_val ((x.1, (x.2.1,
              x.2.2.1)) :: st0.2.2.2.2.2.2.2.1) rfl rfl) (eval_val ((x.1, (x.2.1,
                  x.2.2.1)) :: st0.2.2.2.2.2.2.2.2.1) rfl rfl) (eval_val kc.2 rfl rfl)
              (eMap_eval_congr F.K_on _ _ _ _ _ _ (eval_val st0.2.2.2.2.1 rfl rfl) fun e => eval_val (if (decide
                  (e.1.1 = x.1) && (decide (e.1.2.1 = x.2.1) && decide (e.1.2.2 = x.2.2.1))) = true then (e.1, (e.2.1,
                      (e.2.2.1, true))) else e) rfl rfl)) fun st' hst' =>
          cds_ret_eval (optResp sp
              (aRecvUnfreshVal s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun _ => aRecvHonestVal),
              ((st', (fgL0, (rootL0, (raw0, (log0, (resp', pows0)))))), saux0))
            (by dsimp only [scrubRecvOut, scrubSim]; exact eval_pair_eq _ _ _ (eCaseOpt_eval_eq_optResp _ _ _ _ sp _ _ rfl rfl fun _ => rfl) (eval_pair_eq _ _ _ (fsUpd_base_eval _ _ _ simR1 st' rfl rfl) rfl))
            (eval_pair_eq _ _ _ (eCaseOpt_eval_eq_optResp _ _ _ _ sp _ _ rfl rfl fun _ => rfl) (eval_pair_eq _ _ _
                (fsUpd_base_eval _ _ _ simR2 st' rfl rfl) rfl))
            ⟨⟨⟨hBaseInvUpd st' (by rw [hst']; cases opk <;> rfl), hSim.1.2⟩, hSim.2.1, hSim.2.2⟩, hAux⟩)
        (fun _ => hRetR rfl rfl)

/-! ## 5. Atomic arm steps, `init`, `finish`, and `a1g2RecvKindProgH_elim` -/

private theorem a1gRecvLiftA1gArm_step {qTy : Ty pqAtomicSig} (P : Primitives)
    (armH arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
        (.prod authRespAtomicTy a1g2ShadowStTy))
    (qv : qTy.denote) (se : a1g2RecvShadowStTy.denote) (q : authQueryAtomicTy.denote)
    (hArm : AuthCoinDropRel (simA P (armH.eval (.cons qv (.cons (scrubA1gSt se.1) (.cons q .nil)))))
        (Prod.map id scrubA1gSt <$> simA P (arm.eval (.cons qv (.cons se.1 (.cons q .nil))))) ∧
      ∀ p ∈ support (simA P (arm.eval (.cons qv (.cons se.1 (.cons q .nil))))), A1gFullShadowInv P p.2) :
    AuthCoinDropRel (simA P ((a1gRecvLiftA1gArm armH).eval (.cons qv (.cons (scrubA1gRecvSt se) (.cons q .nil)))))
      (Prod.map id scrubA1gRecvSt <$> simA P ((a1gRecvLiftA1gArm arm).eval (.cons qv (.cons se (.cons q .nil))))) ∧
    ∀ p ∈ support (simA P ((a1gRecvLiftA1gArm arm).eval (.cons qv (.cons se (.cons q .nil))))), A1gRecvFullInv P p.2 := by
  have hEv : ∀ (a : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
      (s : a1g2ShadowStTy.denote) (e : (embedTy m5RecvExtraTy).denote),
      (a1gRecvLiftA1gArm a).eval (.cons qv (.cons (s, e) (.cons q .nil))) = (fun p => (p.1, (p.2,
          e))) <$> a.eval (.cons qv (.cons s (.cons q .nil))) :=
    fun a s e => by
      dsimp only [a1gRecvLiftA1gArm, Comp.eval, Expr.eval, Expr.v0, Expr.v1]; simp only [Env.get, pure_bind]
      rw [compRename_eval a (liftA1gArmRen (a := qTy) (b := a1g2ShadowStTy) (c := a1g2RecvShadowStTy)
          (d := authQueryAtomicTy))
        (.cons qv (.cons s (.cons q .nil))) (.cons s (.cons qv (.cons ((s, e) : a1g2RecvShadowStTy.denote)
            (.cons q .nil))))
        (fun {a} vr => by cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => nomatch vr),
        map_eq_bind_pure_comp]; rfl
  rcases se with ⟨s, e⟩; rw [hEv armH (scrubA1gSt s) e, hEv arm s e, simulateQ_map, simulateQ_map]
  exact ⟨by simpa only [Functor.map_map, Function.comp_def, Prod.map, id_eq] using hArm.1.map (fun p : (Ty.prod authRespAtomicTy a1g2ShadowStTy).denote => (p.1, (p.2, e))),
    fun p hp => by obtain ⟨p0, hp0, rfl⟩ := (mem_support_map_iff' _ _ _).mp hp; exact hArm.2 p0 hp0⟩

set_option maxHeartbeats 600000 in
private theorem a1gRecvArm_leg_step {P : Primitives} {qTy outTy : PT} (F : AuthKindFuels)
    (legH legC : CG [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy qTy))] outTy)
    (noneE : Expr pqAtomicOps [embedTy qTy, a1g2RecvShadowStTy, authQueryAtomicTy] authRespAtomicTy)
    (wrapE : Expr pqAtomicOps [embedTy outTy, embedTy qTy, a1g2RecvShadowStTy, authQueryAtomicTy]
        (.prod authRespAtomicTy a1g2RecvShadowStTy))
    (scrubOut : outTy.denote → outTy.denote) (Q : outTy.denote → Prop)
    (qv : (embedTy qTy).denote) (se : a1g2RecvShadowStTy.denote) (q : authQueryAtomicTy.denote) (hInv : A1gRecvFullInv P se)
    (hCore : CoinDropSupp scrubOut Q
      (simG P (legH.eval (.cons (scrubSim (projVal fgSimTy se.1.1.1.2), (projVal sessAuxLegTy (se.1.2.1, (se.1.2.2.1,
          (se.1.2.2.2.2.1, se.1.2.2.2.2.2.1))), (projVal m5RecvExtraTy se.2, projVal qTy qv))) .nil)))
      (simG P (legC.eval (.cons (projVal fgSimTy se.1.1.1.2, (projVal sessAuxLegTy (se.1.2.1, (se.1.2.2.1,
          (se.1.2.2.2.2.1, se.1.2.2.2.2.2.1))), (projVal m5RecvExtraTy se.2, projVal qTy qv))) .nil))))
    (hNone : ∀ qv s q, noneE.eval (.cons qv (.cons (scrubA1gRecvSt s) (.cons q .nil))) = noneE.eval (.cons qv (.cons s
        (.cons q .nil))))
    (hWrapScrub : ∀ w, wrapE.eval (.cons w (.cons qv (.cons (scrubA1gRecvSt se) (.cons q .nil)))) = wrapE.eval
        (.cons w (.cons qv (.cons se (.cons q .nil)))))
    (hComm : ∀ rL, wrapE.eval (.cons (embedVal outTy (scrubOut rL)) (.cons qv (.cons se (.cons q .nil)))) =
      Prod.map id scrubA1gRecvSt (wrapE.eval (.cons (embedVal outTy rL) (.cons qv (.cons se (.cons q .nil))))))
    (hPres : ∀ rL, Q rL → A1gRecvFullInv P (wrapE.eval (.cons (embedVal outTy rL) (.cons qv (.cons se
        (.cons q .nil))))).2) :
    let argE : Expr pqAtomicOps [embedTy qTy, a1g2RecvShadowStTy, authQueryAtomicTy] (embedTy (.prod fgSimTy
        (.prod sessAuxLegTy (.prod m5RecvExtraTy qTy)))) :=
      .pair (.snd (.fst (.fst (.fst .v1)))) (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))
    let mkArm (leg : CG [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy qTy))] outTy) :
        Comp pqAtomicOps pqAuthSigAndDdhIface [embedTy qTy, a1g2RecvShadowStTy,
            authQueryAtomicTy] (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
      .ite (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1))))) (.ret
          (.pair noneE .v1)) (.bind (liftGdh1 leg argE) (.ret wrapE))
    AuthCoinDropRel (simA P ((mkArm legH).eval (.cons qv (.cons (scrubA1gRecvSt se) (.cons q .nil)))))
      (Prod.map id scrubA1gRecvSt <$> simA P ((mkArm legC).eval (.cons qv (.cons se (.cons q .nil))))) ∧
    ∀ p ∈ support (simA P ((mkArm legC).eval (.cons qv (.cons se (.cons q .nil))))), A1gRecvFullInv P p.2 := by
  intro argE mkArm; rcases se with ⟨⟨⟨⟨pa, simA0⟩, sigB⟩, aux⟩, extraA⟩; dsimp only [mkArm, Comp.eval]
  have hGuard :
      (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1))))).eval
        (.cons qv (.cons (scrubA1gRecvSt ((((pa, simA0), sigB), aux), extraA)) (.cons q .nil))) =
      (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1))))).eval
        (.cons qv (.cons ((((pa, simA0), sigB), aux), extraA) (.cons q .nil))) :=
    a1gHaltGuard2E_scrub_eq F.K_on _ _ _ _ rfl rfl
  rw [hGuard]; split_ifs
  · rw [simulateQ_pure, simulateQ_pure, map_pure]
    exact ⟨by simp only [Expr.eval, Expr.v1, Env.get, Prod.map, id_eq, hNone]; exact .refl _,
      fun p hp => by rw [mem_support_pure_iff] at hp; subst hp; exact hInv⟩
  · rw [simulateQ_bind, simulateQ_bind]
    have hL1 : simA P ((liftGdh1 legH argE).eval (.cons qv (.cons (scrubA1gRecvSt ((((pa, simA0), sigB), aux),
        extraA)) (.cons q .nil)))) =
        embedVal _ <$> (liftGdhToSign (simG P (legH.eval (.cons (scrubSim (projVal fgSimTy simA0),
            (projVal sessAuxLegTy (aux.1, (aux.2.1, (aux.2.2.2.1, aux.2.2.2.2.1))), (projVal m5RecvExtraTy extraA,
                projVal qTy qv))) .nil))) : OracleComp (PrimBaseSpec + AuthSpecC) _) := by
      change simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 legH argE).eval _) = _
      rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim]
      simp only [argE, Expr.eval, Expr.v0, Expr.v1, Env.get, scrubA1gRecvSt, scrubA1gSt, auxSessSliceE]
      change embedVal _ <$> liftGdhToSign (simG P (legH.eval (.cons (projVal fgSimTy (scrubSimAtom simA0),
          _) .nil))) = _
      rw [projVal_scrubSimAtom]; rfl
    have hL2 : simA P ((liftGdh1 legC argE).eval (.cons qv (.cons ((((pa, simA0), sigB), aux), extraA)
        (.cons q .nil)))) =
        embedVal _ <$> (liftGdhToSign (simG P (legC.eval (.cons (projVal fgSimTy simA0, (projVal sessAuxLegTy (aux.1,
            (aux.2.1, (aux.2.2.2.1, aux.2.2.2.2.1))), (projVal m5RecvExtraTy extraA,
                projVal qTy qv))) .nil))) : OracleComp (PrimBaseSpec + AuthSpecC) _) := by
      change simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 legC argE).eval _) = _
      rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim]
      rfl
    rw [hL1, hL2]
    simp only [simulateQ_pure, hWrapScrub]
    let mH' : OracleComp (PrimBaseSpec + sigAndDdhSpec) outTy.denote :=
      liftGdhToSign (simG P (legH.eval (.cons (scrubSim (projVal fgSimTy simA0), (projVal sessAuxLegTy (aux.1,
          (aux.2.1, (aux.2.2.2.1, aux.2.2.2.2.1))), (projVal m5RecvExtraTy extraA, projVal qTy qv))) .nil)))
    let mC' : OracleComp (PrimBaseSpec + sigAndDdhSpec) outTy.denote :=
      liftGdhToSign (simG P (legC.eval (.cons (projVal fgSimTy simA0, (projVal sessAuxLegTy (aux.1, (aux.2.1,
          (aux.2.2.2.1, aux.2.2.2.2.1))), (projVal m5RecvExtraTy extraA, projVal qTy qv))) .nil)))
    let fW : (embedTy outTy).denote → (Ty.prod authRespAtomicTy a1g2RecvShadowStTy).denote :=
      fun w => wrapE.eval (.cons w (.cons qv (.cons ((((pa, simA0), sigB), aux), extraA) (.cons q .nil))))
    change AuthCoinDropRel ((embedVal outTy <$> mH') >>= fun w => pure (fW w))
        (Prod.map id scrubA1gRecvSt <$> ((embedVal outTy <$> mC') >>= fun w => pure (fW w))) ∧
      ∀ p ∈ support ((embedVal outTy <$> mC') >>= fun w => pure (fW w)), A1gRecvFullInv P p.2
    have hLiftRel : AuthCoinDropRel mH' (scrubOut <$> mC') := by
      have hM : (scrubOut <$> mC') =
          liftGdhToSign (scrubOut <$> simG P (legC.eval (.cons (projVal fgSimTy simA0, (projVal sessAuxLegTy (aux.1,
              (aux.2.1, (aux.2.2.2.1, aux.2.2.2.2.1))), (projVal m5RecvExtraTy extraA, projVal qTy qv))) .nil))) := by
        dsimp only [mC']; rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, liftGdhToSign_bind]; rfl
      rw [hM]; exact liftGdhToSign_coinDrop hCore.rel
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      refine .trans _ _ _ (hLiftRel.bind_left _) (.of_eq ?_)
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      exact congrArg (_ >>= ·) (funext fun rL => congrArg pure (hComm rL))
    · rw [mem_support_bind_iff] at hp; obtain ⟨w, hw, hp⟩ := hp; rw [mem_support_pure_iff] at hp; subst hp
      obtain ⟨rL, hrL, rfl⟩ := (mem_support_map_iff' _ _ _).mp hw
      exact hPres rL (hCore.supp rL (mem_support_liftGdhToSign hrL))

private theorem auxPutSessSliceE_eval {Γ : List (Ty pqAtomicSig)} (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (sauxE : Expr pqAtomicOps Γ (embedTy sessAuxLegTy)) (ρ : Env Γ) :
    (auxPutSessSliceE auxE sauxE).eval ρ =
      ((sauxE.eval ρ).1, ((sauxE.eval ρ).2.1, ((auxE.eval ρ).2.2.1,
        ((sauxE.eval ρ).2.2.1, ((sauxE.eval ρ).2.2.2, ((auxE.eval ρ).2.2.2.2.2.1, (auxE.eval ρ).2.2.2.2.2.2)))))) := rfl

attribute [local irreducible] liftGdh1 a1gHaltGuard2E auxSessSliceE auxPutSessSliceE
  fgM5RecvSendShadowLegCH fgM5RecvSendShadowLegC fgM5RecvShadowBH fgM5RecvShadowB

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem a1gRecvArm_sendH_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool) (qv : authSendQAtomicTy.denote) (se : a1g2RecvShadowStTy.denote)
    (q : authQueryAtomicTy.denote) (hInv : A1gRecvFullInv P se) :
    AuthCoinDropRel (simA P ((a1gRecvArm_sendH S F opk).eval (.cons qv (.cons (scrubA1gRecvSt se) (.cons q .nil)))))
      (Prod.map id scrubA1gRecvSt <$> simA P ((a1gRecvArm_send S F opk).eval (.cons qv (.cons se (.cons q .nil))))) ∧
    ∀ p ∈ support (simA P ((a1gRecvArm_send S F opk).eval (.cons qv (.cons se (.cons q .nil))))), A1gRecvFullInv P p.2 := by
  rcases se with ⟨⟨⟨⟨pa, simA0⟩, sigB⟩, aux⟩, extraA⟩; unfold a1gRecvArm_sendH a1gRecvArm_send
  exact a1gRecvArm_leg_step F (fgM5RecvSendShadowLegCH S F opk) (fgM5RecvSendShadowLegC S F opk)
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE
    (.pair (.fst .v0) (.pair (.pair (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0))) (.snd (.fst
        (.fst .v2))))
      (auxPutSessSliceE (.snd (.fst .v2)) (.fst (.snd (.snd .v0))))) (.snd (.snd (.snd .v0)))))
    scrubSendOut (fun r => AuthSimFullInv P r.2.1 ∧ AuxLegRootInv r.2.2.1) qv ((((pa, simA0), sigB), aux),
        extraA) q hInv
    (fgM5RecvSendShadowLeg_coinDrop_scrub hP S F opk _ _ _ _ hInv.2.1 hInv.2.2) (fun _ _ _ => rfl)
    (fun _ => by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, auxPutSessSliceE_eval, scrubA1gRecvSt, scrubA1gSt])
    (fun ⟨_, _, _, _⟩ => by
      simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, auxPutSessSliceE_eval, Prod.map, id_eq, scrubA1gRecvSt,
          scrubA1gSt, scrubSendOut]
      exact Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (scrubSimAtom_embedVal _).symm) rfl) rfl) rfl))
    (fun rL ⟨hS', hA'⟩ => ⟨hInv.1,
      by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, auxPutSessSliceE_eval]; change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy rL.2.1)); rw [projVal_embedVal]; exact hS',
      by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, auxPutSessSliceE_eval]; change ∀ se ∈ projVal (.list seqRootEntryTy) (embedVal (.list seqRootEntryTy) rL.2.2.1.2.2.1), _; rw [projVal_embedVal]; exact hA'⟩)

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem a1gRecvArm_recvH_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool) (qv : authRecvQAtomicTy.denote) (se : a1g2RecvShadowStTy.denote)
    (q : authQueryAtomicTy.denote) (hInv : A1gRecvFullInv P se) :
    AuthCoinDropRel (simA P ((a1gRecvArm_recvH S F opk).eval (.cons qv (.cons (scrubA1gRecvSt se) (.cons q .nil)))))
      (Prod.map id scrubA1gRecvSt <$> simA P ((a1gRecvArm_recv S F opk).eval (.cons qv (.cons se (.cons q .nil))))) ∧
    ∀ p ∈ support (simA P ((a1gRecvArm_recv S F opk).eval (.cons qv (.cons se (.cons q .nil))))), A1gRecvFullInv P p.2 := by
  rcases se with ⟨⟨⟨⟨pa, simA0⟩, sigB⟩, aux⟩, extraA⟩; unfold a1gRecvArm_recvH a1gRecvArm_recv
  exact a1gRecvArm_leg_step F (fgM5RecvShadowBH S F opk) (fgM5RecvShadowB S F opk)
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE
    (.pair (.fst .v0) (.pair (.pair (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0))) (.snd (.fst
        (.fst .v2))))
      (auxPutSessSliceE (.snd (.fst .v2)) (.snd (.snd .v0)))) (.snd .v2)))
    scrubRecvOut (fun r => AuthSimFullInv P r.2.1 ∧ AuxLegRootInv r.2.2) qv ((((pa, simA0), sigB), aux), extraA) q hInv
    (fgM5RecvShadowB_coinDrop_scrub hP S F opk _ _ _ _ hInv.2.1 hInv.2.2) (fun _ _ _ => rfl)
    (fun _ => by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, auxPutSessSliceE_eval, scrubA1gRecvSt, scrubA1gSt])
    (fun ⟨_, _, _⟩ => by
      simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, auxPutSessSliceE_eval, Prod.map, id_eq, scrubA1gRecvSt,
          scrubA1gSt, scrubRecvOut]
      exact Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (scrubSimAtom_embedVal _).symm) rfl) rfl) rfl))
    (fun rL ⟨hS', hA'⟩ => ⟨hInv.1,
      by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, auxPutSessSliceE_eval]; change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy rL.2.1)); rw [projVal_embedVal]; exact hS',
      by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, auxPutSessSliceE_eval]; change ∀ se ∈ projVal (.list seqRootEntryTy) (embedVal (.list seqRootEntryTy) rL.2.2.2.2.1), _; rw [projVal_embedVal]; exact hA'⟩)

private theorem a1g2RecvKindHandleH_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (b : QueryBudget) (se : a1g2RecvShadowStTy.denote) (t : AuthQuery S) (hInv : A1gRecvFullInv P se) :
    AuthCoinDropRel (simA P ((a1g2RecvKindHandleH S b).eval (.cons (scrubA1gRecvSt se) (.cons
        ((authCodec S).qenc t) .nil))))
      (Prod.map id scrubA1gRecvSt <$> simA P ((a1g2RecvKindHandle S b).eval (.cons se (.cons
          ((authCodec S).qenc t) .nil)))) ∧
    ∀ p ∈ support (simA P ((a1g2RecvKindHandle S b).eval (.cons se (.cons
        ((authCodec S).qenc t) .nil)))), A1gRecvFullInv P p.2 := by
  dsimp only [a1g2RecvKindHandleH, a1g2RecvKindHandle]
  rw [dispatchAuthQ_eval_qenc .v1 _ t rfl, dispatchAuthQ_eval_qenc .v1 _ t rfl]; dsimp only [dispatchAuthQEval]
  cases t with
  | initPrin u => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_initPrin_step_q P _ _ se.1 _ hInv)
  | corruptIK u => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_corrupt_step_q P _ _ se.1 _ hInv)
  | genSPK u j => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_genSPK_step_q hP _ _ se.1 _ hInv)
  | genOPK u j o => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_genOPK_step_q P _ _ se.1 _ hInv)
  | sendOPK u i bu m0 m1 => exact a1gRecvArm_sendH_step hP S _ true _ se _ hInv
  | sendNoOPK u i bu m0 m1 => exact a1gRecvArm_sendH_step hP S _ false _ se _ hInv
  | recvOPK k j o msg => exact a1gRecvArm_recvH_step hP S _ true _ se _ hInv
  | recvNoOPK k j o msg => exact a1gRecvArm_recvH_step hP S _ false _ se _ hInv
  | roQuery inp => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_ro_step_q P _ _ se.1 _ hInv)
  | roRootQuery rk dh => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_roRoot_step_q hP _ _ se.1 _ hInv)
  | revealDhSecrets => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_revealDh_step_q P _ _ se.1 _ hInv)
  | registerKey pk => exact a1gRecvLiftA1gArm_step P _ _ _ se _ (a1gArm_register_step_q P _ _ se.1 _ hInv)

private theorem a1g2RecvKindInit_inv (P : Primitives) (S : Setup) (b : QueryBudget)
    (x : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote) (hUV : (∃ u, x.1 = P.x25519Base u) ∧ (∃ v,
        x.2 = P.x25519Base v))
    (as : (Ty.prod .unit a1g2RecvShadowStTy).denote) (has : as ∈ support (simA P ((a1g2RecvKindInit S b).eval
        (.cons x .nil)))) :
    A1gRecvFullInv P as.2 ∧ scrubA1gRecvSt as.2 = as.2 := by
  have hRaw := mem_support_simulateQ (primElimL AuthSpecC P) _ has
  unfold a1g2RecvKindInit at hRaw; dsimp only [Comp.eval] at hRaw
  rw [mem_support_bind_iff] at hRaw; obtain ⟨r0, hr0, has⟩ := hRaw; rw [mem_support_pure_iff] at has; subst has
  obtain ⟨rL, hrL, rfl⟩ := mem_mapCompC (a1g2RecvInitDsl S b.q_total) hr0
  unfold a1g2RecvInitDsl at hrL; dsimp only [bindV, Comp.eval] at hrL
  rw [mem_support_bind_iff] at hrL; obtain ⟨r1, hr1, hrL⟩ := hrL; rw [mem_support_pure_iff] at hrL; subst hrL
  unfold fgInitRecv2Dsl at hr1; dsimp only [liftGdhComp, bindV, Comp.eval] at hr1
  rw [mem_support_bind_iff] at hr1
  obtain ⟨role, _, hr1⟩ := hr1
  rw [mem_support_bind_iff] at hr1
  obtain ⟨spk?, _, hr1⟩ := hr1
  rw [mem_support_bind_iff] at hr1; obtain ⟨secb, _, hr1⟩ := hr1; rw [mem_support_pure_iff] at hr1; subst hr1
  dsimp only [Expr.eval, Env.get, v, Var.vz, Var.vs]
  refine ⟨⟨by change AuthParamsBaseInv P (projVal a1gParams2Ty (embedVal a1gParams2Ty (x.1, (x.2, (role, spk?))))); rw [projVal_embedVal]; exact hUV,
    by change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy ((emptySimE (.litBool secb)).eval .nil))); rw [projVal_embedVal]
       exact ⟨by simp [AuthSimBaseInv, AuthBaseStInv, emptySimE, emptyAuthStE, Expr.eval],
         fun _ h => by simp [emptySimE, Expr.eval] at h, fun _ h => by simp [emptySimE, Expr.eval] at h⟩,
    fun _ h => nomatch h⟩, ?_⟩
  dsimp only [scrubA1gRecvSt, scrubA1gSt]
  have hSc : scrubSimAtom (embedVal fgSimTy ((emptySimE (.litBool secb)).eval .nil)) =
      embedVal fgSimTy ((emptySimE (.litBool secb)).eval .nil) := by rw [scrubSimAtom_embedVal, scrubSim_emptySimE]
  exact congrArg (fun z => ((((embedVal a1gParams2Ty (x.1, (x.2, (role, spk?))), z), _), _), _)) hSc

private theorem findMap2C_eval_congr {τ : PT} {Γ₁ Γ₂ Δ₁ Δ₂ : List PT}
    (pa₁ : Var Γ₁ a1gParams2Ty) [Ext Γ₁ Δ₁] (N : ℕ) (xs₁ : E Δ₁ (.list τ)) (f₁ : Var (τ :: .opt (B 32) :: Δ₁) τ → CG
        (τ :: .opt (B 32) :: Δ₁) (B 32)) (ρ₁ : Env Δ₁)
    (pa₂ : Var Γ₂ a1gParams2Ty) [Ext Γ₂ Δ₂] (xs₂ : E Δ₂ (.list τ)) (f₂ : Var (τ :: .opt (B 32) :: Δ₂) τ → CG
        (τ :: .opt (B 32) :: Δ₂) (B 32)) (ρ₂ : Env Δ₂)
    (hpa : (v pa₁).eval ρ₁ = (v pa₂).eval ρ₂) (hxs : xs₁.eval ρ₁ = xs₂.eval ρ₂)
    (hf : ∀ (x : τ.denote) (acc : Option Bytes), (f₁ .vz).eval (.cons x (.cons (t := .opt (B 32)) acc ρ₁)) =
        (f₂ .vz).eval (.cons x (.cons (t := .opt (B 32)) acc ρ₂))) :
    (findMap2C pa₁ N xs₁ f₁).eval ρ₁ = (findMap2C pa₂ N xs₂ f₂).eval ρ₂ := by
  unfold findMap2C; dsimp only [foldMV, Comp.foldBoundedM, Comp.eval]; rw [hxs]
  refine congrArg (fun g => _root_.ReductionDsl.foldML g none _) (funext fun x => funext fun acc => ?_)
  dsimp only [caseOptV, Comp.caseOptC, Comp.eval]; cases acc with
  | some y => rfl
  | none =>
    dsimp only [bindV, Comp.eval]; rw [hf x none]
    exact congrArg (_ >>= ·) (funext fun z => congrArg₂ (· >>= ·)
      (query_eval_congr_gen (I := pqGapDhIface) (.inr ())
        (.pair (pa2U (v pa₁)) (.pair (pa2V (v pa₁)) (v (.vz : Var (B 32 :: τ :: .opt (B 32) :: Δ₁) (B 32)))))
        (.pair (pa2U (v pa₂)) (.pair (pa2V (v pa₂)) (v (.vz : Var (B 32 :: τ :: .opt (B 32) :: Δ₂) (B 32)))))
        (.cons z (.cons x (.cons (t := .opt (B 32)) none ρ₁))) (.cons z (.cons x (.cons (t := .opt (B 32)) none ρ₂)))
        (by change (((v pa₁).eval ρ₁).1, (((v pa₁).eval ρ₁).2.1, z)) = _; rw [hpa]; rfl))
      (funext fun _ => rfl))

private theorem bindV_eval_congr_gdh {t α : PT} {Γ₁ Γ₂ : List PT}
    (c₁ : CG Γ₁ t) (k₁ : Var (t :: Γ₁) t → CG (t :: Γ₁) α) (ρ₁ : Env Γ₁)
    (c₂ : CG Γ₂ t) (k₂ : Var (t :: Γ₂) t → CG (t :: Γ₂) α) (ρ₂ : Env Γ₂)
    (hc : c₁.eval ρ₁ = c₂.eval ρ₂) (hk : ∀ x, (k₁ .zero).eval (.cons x ρ₁) = (k₂ .zero).eval (.cons x ρ₂)) :
    (bindV c₁ k₁).eval ρ₁ = (bindV c₂ k₂).eval ρ₂ := by dsimp only [bindV, Comp.eval]; rw [hc]; exact congrArg (_ >>= ·) (funext hk)

private theorem initSendRecDh1CandK_scrub_eq (F : AuthKindFuels) {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List PT}
    (sim₁ : Var Γ₁ fgSimTy) (spkPows₁ : Var Γ₂ (.list (.prod (B 32) (B 32)))) (rec₁ : Var Γ₃ (.prod .nat (B 32)))
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] (ρ₁ : Env Δ₁)
    (sim₂ : Var Γ₁' fgSimTy) (spkPows₂ : Var Γ₂' (.list (.prod (B 32) (B 32)))) (rec₂ : Var Γ₃' (.prod .nat (B 32)))
    [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂] (ρ₂ : Env Δ₂)
    (hsim : (v sim₁).eval ρ₁ = scrubSim ((v sim₂).eval ρ₂)) (hsp : (v spkPows₁).eval ρ₁ = (v spkPows₂).eval ρ₂)
    (hrec : (v rec₁).eval ρ₁ = (v rec₂).eval ρ₂) :
    (initSendRecDh1CandK F sim₁ spkPows₁ rec₁).eval ρ₁ = (initSendRecDh1CandK F sim₂ spkPows₂ rec₂).eval ρ₂ := by
  unfold initSendRecDh1CandK; dsimp only [bindV, Comp.eval]
  rw [queryPrimC_eval_congr PTag.pow8 (.snd (v rec₁)) (.snd (v rec₂)) ρ₁ ρ₂ (by simp only [Expr.eval, hrec])]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  have hBase : ((v sim₁).eval ρ₁).1 = ((v sim₂).eval ρ₂).1 := by rw [hsim]; rfl
  have hPows : ((v sim₁).eval ρ₁).2.2.2.2.2.2 = ((v sim₂).eval ρ₂).2.2.2.2.2.2 := by rw [hsim]; rfl
  have hSpkSk :
      (eCaseOpt (eFind F.M_dh (v spkPows₁) fun e => .boolAnd (.boolNot (bytesEmpty (.fst (v e)))) (.bytesBeq (.snd
          (v e)) (v (Var.vz : Var (B 32 :: Δ₁) (B 32)))))
        (eCaseOpt (eFind F.K_on (fsPows (v sim₁)) fun e => .bytesBeq (.snd (v e)) (v (Var.vz : Var (B 32 :: Δ₁) (B 32))))
          (.litBytes 32 []) fun e => .fst (v e))
        fun e => .fst (v e)).eval (Env.cons w ρ₁) =
      (eCaseOpt (eFind F.M_dh (v spkPows₂) fun e => .boolAnd (.boolNot (bytesEmpty (.fst (v e)))) (.bytesBeq (.snd
          (v e)) (v (Var.vz : Var (B 32 :: Δ₂) (B 32)))))
        (eCaseOpt (eFind F.K_on (fsPows (v sim₂)) fun e => .bytesBeq (.snd (v e)) (v (Var.vz : Var (B 32 :: Δ₂) (B 32))))
          (.litBytes 32 []) fun e => .fst (v e))
        fun e => .fst (v e)).eval (Env.cons w ρ₂) :=
    eCaseOpt_eval_congr _ _ _ _ _ _ _ _
      (eFind_eval_congr F.M_dh _ _ _ _ (Env.cons w ρ₁) (Env.cons w ρ₂)
          (by dsimp only [v, Expr.eval, Env.get, Ext.step_wk]; exact hsp) fun _ => rfl)
      (eCaseOpt_eval_congr _ _ _ _ _ _ _ _
        (eFind_eval_congr F.K_on _ _ _ _ (Env.cons w ρ₁) (Env.cons w ρ₂)
            (by dsimp only [fsPows, v, Expr.eval, Env.get, Ext.step_wk]; exact hPows) fun _ => rfl)
        rfl fun _ => rfl)
      fun _ => rfl
  rw [letV_eval_eq, letV_eval_eq, hSpkSk]
  set spkSk0 := (eCaseOpt (eFind F.M_dh (v spkPows₂) fun e => .boolAnd (.boolNot (bytesEmpty (.fst (v e)))) (.bytesBeq
      (.snd (v e)) (v (Var.vz : Var (B 32 :: Δ₂) (B 32)))))
      (eCaseOpt (eFind F.K_on (fsPows (v sim₂)) fun e => .bytesBeq (.snd (v e)) (v (Var.vz : Var (B 32 :: Δ₂) (B 32))))
        (.litBytes 32 []) fun e => .fst (v e))
      fun e => .fst (v e)).eval (Env.cons w ρ₂)
  have hIkPk :
      (eCaseOpt (eFind F.K_on (stPrin (fsBase (v sim₁))) fun e => natEq (.fst (v e)) (.fst (v rec₁)))
        (.litBytes 32 []) fun e => peIkAPk (.snd (v e))).eval (Env.cons spkSk0 (Env.cons w ρ₁)) =
      (eCaseOpt (eFind F.K_on (stPrin (fsBase (v sim₂))) fun e => natEq (.fst (v e)) (.fst (v rec₂)))
        (.litBytes 32 []) fun e => peIkAPk (.snd (v e))).eval (Env.cons spkSk0 (Env.cons w ρ₂)) :=
    eCaseOpt_eval_congr _ _ _ _ _ _ _ _
      (eFind_eval_congr F.K_on _ _ _ _ (Env.cons spkSk0 (Env.cons w ρ₁)) (Env.cons spkSk0 (Env.cons w ρ₂))
        (by dsimp only [stPrin, fsBase, v, Expr.eval, Env.get, Ext.step_wk]; exact congrArg (·.2.2.1) hBase)
        fun x => by dsimp only [natEq, v, Expr.eval, Env.get, Ext.step_wk, Var.zero]; change decide (x.1 = ((v rec₁).eval ρ₁).1) = decide (x.1 = ((v rec₂).eval ρ₂).1); rw [hrec])
      rfl fun _ => rfl
  rw [letV_eval_eq, letV_eval_eq, hIkPk]
  exact queryPrimC_eval_congr PTag.x25519 _ _ _ _ rfl

private theorem respCand2C_scrub_eq (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List PT}
    (sim₁ : Var Γ₁ fgSimTy) (r₁ : Var Γ₂ respRecTy) [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] (pk₁ : E Δ₁ (B 32)) (ρ₁ : Env Δ₁)
    (sim₂ : Var Γ₁' fgSimTy) (r₂ : Var Γ₂' respRecTy) [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] (pk₂ : E Δ₂ (B 32)) (ρ₂ : Env Δ₂)
    (hsim : (v sim₁).eval ρ₁ = scrubSim ((v sim₂).eval ρ₂)) (hr : (v r₁).eval ρ₁ =
        (v r₂).eval ρ₂) (hpk : pk₁.eval ρ₁ = pk₂.eval ρ₂) :
    (respCand2C S K sim₁ r₁ pk₁).eval ρ₁ = (respCand2C S K sim₂ r₂ pk₂).eval ρ₂ := by
  unfold respCand2C; refine queryPrimC_eval_congr PTag.x25519 _ _ ρ₁ ρ₂ (Prod.ext ?_ hpk)
  have hBase : ((v sim₁).eval ρ₁).1 = ((v sim₂).eval ρ₂).1 := by rw [hsim]; rfl
  exact eCaseOpt_eval_congr _ _ _ _ _ _ _ _ (eFind_eval_congr (min K S.N_dh) _ _ _ _ _ _
      (by dsimp only [stSpks, fsBase, Expr.eval]; rw [hBase]) fun x => by
    dsimp only [nat2Eq, natEq, Expr.eval, Env.get, Ext.wk, v, Var.vz, Var.zero]
    change (decide (x.1.1 = ((v r₁).eval ρ₁).1.1) && decide (x.1.2 =
        ((v r₁).eval ρ₁).1.2)) = _; rw [hr]; rfl) rfl fun _ => rfl

private theorem fgExtractM5RecvK_scrub_eq (S : Setup) (F : AuthKindFuels)
    (pa : a1gParams2Ty.denote) (sim : fgSimTy.denote) (sendRecs : List (ℕ × Bytes)) :
    (fgExtractM5RecvK S F).eval (.cons ((pa, scrubSim sim), sendRecs) .nil) =
      (fgExtractM5RecvK S F).eval (.cons ((pa, sim), sendRecs) .nil) := by
  rcases sim with ⟨st0, fgL0, rootL0, raw0, log0, resp0, pows0⟩
  set sim2 : fgSimTy.denote := (st0, (fgL0, (rootL0, (raw0, (log0, (resp0, pows0))))))
  set sim1 : fgSimTy.denote := (st0, (fgL0, (rootL0.map scrubRootEntry, (raw0, (log0, (resp0, pows0))))))
  unfold fgExtractM5RecvK; rw [letV_eval_eq, letV_eval_eq, letV_eval_eq, letV_eval_eq, letV_eval_eq, letV_eval_eq]
  refine bindV_eval_congr_gdh _ _ _ _ _ _ (query_eval_congr_gen (I := pqGapDhIface) (.inl PTag.pow8) _ _ _ _
      (eval_val pa.1 rfl rfl)) fun powU => ?_
  refine caseOptV_eval_congr _ _ _ _ _ _ _ _
    (eFind_eval_congr F.K_on _ _ _ _ _ _ (eval_val pows0 rfl rfl) fun e => eval_val (e.2 == powU) rfl rfl)
    ?_ fun hit => query_eval_congr_gen (I := pqGapDhIface) (.inl PTag.x25519) _ _ _ _ (eval_val (hit.1, pa.2.1) rfl rfl)
  refine bindV_eval_congr_gdh _ _ _ _ _ _ (by
      unfold logScan2C
      dsimp only [findMV, Comp.findBoundedM, Comp.eval, eMap, fsLog, Expr.eval, Env.get, v, Var.vz, Var.vs]
      exact congrArg (fun f => _root_.ReductionDsl.findML f _) (funext fun z => query_eval_congr_gen
          (I := pqGapDhIface) (.inr ()) _ _ _ _ rfl)) fun f => ?_
  refine caseOptV_eval_congr _ _ _ _ _ _ _ _ (eval_val f rfl rfl) ?_ fun z => congrArg pure (eval_val z rfl rfl)
  refine bindV_eval_congr_gdh _ _ _ _ _ _ (by
      dsimp only [mapMV, Comp.mapBoundedM, Comp.eval]
      exact congrArg₂ (fun g l => _root_.ReductionDsl.mapML g (List.take F.M_dh l))
        (funext fun sb => bindV_eval_congr_gdh _ _ _ _ _ _ (query_eval_congr_gen (I := pqGapDhIface)
            (.inl PTag.pow8) _ _ _ _ (eval_val sb.2.2.1 rfl rfl)) fun w => congrArg pure (eval_val (sb.2.1,
                w) rfl rfl))
        (eval_val st0.2.2.2.1 rfl rfl)) fun spkPows => ?_
  refine bindV_eval_congr_gdh _ _ _ _ _ _
    (findMap2C_eval_congr _ F.M_dh _ _ _ _ _ _ _ (eval_val pa rfl rfl) (eval_val sendRecs rfl rfl)
      fun rec acc => initSendRecDh1CandK_scrub_eq F _ _ _ _ _ _ _ _ rfl (eval_val spkPows rfl rfl) (eval_val rec rfl rfl)) fun f2 => ?_
  refine caseOptV_eval_congr _ _ _ _ _ _ _ _ (eval_val f2 rfl rfl) ?_ fun z => congrArg pure (eval_val z rfl rfl)
  refine bindV_eval_congr_gdh _ _ _ _ _ _
    (findMap2C_eval_congr _ F.M_sess _ _ _ _ _ _ _ (eval_val pa rfl rfl) (eval_val resp0 rfl rfl)
      fun r acc => respCand2C_scrub_eq S F.K_on _ _ _ _ _ _ _ _ rfl (eval_val r rfl rfl) (eval_val r.2.1 rfl rfl)) fun f3 => ?_
  exact congrArg pure (eCaseOpt_eval_congr _ _ _ _ _ _ _ _ (eval_val f3 rfl rfl) (eval_val
      (List.replicate 32 0) rfl rfl) fun z => eval_val z rfl rfl)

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
  costedReduction_auth_elim_scrub S P (a1g2RecvKindInit S b) (a1g2RecvKindHandleH S b) (a1g2RecvKindHandle S b)
    (a1g2RecvKindFinish S b) scrubA1gRecvSt (A1gRecvFullInv P) A x
    (a1g2RecvKindInit_inv P S b x hUV) (a1g2RecvKindHandleH_step hP S b) fun se bOut => by
      unfold a1g2RecvKindFinish; rw [liftGdh1_eval, liftGdh1_eval]
      dsimp only [Expr.eval, Expr.v0, Env.get, scrubA1gRecvSt, scrubA1gSt]
      change embedVal _ <$> liftGdhToSign ((fgExtractM5RecvK S _).eval (.cons ((projVal a1gParams2Ty se.1.1.1.1,
          projVal fgSimTy (scrubSimAtom se.1.1.1.2)), projVal (.list (.prod .nat (B 32))) se.2.2) .nil)) = _
      rw [projVal_scrubSimAtom, fgExtractM5RecvK_scrub_eq]; rfl

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHRefine
