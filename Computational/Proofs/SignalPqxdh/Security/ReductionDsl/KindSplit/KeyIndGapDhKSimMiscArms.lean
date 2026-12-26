/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.StepSim
import Computational.Proofs.GameHop.ReductionDsl.SupportWP
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndCore
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKem
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigProg
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigEval

/-!
# State-Growing Non-Session Step Simulation for Shadow-Indexed `KeyInd` Gap-DH

Proves the `KeyIndStepSim` obligations for the four state-growing non-session, non-RO query arms
(`initPrin`, `genSPK`, `genOPK`, `registerKey`) across `gdhShadowHandle2Atomic`,
`sigKeyInd1KeyKindAtomicProg`, and `fgKeyInd1KeyGapDhKindAtomicProg`.
-/

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimMiscArms

public section

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface pqAtomicSig pqAtomicOps pqKeyIndCodec)
open _root_.SignalPqxdh (Bytes Setup QueryBudget KeyIndQuery)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.Sig1Key (embedGdhSigDdh)
open _root_.SignalPqxdh.Costed (PB)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqChalIface pqPrimIface pqGapDhIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle pqSamplers ChallengerOracle B U32 keyIndQenc
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  PT Ext v letV bindV caseOptV caseSumV eFind eAny findMV anyMV
  Ext.wk Ext.step_wk' Ext.refl_wk' Env.get_zero' Env.get_succ'
  keyIndStateTy keyIndQueryTy keyIndRespTy paramsTy params2Ty simTy gdhState2Ty
  paU paV paUp paPrinFlag paPrinIdx paSpkIdx paOpkMode paOpkIdx
  pa2V pa2SpkTarget pa2OpkMode pa2OpkTarget pa2Mk
  smBase smFgL smRaw smLog smPows smMk smUpd
  stSecb stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb stRo stAdv stMk stUpd
  corruptB testB revealB revealSpkB
  rNone rInitPrin rBundle rPk
  wrapBase2 wrapSim2
  initPrinGdh2B genSpkGdh2B genOpkGdh2B initiateGdh2B acceptOpkGdh2B acceptNoOpkGdhB
  finishAcceptGdhC roParsedC roRawFallbackC registerGdhB gdhHandle2
  s1Fg s1Base s1Target s1Pk s1Budget s1Forgery s1Mk s1Upd sig1KeyTargetGenSpkB
  peSecIKAsign peIkAPk sbMk buMk natEq nat2Eq nat3Eq isSomeE eCaseOpt eLet eLet2 litB u32OfNat encEC encKEM
  sBytes32 sRandom64 sDrKey96 qX25519 qX25519Base qPow8 qIsCanonical qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps gPrim liftBase s1Prim qSigDdhSign liftGdhToSigDdh liftGdhToSigDdh_eval
  renamePair embedGdhSigDdh_bind embedGdhSigDdh_pure
  findHonestC isGameSpkC isGameOpkC resolveSigPkC honestPeerC checkProvC partnerC
  koskSenderOkPowsC koskBundleOkPowsC lookupSpkSkC chooseRespRandC chooseInitRandC
  mkSecretPosC mkPairPosC computePosC computeOptPosInitC fgPatchC
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_eval liftGdhToSign_pure liftGdhToSign_bind
  mem_support_liftGdhToSign pullEnv_twoVarRen renameComp renameComp_eval sigChalQ_dsl
)
open Computational.Proofs.ReductionDsl.StepSim (bumpPred bind_congr_support)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal projVal_embedVal embedVal_projVal embedEnv
  mapComp mapComp_eval liftKeyIndHandle liftKeyIndHandle_eval
  tlGapDhKeyInd tlSigDdhKeyInd keyIndUnsupportedPrimW
)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  optNatMatchesE sig1KeyActiveStTy gdh1KeyActiveStateTy saTP saInner
  sig1KeyActiveInitPrinB sig1KeyActiveInitiateCheckC sig1KeyActivePreDispatchC sig1KeyActiveHandleC
  callGdhActiveHandle initPrin1KeyActiveGdhB genSpkGdhActiveB
  genSpk1KeyActiveGdhB genOpkActiveGdhB initiateActiveGdhB initiateGdhActiveInnerB gdh1KeyActiveHandle
  sigKeyInd1KeyActiveAtomicProg fgKeyInd1KeyGapDhActiveAtomicProg
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  finPairToNatE finTripleToNatE
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  keyIndKFuelsOfBudget fgShadowAtomicTy
)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  liftSigDdhNoFgArm
  sigKindInitPrinLeg sigKindGenSpkLeg sigWrapGdh2NoFgLeg sig1KeyKindHandleC
  gdhKindInitPrinLeg gdhKindGenSpkLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg gdh1KeyKindHandleC
  sig1KeyActiveInitPrinB_unsupported sig1KeyTargetGenSpkB_unsupported
  extract1KeyActiveC_unsupported initPrin1KeyActiveGdhB_unsupported
  genSpk1KeyActiveGdhB_unsupported genOpkActiveGdhB_unsupported
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  keyIndSimBounds keyIndSimPred keyIndSimPred_zero_iff_kind keyIndSimPred_one_iff_kind
  fixSent beq_fixSent_of_le_mOn
  stPrinList stSpksList stOpksList stSessList stRespsList stUsedOList stUsedNList stKybList stAdvList
  BaseOnlineLenInv dispatchKeyIndQ_eval runAt2_eval
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase (
  forgetSig1KeyActiveK forgetGdh1KeyActiveK
  GdhSimInv Sig1KeyActiveSimInv Gdh1KeyActiveSimInv KeyIndStepSim
  entryMatchesC_unsupported_zero
)

section Arms

set_option allowUnsafeReducibility true
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.sigAndDdhSpec
  _root_.SignalPqxdh.sigOracleSpec
  _root_.SignalPqxdh.gapDhOracleSpec
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqSamplers
  sigKeyInd1KeyActiveAtomicProg
  fgKeyInd1KeyGapDhActiveAtomicProg
  _root_.ReductionDsl.CostedReduction.σ
  Env.get

private abbrev E := Expr pqxdhOps
private abbrev C {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T) := Comp pqxdhOps I

private theorem bumpPred_online_0 {S : Setup} {c : Fin 3 → ℕ} {t : KeyIndQuery S} (hOn : keyIndQueryKind t = 0) :
    bumpPred (keyIndSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, keyIndSimPred_zero_iff_kind, hOn]

private theorem bumpPred_online_1 {S : Setup} {c : Fin 3 → ℕ} {t : KeyIndQuery S} (hOn : keyIndQueryKind t = 0) :
    bumpPred (keyIndSimPred S) c t 1 = c 1 := by simp [bumpPred, keyIndSimPred_one_iff_kind, hOn]

private theorem bumpPred_online_2 {S : Setup} {c : Fin 3 → ℕ} {t : KeyIndQuery S} :
    bumpPred (keyIndSimPred S) c t 2 = c 2 + 1 := by simp [bumpPred, keyIndSimPred]

private theorem BaseOnlineLenInv.upd_online {S : Setup} {c : Fin 3 → ℕ} {t : KeyIndQuery S}
    {bSt bSt' : keyIndStateTy.denote} (hInv : BaseOnlineLenInv c bSt) (hOn : keyIndQueryKind t = 0)
    (hPrin : (stPrinList bSt').length ≤ (stPrinList bSt).length + 1)
    (hSpks : (stSpksList bSt').length ≤ (stSpksList bSt).length + 1)
    (hOpks : (stOpksList bSt').length ≤ (stOpksList bSt).length + 1)
    (hSess : (stSessList bSt').length ≤ (stSessList bSt).length)
    (hResps : (stRespsList bSt').length ≤ (stRespsList bSt).length)
    (hUsedO : (stUsedOList bSt').length ≤ (stUsedOList bSt).length)
    (hUsedN : (stUsedNList bSt').length ≤ (stUsedNList bSt).length)
    (hKyb : (stKybList bSt').length ≤ (stKybList bSt).length)
    (hAdv : (stAdvList bSt').length ≤ (stAdvList bSt).length + 1) :
    BaseOnlineLenInv (bumpPred (keyIndSimPred S) c t) bSt' := by
  have := bumpPred_online_0 (c := c) hOn; have := bumpPred_online_1 (c := c) hOn
  have := bumpPred_online_2 (S := S) (c := c) (t := t)
  have := hInv.prin_le; have := hInv.spks_le; have := hInv.opks_le
  have := hInv.sess_le; have := hInv.resps_le; have := hInv.usedO_le
  have := hInv.usedN_le; have := hInv.kyb_le; have := hInv.adv_le; have := hInv.counts_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem GdhSimInv.upd_online_base_pows {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ}
    {t : KeyIndQuery S} {sm sm' : simTy.denote} {sh : fgShadowAtomicTy.denote}
    (hInv : GdhSimInv S b c (embedVal simTy sm, sh)) (hOn : keyIndQueryKind t = 0)
    (hBase : BaseOnlineLenInv (bumpPred (keyIndSimPred S) c t) sm'.1)
    (hFgL : sm'.2.1 = sm.2.1) (hRaw : sm'.2.2.1 = sm.2.2.1) (hLog : sm'.2.2.2.1 = sm.2.2.2.1)
    (hPows : sm'.2.2.2.2.length ≤ sm.2.2.2.2.length + 1) :
    GdhSimInv S b (bumpPred (keyIndSimPred S) c t) (embedVal simTy sm', sh) := by
  have h0 := bumpPred_online_0 (c := c) hOn
  have h1 := bumpPred_online_1 (c := c) hOn
  have hProj : projVal keyIndStateTy (embedVal simTy sm').1 = sm'.1 := congrArg Prod.fst (projVal_embedVal simTy sm')
  have hFgEq : (embedVal simTy sm').2.1 = (embedVal simTy sm).2.1 := congrArg (List.map _) hFgL
  have hRawEq : (embedVal simTy sm').2.2.1 = (embedVal simTy sm).2.2.1 := congrArg (List.map _) hRaw
  have hLogEq : (embedVal simTy sm').2.2.2.1 = (embedVal simTy sm).2.2.2.1 := congrArg (List.map _) hLog
  have hPowsOld : sm.2.2.2.2.length ≤ c 0 := by simpa [embedVal] using hInv.pows_len
  obtain ⟨tagged, hRel, hWf, hRoLe⟩ := hInv.fg_shadow
  exact ⟨hProj ▸ hBase, Nat.le_trans hInv.fg_sess_le (by omega), ⟨tagged, hFgEq ▸ hRel, hWf, h1 ▸ hRoLe⟩,
    by rw [hRawEq, h1]; exact hInv.raw_len, hRawEq ▸ hInv.raw_shadow, by rw [hLogEq, h1]; exact hInv.log_len,
    by rw [h0]; simpa [embedVal] using Nat.le_trans hPows (Nat.add_le_add_right hPowsOld 1)⟩

private theorem baseOnlineLenInv_of_gdhSimInv {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ}
    {sm : simTy.denote} {sh : fgShadowAtomicTy.denote} (hInv : GdhSimInv S b c (embedVal simTy sm, sh)) :
    BaseOnlineLenInv c sm.1 :=
  (congrArg Prod.fst (projVal_embedVal simTy sm)) ▸ hInv.online_len

private theorem c0_le_kOn {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ} {bSt : keyIndStateTy.denote}
    (hBase : BaseOnlineLenInv c bSt) (hB : ∀ j, c j ≤ keyIndSimBounds b j) :
    c 0 ≤ (keyIndKFuelsOfBudget S b).kOn := by
  have := hB 0; have := hB 2; have := hBase.counts_eq; dsimp only [keyIndSimBounds, keyIndKFuelsOfBudget] at *; omega

private theorem gdhSimInv_unchanged_online {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ}
    {t : KeyIndQuery S} {sm : simTy.denote} {sh : fgShadowAtomicTy.denote}
    (hInv : GdhSimInv S b c (embedVal simTy sm, sh)) (hOn : keyIndQueryKind t = 0) :
    GdhSimInv S b (bumpPred (keyIndSimPred S) c t) (embedVal simTy sm, sh) :=
  GdhSimInv.upd_online_base_pows hInv hOn
    (BaseOnlineLenInv.upd_online (baseOnlineLenInv_of_gdhSimInv hInv) hOn (Nat.le_succ _) (Nat.le_succ _)
      (Nat.le_succ _) le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _)) rfl rfl rfl (Nat.le_succ _)

@[local simp] private theorem liftBase_queries' {Ch : ChallengerOracle}
    (w : (pqChalIface Ch).Tag → ℕ) (ws : (pqChalIface Ch).smp.Samp → ℕ) {Γ : List PT} {τ : PT}
    (c : C pqPrimIface Γ τ) :
    (liftBase (C := Ch) c).queries w ws = Comp.queries (I := pqPrimIface) (fun g => w (.inl g)) ws c := by
  induction c <;> simp_all [liftBase, Comp.queries]

@[local simp] private theorem liftGdhToSigDdh_unsup {Γ : List PT} {t : PT} (c : C pqGapDhIface Γ t) :
    (liftGdhToSigDdh c).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = c.queries tlGapDhKeyInd.unsupportedW (fun _ => 0) := by
  induction c with | query g _ => (rcases g with _ | ⟨⟩ <;> rfl) | sample _ _ => rfl | _ => simp_all [liftGdhToSigDdh, Comp.queries]

@[local simp] private theorem liftGdhComp_unsup {Γ : List PT} {t : PT} (c : C pqGapDhIface Γ t) :
    (liftGdhComp c).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = c.queries tlGapDhKeyInd.unsupportedW (fun _ => 0) := by
  induction c with | query g _ => (rcases g with _ | ⟨⟩ <;> rfl) | sample _ _ => rfl | _ => simp_all [liftGdhComp,
      Comp.queries]

@[local simp] private theorem renameComp_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List PT} {t : PT} (ρ : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.Ren Γ Δ) (c : C I Γ t),
      (renameComp ρ c).queries w ws = c.queries w ws := by
  intro _ Δ _ ρ c; induction c generalizing Δ <;> simp_all [renameComp, Comp.queries]

@[local simp] private theorem wrapBase2_unsup {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (c : C pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) :
    (wrapBase2 pa sm c).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = c.queries keyIndUnsupportedPrimW (fun _ => 0) := by
  simp [wrapBase2, gPrim, bindV, Comp.queries, tlGapDhKeyInd]; rfl

@[local simp] private theorem wrapSim2_unsup {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty) (c : C pqGapDhIface Δ (.prod keyIndRespTy simTy)) :
    (wrapSim2 pa c).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = c.queries tlGapDhKeyInd.unsupportedW (fun _ => 0) := by
  simp [wrapSim2, bindV, Comp.queries]

@[local simp] private theorem gdhHandle2_unsupported (S : Setup) (K : Nat) :
    (gdhHandle2 S K).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhHandle2, wrapBase2_unsup, wrapSim2_unsup, entryMatchesC_unsupported_zero,
    initPrinGdh2B, genSpkGdh2B, genOpkGdh2B, initiateGdh2B, acceptOpkGdh2B, acceptNoOpkGdhB, finishAcceptGdhC,
    corruptB, testB, roParsedC, roRawFallbackC, revealB, registerGdhB, revealSpkB, gPrim,
    chooseInitRandC, chooseRespRandC, lookupSpkSkC, computePosC, mkPairPosC, fgPatchC, findHonestC, honestPeerC,
    checkProvC, koskBundleOkPowsC, koskSenderOkPowsC, computeOptPosInitC, mkSecretPosC, isGameSpkC, isGameOpkC,
    resolveSigPkC, partnerC, findMV, anyMV, liftBase_queries', letV, bindV, caseOptV, caseSumV, Comp.queries]
  simp [sBytes32, sRandom64, sDrKey96, qX25519, qX25519Base, qPow8, qIsCanonical, qSigPkGen, qSigSign, qSigVerify,
    qKemKeyGen, qKemEncaps, qKemDecaps, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

local macro "close_misc_unsup" : tactic => `(tactic| (
  simp only [sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, sig1KeyActiveInitiateCheckC,
    sigKindInitPrinLeg, sigKindGenSpkLeg, sigWrapGdh2NoFgLeg,
    gdh1KeyActiveHandle, callGdhActiveHandle, gdhWrapDelegNoFgLeg,
    initiateActiveGdhB, initiateGdhActiveInnerB,
    sig1KeyActiveInitPrinB_unsupported, sig1KeyTargetGenSpkB_unsupported, extract1KeyActiveC_unsupported,
    initPrin1KeyActiveGdhB_unsupported, genSpk1KeyActiveGdhB_unsupported, genOpkActiveGdhB_unsupported,
    genSpkGdh2B, genOpkGdh2B, registerGdhB,
    _root_.ReductionDsl.Comp.rename_queries, renameComp_queries,
    liftGdhToSigDdh_unsup, liftGdhComp_unsup, wrapSim2_unsup, gdhHandle2_unsupported,
    entryMatchesC_unsupported_zero, gPrim, s1Prim, chooseInitRandC, lookupSpkSkC, computePosC, mkPairPosC,
    fgPatchC, findHonestC, honestPeerC, checkProvC, koskBundleOkPowsC, computeOptPosInitC, mkSecretPosC,
    isGameSpkC, isGameOpkC, resolveSigPkC, partnerC, findMV, anyMV, liftBase_queries',
    letV, bindV, caseOptV, caseSumV, Comp.queries]
  simp [sBytes32, sRandom64, sDrKey96, qX25519, qX25519Base, qPow8, qIsCanonical, qSigSign, qSigVerify,
    qKemKeyGen, qKemEncaps, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]))

private theorem genSpkGdh2B_inv {S : Setup} {b : QueryBudget} {K : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {pa : Var Γ₁ params2Ty} {sm : Var Γ₂ simTy} {bSt : Var Γ₃ keyIndStateTy} {x : Var Γ₄ (.prod .nat .nat)}
    {env : Env Δ} {c : Fin 3 → ℕ} {t : KeyIndQuery S} {smVal : simTy.denote} {sh : fgShadowAtomicTy.denote}
    (hSm : (v sm).eval env = smVal) (hBSt : (v bSt).eval env = smVal.1)
    (hInv : GdhSimInv S b c (embedVal simTy smVal, sh)) (hOn : keyIndQueryKind t = 0)
    {p : (keyIndRespTy.prod simTy).denote} (hp : p ∈ support ((genSpkGdh2B K pa sm bSt x).eval env)) :
    GdhSimInv S b (bumpPred (keyIndSimPred S) c t) (embedVal simTy p.2, sh) := by
  have hBase := baseOnlineLenInv_of_gdhSimInv hInv
  unfold genSpkGdh2B at hp; simp only [caseOptV, Comp.eval] at hp
  split_ifs at hp
  · simp only [mem_support_pure_iff, Expr.eval] at hp; rw [hp, hSm]; exact gdhSimInv_unchanged_online hInv hOn
  · cases hFind : (eFind K (stPrin (v bSt)) fun p => natEq (.fst (v p)) (.fst (v x))).eval env with
    | none =>
      rw [hFind] at hp
      simp only [mem_support_pure_iff, Expr.eval] at hp
      rw [hp, hSm]
      exact gdhSimInv_unchanged_online hInv hOn
    | some _ =>
      rw [hFind] at hp
      simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
      simp only [v, Expr.eval] at hSm hBSt
      refine GdhSimInv.upd_online_base_pows hInv hOn ?_ ?_ ?_ ?_ ?_
      · refine BaseOnlineLenInv.upd_online hBase hOn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [smUpd, smMk, stUpd, stMk, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN,
            stKyb, stAdv, smFgL, smRaw, smLog, smPows, stPrinList, stSpksList, stOpksList, stSessList,
            stRespsList, stUsedOList, stUsedNList, stKybList, stAdvList, v, Ext.step_wk', Ext.refl_wk',
            Env.get_succ', Expr.eval, hBSt, List.length_cons, Nat.le_refl, Nat.le_succ]
      all_goals
        simp only [smUpd, smMk, smFgL, smRaw, smLog, smPows, v, Ext.step_wk', Ext.refl_wk', Env.get_succ',
          Expr.eval, hSm, Nat.le_succ]

private theorem registerGdhB_inv {S : Setup} {b : QueryBudget} {Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {sm : Var Γ₂ simTy} {bSt : Var Γ₃ keyIndStateTy} {sk : Var Γ₄ (B 32)} {env : Env Δ}
    {c : Fin 3 → ℕ} {t : KeyIndQuery S} {smVal : simTy.denote} {sh : fgShadowAtomicTy.denote}
    (hSm : (v sm).eval env = smVal) (hBSt : (v bSt).eval env = smVal.1)
    (hInv : GdhSimInv S b c (embedVal simTy smVal, sh)) (hOn : keyIndQueryKind t = 0)
    {p : (keyIndRespTy.prod simTy).denote} (hp : p ∈ support ((registerGdhB sm bSt sk).eval env)) :
    GdhSimInv S b (bumpPred (keyIndSimPred S) c t) (embedVal simTy p.2, sh) := by
  have hBase := baseOnlineLenInv_of_gdhSimInv hInv
  unfold registerGdhB at hp; simp only [Comp.eval] at hp
  split_ifs at hp
  · simp only [mem_support_pure_iff, Expr.eval] at hp; rw [hp, hSm]; exact gdhSimInv_unchanged_online hInv hOn
  · simp only [bindV, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hp
    rcases hp with ⟨_, _, _, _, rfl⟩; simp only [v, Expr.eval] at hSm hBSt
    refine GdhSimInv.upd_online_base_pows hInv hOn ?_ ?_ ?_ ?_ ?_
    · refine BaseOnlineLenInv.upd_online hBase hOn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [smUpd, smMk, stUpd, stMk, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN,
          stKyb, stAdv, smFgL, smRaw, smLog, smPows, stPrinList, stSpksList, stOpksList, stSessList,
          stRespsList, stUsedOList, stUsedNList, stKybList, stAdvList, v, Ext.step_wk', Ext.refl_wk',
          Env.get_succ', Expr.eval, hBSt, List.length_cons, Nat.le_refl, Nat.le_succ]
    all_goals
      simp only [smUpd, smMk, smFgL, smRaw, smLog, smPows, v, Ext.step_wk', Ext.refl_wk', Env.get_succ',
        Expr.eval, hSm, List.length_cons, Nat.le_refl]

private theorem liftGdhToSigDdh_comp_rename :
    ∀ {Γ : List PT} {t : PT} (c : C pqGapDhIface Γ t) {Δ : List PT} (ξ : ∀ {τ}, Var Γ τ → Var Δ τ),
      liftGdhToSigDdh (c.rename ξ) = (liftGdhToSigDdh c).rename ξ := by
  intro _ _ c; induction c with
  | query g _ => intro _ _; rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => intro _ _; rfl
  | _ => intro _ _; simp_all [liftGdhToSigDdh, Comp.rename]

private theorem decide_eq_fixSent_of_le_mOn {S : Setup} {b : QueryBudget} {len n : ℕ}
    (hLen : len ≤ min b.q_on b.q_total) : decide (len = n) = decide (len = fixSent S b n) := by
  simpa [beq_iff_eq] using beq_fixSent_of_le_mOn (S := S) (b := b) (n := n) hLen

private theorem smUpd_base_eval {Γ : List PT} (sm : E Γ simTy) (base : E Γ keyIndStateTy) (ρ : Env Γ) :
    (smUpd sm (base := base)).eval ρ = (base.eval ρ, (sm.eval ρ).2) := rfl

private def optNatMatchesVal (tp? : Option ℕ) (u : ℕ) : Bool :=
  match tp? with | none => false | some tp => decide (u = tp)

private theorem optNatMatchesE_eval {Γ : List PT} (tpOpt : E Γ (.opt .nat)) (u : E Γ .nat) (ρ : Env Γ) :
    (optNatMatchesE tpOpt u).eval ρ = optNatMatchesVal (tpOpt.eval ρ) (u.eval ρ) := by
  simp only [optNatMatchesE, eLet2, eLet, eCaseOpt, natEq, Expr.eval, v, Ext.wk, Env.get_zero', Env.get_succ']
  cases tpOpt.eval ρ <;> rfl

private def evalSDBytes32 := (liftGdhComp (gPrim (sBytes32 (Γ := [])))).eval .nil
private def evalSDRandom64 := (liftGdhComp (gPrim (sRandom64 (Γ := [])))).eval .nil
private def litB32_nil : Bytes := (litB (Γ := []) 32 []).eval .nil
private def evalSDX25519Base (x : Bytes) := (liftGdhComp (gPrim (qX25519Base (Γ := [B 32])
    (.var .zero)))).eval (.cons x .nil)
private def evalSDKemKeyGen (seed : Bytes) := (liftGdhComp (gPrim (qKemKeyGen (Γ := [B 64])
    (.var .zero)))).eval (.cons seed .nil)
private def evalSDSigSign (m : ℕ+) (arg : (Ty.prod (B 32) (.prod (B m) (B 64))).denote) :=
  (liftGdhComp (gPrim (qSigSign m (Γ := [.prod (B 32) (.prod (B m) (B 64))]) (.var .zero)))).eval (.cons arg .nil)
private def evalSDSigChal (m : ℕ+) (msg : Bytes) := (sigChalQ_dsl m (Γ := [B m]) (.var .zero)).eval (.cons msg .nil)
private def evalS1Bytes32 := (s1Prim (sBytes32 (Γ := []))).eval .nil
private def evalS1Random64 := (s1Prim (sRandom64 (Γ := []))).eval .nil
private def evalS1X25519Base (x : Bytes) := (s1Prim (qX25519Base (Γ := [B 32]) (.var .zero))).eval (.cons x .nil)
private def evalS1KemKeyGen (seed : Bytes) := (s1Prim (qKemKeyGen (Γ := [B 64]) (.var .zero))).eval (.cons seed .nil)
private def evalQSigDdhSign (m : ℕ+) (msg : Bytes) := (qSigDdhSign m (Γ := [B m]) (.var .zero)).eval (.cons msg .nil)

private theorem eval_litB32_nil {Γ : List PT} (ρ : Env Γ) : (litB 32 []).eval ρ = litB32_nil := rfl
private theorem eval_liftGdhComp_sBytes32 {Γ : List PT} (ρ : Env Γ) : (liftGdhComp (gPrim (sBytes32
    (Γ := Γ)))).eval ρ = evalSDBytes32 := rfl
private theorem eval_liftGdhComp_sRandom64 {Γ : List PT} (ρ : Env Γ) : (liftGdhComp (gPrim (sRandom64
    (Γ := Γ)))).eval ρ = evalSDRandom64 := rfl
private theorem eval_liftGdhComp_qX25519Base {Γ : List PT} (e : E Γ (B 32)) (ρ : Env Γ) : (liftGdhComp (gPrim
    (qX25519Base e))).eval ρ = evalSDX25519Base (e.eval ρ) := rfl
private theorem eval_liftGdhComp_qKemKeyGen {Γ : List PT} (e : E Γ (B 64)) (ρ : Env Γ) : (liftGdhComp (gPrim
    (qKemKeyGen e))).eval ρ = evalSDKemKeyGen (e.eval ρ) := rfl
private theorem eval_liftGdhComp_qSigSign (m : ℕ+) {Γ : List PT} (e : E Γ (.prod (B 32) (.prod (B m)
    (B 64)))) (ρ : Env Γ) : (liftGdhComp (gPrim (qSigSign m e))).eval ρ = evalSDSigSign m (e.eval ρ) := rfl
private theorem eval_sigChalQ_dsl (m : ℕ+) {Γ : List PT} (e : E Γ
    (B m)) (ρ : Env Γ) : (sigChalQ_dsl m e).eval ρ = evalSDSigChal m (e.eval ρ) := rfl
private theorem eval_liftGdhToSigDdh_sBytes32 {Γ : List PT} (ρ : Env Γ) : (liftGdhToSigDdh (gPrim (sBytes32
    (Γ := Γ)))).eval ρ = evalSDBytes32 := rfl
private theorem eval_liftGdhToSigDdh_sRandom64 {Γ : List PT} (ρ : Env Γ) : (liftGdhToSigDdh (gPrim (sRandom64
    (Γ := Γ)))).eval ρ = evalSDRandom64 := rfl
private theorem eval_liftGdhToSigDdh_qX25519Base {Γ : List PT} (e : E Γ (B 32)) (ρ : Env Γ) : (liftGdhToSigDdh (gPrim
    (qX25519Base e))).eval ρ = evalSDX25519Base (e.eval ρ) := rfl
private theorem eval_liftGdhToSigDdh_qKemKeyGen {Γ : List PT} (e : E Γ (B 64)) (ρ : Env Γ) : (liftGdhToSigDdh (gPrim
    (qKemKeyGen e))).eval ρ = evalSDKemKeyGen (e.eval ρ) := rfl
private theorem eval_liftGdhToSigDdh_qSigSign (m : ℕ+) {Γ : List PT} (e : E Γ (.prod (B 32) (.prod (B m)
    (B 64)))) (ρ : Env Γ) : (liftGdhToSigDdh (gPrim (qSigSign m e))).eval ρ = evalSDSigSign m (e.eval ρ) := rfl
private theorem eval_s1Prim_sBytes32 {Γ : List PT} (ρ : Env Γ) : (s1Prim (sBytes32 (Γ := Γ))).eval ρ = evalS1Bytes32 := rfl
private theorem eval_s1Prim_sRandom64 {Γ : List PT} (ρ : Env Γ) : (s1Prim (sRandom64
    (Γ := Γ))).eval ρ = evalS1Random64 := rfl
private theorem eval_s1Prim_qX25519Base {Γ : List PT} (e : E Γ (B 32)) (ρ : Env Γ) : (s1Prim
    (qX25519Base e)).eval ρ = evalS1X25519Base (e.eval ρ) := rfl
private theorem eval_s1Prim_qKemKeyGen {Γ : List PT} (e : E Γ (B 64)) (ρ : Env Γ) : (s1Prim
    (qKemKeyGen e)).eval ρ = evalS1KemKeyGen (e.eval ρ) := rfl
private theorem eval_qSigDdhSign (m : ℕ+) {Γ : List PT} (e : E Γ
    (B m)) (ρ : Env Γ) : (qSigDdhSign m e).eval ρ = evalQSigDdhSign m (e.eval ρ) := rfl

private theorem registerGdhB_eval_eq {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (sm : Var Γ₁ simTy) (bSt : Var Γ₂ keyIndStateTy) (sk : Var Γ₃ (B 32)) (env : Env Δ) :
    (registerGdhB sm bSt sk).eval env =
      (registerGdhB (.zero : Var [simTy, keyIndStateTy, B 32] simTy)
        (.succ .zero : Var [simTy, keyIndStateTy, B 32] keyIndStateTy)
        (.succ (.succ .zero) : Var [simTy, keyIndStateTy, B 32] (B 32))).eval
        (.cons ((v sm).eval env) (.cons ((v bSt).eval env) (.cons (t := B 32) ((v sk).eval env) .nil))) := by
  simp [registerGdhB, bindV, smUpd, smMk, stUpd, stMk, stSecb, stPrin, stSpks, stOpks, stSess, stResps,
    stUsedO, stUsedN, stKyb, stRo, stAdv, smFgL, smRaw, smLog, smPows, rPk, rNone, gPrim, qX25519Base, qPow8,
    Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ', Comp.eval, Expr.eval, v]

private theorem mem_support_embedGdhSigDdh {α : Type}
    (oa : OracleComp _root_.SignalPqxdh.Security.FgGapDh.GdhSimSpec α) (y : α) :
    y ∈ support (embedGdhSigDdh oa) ↔ y ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp only [embedGdhSigDdh_pure, support_pure, iff_self]
  | query_bind q _ ih =>
    rcases q with pq | dq <;> (
      change y ∈ support (liftM (OracleSpec.query
          (spec := _root_.SignalPqxdh.Security.Sig1Key.SigDdhSimSpec) _) >>= _) ↔ _
      simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]; exact exists_congr fun u => ih u)

private def fixSigLeg (S : Setup) (b : QueryBudget) (st : sig1KeyActiveStTy.denote) : sig1KeyActiveStTy.denote :=
  (st.1, (st.2.1, (fixSent S b st.2.2.1, st.2.2.2)))

private def fixParamsLeg (S : Setup) (b : QueryBudget) (pa : paramsTy.denote) : paramsTy.denote :=
  let (u, (vPk, (up, (pf, (pi, (df, (ei, (si, (om, (oi, md)))))))))) := pa
  (u, (vPk, (up, (pf, (fixSent S b pi, (df, (fixSent S b ei, (fixSent S b si, (om, (fixSent S b oi, md))))))))))

private def fixGdhLeg (S : Setup) (b : QueryBudget) (stA : gdh1KeyActiveStateTy.denote) : gdh1KeyActiveStateTy.denote :=
  (((fixParamsLeg S b stA.1.1.1, stA.1.1.2), stA.1.2), stA.2)

private theorem sigDdhNoFg_step (S : Setup) (b : QueryBudget) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (forget : (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote → (embedTy stTy).denote)
    (inv : (Fin 3 → ℕ) → (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote → Prop)
    (kindHandle : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface
      [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q]
      (.prod (pqKeyIndCodec S).R (.prod (embedTy stTy) fgShadowAtomicTy)))
    (oldHandle : C pqSigAndDdhIface [stTy, keyIndQueryTy] (.prod keyIndRespTy stTy))
    (fixLeg : stTy.denote → stTy.denote) (hOldUnsup : oldHandle.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hForget : ∀ st sh, forget (embedVal stTy st, sh) = embedVal stTy (fixLeg st))
    (t : KeyIndQuery S) (pay : PayAtomic.denote) (payLeg : qPayTy.denote)
    (payE : Expr pqAtomicOps (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
        (embedTy qPayTy))
    (arm : C pqSigAndDdhIface [stTy, qPayTy] (.prod keyIndRespTy stTy))
    (hUnsup : arm.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hDispK : ∀ s', kindHandle.eval (.cons s' (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      (liftSigDdhNoFgArm S payE arm).eval (.cons pay (.cons s' (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    (hPayE : ∀ s', payE.eval (.cons pay (.cons s' (.cons ((pqKeyIndCodec S).qenc t) .nil))) = embedVal qPayTy payLeg)
    (hSim : ∀ c st sh, (∀ j, c j ≤ keyIndSimBounds b j) → inv c (embedVal stTy st, sh) →
      ((fun r => (r.1, fixLeg r.2)) <$> arm.eval (.cons st (.cons payLeg .nil))) =
      oldHandle.eval (.cons (fixLeg st) (.cons (keyIndQenc (S := S) t) .nil)))
    (hInvStep : ∀ c st sh r, (∀ j, c j ≤ keyIndSimBounds b j) → inv c (embedVal stTy st, sh) →
      r ∈ support (arm.eval (.cons st (.cons payLeg .nil))) → inv (bumpPred (keyIndSimPred S) c t) (embedVal stTy r.2,
          sh)) :
    KeyIndStepSim S b forget inv kindHandle (liftKeyIndHandle tlSigDdhKeyInd S oldHandle) t := by
  intro c ⟨stAt, sh⟩ hB _ hInv
  have hs1 : stAt = embedVal stTy (projVal stTy stAt) := (embedVal_projVal stTy stAt).symm
  rw [hs1] at hInv ⊢; generalize projVal stTy stAt = st at hInv ⊢
  have hArmEval : (liftSigDdhNoFgArm S payE arm).eval (.cons pay (.cons (embedVal stTy st, sh) (.cons
      ((pqKeyIndCodec S).qenc t) .nil))) =
      (fun v0 => (v0.1, (v0.2, sh))) <$> (embedVal (.prod keyIndRespTy stTy) <$> arm.eval (.cons st
          (.cons payLeg .nil))) := by
    unfold liftSigDdhNoFgArm
    simp only [Comp.eval, runAt2_eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get, hPayE _, map_eq_bind_pure_comp,
        Function.comp_def]
    have hEnv : (Env.cons (embedVal stTy st) (.cons (embedVal qPayTy payLeg) .nil) : Env [embedTy stTy,
        embedTy qPayTy]) =
        embedEnv (.cons st (.cons payLeg .nil) : Env [stTy, qPayTy]) := rfl
    rw [hEnv, mapComp_eval tlSigDdhKeyInd arm hUnsup]; simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [hDispK _, hArmEval]
  refine ⟨?_, fun p hp => ?_⟩
  · rw [Functor.map_map, Functor.map_map, hForget,
        liftKeyIndHandle_eval tlSigDdhKeyInd S oldHandle hOldUnsup (fixLeg st) t]
    change _ = embedVal (.prod keyIndRespTy stTy) <$> oldHandle.eval (.cons (fixLeg st) (.cons (keyIndQenc
        (S := S) t) .nil))
    rw [← hSim c st sh hB hInv, Functor.map_map]
    exact congrArg (· <$> arm.eval (.cons st (.cons payLeg .nil))) (funext fun r => by
      change (embedVal keyIndRespTy r.1, forget (embedVal stTy r.2, sh)) = _; rw [hForget]; rfl)
  · simp only [map_eq_bind_pure_comp, Function.comp_def, mem_support_bind_iff, mem_support_pure_iff] at hp
    rcases hp with ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact hInvStep c st sh r hB hInv hr

private theorem sigNoFg_step (S : Setup) (b : QueryBudget) (t : KeyIndQuery S) {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (pay : PayAtomic.denote) (payLeg : qPayTy.denote)
    (payE : Expr pqAtomicOps (PayAtomic :: [.prod (embedTy sig1KeyActiveStTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
        (embedTy qPayTy))
    (arm : C pqSigAndDdhIface [sig1KeyActiveStTy, qPayTy] (.prod keyIndRespTy sig1KeyActiveStTy))
    (hUnsup : arm.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hDispK : ∀ s', (sig1KeyKindHandleC S b).eval (.cons s' (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      (liftSigDdhNoFgArm S payE arm).eval (.cons pay (.cons s' (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    (hPayE : ∀ s', payE.eval (.cons pay (.cons s' (.cons ((pqKeyIndCodec S).qenc t) .nil))) = embedVal qPayTy payLeg)
    (hSim : ∀ c st sh, (∀ j, c j ≤ keyIndSimBounds b j) → GdhSimInv S b c (embedVal simTy st.2.1, sh) →
      ((fun r => (r.1, fixSigLeg S b r.2)) <$> arm.eval (.cons st (.cons payLeg .nil))) =
      (sig1KeyActiveHandleC S b.q_total).eval (.cons (fixSigLeg S b st) (.cons (keyIndQenc (S := S) t) .nil)))
    (hInvStep : ∀ c st sh r, (∀ j, c j ≤ keyIndSimBounds b j) → GdhSimInv S b c (embedVal simTy st.2.1, sh) →
      r ∈ support (arm.eval (.cons st (.cons payLeg .nil))) → GdhSimInv S b (bumpPred
          (keyIndSimPred S) c t) (embedVal simTy r.2.2.1, sh)) :
    KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle t :=
  sigDdhNoFg_step S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
    (sig1KeyKindHandleC S b) (sig1KeyActiveHandleC S b.q_total) (fixSigLeg S b)
    (by close_misc_unsup) (fun ⟨_, _, _, _⟩ _ => rfl) t pay payLeg payE arm hUnsup hDispK hPayE hSim hInvStep

private theorem gdhNoFg_step (S : Setup) (b : QueryBudget) (t : KeyIndQuery S) {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (pay : PayAtomic.denote) (payLeg : qPayTy.denote)
    (payE : Expr pqAtomicOps (PayAtomic :: [.prod (embedTy gdh1KeyActiveStateTy) fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : C pqSigAndDdhIface [gdh1KeyActiveStateTy, qPayTy] (.prod keyIndRespTy gdh1KeyActiveStateTy))
    (hUnsup : arm.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hDispK : ∀ s', (gdh1KeyKindHandleC S b).eval (.cons s' (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      (liftSigDdhNoFgArm S payE arm).eval (.cons pay (.cons s' (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    (hPayE : ∀ s', payE.eval (.cons pay (.cons s' (.cons ((pqKeyIndCodec S).qenc t) .nil))) = embedVal qPayTy payLeg)
    (hSim : ∀ c st sh, (∀ j, c j ≤ keyIndSimBounds b j) → Gdh1KeyActiveSimInv S b c (embedVal gdh1KeyActiveStateTy st,
        sh) →
      ((fun r => (r.1, fixGdhLeg S b r.2)) <$> arm.eval (.cons st (.cons payLeg .nil))) =
      (gdh1KeyActiveHandle S b.q_total).eval (.cons (fixGdhLeg S b st) (.cons (keyIndQenc (S := S) t) .nil)))
    (hInvStep : ∀ c st sh r, (∀ j, c j ≤ keyIndSimBounds b j) → Gdh1KeyActiveSimInv S b c
        (embedVal gdh1KeyActiveStateTy st, sh) →
      r ∈ support (arm.eval (.cons st (.cons payLeg .nil))) →
      Gdh1KeyActiveSimInv S b (bumpPred (keyIndSimPred S) c t) (embedVal gdh1KeyActiveStateTy r.2, sh)) :
    KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle t :=
  sigDdhNoFg_step S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
    (gdh1KeyKindHandleC S b) (gdh1KeyActiveHandle S b.q_total) (fixGdhLeg S b)
    (by close_misc_unsup) (fun ⟨⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩, _, _⟩ _ => rfl)
    t pay payLeg payE arm hUnsup hDispK hPayE hSim hInvStep

theorem sigKeyInd1KeyKindAtomicProg_hStep_initPrin (S : Setup) (b : QueryBudget) (u : Fin S.N_id) :
    KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle (.initPrin u) := by
  let f := keyIndKFuelsOfBudget S b
  refine sigNoFg_step S b (.initPrin u) u u.val (aop (.finVal S.N_id) .v0) (sigKindInitPrinLeg f.kOn)
    (by close_misc_unsup) (fun s' => by unfold sig1KeyKindHandleC; exact dispatchKeyIndQ_eval S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' (.initPrin u))
    (fun _ => rfl) ?_ ?_
  · intro c ⟨tp?, sm, ord, pk, sigB, fg?⟩ sh hB hInv
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv
    have hLenK : sm.1.2.1.length ≤ f.kOn := Nat.le_trans hBase.prin_le (c0_le_kOn (S := S) hBase hB)
    have hTakeK := List.take_of_length_le hLenK
    have hTakeQ := List.take_of_length_le (Nat.le_trans hLenK (Nat.min_le_right _ _))
    have hBeq : decide (sm.1.2.1.length = ord) = decide (sm.1.2.1.length = fixSent S b ord) :=
      decide_eq_fixSent_of_le_mOn (S := S) (b := b) (n := ord) (Nat.le_trans hBase.prin_le (hB 0))
    cases fg? with
    | some _ =>
      simp only [sigKindInitPrinLeg, sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, fixSigLeg, saInner, s1Forgery,
        isSomeE, rNone, bindV, caseSumV, v, Ext.wk, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ',
        Comp.eval, Expr.eval, ite_true, pure_bind, map_pure]
    | none =>
      simp only [sigKindInitPrinLeg, sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, sig1KeyActiveInitPrinB,
        fixSigLeg, keyIndQenc, saInner, saTP, s1Fg, s1Base, smBase, s1Target, s1Pk, s1Budget, s1Forgery, s1Upd, s1Mk,
        smUpd_base_eval, stPrin, eAny, rNone, rInitPrin, isSomeE, natEq, eval_litB32_nil, eval_s1Prim_sBytes32,
        eval_s1Prim_qX25519Base, letV, bindV, caseSumV, v, Ext.wk, Ext.step_wk', Ext.refl_wk', Comp.eval, Expr.eval,
        Env.get, hTakeK, hTakeQ, hBeq, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_def]
      cases List.any sm.1.2.1 (fun x => decide (x.1 = u.val)) <;> simp only [Bool.false_eq_true, ↓reduceIte,
          bind_assoc, pure_bind]
  · intro c ⟨tp?, sm, ord, pk, sigB, fg?⟩ sh r hB hInv hr
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv
    have hTakeK : sm.1.2.1.take f.kOn = sm.1.2.1 :=
      List.take_of_length_le (Nat.le_trans hBase.prin_le (c0_le_kOn (S := S) hBase hB))
    cases fg? with
    | some _ =>
      simp only [sigKindInitPrinLeg, saInner, s1Forgery, isSomeE, v, Ext.wk, Env.get_zero', Comp.eval, Expr.eval,
        ↓reduceIte, mem_support_pure_iff] at hr
      rw [hr]; exact gdhSimInv_unchanged_online hInv rfl
    | none =>
      simp only [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, saInner, saTP, s1Fg, s1Base, smBase, s1Target, s1Pk,
        s1Budget, s1Forgery, s1Upd, s1Mk, smUpd_base_eval, stPrin, eAny, isSomeE, natEq, eval_s1Prim_sBytes32,
        eval_s1Prim_qX25519Base, letV, bindV, v, Ext.wk, Ext.step_wk', Ext.refl_wk', Comp.eval, Expr.eval, Env.get,
        hTakeK, Bool.false_eq_true, ↓reduceIte, pure_bind] at hr
      cases hDup : List.any sm.1.2.1 (fun x => decide (x.1 = u.val)) <;> simp only [hDup, Bool.false_eq_true,
          ↓reduceIte] at hr
      · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr; rcases hr with ⟨_, _, _, _, rfl⟩
        exact GdhSimInv.upd_online_base_pows hInv rfl
          (BaseOnlineLenInv.upd_online hBase rfl le_rfl (Nat.le_succ _)
              (Nat.le_succ _) le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _))
          rfl rfl rfl (Nat.le_succ _)
      · rw [mem_support_pure_iff] at hr; rw [hr]; exact gdhSimInv_unchanged_online hInv rfl

theorem sigKeyInd1KeyKindAtomicProg_hStep_genSPK (S : Setup) (b : QueryBudget)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle (.genSPK u j) := by
  let f := keyIndKFuelsOfBudget S b
  refine sigNoFg_step S b (.genSPK u j) (u, j) (u.val, j.val) (finPairToNatE S.N_id S.N_recv .v0)
    (sigKindGenSpkLeg f.kOn) (by close_misc_unsup)
    (fun s' => by unfold sig1KeyKindHandleC; exact dispatchKeyIndQ_eval S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' (.genSPK u j))
    (fun _ => rfl) ?_ ?_
  · intro c ⟨tp?, sm, ord, pk, sigB, fg?⟩ sh hB hInv
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv
    have hPrinLen : sm.1.2.1.length ≤ f.kOn := Nat.le_trans hBase.prin_le (c0_le_kOn (S := S) hBase hB)
    have hSpksLen : sm.1.2.2.1.length ≤ f.kOn := Nat.le_trans hBase.spks_le (c0_le_kOn (S := S) hBase hB)
    have hTakePrinK := List.take_of_length_le hPrinLen
    have hTakePrinQ := List.take_of_length_le (Nat.le_trans hPrinLen (Nat.min_le_right _ _))
    have hTakeSpksK := List.take_of_length_le hSpksLen
    have hTakeSpksQ := List.take_of_length_le (Nat.le_trans hSpksLen (Nat.min_le_right _ _))
    cases fg? with
    | some _ =>
      simp only [sigKindGenSpkLeg, sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, fixSigLeg, saInner, s1Forgery,
        isSomeE, rNone, bindV, caseSumV, v, Ext.wk, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ',
        Comp.eval, Expr.eval, ite_true, pure_bind, map_pure]
    | none =>
      cases hMatch : optNatMatchesVal tp? u.val
      · simp only [sigKindGenSpkLeg, sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, fixSigLeg, keyIndQenc,
          optNatMatchesE_eval, hMatch, rNone, rBundle, peSecIKAsign, peIkAPk, sbMk, buMk, u32OfNat, encEC, encKEM,
          isSomeE, eCaseOpt, renamePair, _root_.ReductionDsl.Env.ofRename, liftGdhToSigDdh_comp_rename,
          _root_.ReductionDsl.Comp.rename_eval, gdhHandle2, wrapSim2, genSpkGdh2B, liftGdhToSigDdh,
          s1Forgery, saInner, saTP, s1Pk, s1Fg, s1Upd, s1Mk, s1Target, s1Budget, smBase, stSpks, stPrin,
          pa2SpkTarget, pa2V, pa2Mk, natEq, nat2Eq, eval_litB32_nil, smUpd_base_eval,
          eval_liftGdhToSigDdh_sBytes32, eval_liftGdhToSigDdh_sRandom64, eval_liftGdhToSigDdh_qX25519Base,
          eval_liftGdhToSigDdh_qKemKeyGen, eval_liftGdhToSigDdh_qSigSign, caseOptV, letV, bindV, caseSumV, eAny, eFind,
          Comp.eval, Expr.eval, Env.get, v, Ext.wk, Ext.refl_wk', Ext.step_wk', hTakeSpksK, hTakeSpksQ, hTakePrinK, hTakePrinQ,
          Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        cases List.any sm.1.2.2.1 (fun x => decide (x.1.1 = u.val) && decide (x.1.2 = j.val))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases List.find? (fun x => decide (x.1 = u.val)) sm.1.2.1
          · simp only [pure_bind]
          · simp only [bind_assoc, pure_bind]; (iterate 8 refine bind_congr_support _ _ _ fun _ _ => ?_); rfl
        · simp only [↓reduceIte, pure_bind]
      · simp only [sigKindGenSpkLeg, sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, sig1KeyTargetGenSpkB, fixSigLeg,
          keyIndQenc, optNatMatchesE_eval, hMatch, rNone, rBundle, peIkAPk, sbMk, buMk, u32OfNat, encEC, encKEM, isSomeE,
          s1Forgery, saInner, saTP, s1Pk, s1Fg, s1Base, smBase, s1Upd, s1Mk, s1Target, s1Budget, stSpks, stPrin,
          smUpd_base_eval, natEq, nat2Eq, eval_s1Prim_sBytes32, eval_s1Prim_sRandom64, eval_s1Prim_qX25519Base,
          eval_s1Prim_qKemKeyGen, caseOptV, letV, bindV, caseSumV, eAny, eFind, Comp.eval, Expr.eval, Env.get, v,
          Ext.wk, Ext.refl_wk', Ext.step_wk', hTakeSpksK, hTakeSpksQ, hTakePrinK, hTakePrinQ,
          Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        cases List.any sm.1.2.2.1 (fun x => decide (x.1.1 = u.val) && decide (x.1.2 = j.val))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases List.find? (fun x => decide (x.1 = u.val)) sm.1.2.1
          · simp only [pure_bind]
          · cases decide (sigB = 0)
            · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc,
                  pure_bind]; (iterate 6 refine bind_congr_support _ _ _ fun _ _ => ?_); rfl
            · simp only [↓reduceIte, pure_bind]
        · simp only [↓reduceIte, pure_bind]
  · intro c ⟨tp?, sm, ord, pk, sigB, fg?⟩ sh r hB hInv hr
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv
    have hTakePrinK : sm.1.2.1.take f.kOn = sm.1.2.1 :=
      List.take_of_length_le (Nat.le_trans hBase.prin_le (c0_le_kOn (S := S) hBase hB))
    have hTakeSpksK : sm.1.2.2.1.take f.kOn = sm.1.2.2.1 :=
      List.take_of_length_le (Nat.le_trans hBase.spks_le (c0_le_kOn (S := S) hBase hB))
    cases fg? with
    | some _ =>
      simp only [sigKindGenSpkLeg, saInner, s1Forgery, isSomeE, v, Ext.wk, Env.get_zero', Comp.eval, Expr.eval,
        ↓reduceIte, mem_support_pure_iff] at hr
      rw [hr]; exact gdhSimInv_unchanged_online hInv rfl
    | none =>
      cases hMatch : optNatMatchesVal tp? u.val
      · simp only [sigKindGenSpkLeg, optNatMatchesE_eval, hMatch, saInner, saTP, s1Fg, s1Pk, s1Upd, s1Mk, smBase,
          wrapSim2, isSomeE, s1Forgery, letV, bindV, v, Ext.wk, liftGdhToSigDdh_eval, embedGdhSigDdh_bind,
          embedGdhSigDdh_pure, Comp.eval, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
          mem_support_bind_iff, mem_support_pure_iff] at hr
        rcases hr with ⟨p0, hp0, rfl⟩; exact genSpkGdh2B_inv rfl rfl hInv rfl ((mem_support_embedGdhSigDdh _ _).mp hp0)
      · simp only [sigKindGenSpkLeg, sig1KeyTargetGenSpkB, optNatMatchesE_eval, hMatch, saInner, saTP, s1Fg, s1Base,
          smBase, s1Target, s1Pk, s1Budget, s1Forgery, s1Upd, s1Mk, smUpd_base_eval, stSpks, stPrin, isSomeE, natEq, nat2Eq,
          eval_s1Prim_sBytes32, eval_s1Prim_sRandom64, eval_s1Prim_qX25519Base, eval_s1Prim_qKemKeyGen, eval_qSigDdhSign,
          caseOptV, letV, bindV, eAny, eFind, v, Ext.wk, Ext.step_wk', Ext.refl_wk', Comp.eval, Expr.eval, Env.get,
          hTakeSpksK, hTakePrinK, Bool.false_eq_true, ↓reduceIte, pure_bind] at hr
        cases hDup : List.any sm.1.2.2.1 (fun x => decide (x.1.1 = u.val) && decide (x.1.2 = j.val)) <;>
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hr
        · cases hFind : List.find? (fun x => decide (x.1 = u.val)) sm.1.2.1 <;> simp only [hFind] at hr
          · simp only [pure_bind, mem_support_pure_iff] at hr; rw [hr]; exact gdhSimInv_unchanged_online hInv rfl
          · cases hBud : decide (sigB = 0) <;> simp only [hBud, Bool.false_eq_true, ↓reduceIte] at hr
            · simp only [bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hr
              rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
              exact GdhSimInv.upd_online_base_pows hInv rfl
                (BaseOnlineLenInv.upd_online hBase rfl (Nat.le_succ _) le_rfl
                    (Nat.le_succ _) le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _))
                rfl rfl rfl (Nat.le_succ _)
            · simp only [pure_bind, mem_support_pure_iff] at hr; rw [hr]; exact gdhSimInv_unchanged_online hInv rfl
        · simp only [pure_bind, mem_support_pure_iff] at hr; rw [hr]; exact gdhSimInv_unchanged_online hInv rfl

theorem sigKeyInd1KeyKindAtomicProg_hStep_genOPK (S : Setup) (b : QueryBudget)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle (.genOPK u j o) := by
  let f := keyIndKFuelsOfBudget S b
  refine sigNoFg_step S b (.genOPK u j o) (u, (j, o)) (u.val, (j.val,
      o.val)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B f.kOn pa sm bSt x)) (by close_misc_unsup)
    (fun s' => by unfold sig1KeyKindHandleC; exact dispatchKeyIndQ_eval S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' (.genOPK u j o))
    (fun _ => rfl) ?_ ?_
  · intro c ⟨tp?, sm, ord, pk, bud, fg?⟩ sh hB hInv
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv
    have hOpksLen : sm.1.2.2.2.1.length ≤ f.kOn := Nat.le_trans hBase.opks_le (c0_le_kOn (S := S) hBase hB)
    have hTakeK := List.take_of_length_le hOpksLen
    have hTakeB := List.take_of_length_le (Nat.le_trans hOpksLen (Nat.min_le_right _ _))
    cases fg? with
    | some _ =>
      simp only [sigWrapGdh2NoFgLeg, sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, fixSigLeg, isSomeE, s1Forgery,
        saInner, rNone, letV, bindV, caseSumV, Comp.eval, Expr.eval, Env.get, v, Ext.wk, Ext.refl_wk', Ext.step_wk',
        ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
    | none =>
      simp only [sigWrapGdh2NoFgLeg, sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, fixSigLeg, keyIndQenc, rNone,
        isSomeE, eCaseOpt, renamePair, _root_.ReductionDsl.Env.ofRename, liftGdhToSigDdh_comp_rename,
        _root_.ReductionDsl.Comp.rename_eval, gdhHandle2, wrapSim2, genOpkGdh2B, liftGdhToSigDdh,
        s1Forgery, saInner, saTP, s1Pk, s1Fg, s1Upd, s1Mk, s1Target, s1Budget, smBase, stOpks,
        pa2OpkMode, pa2OpkTarget, pa2V, pa2Mk, natEq, nat2Eq, nat3Eq,
        eval_liftGdhToSigDdh_sBytes32, eval_liftGdhToSigDdh_qX25519Base, letV, bindV, caseSumV, eAny,
        Comp.eval, Expr.eval, Env.get, v, Ext.wk, Ext.refl_wk', Ext.step_wk', hTakeK, hTakeB,
        Bool.false_eq_true, Bool.false_and, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      cases List.any sm.1.2.2.2.1 (fun x => decide (x.1.1 = u.val) && (decide (x.1.2.1 = j.val) && decide
          (x.1.2.2 = o.val)))
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        exact bind_congr_support _ _ _ fun _ _ => bind_congr_support _ _ _ fun _ _ => rfl
      · simp only [↓reduceIte, pure_bind]
  · intro c ⟨tp?, sm, ord, pk, bud, fg?⟩ sh r hB hInv hr
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv
    have hTakeK : sm.1.2.2.2.1.take f.kOn = sm.1.2.2.2.1 :=
      List.take_of_length_le (Nat.le_trans hBase.opks_le (c0_le_kOn (S := S) hBase hB))
    cases fg? with
    | some _ =>
      simp only [sigWrapGdh2NoFgLeg, isSomeE, s1Forgery, saInner, Comp.eval, Expr.eval, Env.get, v, Ext.wk,
          Ext.refl_wk',
        ↓reduceIte, mem_support_pure_iff] at hr
      subst hr; exact gdhSimInv_unchanged_online hInv rfl
    | none =>
      simp only [sigWrapGdh2NoFgLeg, wrapSim2, genOpkGdh2B, liftGdhToSigDdh, isSomeE, eCaseOpt,
        s1Forgery, saInner, saTP, s1Pk, s1Fg, s1Upd, s1Mk, s1Target, s1Budget, smBase, stOpks,
        pa2OpkMode, pa2OpkTarget, pa2V, pa2Mk, natEq, nat2Eq, nat3Eq,
        eval_liftGdhToSigDdh_sBytes32, eval_liftGdhToSigDdh_qX25519Base, smUpd_base_eval, letV, bindV, eAny,
        Comp.eval, Expr.eval, Env.get, v, Ext.wk, Ext.refl_wk', Ext.step_wk',
        Bool.false_eq_true, Bool.false_and, ↓reduceIte, bind_assoc, pure_bind, hTakeK] at hr
      cases hDup : List.any sm.1.2.2.2.1 (fun x => decide (x.1.1 = u.val) && (decide (x.1.2.1 = j.val) && decide
          (x.1.2.2 = o.val))) <;>
        simp only [hDup, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] at hr
      · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr; obtain ⟨_, _, _, _, rfl⟩ := hr
        exact GdhSimInv.upd_online_base_pows (t := .genOPK u j o) hInv rfl
          (BaseOnlineLenInv.upd_online hBase rfl (Nat.le_succ _)
              (Nat.le_succ _) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _))
          rfl rfl rfl (Nat.le_succ _)
      · rw [mem_support_pure_iff] at hr; subst hr; exact gdhSimInv_unchanged_online hInv rfl

theorem sigKeyInd1KeyKindAtomicProg_hStep_registerKey (S : Setup) (b : QueryBudget) (sk : Bytes) :
    KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle (.registerKey sk) := by
  refine sigNoFg_step S b (.registerKey sk) (PayAtomic := PB 32) (qPayTy := B 32) sk sk .v0
    (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)) (by close_misc_unsup)
    (fun s' => by unfold sig1KeyKindHandleC; exact dispatchKeyIndQ_eval S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' (.registerKey sk))
    (fun _ => rfl) ?_ ?_
  · intro c ⟨tp?, sm, ord, pk, sigB, fg?⟩ sh _ _
    cases fg? with
    | some _ =>
      simp [sigWrapGdh2NoFgLeg, sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, fixSigLeg,
        saInner, s1Forgery, isSomeE, rNone, bindV, caseSumV, Comp.eval, Expr.eval, v, Ext.wk]
    | none =>
      simp only [sigWrapGdh2NoFgLeg, sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, fixSigLeg, keyIndQenc,
        gdhHandle2, wrapSim2, saInner, saTP, s1Forgery, s1Pk, s1Fg, s1Upd, s1Mk, s1Target, s1Budget, smBase,
        isSomeE, liftGdhToSigDdh_eval, _root_.ReductionDsl.Comp.rename_eval, _root_.ReductionDsl.Env.ofRename,
        renamePair, letV, bindV, caseSumV, Comp.eval, Expr.eval, v, Ext.wk, Env.get,
        Bool.false_eq_true, ↓reduceIte, pure_bind]
      rw [registerGdhB_eval_eq, registerGdhB_eval_eq]
      simp only [embedGdhSigDdh_bind, embedGdhSigDdh_pure, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, Expr.eval, v, Ext.wk, Env.get]; rfl
  · intro c ⟨tp?, sm, ord, pk, sigB, fg?⟩ sh r _ hInv hr
    cases fg? with
    | some _ =>
      simp only [sigWrapGdh2NoFgLeg, saInner, s1Forgery, isSomeE, rNone, Comp.eval, Expr.eval, Env.get, v, Ext.wk,
        ↓reduceIte, mem_support_pure_iff] at hr
      subst hr; exact gdhSimInv_unchanged_online hInv rfl
    | none =>
      simp only [sigWrapGdh2NoFgLeg, wrapSim2, saInner, saTP, s1Forgery, s1Pk, s1Fg, s1Upd, s1Mk, s1Target, s1Budget,
        smBase, isSomeE, liftGdhToSigDdh_eval, letV, bindV, Comp.eval, Expr.eval, v, Ext.wk, Env.get,
        pure_bind, Bool.false_eq_true, ↓reduceIte] at hr
      rw [registerGdhB_eval_eq] at hr
      simp only [embedGdhSigDdh_bind, embedGdhSigDdh_pure, bind_assoc, pure_bind, mem_support_bind_iff,
          mem_support_pure_iff] at hr
      rcases hr with ⟨r0, hr0, rfl⟩
      exact registerGdhB_inv (t := .registerKey sk) rfl rfl hInv rfl ((mem_support_embedGdhSigDdh _ _).mp hr0)

private theorem gdh1KeyActiveSimInv_of_embed {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ}
    {pa : paramsTy.denote} {sm : simTy.denote} {sigB : ℕ} {tp? : Option ℕ} {cnt : ℕ}
    {sh : fgShadowAtomicTy.denote}
    (hSim : GdhSimInv S b c (embedVal simTy sm, sh)) (hCnt : cnt ≤ c 0) :
    Gdh1KeyActiveSimInv S b c (embedVal gdh1KeyActiveStateTy (((pa, sm), sigB), (tp?, cnt)), sh) :=
  ⟨hSim, hCnt⟩

theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_initPrin (S : Setup) (b : QueryBudget) (u : Fin S.N_id) :
    KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle (.initPrin u) := by
  let f := keyIndKFuelsOfBudget S b
  refine gdhNoFg_step S b (.initPrin u) u u.val (aop (.finVal S.N_id) .v0)
    (gdhKindInitPrinLeg f.kOn) (initPrin1KeyActiveGdhB_unsupported f.kOn .zero (.succ .zero))
    (fun s' => by unfold gdh1KeyKindHandleC; exact dispatchKeyIndQ_eval S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' (.initPrin u))
    (fun _ => rfl) ?_ ?_
  · intro c ⟨⟨⟨pa, sm⟩, sigB⟩, tp?, cnt⟩ sh hB hInv
    rcases pa with ⟨_, _, _, _, prinIdx, _, _, _, _, _, _⟩
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv.sim_inv
    have hPrinLen : sm.1.2.1.length ≤ f.kOn := Nat.le_trans hBase.prin_le (c0_le_kOn (S := S) hBase hB)
    have hTakeK := List.take_of_length_le hPrinLen
    have hTakeB := List.take_of_length_le (Nat.le_trans hPrinLen (Nat.min_le_right _ _))
    have hBeq : decide (sm.1.2.1.length = prinIdx) = decide (sm.1.2.1.length = fixSent S b prinIdx) :=
      decide_eq_fixSent_of_le_mOn (S := S) (b := b) (n := prinIdx) (Nat.le_trans hBase.prin_le (hB 0))
    simp only [gdhKindInitPrinLeg, gdh1KeyActiveHandle, initPrin1KeyActiveGdhB, fixGdhLeg, fixParamsLeg, keyIndQenc,
      rNone, rInitPrin, letV, bindV, caseSumV, eAny, smBase, stPrin, paPrinFlag, paPrinIdx, paUp, natEq,
      smUpd_base_eval, eval_litB32_nil, eval_liftGdhComp_sBytes32, eval_liftGdhComp_qX25519Base, Comp.eval, Expr.eval,
      Env.get, v, Ext.wk, Ext.refl_wk', Ext.step_wk', hTakeK, hTakeB, hBeq, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
    cases List.any sm.1.2.1 (fun x => decide (x.1 = u.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    · simp only [↓reduceIte, pure_bind]
  · intro c ⟨⟨⟨pa, sm⟩, sigB⟩, tp?, cnt⟩ sh r hB hInv hr
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv.sim_inv
    have hTakeK : sm.1.2.1.take f.kOn = sm.1.2.1 :=
      List.take_of_length_le (Nat.le_trans hBase.prin_le (c0_le_kOn (S := S) hBase hB))
    have hCnt' : cnt ≤ bumpPred (keyIndSimPred S) c (.initPrin u) 0 := by
      rw [bumpPred_online_0 rfl]; exact Nat.le_succ_of_le hInv.sendOpkCnt_le
    simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, rInitPrin, letV, bindV, eAny, smBase, stPrin, natEq,
      eval_liftGdhComp_sBytes32, eval_liftGdhComp_qX25519Base, smUpd_base_eval, Comp.eval, Expr.eval, Env.get, v,
      Ext.wk, Ext.refl_wk', Ext.step_wk', pure_bind, hTakeK] at hr
    cases hDup : List.any sm.1.2.1 (fun x => decide (x.1 = u.val)) <;> simp only [hDup, Bool.false_eq_true,
        ↓reduceIte] at hr
    · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr; obtain ⟨_, _, _, _, rfl⟩ := hr
      dsimp only
      apply gdh1KeyActiveSimInv_of_embed _ hCnt'
      exact GdhSimInv.upd_online_base_pows (t := .initPrin u) hInv.sim_inv rfl
        (BaseOnlineLenInv.upd_online hBase rfl le_rfl (Nat.le_succ _)
            (Nat.le_succ _) le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _))
        rfl rfl rfl (Nat.le_succ _)
    · rw [mem_support_pure_iff] at hr; subst hr; exact ⟨gdhSimInv_unchanged_online hInv.sim_inv rfl, hCnt'⟩

set_option maxHeartbeats 600000 in
theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_genSPK (S : Setup) (b : QueryBudget)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle (.genSPK u j) := by
  let f := keyIndKFuelsOfBudget S b
  refine gdhNoFg_step S b (.genSPK u j) (u, j) (u.val, j.val) (finPairToNatE S.N_id S.N_recv .v0)
    (gdhKindGenSpkLeg f.kOn) (genSpk1KeyActiveGdhB_unsupported f.kOn .zero (.succ .zero))
    (fun s' => by unfold gdh1KeyKindHandleC; exact dispatchKeyIndQ_eval S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' (.genSPK u j))
    (fun _ => rfl) ?_ ?_
  · intro c ⟨⟨⟨pa, sm⟩, sigB⟩, tp?, cnt⟩ sh hB hInv
    rcases pa with ⟨_, _, _, _, _, _, _, spkIdx, _, _, _⟩
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv.sim_inv
    have hPrinLen : sm.1.2.1.length ≤ f.kOn := Nat.le_trans hBase.prin_le (c0_le_kOn (S := S) hBase hB)
    have hSpksLen : sm.1.2.2.1.length ≤ f.kOn := Nat.le_trans hBase.spks_le (c0_le_kOn (S := S) hBase hB)
    have hTakePrinK := List.take_of_length_le hPrinLen
    have hTakePrinB := List.take_of_length_le (Nat.le_trans hPrinLen (Nat.min_le_right _ _))
    have hTakeSpksK := List.take_of_length_le hSpksLen
    have hTakeSpksB := List.take_of_length_le (Nat.le_trans hSpksLen (Nat.min_le_right _ _))
    have hBeq : decide (sm.1.2.2.1.length = spkIdx) = decide (sm.1.2.2.1.length = fixSent S b spkIdx) :=
      decide_eq_fixSent_of_le_mOn (S := S) (b := b) (n := spkIdx) (Nat.le_trans hBase.spks_le (hB 0))
    cases hMatch : optNatMatchesVal tp? u.val
    · simp only [gdhKindGenSpkLeg, gdh1KeyActiveHandle, genSpk1KeyActiveGdhB, genSpkGdhActiveB, liftGdhComp,
        fixGdhLeg, fixParamsLeg, keyIndQenc, rNone, rBundle, optNatMatchesE_eval, hMatch, peSecIKAsign, peIkAPk,
        sbMk, buMk, u32OfNat, encEC, encKEM, caseOptV, letV, bindV,
        caseSumV, eAny, eFind, smBase, stSpks, stPrin, paSpkIdx, paV, natEq, nat2Eq, eval_litB32_nil, smUpd_base_eval,
        eval_liftGdhComp_sBytes32, eval_liftGdhComp_sRandom64, eval_liftGdhComp_qX25519Base, eval_liftGdhComp_qKemKeyGen,
        eval_liftGdhComp_qSigSign, Comp.eval, Expr.eval, Env.get, v, Ext.wk, Ext.refl_wk', Ext.step_wk',
        hTakePrinK, hTakePrinB, hTakeSpksK, hTakeSpksB, hBeq, Bool.false_eq_true, ↓reduceIte,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      cases List.any sm.1.2.2.1 (fun x => decide (x.1.1 = u.val) && decide (x.1.2 = j.val))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases List.find? (fun x => decide (x.1 = u.val)) sm.1.2.1
        · simp only [pure_bind]
        · simp only [bind_assoc, pure_bind]; (iterate 8 refine bind_congr_support _ _ _ fun _ _ => ?_); rfl
      · simp only [↓reduceIte, pure_bind]
    · simp only [gdhKindGenSpkLeg, gdh1KeyActiveHandle, genSpk1KeyActiveGdhB, fixGdhLeg, fixParamsLeg, keyIndQenc,
        rNone, rBundle, optNatMatchesE_eval, hMatch, peIkAPk, sbMk, buMk, u32OfNat, encEC, encKEM, caseOptV, letV, bindV,
        caseSumV, eAny, eFind, smBase, stSpks,
        stPrin, paSpkIdx, paV, natEq, nat2Eq, eval_litB32_nil, smUpd_base_eval, eval_liftGdhComp_sBytes32,
        eval_liftGdhComp_sRandom64, eval_liftGdhComp_qX25519Base, eval_liftGdhComp_qKemKeyGen,
        Comp.eval, Expr.eval, Env.get, v, Ext.wk, Ext.refl_wk', Ext.step_wk',
        hTakePrinK, hTakePrinB, hTakeSpksK, hTakeSpksB, hBeq, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      cases List.any sm.1.2.2.1 (fun x => decide (x.1.1 = u.val) && decide (x.1.2 = j.val))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases List.find? (fun x => decide (x.1 = u.val)) sm.1.2.1
        · simp only [pure_bind]
        · cases decide (sigB = 0)
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc,
                pure_bind]; (iterate 6 refine bind_congr_support _ _ _ fun _ _ => ?_); rfl
          · simp only [↓reduceIte, pure_bind]
      · simp only [↓reduceIte, pure_bind]
  · intro c ⟨⟨⟨pa, sm⟩, sigB⟩, tp?, cnt⟩ sh r hB hInv hr
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv.sim_inv
    have hTakePrinK : sm.1.2.1.take f.kOn = sm.1.2.1 :=
      List.take_of_length_le (Nat.le_trans hBase.prin_le (c0_le_kOn (S := S) hBase hB))
    have hTakeSpksK : sm.1.2.2.1.take f.kOn = sm.1.2.2.1 :=
      List.take_of_length_le (Nat.le_trans hBase.spks_le (c0_le_kOn (S := S) hBase hB))
    have hCnt' : cnt ≤ bumpPred (keyIndSimPred S) c (.genSPK u j) 0 := by
      rw [bumpPred_online_0 rfl]; exact Nat.le_succ_of_le hInv.sendOpkCnt_le
    have hUnch : Gdh1KeyActiveSimInv S b (bumpPred (keyIndSimPred S) c (.genSPK u j))
        (embedVal gdh1KeyActiveStateTy (((pa, sm), sigB), (tp?, cnt)), sh) :=
          ⟨gdhSimInv_unchanged_online hInv.sim_inv rfl, hCnt'⟩
    have hGrown : ∀ sigB' bE, Gdh1KeyActiveSimInv S b (bumpPred (keyIndSimPred S) c (.genSPK u j))
        (embedVal gdh1KeyActiveStateTy (((pa, ((sm.1.1, (sm.1.2.1, (((u.val, j.val), bE) :: sm.1.2.2.1, sm.1.2.2.2))),
            sm.2)), sigB'), (tp?, cnt)), sh) := by
      intro _ _
      apply gdh1KeyActiveSimInv_of_embed _ hCnt'
      exact GdhSimInv.upd_online_base_pows (t := .genSPK u j) hInv.sim_inv rfl
        (BaseOnlineLenInv.upd_online hBase rfl (Nat.le_succ _) le_rfl
            (Nat.le_succ _) le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _))
        rfl rfl rfl (Nat.le_succ _)
    cases hMatch : optNatMatchesVal tp? u.val
    · simp only [gdhKindGenSpkLeg, genSpk1KeyActiveGdhB, genSpkGdhActiveB, liftGdhComp, optNatMatchesE_eval, hMatch,
        caseOptV, letV, bindV, eAny, eFind, smBase, stSpks, stPrin, paSpkIdx, paV, natEq, nat2Eq,
        eval_liftGdhComp_sBytes32, eval_liftGdhComp_sRandom64, eval_liftGdhComp_qX25519Base, eval_liftGdhComp_qKemKeyGen,
        eval_liftGdhComp_qSigSign, smUpd_base_eval, Comp.eval, Expr.eval, Env.get, v, Ext.wk, Ext.refl_wk', Ext.step_wk',
        Bool.false_eq_true, ↓reduceIte, pure_bind, hTakePrinK, hTakeSpksK] at hr
      cases hDup : List.any sm.1.2.2.1 (fun x => decide (x.1.1 = u.val) && decide (x.1.2 = j.val)) <;>
        simp only [hDup, Bool.false_eq_true, ↓reduceIte, pure_bind] at hr
      · cases hFind : List.find? (fun x => decide (x.1 = u.val)) sm.1.2.1 <;> simp only [hFind, bind_assoc,
            pure_bind] at hr
        · rw [mem_support_pure_iff] at hr; subst hr; exact hUnch
        · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hr
          exact hGrown _ _
      · rw [mem_support_pure_iff] at hr; subst hr; exact hUnch
    · simp only [gdhKindGenSpkLeg, genSpk1KeyActiveGdhB, optNatMatchesE_eval, hMatch, caseOptV, letV, bindV, eAny,
          eFind,
        smBase, stSpks, stPrin, paSpkIdx, paV, natEq, nat2Eq, eval_liftGdhComp_sBytes32, eval_liftGdhComp_sRandom64,
        eval_liftGdhComp_qX25519Base, eval_liftGdhComp_qKemKeyGen, eval_sigChalQ_dsl, smUpd_base_eval,
        Comp.eval, Expr.eval, Env.get, v, Ext.wk, Ext.refl_wk', Ext.step_wk', ↓reduceIte, pure_bind, hTakePrinK, hTakeSpksK] at hr
      cases hDup : List.any sm.1.2.2.1 (fun x => decide (x.1.1 = u.val) && decide (x.1.2 = j.val)) <;>
        simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hr
      · cases hFind : List.find? (fun x => decide (x.1 = u.val)) sm.1.2.1 <;> simp only [hFind] at hr
        · rw [mem_support_pure_iff] at hr; subst hr; exact hUnch
        · cases hSig0 : decide (sigB = 0) <;> simp only [hSig0, Bool.false_eq_true, ↓reduceIte] at hr
          · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hr
            exact hGrown _ _
          · rw [mem_support_pure_iff] at hr; subst hr; exact hUnch
      · rw [mem_support_pure_iff] at hr; subst hr; exact hUnch

theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_genOPK (S : Setup) (b : QueryBudget)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle (.genOPK u j o) := by
  let f := keyIndKFuelsOfBudget S b
  refine gdhNoFg_step S b (.genOPK u j o) (u, (j, o)) (u.val, (j.val,
      o.val)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
    (gdhKindGenOpkLeg f.kOn) (genOpkActiveGdhB_unsupported f.kOn .zero (.succ .zero))
    (fun s' => by unfold gdh1KeyKindHandleC; exact dispatchKeyIndQ_eval S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' (.genOPK u j o))
    (fun _ => rfl) ?_ ?_
  · intro c ⟨⟨⟨pa, sm⟩, sigB⟩, tp?, cnt⟩ sh hB hInv
    rcases pa with ⟨_, _, _, _, _, _, _, _, _, opkIdx, _⟩
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv.sim_inv
    have hOpksLen : sm.1.2.2.2.1.length ≤ f.kOn := Nat.le_trans hBase.opks_le (c0_le_kOn (S := S) hBase hB)
    have hTakeK := List.take_of_length_le hOpksLen
    have hTakeB := List.take_of_length_le (Nat.le_trans hOpksLen (Nat.min_le_right _ _))
    have hBeq : decide (sm.1.2.2.2.1.length = opkIdx) = decide (sm.1.2.2.2.1.length = fixSent S b opkIdx) :=
      decide_eq_fixSent_of_le_mOn (S := S) (b := b) (n := opkIdx) (Nat.le_trans hBase.opks_le (hB 0))
    simp only [gdhKindGenOpkLeg, gdh1KeyActiveHandle, genOpkActiveGdhB, fixGdhLeg, fixParamsLeg, keyIndQenc, rNone, rPk,
      letV, bindV, caseSumV, eAny, smBase, stOpks, paOpkMode, paOpkIdx, paV, natEq, nat2Eq, nat3Eq,
      smUpd_base_eval, eval_litB32_nil, eval_liftGdhComp_sBytes32, eval_liftGdhComp_qX25519Base, Comp.eval, Expr.eval,
      Env.get, v, Ext.wk, Ext.refl_wk', Ext.step_wk', hTakeK, hTakeB, hBeq, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
    cases List.any sm.1.2.2.2.1 (fun x => decide (x.1.1 = u.val) && (decide (x.1.2.1 = j.val) && decide
        (x.1.2.2 = o.val)))
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    · simp only [↓reduceIte, pure_bind]
  · intro c ⟨⟨⟨pa, sm⟩, sigB⟩, tp?, cnt⟩ sh r hB hInv hr
    have hBase := baseOnlineLenInv_of_gdhSimInv hInv.sim_inv
    have hTakeK : sm.1.2.2.2.1.take f.kOn = sm.1.2.2.2.1 :=
      List.take_of_length_le (Nat.le_trans hBase.opks_le (c0_le_kOn (S := S) hBase hB))
    have hCnt' : cnt ≤ bumpPred (keyIndSimPred S) c (.genOPK u j o) 0 := by
      rw [bumpPred_online_0 rfl]; exact Nat.le_succ_of_le hInv.sendOpkCnt_le
    simp only [gdhKindGenOpkLeg, genOpkActiveGdhB, rPk, letV, bindV, eAny, smBase, stOpks, natEq, nat2Eq, nat3Eq,
      eval_liftGdhComp_sBytes32, eval_liftGdhComp_qX25519Base, smUpd_base_eval, Comp.eval, Expr.eval, Env.get, v,
      Ext.wk, Ext.refl_wk', Ext.step_wk', pure_bind, hTakeK] at hr
    cases hDup : List.any sm.1.2.2.2.1 (fun x => decide (x.1.1 = u.val) && (decide (x.1.2.1 = j.val) && decide
        (x.1.2.2 = o.val))) <;>
      simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hr
    · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr; obtain ⟨_, _, _, _, rfl⟩ := hr
      dsimp only
      apply gdh1KeyActiveSimInv_of_embed _ hCnt'
      exact GdhSimInv.upd_online_base_pows (t := .genOPK u j o) hInv.sim_inv rfl
        (BaseOnlineLenInv.upd_online hBase rfl (Nat.le_succ _)
            (Nat.le_succ _) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _))
        rfl rfl rfl (Nat.le_succ _)
    · rw [mem_support_pure_iff] at hr; subst hr; exact ⟨gdhSimInv_unchanged_online hInv.sim_inv rfl, hCnt'⟩

theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_registerKey (S : Setup) (b : QueryBudget) (sk : Bytes) :
    KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle (.registerKey sk) := by
  refine gdhNoFg_step S b (.registerKey sk) (PayAtomic := PB 32) (qPayTy := B 32) sk sk .v0
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk)) (by close_misc_unsup)
    (fun s' => by unfold gdh1KeyKindHandleC; exact dispatchKeyIndQ_eval S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' (.registerKey sk))
    (fun _ => rfl) ?_ ?_
  · intro c ⟨⟨⟨pa, sm⟩, sigB⟩, rp?, cnt⟩ sh _ _
    simp only [gdhWrapDelegNoFgLeg, gdh1KeyActiveHandle, callGdhActiveHandle, fixGdhLeg, keyIndQenc,
      renameComp_eval, pullEnv_twoVarRen, liftGdhComp_eval, gdhHandle2, wrapSim2, smBase, letV, bindV, caseSumV,
      Comp.eval, Expr.eval, v, Ext.wk, Env.get, pure_bind]
    rw [registerGdhB_eval_eq, registerGdhB_eval_eq]
    simp only [liftGdhToSign_bind, liftGdhToSign_pure, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, Expr.eval, v, Ext.wk, Env.get]; rfl
  · intro c ⟨⟨⟨pa, sm⟩, sigB⟩, rp?, cnt⟩ sh r _ hInv hr
    simp only [gdhWrapDelegNoFgLeg, wrapSim2, smBase, liftGdhComp_eval, letV, bindV,
      Comp.eval, Expr.eval, v, Ext.wk, Env.get, pure_bind] at hr
    rw [registerGdhB_eval_eq] at hr
    simp only [liftGdhToSign_bind, liftGdhToSign_pure, bind_assoc, pure_bind, mem_support_bind_iff,
        mem_support_pure_iff] at hr
    rcases hr with ⟨r0, hr0, rfl⟩
    exact ⟨registerGdhB_inv (t := .registerKey sk) rfl rfl hInv.sim_inv rfl (mem_support_liftGdhToSign hr0),
      by rw [bumpPred_online_0 (S := S) rfl]; exact Nat.le_succ_of_le hInv.sendOpkCnt_le⟩

end Arms

end

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimMiscArms
