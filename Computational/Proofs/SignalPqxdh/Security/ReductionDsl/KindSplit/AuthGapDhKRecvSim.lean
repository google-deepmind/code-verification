/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5GapDhRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SoundnessTwoClass
import Computational.Proofs.ReductionDsl.StepSim
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhGrow
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthCoreSimSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhFinish
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhStepBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhStepPows
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhStepSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRoRoot
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Simulation and `GapDhWithSign` Equivalence for `a1g2RecvKindProg`

**Checked by Lean.** Proves pointwise `OracleComp` equivalence between `a1g2RecvKindProg S b`
and the per-target shallow simulator `fgAuthM5RecvGapDhRunAt` (`a1g2RecvKindProg_eval_eq_sampleAt`),
deriving:
- `a1g2RecvKindProg_evalDist_eq` and `a1g2RecvKindProg_gapDhWithSign_eq` against
  `fgAuth1KeyGapDhRecvAdv`, and
- `a1g2RecvKindProg_sig_bounded` (semantic signing query bound `2 * min S.N_spk_tot S.N_recv`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvSim

open scoped BigOperators ENNReal
open _root_.Computational.Proofs.ReductionDsl.StepSim
  (bumpPred isGamePred isQueryBoundP_min)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (authRdec_embedVal compRename_eval comp_queries_zero_of_zero embedEnv embedTy embedVal
   embedVal_projVal liftAuth1Stage liftAuthHandle_eval mapComp_eval projVal projVal_embedVal
   tlAuthSigDdh)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels aNoneAtomicE authQueryAtomicTy authRespAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (AuthBaseAtomOnlineBounded AuthBaseValOnlineBounded AuthCounterInv authSimBounds authSimPred
   authSimPred_partition dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindProg a1g2ShadowStTy a1gArm_corrupt a1gArm_genOPK a1gArm_genSPK a1gArm_initPrin
   a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery a1gArm_roRootQuery a1gHaltGuard2E auxFgCtr
   auxFgRoAvl auxFgRootCtr auxFgRootRoAvl auxFgRootSess auxFgSess auxRawAvl emptyFgAuthShadowAuxE
   fgAuthShadowAuxTy liftGdh1 patchWithShadowC rootPatchWithShadowC seqFgEntryTy seqRootEntryTy
   sessAuxLegTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvInitDsl a1g2RecvKindFinish a1g2RecvKindInit a1g2RecvKindProg a1g2RecvShadowStTy
   a1gRecvArm_recv a1gRecvArm_send a1gRecvLiftA1gArm checkBundleProvExactGdhC
   checkBundleSpkHonIdealGdhC fgExtractM5RecvK fgInitRecv2Dsl fgM5RecvSendShadowC
   fgM5RecvSendShadowLegC fgM5RecvShadowB fgM5RecvShadowC iasAdG iasAeadCtG initSendRecDh1CandK
   liftA1gArmRen m5RecvExtraTy sampleRoleRecv2C)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA
  (a1g2KindProg_forgetSim a1gHaltGuard2E_eval_eq legHaltGuardE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase
  (FgSimShadowInv FgTableShadow RootTableShadow forgetGdh gdhOldAtomicProg patchWithShadowC_sim
   rootPatchWithShadowC_sim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRoRoot
  (liftGdh1_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine
  (RoCacheRelB192 ShadowRelB192 ShadowRelPair32)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (dfltDrKeyE dfltPbytesPair32E)
open _root_.OracleComp
  (IsQueryBoundP bind_congr_of_forall_mem_support isQueryBoundP_bind isQueryBoundP_pure
   isQueryBoundP_query_bind_iff liftComp_bind liftComp_map liftComp_pure mem_support_query)
open _root_.Proofs.SignalPqxdh.Security
  (FgAuth1KeySimState FgAuthM5RecvSimState extractCdhFromAuthM5Recv fgAuth1KeyGapDhRecvAdv
   fgAuth1KeyStep fgAuth1KeyStepHalt fgAuthM5RecvFinishGdh fgAuthM5RecvFinishNonIdealGdh
   fgAuthM5RecvGapDhRunAt fgAuthM5RecvNoOPKGdh fgAuthM5RecvOPKGdh fgAuthM5RecvSendGdh
   fgAuthM5RecvStep fgAuthM5RecvStepHalt initSendRecDh1CandWithPowsGdh
   isQueryBoundP_fgAuth1KeyGapDhRecvAdv_sig liftAuthSimStep1Key)
open _root_.ReductionDsl
  (Comp CostedReduction Env Expr PB Ty Var anyML bundleV drKeyT handlerImpl isQueryBoundP_of_imp
   pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh
  (AuthAdversary AuthInitiatorEntry AuthQuery AuthResponse AuthState BoundedAdv Bytes DRKey
   GapDhWithSign GapDhWithSignAdv HandshakeHdr KeyId PreKeyBundleInput PreKeyMsg PrimBaseSpec
   Primitives PrincipalEntry QueryBudget SessionId Setup authMaxMsgLen authMaxWireLen authSpec
   checkAndMarkKyberBaseKeySeen encodeEC encodeKEM firstMsgAD gapDhWithSignExp isSigChalQuery
   primBaseImpl primImpl primSpec sampleScalar32 sigAndDdhSpec)
open _root_.SignalPqxdh.Costed
  (authCodec pqAuthSigAndDdhIface preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted
  (B PTag U32 gapDhDdhOracle hdrV msgKeysT pqGapDhIface pqPrimIface pqSig pqxdhOps sidT sidV)
open _root_.SignalPqxdh.Security
  (FgAuthSimState FgRootEntry IdealAuthSession anyMPrim fgRootPatch isTargetPrinCorrupted
   liftGdhToSign lookupAuthSpkSkFromPows lookupSenderIkPk respAuthDh1CandGdh sameSaltKey
   sampleIndexRange2 unifGdh unifGdhSign)
open _root_.SignalPqxdh.Security.AuthSubHops1to3
  (checkBundleProvenanceExactPrim checkBundleSpkHonIdealPrim matchIdealAuthHandshakePrim)
open _root_.SignalPqxdh.Security.FgGapDh
  (FgPatchEntry FgPoS GdhSimSpec computeTwoSideOrPairPos embedPrim embedUnif fgPatch
   findHonestPrincipalPrim findMGdh findMPrim koskBundleOkPrim koskSenderOkPrim primGdhQ
   sampleIndexRange)
open _root_.SignalPqxdh.Security.FgGapDh1Key
  (GdhSignSimSpec runWithGdhSignStep)
open _root_.SignalPqxdh.Security.ReductionDsl
  (authQueryToVal authRespToVal authRespTy authSessionEntryToVal authSessionEntryTy authStateToVal
   authStateTy drKeyToVal drKeyTy eval_queryPrimC eval_sampleBoolC eval_sampleBytes32C
   eval_sampleDrKey96C eval_sampleIndexC fgPatchEntryToVal fgPatchEntryTy fgPosToVal fgPosTy
   handshakeHdrToVal handshakeHdrTy msgKeysToVal opkEntryToVal preKeyBundleToVal preKeyBundleTy
   preKeyMsgToVal preKeyMsgTy principalEntryToVal principalEntryTy sessionIdToVal sessionIdTy
   spkBundleEntryToVal valToDrKey_drKeyToVal valToFgPos valToFgPos_fgPosToVal)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs
  (AGrow AgInv AgInv2 Env.get_vs Env.get_vz Ext Ext.refl_wk Ext.step_wk a1g2HandleDsl
   a1g2HandleDsl_eval a1g2StToVal a1g2StTy a1gClampedSigB a1gParams2Ty a1gRole2Ty
   agBytes_beq_nil agFindHonest_eq agFindML_eq_findMGdh agFoldML_findMap_map agIsGameOpk_eq
   agIsGameSpk_eq agList_fgPatchEntry_roundtrip' agList_rootEntry_roundtrip'
   agMemSupport_mapML_length agPow8_congr agResolveSigPk_eq agRespCand_eq agS_embedPrim_eq
   agS_x25519_congr agSpkPows_eq agValToAuthResp_authRespToVal
   agValToFgPatchEntry_fgPatchEntryToVal agValToRootEntry_rootEntryToVal anyMV bindV bind_congr'
   buIkB buOpkB buPqspkB buPqspkId buSpkB buSpkId bytesEmpty caseOptV eAny eCaseOpt eCaseSum
   eFind eLet eLet2 eMap emptyAuthStE emptySimE encEC_eval encKEM_eval eval_natEq eval_queryDdh
   fgAuth1KeyGapDhProg fgAuth1KeyStepHalt_agInv2 fgSimToVal fgSimTy findHonestC findHonestC_eval
   findMV findMap2C firstMsgADE_evalHs foldMV fsBase fsLog fsMk fsPows fsUpd gs2Ty
   hdEkAPk hdIkAPk hdMk hdOpkId hdPqspkId hdSpkId isAdvPowsC_eval isGameOpkC_eval isGameSpkC_eval
   isSomeE koskBundleOkPowsC koskSenderOkPowsC kyberCheckE kyberEq letV logScan2C lookupSpkSkC_eval
   mapMV mkSecretPosC_eval nat2Eq nat3Eq oeConsumed oeOpkPk oeOpkSk oeUpd optFst optSnd optU32Eq
   pa2Role pa2RoleVal pa2U pa2V pa2Val paSpkOpt patchC patchC_eval patchKeyTy peCorrupted peIkAPk
   pmAeadCt pmEphAPk quadTy queryPrimC_pow8_eval queryPrimC_x25519_eval resolveSigPkC_eval
   respCand2C respRecToVal rootEntryToVal rootEntryTy rootPatchC rootPatchC_eval sampleSpkPair2C
   sampleSpkPair2Prob sbPqspkPk sbSpkPk sbSpkSk seMk sidEq slice32 stKyb stMk stOpks stPrin
   stSecb stSess stSpks stUpd stUsedN stUsedO stUsedS take_map_of_le take_min_of_le twoSideC
   twoSideC_eval twoSideOptC_eval v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (embedPrim_bind embedPrim_map embedPrim_pure iasMk iasSpqrSalt? idealAuthSessionToVal
   idealAuthSessionTy map_nat3Tuple_id matchIdealAuthHandshakeC matchIdealAuthHandshakeC_eval
   sameSaltKeyE_eval)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
  (liftGdhComp_eval liftGdhToSign_bind liftGdhToSign_map liftGdhToSign_pure
   mem_support_liftGdhToSign)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.DistHelpers
  (evalDist_sampleIndexRange_bind mem_support_sampleIndexRange_lt
   mem_support_sampleIndexRange_of_lt sum_range_mul_div_mod_ennreal)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.sigAndDdhOracle
  gapDhDdhOracle

local instance instMeasurableSpaceListUInt8Recv : MeasurableSpace (List UInt8) := ⊤
local instance instMeasurableSpaceBytesRecv : MeasurableSpace Bytes := ⊤
local instance instDiscreteMeasurableSpaceListUInt8Recv :
    DiscreteMeasurableSpace (List UInt8) := ⟨fun _ => trivial⟩
local instance instDiscreteMeasurableSpaceBytesRecv :
    DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩

/-! ## Generic coupling and encoding injectivity helpers -/

private theorem mem_support_map_iff' {ι : Type} {Sp : OracleSpec ι} {α β : Type}
    (f : α → β) (mx : OracleComp Sp α) {y : β} :
    y ∈ support (f <$> mx) ↔ ∃ x ∈ support mx, f x = y := by
  rw [map_eq_bind_pure_comp, mem_support_bind_iff]
  simp [Function.comp, eq_comm]

private theorem bind_congr_of_map_eq_inj {ι : Type} {spec : OracleSpec ι} {α β γ δ : Type}
    {ma : OracleComp spec α} {mb : OracleComp spec β}
    {f : α → γ} {g : β → γ}
    (hMap : f <$> ma = g <$> mb)
    (hInj : ∀ b1 ∈ support mb, ∀ b2 ∈ support mb, g b1 = g b2 → b1 = b2)
    {kA : α → OracleComp spec δ} {kB : β → OracleComp spec δ}
    (hK : ∀ a ∈ support ma, ∀ b ∈ support mb, f a = g b → kA a = kB b) :
    ma >>= kA = mb >>= kB := by
  classical
  let kMid : γ → OracleComp spec δ := fun c =>
    if h : ∃ b ∈ support mb, g b = c then kB (Classical.choose h) else ma >>= kA
  have hL : ma >>= kA = (f <$> ma) >>= kMid := by
    rw [bind_map_left]
    refine bind_congr_of_forall_mem_support ma fun a ha => ?_
    obtain ⟨b, hb, hgb⟩ := (mem_support_map_iff' g mb).mp
      (hMap ▸ (mem_support_map_iff' f ma).mpr ⟨a, ha, rfl⟩)
    have hex : ∃ b ∈ support mb, g b = f a := ⟨b, hb, hgb⟩
    simpa only [kMid, hex, ↓reduceDIte] using
      hK a ha (Classical.choose hex) (Classical.choose_spec hex).1 (Classical.choose_spec hex).2.symm
  have hR : mb >>= kB = (g <$> mb) >>= kMid := by
    rw [bind_map_left]
    refine bind_congr_of_forall_mem_support mb fun b hb => ?_
    have hex : ∃ b' ∈ support mb, g b' = g b := ⟨b, hb, rfl⟩
    simpa only [kMid, hex, ↓reduceDIte] using congrArg kB
      (hInj b hb (Classical.choose hex) (Classical.choose_spec hex).1
        (Classical.choose_spec hex).2.symm)
  rw [hL, hMap, ← hR]

private theorem drKeyToVal_inj : Function.Injective drKeyToVal :=
  Function.LeftInverse.injective valToDrKey_drKeyToVal

private theorem fgPatchEntryToVal_inj : Function.Injective fgPatchEntryToVal :=
  Function.LeftInverse.injective agValToFgPatchEntry_fgPatchEntryToVal

private theorem rootEntryToVal_inj : Function.Injective rootEntryToVal :=
  Function.LeftInverse.injective agValToRootEntry_rootEntryToVal

private theorem embedVal_inj {t : Ty pqSig} : Function.Injective (embedVal t) :=
  Function.LeftInverse.injective (projVal_embedVal t)

private theorem sessionIdToVal_inj {S : Setup} :
    Function.Injective (sessionIdToVal (S := S)) := by
  intro a b h
  cases a
  all_goals
    cases b
    all_goals
      simp only [sessionIdToVal, sidV, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq] at h
  · exact congrArg₂ SessionId.sendOPK (Fin.ext h.1) (Fin.ext h.2)
  · exact congrArg₂ SessionId.sendNoOPK (Fin.ext h.1) (Fin.ext h.2)
  · rw [Fin.ext h.1, Fin.ext h.2.1, Fin.ext h.2.2]
  · rw [Fin.ext h.1, Fin.ext h.2.1, Fin.ext h.2.2]

private theorem list_map_inj {α β : Type} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} (h : l₁.map f = l₂.map f) : l₁ = l₂ :=
  List.map_injective_iff.mpr hf h

private theorem authStateToVal_inj {S : Setup} :
    Function.Injective (authStateToVal (S := S)) := by
  have hSess : Function.Injective (authSessionEntryToVal (S := S)) := by
    rintro ⟨s1, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨s2, _, _, _, _, _, _, _, _, _, _, _⟩ h
    simp only [authSessionEntryToVal, Prod.mk.injEq] at h
    have hs := sessionIdToVal_inj h.1
    rcases h with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    subst hs
    rfl
  intro a b h
  cases a
  cases b
  simp only [authStateToVal, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  simp only [AuthState.mk.injEq]
  refine ⟨h1, h2, list_map_inj (Function.injective_id.prodMap ?_) h3,
    list_map_inj (Function.injective_id.prodMap ?_) h4,
    list_map_inj ((Function.injective_id (α := ℕ × ℕ × ℕ)).prodMap ?_) h5, list_map_inj hSess h6,
    list_map_inj sessionIdToVal_inj h7, list_map_inj (fun _ _ he => he) h8,
    list_map_inj (fun _ _ he => he) h9, list_map_inj (fun _ _ he => he) h10,
    list_map_inj ?_ h11, list_map_inj ?_ h12, list_map_inj ?_ h13, list_map_inj ?_ h14,
    list_map_inj (Function.injective_id.prodMap drKeyToVal_inj) h15, h16, h17⟩
  all_goals
    intro x y he
    cases x
    cases y
    cases he
    rfl

private theorem fgSimToVal_inj {S : Setup} :
    Function.Injective (fgSimToVal (S := S)) := by
  intro a b h
  cases a
  cases b
  simp only [fgSimToVal, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  simp only [FgAuthSimState.mk.injEq]
  refine ⟨authStateToVal_inj h1, list_map_inj fgPatchEntryToVal_inj h2,
    list_map_inj rootEntryToVal_inj h3,
    list_map_inj (Function.injective_id.prodMap drKeyToVal_inj) h4, h5, list_map_inj ?_ h6, h7⟩
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ he
  cases he
  rfl

private theorem a1g2StToVal_inj_of_agInv2 {S : Setup} {K k : ℕ} {pa : a1gParams2Ty.denote}
    {s1 s2 : FgAuth1KeySimState S}
    (h1 : AgInv2 K k s1) (h2 : AgInv2 K k s2)
    (heq : a1g2StToVal S K pa s1 = a1g2StToVal S K pa s2) :
    s1 = s2 := by
  rcases s1 with ⟨sim1, sig1⟩
  rcases s2 with ⟨sim2, sig2⟩
  simp only [a1g2StToVal, a1gClampedSigB, Prod.mk.injEq] at heq
  have hSim : sim1 = sim2 := fgSimToVal_inj heq.1.2
  have hSig : sig1 = sig2 := by
    have ha : sig1 ≤ min S.N_spk_tot S.N_recv := h1.2.2.1
    have hb : k + (min S.N_spk_tot S.N_recv - sig1) ≤ K := h1.2.2.2
    have hc : sig2 ≤ min S.N_spk_tot S.N_recv := h2.2.2.1
    have hd : k + (min S.N_spk_tot S.N_recv - sig2) ≤ K := h2.2.2.2
    have hSigEq : min K (min S.N_spk_tot S.N_recv) - (min S.N_spk_tot S.N_recv - sig1) =
        min K (min S.N_spk_tot S.N_recv) - (min S.N_spk_tot S.N_recv - sig2) := heq.2
    omega
  subst hSim hSig
  rfl

private theorem liftGdh1_eval_sign {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftGdh1 c e).eval ρ =
      embedVal out <$> liftGdhToSign (c.eval (.cons (projVal a (e.eval ρ)) .nil)) := by
  rw [liftGdh1_eval]
  have hArg : embedEnv (.cons (projVal a (e.eval ρ)) .nil : Env [a]) = .cons (e.eval ρ) .nil := by
    simp only [embedEnv, embedVal_projVal]
  rw [← hArg, mapComp_eval _ _ (comp_queries_zero_of_zero (fun _ => rfl) _), liftGdhComp_eval]

private theorem a1gHaltGuard2E_eval_corrupted {S : Setup} {b : QueryBudget}
    {U V : Bytes} {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)}
    {aux : fgAuthShadowAuxTy.denote} {st : FgAuthSimState S}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (ρ : Env Γ)
    (hPa : projVal a1gParams2Ty (paE.eval ρ) = pa2Val S U V true uIdx bIdx)
    (hSim : projVal fgSimTy (simE.eval ρ) = fgSimToVal st)
    (hShadow : FgSimShadowInv S b c (simE.eval ρ) aux) :
    (a1gHaltGuard2E (AuthKindFuels.ofBudget S b).K_on paE simE).eval ρ =
      isTargetPrinCorrupted uIdx st := by
  rw [a1gHaltGuard2E_eval_eq S b paE simE ρ hShadow, hPa, hSim]
  have hPrinLe : st.base.principals.length ≤ b.q_total := by
    have hb : AuthBaseValOnlineBounded (c 0) (authStateToVal st.base) := by
      have h0 := (AuthBaseAtomOnlineBounded.iff_embedVal _).mp
        ((embedVal_projVal authStateTy (simE.eval ρ).1).symm ▸ hShadow.base_online)
      rwa [show projVal authStateTy (simE.eval ρ).1 = authStateToVal st.base from
        congrArg Prod.fst hSim] at h0
    have hp := hb.principals_le
    have := hShadow.counter_inv.on_le
    simp only [authStateToVal, List.length_map] at hp
    omega
  simp only [legHaltGuardE, eCaseSum, pa2Role, pa2Val, pa2RoleVal, eCaseOpt, eFind,
    Expr.findBounded, stPrin, fsBase, eval_natEq, peCorrupted, Expr.eval, v, Ext.step_wk,
    Ext.refl_wk, Env.get_vz, Env.get_vs, fgSimToVal, authStateToVal,
    take_map_of_le _ _ hPrinLe, ↓reduceIte, isTargetPrinCorrupted, List.find?_map,
    Function.comp_def, Prod.map, id_eq]
  cases st.base.principals.find? (fun p => p.1 == uIdx) with
  | none => rfl
  | some _ => rfl

/-! ## State invariant `RecvSimInv` and shared state helpers -/

/-- Relational simulation invariant between atomic state `stAtom : a1g2RecvShadowStTy.denote`
and shallow `.g4_fn` simulator state `stSh : FgAuthM5RecvSimState S`. -/
private structure RecvSimInv (S : Setup) (b : QueryBudget) (U V : Bytes) (uIdx bIdx : ℕ)
    (c : Fin 4 → ℕ) (stAtom : a1g2RecvShadowStTy.denote) (stSh : FgAuthM5RecvSimState S) : Prop where
  pa_eq        : projVal a1gParams2Ty stAtom.1.1.1.1 = pa2Val S U V true uIdx bIdx
  sim_eq       : projVal fgSimTy stAtom.1.1.1.2 = fgSimToVal stSh.sim
  sigB_eq      : stAtom.1.1.2 = a1gClampedSigB S b.q_total ⟨stSh.sim, stSh.sigBudget⟩
  extra_eq     : projVal m5RecvExtraTy stAtom.2 =
    (stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs)
  shadow_inv   : FgSimShadowInv S b c stAtom.1.1.1.2 stAtom.1.2
  ag_inv       : AgInv2 b.q_total (b.q_total - c 3) ⟨stSh.sim, stSh.sigBudget⟩
  ideal_len    : stSh.idealSessions.length ≤ c 0
  sendRecs_len : stSh.sendRecs.length ≤ c 0

private def mkWrapA (stAtom : a1g2RecvShadowStTy.denote) (r1 : authRespTy.denote)
    (sV : fgSimTy.denote) (saux : sessAuxLegTy.denote) (ex : (embedTy m5RecvExtraTy).denote) :
    authRespAtomicTy.denote × a1g2RecvShadowStTy.denote :=
  (embedVal authRespTy r1,
    (((stAtom.1.1.1.1, embedVal fgSimTy sV), stAtom.1.1.2),
      (embedVal (.list seqFgEntryTy) saux.1, saux.2.1, auxFgRoAvl stAtom.1.2,
       embedVal (.list seqRootEntryTy) saux.2.2.1, saux.2.2.2, auxFgRootRoAvl stAtom.1.2,
       auxRawAvl stAtom.1.2)),
    ex)

private def sendWrapA (stAtom : a1g2RecvShadowStTy.denote)
    (r : (Ty.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))).denote) :
    authRespAtomicTy.denote × a1g2RecvShadowStTy.denote :=
  mkWrapA stAtom r.1 r.2.1 r.2.2.1 (embedVal m5RecvExtraTy r.2.2.2)

private def recvWrapA (stAtom : a1g2RecvShadowStTy.denote)
    (r : (Ty.prod authRespTy (.prod fgSimTy sessAuxLegTy)).denote) :
    authRespAtomicTy.denote × a1g2RecvShadowStTy.denote :=
  mkWrapA stAtom r.1 r.2.1 r.2.2 stAtom.2

private theorem sendWrapA_eq_mkWrapA (stAtom : a1g2RecvShadowStTy.denote)
    {r1 r2 : authRespTy.denote} {s1 s2 : fgSimTy.denote} {u1 u2 : sessAuxLegTy.denote}
    {e1 e2 : m5RecvExtraTy.denote}
    (hr : r1 = r2) (hs : s1 = s2) (hu : u1 = u2) (he : e1 = e2) :
    sendWrapA stAtom (r1, (s1, (u1, e1))) =
      mkWrapA stAtom r2 s2 u2 (embedVal m5RecvExtraTy e2) := by
  subst hr hs hu he
  rfl

private theorem recvWrapA_eq_mkWrapA (stAtom : a1g2RecvShadowStTy.denote)
    {r1 r2 : authRespTy.denote} {s1 s2 : fgSimTy.denote} {u1 u2 : sessAuxLegTy.denote}
    (hr : r1 = r2) (hs : s1 = s2) (hu : u1 = u2) :
    recvWrapA stAtom (r1, (s1, u1)) = mkWrapA stAtom r2 s2 u2 stAtom.2 := by
  subst hr hs hu
  rfl

private def sauxOfAtom (stAtom : a1g2RecvShadowStTy.denote) : sessAuxLegTy.denote :=
  (projVal (.list seqFgEntryTy) (auxFgSess stAtom.1.2),
    (auxFgCtr stAtom.1.2,
      (projVal (.list seqRootEntryTy) (auxFgRootSess stAtom.1.2), auxFgRootCtr stAtom.1.2)))

private theorem agrow_mk {S : Setup} {st st' : FgAuthSimState S}
    (h1 : st'.base.principals.length ≤ st.base.principals.length + 1 := by exact Nat.le_succ _)
    (h2 : st'.base.spkBundles.length ≤ st.base.spkBundles.length + 1 := by exact Nat.le_succ _)
    (h3 : st'.base.opkEntries.length ≤ st.base.opkEntries.length + 1 := by exact Nat.le_succ _)
    (h4 : st'.base.sessions.length ≤ st.base.sessions.length + 1 := by exact Nat.le_succ _)
    (h5 : st'.base.usedSendSessions.length ≤ st.base.usedSendSessions.length + 1 :=
      by exact Nat.le_succ _)
    (h6 : st'.base.usedRecvOPK.length ≤ st.base.usedRecvOPK.length + 1 := by exact Nat.le_succ _)
    (h7 : st'.base.usedRecvNoOPK.length ≤ st.base.usedRecvNoOPK.length + 1 :=
      by exact Nat.le_succ _)
    (h8 : st'.base.seenKyberBaseKeys.length ≤ st.base.seenKyberBaseKeys.length + 1 :=
      by exact Nat.le_succ _)
    (h9 : st'.base.roCache.length ≤ st.base.roCache.length + 1 := by exact Nat.le_succ _)
    (h10 : st'.base.rootRoCache.length ≤ st.base.rootRoCache.length + 1 := by exact Nat.le_succ _)
    (h11 : st'.base.advKeys.length ≤ st.base.advKeys.length + 1 := by exact Nat.le_succ _)
    (h12 : st'.rawRoCache.length ≤ st.rawRoCache.length + 1 := by exact Nat.le_succ _)
    (h13 : st'.advKeyPows.length ≤ st.advKeyPows.length + 1 := by exact Nat.le_succ _) :
    AGrow st st' :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

private theorem agInv2_upd_sim {S : Setup} {K k : ℕ} {st : FgAuthM5RecvSimState S}
    (h : AgInv2 K (k + 1) ⟨st.sim, st.sigBudget⟩)
    (sim' : FgAuthSimState S) (hGrow : AGrow st.sim sim')
    (hResp : sim'.respRecs.length ≤ st.sim.respRecs.length + 1) :
    AgInv2 K k ⟨sim', st.sigBudget⟩ :=
  ⟨AgInv.of_grow K k st.sim sim' h.1 hGrow,
   by
     have := h.2.1
     dsimp only at *
     omega,
   h.2.2.1,
   Nat.le_trans (Nat.add_le_add_right (Nat.le_succ _) _) h.2.2.2⟩

private theorem bumpPred_on_eqs {S : Setup} (c : Fin 4 → ℕ) (t : AuthQuery S)
    (hon : authSimPred S 0 t) :
    bumpPred (authSimPred S) c t 0 = c 0 + 1 ∧ bumpPred (authSimPred S) c t 1 = c 1 ∧
      bumpPred (authSimPred S) c t 2 = c 2 ∧ bumpPred (authSimPred S) c t 3 = c 3 + 1 := by
  have hp := authSimPred_partition t
  simp only [hon, ↓reduceIte] at hp
  have h1 : ¬ authSimPred S 1 t := fun h => by
    simp only [h, ↓reduceIte] at hp
    split_ifs at hp
    all_goals omega
  have h2 : ¬ authSimPred S 2 t := fun h => by
    simp only [h, h1, ↓reduceIte] at hp
    omega
  exact ⟨by simp [bumpPred, hon], by simp [bumpPred, h1],
    by simp [bumpPred, h2], by simp [bumpPred, authSimPred]⟩

section RecvSimInvLemmas

variable {S : Setup} {b : QueryBudget} {U V : Bytes} {uIdx bIdx : ℕ} {c : Fin 4 → ℕ}
  {stAtom : a1g2RecvShadowStTy.denote} {stSh : FgAuthM5RecvSimState S}

private theorem RecvSimInv.sim_embed_eq (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    embedVal fgSimTy (fgSimToVal stSh.sim) = stAtom.1.1.1.2 := by
  rw [← h.sim_eq, embedVal_projVal]

private theorem RecvSimInv.base_online_val (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    AuthBaseValOnlineBounded (c 0) (authStateToVal stSh.sim.base) := by
  rw [← AuthBaseAtomOnlineBounded.iff_embedVal]
  have h1 := h.shadow_inv.base_online
  rwa [← h.sim_embed_eq] at h1

private theorem RecvSimInv.c0_le_kon (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    c 0 ≤ (AuthKindFuels.ofBudget S b).K_on := by
  have := h.shadow_inv.counter_inv.on_le
  dsimp only [AuthKindFuels.ofBudget]
  omega

private theorem RecvSimInv.resp_len (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    stSh.sim.respRecs.length ≤ c 0 := by
  have h1 := h.shadow_inv.resp_len
  rw [← h.sim_embed_eq] at h1
  simpa [embedVal, fgSimToVal] using h1

private theorem RecvSimInv.log_len (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    stSh.sim.advRoLog.length ≤ c 1 := by
  have h1 := h.shadow_inv.log_len
  rw [← h.sim_embed_eq] at h1
  simpa [embedVal, fgSimToVal] using h1

private theorem RecvSimInv.base_kon (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    AuthBaseValOnlineBounded (AuthKindFuels.ofBudget S b).K_on (authStateToVal stSh.sim.base) :=
  h.base_online_val.mono h.c0_le_kon

private theorem RecvSimInv.prin_le_kon (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    stSh.sim.base.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on :=
  (List.length_map _).symm ▸ h.base_kon.principals_le

private theorem RecvSimInv.spk_le_kon (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    stSh.sim.base.spkBundles.length ≤ (AuthKindFuels.ofBudget S b).K_on :=
  (List.length_map _).symm ▸ h.base_kon.spkBundles_le

private theorem RecvSimInv.opk_le_kon (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    stSh.sim.base.opkEntries.length ≤ (AuthKindFuels.ofBudget S b).K_on :=
  (List.length_map _).symm ▸ h.base_kon.opkEntries_le

private theorem RecvSimInv.pows_le_kon (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    stSh.sim.advKeyPows.length ≤ (AuthKindFuels.ofBudget S b).K_on := by
  have h1 := h.shadow_inv.pows_len
  rw [← h.sim_embed_eq] at h1
  exact (show stSh.sim.advKeyPows.length ≤ c 0 by simpa [embedVal, fgSimToVal] using h1).trans
    h.c0_le_kon

private theorem RecvSimInv.bump_unchanged (t : AuthQuery S)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (h : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t) stAtom stSh := by
  have h3 : c 3 + 1 ≤ b.q_total := hroom 3 trivial
  have hBump3 : bumpPred (authSimPred S) c t 3 = c 3 + 1 := by simp [bumpPred, authSimPred]
  have hBump0 : c 0 ≤ bumpPred (authSimPred S) c t 0 := by
    simp only [bumpPred]
    split_ifs
    all_goals omega
  exact
    { h with
      shadow_inv := h.shadow_inv.bump_unchanged t hroom
      ag_inv := hBump3 ▸ AgInv2.mono b.q_total (b.q_total - (c 3 + 1)) _
        ((show b.q_total - c 3 = b.q_total - (c 3 + 1) + 1 by omega) ▸ h.ag_inv)
      ideal_len := h.ideal_len.trans hBump0
      sendRecs_len := h.sendRecs_len.trans hBump0 }

private theorem RecvSimInv.fgShadow_saux (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    FgTableShadow S b (c 0) (c 1)
      (embedVal (.list fgPatchEntryTy) (stSh.sim.fgL.map fgPatchEntryToVal))
      (auxFgRoAvl stAtom.1.2) (embedVal (.list seqFgEntryTy) (sauxOfAtom stAtom).1)
      (sauxOfAtom stAtom).2.1 := by
  have h1 := hInv.shadow_inv.fg_shadow
  rw [← hInv.sim_embed_eq] at h1
  dsimp only [sauxOfAtom]
  rwa [embedVal_projVal]

private theorem RecvSimInv.rootShadow_saux (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    RootTableShadow S b (c 0) (c 2)
      (embedVal (.list rootEntryTy) (stSh.sim.fgRootL.map rootEntryToVal))
      (auxFgRootRoAvl stAtom.1.2) (embedVal (.list seqRootEntryTy) (sauxOfAtom stAtom).2.2.1)
      (sauxOfAtom stAtom).2.2.2 := by
  have h1 := hInv.shadow_inv.root_shadow
  rw [← hInv.sim_embed_eq] at h1
  dsimp only [sauxOfAtom]
  rwa [embedVal_projVal]

private theorem RecvSimInv.fgShadow_mono_saux (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    FgTableShadow S b (c 0 + 1) (c 1)
      (embedVal (.list fgPatchEntryTy) (stSh.sim.fgL.map fgPatchEntryToVal))
      (auxFgRoAvl stAtom.1.2) (embedVal (.list seqFgEntryTy) (sauxOfAtom stAtom).1)
      (sauxOfAtom stAtom).2.1 := by
  obtain ⟨fgT, hRel, hA, hB, hC, hD⟩ := hInv.fgShadow_saux
  exact ⟨fgT, hRel.mono_cap (by omega), by omega, hB, by omega, hD⟩

private theorem RecvSimInv.rootShadow_mono_saux (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    RootTableShadow S b (c 0 + 1) (c 2)
      (embedVal (.list rootEntryTy) (stSh.sim.fgRootL.map rootEntryToVal))
      (auxFgRootRoAvl stAtom.1.2) (embedVal (.list seqRootEntryTy) (sauxOfAtom stAtom).2.2.1)
      (sauxOfAtom stAtom).2.2.2 := by
  obtain ⟨rtT, hRel, hA, hB, hC, hD⟩ := hInv.rootShadow_saux
  exact ⟨rtT, hRel.mono_cap (by omega), by omega, hB, by omega, hD⟩

private theorem RecvSimInv.base_online_succ (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    AuthBaseAtomOnlineBounded (c 0 + 1)
      (embedVal authStateTy (authStateToVal stSh.sim.base)) := by
  have h1 := hInv.shadow_inv.base_online.mono (Nat.le_succ (c 0))
  rwa [← hInv.sim_embed_eq] at h1

private structure OnlineStepCtx (S : Setup) (b : QueryBudget) (β : Type) where
  U : Bytes
  V : Bytes
  uIdx : ℕ
  bIdx : ℕ
  c : Fin 4 → ℕ
  stAtom : a1g2RecvShadowStTy.denote
  stSh : FgAuthM5RecvSimState S
  t : AuthQuery S
  hon : authSimPred S 0 t
  hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j
  hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh
  kA : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec β
  kS : AuthResponse × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec β
  hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
    RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t) pA.2 pS.2 →
    kA pA = kS pS

private theorem OnlineStepCtx.mkWrap_k {β : Type} (ctx : OnlineStepCtx S b β)
    (r : AuthResponse) (stSh' : FgAuthM5RecvSimState S)
    (saux' : sessAuxLegTy.denote) (exAtom' : (embedTy m5RecvExtraTy).denote)
    (hEx : projVal m5RecvExtraTy exAtom' =
      (stSh'.idealSessions.map idealAuthSessionToVal, stSh'.sendRecs))
    (hBaseAtom' : AuthBaseAtomOnlineBounded (ctx.c 0 + 1)
      (embedVal authStateTy (authStateToVal stSh'.sim.base)) := by exact ctx.hInv.base_online_succ)
    (hRespLen' : stSh'.sim.respRecs.length ≤ ctx.stSh.sim.respRecs.length + 1 :=
      by exact Nat.le_succ _)
    (hGrow : AGrow ctx.stSh.sim stSh'.sim := by exact agrow_mk)
    (hFgSh' : FgTableShadow S b (ctx.c 0 + 1) (ctx.c 1)
      (embedVal (.list fgPatchEntryTy) (stSh'.sim.fgL.map fgPatchEntryToVal))
      (auxFgRoAvl ctx.stAtom.1.2) (embedVal (.list seqFgEntryTy) saux'.1) saux'.2.1 :=
      by exact ctx.hInv.fgShadow_mono_saux)
    (hRtSh' : RootTableShadow S b (ctx.c 0 + 1) (ctx.c 2)
      (embedVal (.list rootEntryTy) (stSh'.sim.fgRootL.map rootEntryToVal))
      (auxFgRootRoAvl ctx.stAtom.1.2) (embedVal (.list seqRootEntryTy) saux'.2.2.1) saux'.2.2.2 :=
      by exact ctx.hInv.rootShadow_mono_saux)
    (hIdealLen' : stSh'.idealSessions.length ≤ ctx.c 0 + 1 :=
      by exact Nat.le_succ_of_le ctx.hInv.ideal_len)
    (hSendRecsLen' : stSh'.sendRecs.length ≤ ctx.c 0 + 1 :=
      by exact Nat.le_succ_of_le ctx.hInv.sendRecs_len)
    (hSigBSh : stSh'.sigBudget = ctx.stSh.sigBudget := by rfl)
    (hRaw : stSh'.sim.rawRoCache = ctx.stSh.sim.rawRoCache := by rfl)
    (hLog : stSh'.sim.advRoLog = ctx.stSh.sim.advRoLog := by rfl)
    (hPows : stSh'.sim.advKeyPows = ctx.stSh.sim.advKeyPows := by rfl) :
    ctx.kA (mkWrapA ctx.stAtom (authRespToVal r) (fgSimToVal stSh'.sim) saux' exAtom') =
      ctx.kS (r, stSh') := by
  have h3 : ctx.c 3 + 1 ≤ b.q_total := ctx.hroom 3 trivial
  obtain ⟨hBump0, hBump1, hBump2, hBump3⟩ := bumpPred_on_eqs ctx.c ctx.t ctx.hon
  have hSimEq := ctx.hInv.sim_embed_eq
  have hRespAtomLen' : (embedVal fgSimTy (fgSimToVal stSh'.sim)).2.2.2.2.2.1.length ≤
      ctx.c 0 + 1 := by
    have := ctx.hInv.resp_len
    simp only [embedVal, fgSimToVal, List.length_map]
    omega
  have hPowsEq :
      (embedVal fgSimTy (fgSimToVal stSh'.sim)).2.2.2.2.2.2 = ctx.stAtom.1.1.1.2.2.2.2.2.2.2 :=
    (congrArg (embedVal (.list (.prod (B 32) (B 32)))) hPows).trans
      (congrArg (fun x => x.2.2.2.2.2.2) hSimEq)
  have hLogEq :
      (embedVal fgSimTy (fgSimToVal stSh'.sim)).2.2.2.2.1 = ctx.stAtom.1.1.1.2.2.2.2.2.1 :=
    (congrArg (embedVal (.list (B 192))) hLog).trans (congrArg (fun x => x.2.2.2.2.1) hSimEq)
  have hRawEq :
      (embedVal fgSimTy (fgSimToVal stSh'.sim)).2.2.2.1 = ctx.stAtom.1.1.1.2.2.2.2.1 := by
    rw [← hSimEq]
    exact congrArg (fun l => embedVal (.list (.prod (B 192) drKeyTy))
      (l.map (Prod.map id drKeyToVal))) hRaw
  refine ctx.hK _ (r, stSh')
    ((authRdec_embedVal S ctx.t (authRespToVal r)).trans (agValToAuthResp_authRespToVal r))
    { pa_eq := ctx.hInv.pa_eq
      sim_eq := by
        dsimp only [mkWrapA]
        exact projVal_embedVal fgSimTy _
      sigB_eq := by
        dsimp only [mkWrapA]
        rw [ctx.hInv.sigB_eq, ← hSigBSh]
        rfl
      extra_eq := hEx
      shadow_inv :=
        { counter_inv := ctx.hInv.shadow_inv.counter_inv.bump ctx.t ctx.hroom
          base_online := hBump0 ▸ hBaseAtom'
          pows_len := hBump0 ▸ hPowsEq ▸ Nat.le_succ_of_le ctx.hInv.shadow_inv.pows_len
          resp_len := hBump0 ▸ hRespAtomLen'
          log_len := hBump1 ▸ hLogEq ▸ ctx.hInv.shadow_inv.log_len
          fg_shadow := hBump0 ▸ hBump1 ▸ hFgSh'
          root_shadow := hBump0 ▸ hBump2 ▸ hRtSh'
          raw_rel := hRawEq ▸ ctx.hInv.shadow_inv.raw_rel
          raw_len := hBump1 ▸ hRawEq ▸ ctx.hInv.shadow_inv.raw_len }
      ag_inv := hBump3 ▸ hSigBSh.symm ▸ agInv2_upd_sim
        ((show b.q_total - ctx.c 3 = b.q_total - (ctx.c 3 + 1) + 1 by omega) ▸ ctx.hInv.ag_inv)
        stSh'.sim hGrow hRespLen'
      ideal_len := hBump0 ▸ hIdealLen'
      sendRecs_len := hBump0 ▸ hSendRecsLen' }

private theorem ret_wrap_eq {α β : Type} {f : α → OracleComp GdhSignSimSpec β}
    {g : AuthResponse × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec β}
    {a1 a2 : α} {mS : OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S)}
    {r : AuthResponse} {st : FgAuthM5RecvSimState S}
    (ha : a1 = a2) (hm : mS = pure (r, st)) (h : f a2 = g (r, st)) :
    f a1 = (liftGdhToSign mS >>= g) := by
  rw [ha, hm, liftGdhToSign_pure, pure_bind]
  exact h

private theorem eCaseOpt_authResp_eval {α : Type} {Γ : List (Ty pqSig)} {a : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)} {rNoneE : Expr pqxdhOps Γ authRespTy}
    {rSomeE : Var (a :: Γ) a → Expr pqxdhOps (a :: Γ) authRespTy} {env : Env Γ}
    (o : Option α) (f : α → a.denote) {rSome rNone : AuthResponse}
    (he : e.eval env = o.map f)
    (hNone : rNoneE.eval env = authRespToVal rNone)
    (hSome : ∀ x, (rSomeE .vz).eval (.cons (f x) env) = authRespToVal rSome) :
    (eCaseOpt e rNoneE rSomeE).eval env =
      authRespToVal (if o.isSome then rSome else rNone) := by
  simp only [eCaseOpt, Expr.eval, he]
  cases o with
  | none => exact hNone
  | some x => exact hSome x

private theorem opt_ite_pure {α γ δ : Type} (o : Option α) (a b : γ) (st : δ) :
    (if o.isSome then (pure (a, st) : OracleComp GdhSimSpec (γ × δ)) else pure (b, st)) =
      pure (if o.isSome then a else b, st) := by
  cases o
  all_goals rfl

end RecvSimInvLemmas

/-! ## Unified handler dispatch and 8 shared non-session arms -/

private def isNonSessQ {S : Setup} : AuthQuery S → Bool
  | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => false
  | _ => true

private theorem a1g2RecvKindHandle_eval (S : Setup) (b : QueryBudget)
    (stAtom : a1g2RecvShadowStTy.denote) (t : AuthQuery S) :
    let F := AuthKindFuels.ofBudget S b
    (a1g2RecvKindProg S b).handle.eval (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) =
      dispatchAuthQEval (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) t
        (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
        (a1gRecvLiftA1gArm (a1gArm_genSPK F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
        (a1gRecvArm_send S F true) (a1gRecvArm_send S F false)
        (a1gRecvArm_recv S F true) (a1gRecvArm_recv S F false)
        (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
        (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F)) :=
  dispatchAuthQ_eval_qenc .v1 (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) t rfl
    _ _ _ _ _ _ _ _ _ _ _ _

private theorem a1gRecvLiftA1gArm_eval {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (x : qTy.denote) (s1 : a1g2ShadowStTy.denote) (ex : (embedTy m5RecvExtraTy).denote)
    (q : authQueryAtomicTy.denote) :
    (a1gRecvLiftA1gArm arm).eval (.cons x (.cons (s1, ex) (.cons q .nil))) =
      Prod.map id (fun s1' => (s1', ex)) <$> arm.eval (.cons x (.cons s1 (.cons q .nil))) := by
  simp only [a1gRecvLiftA1gArm, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get, pure_bind]
  rw [compRename_eval arm (liftA1gArmRen (a := qTy) (b := a1g2ShadowStTy)
        (c := a1g2RecvShadowStTy) (d := authQueryAtomicTy))
      (.cons x (.cons s1 (.cons q .nil)))
      (.cons s1 (.cons x (.cons (s1, ex) (.cons q .nil))))
      (fun w => by
        cases w with
        | zero => rfl
        | succ w =>
          cases w with
          | zero => rfl
          | succ w =>
            cases w with
            | zero => rfl
            | succ z => nomatch z)]
  simp only [map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]

private theorem isNonSess_eq {S : Setup} (t : AuthQuery S) (hNS : isNonSessQ t = true)
    (s1 : a1g2ShadowStTy.denote) (ex : (embedTy m5RecvExtraTy).denote) (b : QueryBudget) :
    (a1g2RecvKindProg S b).handle.eval (.cons (s1, ex) (.cons ((authCodec S).qenc t) .nil)) =
      Prod.map id (fun s1' => (s1', ex)) <$>
        (a1g2KindProg S b).handle.eval (.cons s1 (.cons ((authCodec S).qenc t) .nil)) := by
  rw [a1g2RecvKindHandle_eval S b (s1, ex) t,
    show (a1g2KindProg S b).handle.eval (.cons s1 (.cons ((authCodec S).qenc t) .nil)) = _ from
      dispatchAuthQ_eval_qenc .v1 (.cons s1 (.cons ((authCodec S).qenc t) .nil)) t rfl
        _ _ _ _ _ _ _ _ _ _ _ _]
  cases t with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => cases hNS
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
    exact a1gRecvLiftA1gArm_eval _ _ s1 ex _

private theorem fgAuthM5RecvStepHalt_nonSess_eq {S : Setup} (uIdx bIdx maxLen : ℕ) (U V : Bytes)
    (t : AuthQuery S) (stSh : FgAuthM5RecvSimState S) (hNS : isNonSessQ t = true) :
    fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V t stSh =
      Prod.map id (fun st1 : FgAuth1KeySimState S =>
        ({ stSh with
           sim := st1.sim
           sigBudget := st1.sigBudget } : FgAuthM5RecvSimState S)) <$>
        fgAuth1KeyStepHalt true uIdx bIdx S maxLen U V t ⟨stSh.sim, stSh.sigBudget⟩ := by
  unfold fgAuthM5RecvStepHalt fgAuth1KeyStepHalt
  by_cases hC : isTargetPrinCorrupted uIdx stSh.sim = true
  · simp only [hC, Bool.true_and, ↓reduceIte, map_pure, Prod.map, id_eq]
  · simp only [hC, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
    unfold fgAuthM5RecvStep fgAuth1KeyStep
    cases t with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => cases hNS
    | initPrin _ | genSPK _ _ =>
      simp only [map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
    | corruptIK _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _
    | revealDhSecrets | registerKey _ =>
      unfold liftAuthSimStep1Key
      simp only [map_bind, map_pure, Prod.map, id_eq]

private theorem recvHandle_nonSess_sim {S : Setup} {b : QueryBudget} {U V : Bytes}
    {uIdx bIdx : ℕ} {c : Fin 4 → ℕ} {stAtom : a1g2RecvShadowStTy.denote}
    {stSh : FgAuthM5RecvSimState S} (t : AuthQuery S) (hNS : isNonSessQ t = true)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    {β : Type}
    (kA : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec β)
    (kS : AuthResponse × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((a1g2RecvKindProg S b).handle.eval (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
      (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V t stSh >>= kS) := by
  rcases stAtom with ⟨s1, ex⟩
  obtain ⟨hForget, hSupGdh⟩ :=
    (a1g2KindProg_forgetSim S b (U, V)).hHandle c s1 t hc hroom hInv.shadow_inv
  have h3 : c 3 + 1 ≤ b.q_total := hroom 3 trivial
  have hBump3 : bumpPred (authSimPred S) c t 3 = c 3 + 1 := by simp [bumpPred, authSimPred]
  have hBump0 : c 0 ≤ bumpPred (authSimPred S) c t 0 := by
    simp only [bumpPred]
    split_ifs
    all_goals omega
  have hAgStep : AgInv2 b.q_total ((b.q_total - (c 3 + 1)) + 1) ⟨stSh.sim, stSh.sigBudget⟩ :=
    (show b.q_total - c 3 = b.q_total - (c 3 + 1) + 1 by omega) ▸ hInv.ag_inv
  have hAgOut := fgAuth1KeyStepHalt_agInv2 true uIdx bIdx b.q_total (b.q_total - (c 3 + 1)) U V t
    ⟨stSh.sim, stSh.sigBudget⟩ hAgStep
  have hOldEval :
      (gdhOldAtomicProg S b).handle.eval
          (.cons (forgetGdh s1) (.cons ((authCodec S).qenc t) .nil)) =
        (fun r => (embedVal authRespTy (authRespToVal r.1),
          embedVal a1g2StTy (a1g2StToVal S b.q_total (pa2Val S U V true uIdx bIdx) r.2))) <$>
        fgAuth1KeyStepHalt true uIdx bIdx S b.q_total U V t ⟨stSh.sim, stSh.sigBudget⟩ := by
    rw [show forgetGdh s1 = embedVal a1g2StTy
        (a1g2StToVal S b.q_total (pa2Val S U V true uIdx bIdx) ⟨stSh.sim, stSh.sigBudget⟩) from
      Prod.ext (Prod.ext
        ((embedVal_projVal a1gParams2Ty _).symm.trans (congrArg (embedVal a1gParams2Ty) hInv.pa_eq))
        hInv.sim_embed_eq.symm) hInv.sigB_eq]
    dsimp only [gdhOldAtomicProg, liftAuth1Stage, fgAuth1KeyGapDhProg]
    refine (liftAuthHandle_eval tlAuthSigDdh S (fun _ => rfl) (a1g2HandleDsl S b.q_total) _ t).trans
      ?_
    rw [show (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t = authQueryToVal t by
        cases t
        all_goals rfl,
      a1g2HandleDsl_eval S b.q_total ⟨stSh.sim, stSh.sigBudget⟩ U V true uIdx bIdx hAgStep t,
      Functor.map_map]
    rfl
  rw [isNonSess_eq t hNS s1 ex b,
    fgAuthM5RecvStepHalt_nonSess_eq uIdx bIdx b.q_total U V t stSh hNS]
  erw [bind_map_left, bind_map_left]
  refine bind_congr_of_map_eq_inj (f := Prod.map id forgetGdh)
    (g := fun r => (embedVal authRespTy (authRespToVal r.1),
      embedVal a1g2StTy (a1g2StToVal S b.q_total (pa2Val S U V true uIdx bIdx) r.2)))
    (hForget.trans hOldEval) ?_ ?_
  · intro r1 hr1 r2 hr2 hEq
    simp only [Prod.mk.injEq] at hEq
    exact Prod.ext
      (Function.LeftInverse.injective agValToAuthResp_authRespToVal (embedVal_inj hEq.1))
      (a1g2StToVal_inj_of_agInv2 (hAgOut r1 hr1) (hAgOut r2 hr2) (embedVal_inj hEq.2))
  · intro pA hpA rS hrS hEq
    simp only [Prod.map, id_eq, Prod.mk.injEq] at hEq
    have hProjSt : projVal a1g2StTy pA.2.1 =
        a1g2StToVal S b.q_total (pa2Val S U V true uIdx bIdx) rS.2 := by
      simpa only [projVal_embedVal, forgetGdh] using congrArg (projVal a1g2StTy) hEq.2
    refine hK (pA.1, (pA.2, ex))
      (rS.1,
        { stSh with
          sim := rS.2.sim
          sigBudget := rS.2.sigBudget })
      (hEq.1.symm ▸
        (authRdec_embedVal S t (authRespToVal rS.1)).trans (agValToAuthResp_authRespToVal rS.1))
      { pa_eq := congrArg (fun x => x.1.1) hProjSt
        sim_eq := congrArg (fun x => x.1.2) hProjSt
        sigB_eq := congrArg Prod.snd hProjSt
        extra_eq := hInv.extra_eq
        shadow_inv := hSupGdh pA hpA
        ag_inv := hBump3 ▸ hAgOut rS hrS
        ideal_len := hInv.ideal_len.trans hBump0
        sendRecs_len := hInv.sendRecs_len.trans hBump0 }

/-! ## Shared evaluation combinators and subroutine lemmas for `send` and `recv` -/

section StepCombinators

variable {Γ : List (Ty pqSig)} {a b : Ty pqSig} {α β : Type}

private def mkSendPreKeyMsg (uEntry : PrincipalEntry) (bu : PreKeyBundleInput)
    (ekAPk kemCt ephAPk pqRatchetMsg aeadCt : Bytes) : PreKeyMsg :=
  { hdr :=
      { ikAPk := uEntry.ikAPk
        ekAPk := ekAPk
        spkId := bu.spkId
        opkId? := bu.opkB?.map Prod.fst
        pqspkId := bu.pqspkId
        kemCt := kemCt }
    ephAPk := ephAPk
    pqRatchetMsg := pqRatchetMsg
    aeadCt := aeadCt }

private theorem wm_send_eval {Γ : List (Ty pqSig)} (env : Env Γ)
    (buE : Expr pqxdhOps Γ preKeyBundleTy)
    {ikE ekE ephE : Expr pqxdhOps Γ (B 32)} {kemE : Expr pqxdhOps Γ (B 1568)}
    {pqE ctE : Expr pqxdhOps Γ (B authMaxWireLen)}
    (uEntry : PrincipalEntry) (bu : PreKeyBundleInput) (ekAPk kemCt ephAPk pqMsg aeadCt : Bytes)
    (hBu : buE.eval env = preKeyBundleToVal bu)
    (hIk : ikE.eval env = uEntry.ikAPk) (hEk : ekE.eval env = ekAPk)
    (hKem : kemE.eval env = kemCt) (hEph : ephE.eval env = ephAPk)
    (hPq : pqE.eval env = pqMsg) (hCt : ctE.eval env = aeadCt) :
    (Expr.pair (hdMk ikE ekE (buSpkId buE) (optFst (buOpkB buE)) (buPqspkId buE) kemE)
      (.pair ephE (.pair pqE ctE)) : Expr pqxdhOps Γ preKeyMsgTy).eval env =
      preKeyMsgToVal (mkSendPreKeyMsg uEntry bu ekAPk kemCt ephAPk pqMsg aeadCt) := by
  simp only [Expr.eval, optFst, eCaseOpt, buOpkB, hBu, hIk, hEk, hKem, hEph, hPq, hCt,
    mkSendPreKeyMsg, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV, hdrV,
    preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV]
  cases bu.opkB?
  all_goals rfl

private theorem se_send_eval {S : Setup} {Γ : List (Ty pqSig)} (env : Env Γ)
    (buE : Expr pqxdhOps Γ preKeyBundleTy) {sidE : Expr pqxdhOps Γ sessionIdTy}
    {spkHE pqspkHE freshE : Expr pqxdhOps Γ .bool} {ekSkE ephSkE : Expr pqxdhOps Γ (B 32)}
    {m0E m1E : Expr pqxdhOps Γ (B authMaxMsgLen)}
    (bu : PreKeyBundleInput) (se : AuthInitiatorEntry S) (m0 m1 : Bytes)
    (hBu : buE.eval env = preKeyBundleToVal bu) (hSid : sidE.eval env = sessionIdToVal se.sid)
    (hSpkH : spkHE.eval env = se.spkHonest) (hPqH : pqspkHE.eval env = se.pqspkHonest)
    (hEkS : ekSkE.eval env = se.ekASk) (hEphS : ephSkE.eval env = se.ephASk)
    (hFresh : freshE.eval env = se.fresh) (hM0 : m0E.eval env = m0) (hM1 : m1E.eval env = m1)
    (hPIk : bu.ikB = se.peerIkPk := by rfl) (hPSpk : bu.spkB = se.peerSpkPk := by rfl)
    (hPOpk : bu.opkB?.map Prod.snd = se.peerOpkPk? := by rfl)
    (hPPq : bu.pqspkB = se.peerPqspkPk := by rfl) (hOpkH : false = se.opkHonest := by rfl)
    (hChal : (se.fresh && (m0 != m1)) = se.challenged := by rfl) :
    (seMk sidE (buIkB buE) (buSpkB buE) (optSnd (buOpkB buE)) (buPqspkB buE)
      spkHE (.litBool false) pqspkHE ekSkE ephSkE freshE
      (.boolAnd freshE (.boolNot (.bytesBeq m0E m1E)))).eval env =
      authSessionEntryToVal se := by
  simp only [Expr.eval, Expr.eval_bytesBeq, optSnd, eCaseOpt, buOpkB, bne, hBu, hSid, hSpkH, hPqH,
    hEkS, hEphS, hFresh, hM0, hM1, authSessionEntryToVal, preKeyBundleToVal,
    _root_.SignalPqxdh.LegacyCosted.bundleV, ← hPIk, ← hPSpk, ← hPOpk, ← hPPq, ← hOpkH, ← hChal]
  cases bu.opkB?
  all_goals rfl

private theorem idealE_send_eval {S : Setup} {Γ : List (Ty pqSig)} (env : Env Γ)
    (buE : Expr pqxdhOps Γ preKeyBundleTy) {sidE : Expr pqxdhOps Γ sessionIdTy}
    {ikE ekPkE ephPkE rk1E ck10E mkSeedE ck11E : Expr pqxdhOps Γ (B 32)}
    {kemE : Expr pqxdhOps Γ (B 1568)} {saltE : Expr pqxdhOps Γ (.opt (B 32))}
    {pqE ctE : Expr pqxdhOps Γ (B authMaxWireLen)} {adE : Expr pqxdhOps Γ (B 8318)}
    {msgE : Expr pqxdhOps Γ (B authMaxMsgLen)} {drE : Expr pqxdhOps Γ drKeyTy}
    {mkE : Expr pqxdhOps Γ msgKeysT}
    (bu : PreKeyBundleInput) (idealE : IdealAuthSession S)
    (hBu : buE.eval env = preKeyBundleToVal bu)
    (hSid : sidE.eval env = sessionIdToVal idealE.sid) (hIk : ikE.eval env = idealE.ikAPk)
    (hEk : ekPkE.eval env = idealE.ekAPk) (hKem : kemE.eval env = idealE.kemCt)
    (hEph : ephPkE.eval env = idealE.ephAPk) (hSalt : saltE.eval env = idealE.spqrSalt?)
    (hPq : pqE.eval env = idealE.pqRatchetMsg) (hAd : adE.eval env = idealE.ad)
    (hCt : ctE.eval env = idealE.aeadCt) (hMsg : msgE.eval env = idealE.msgPlain)
    (hDr : drE.eval env = drKeyToVal idealE.drKey) (hRk1 : rk1E.eval env = idealE.rk1)
    (hCk10 : ck10E.eval env = idealE.ck1_0) (hMkS : mkSeedE.eval env = idealE.mkSeed)
    (hCk11 : ck11E.eval env = idealE.ck1_1) (hMk : mkE.eval env = msgKeysToVal idealE.deriveMessageKeys)
    (hPIk : bu.ikB = idealE.peerIkPk := by rfl) (hPSpk : bu.spkB = idealE.peerSpkPk := by rfl)
    (hPOpk : bu.opkB?.map Prod.snd = idealE.peerOpkPk? := by rfl)
    (hPPq : bu.pqspkB = idealE.peerPqspkPk := by rfl) :
    (iasMk sidE ikE (buIkB buE) (buSpkB buE) (optSnd (buOpkB buE)) ekPkE (buPqspkB buE) kemE
      ephPkE saltE pqE adE ctE msgE drE rk1E ck10E mkSeedE ck11E mkE).eval env =
      idealAuthSessionToVal idealE := by
  simp only [Expr.eval, optSnd, eCaseOpt, buOpkB, hBu, hSid, hIk, hEk, hKem, hEph, hSalt, hPq,
    hAd, hCt, hMsg, hDr, hRk1, hCk10, hMkS, hCk11, hMk, idealAuthSessionToVal, preKeyBundleToVal,
    _root_.SignalPqxdh.LegacyCosted.bundleV, ← hPIk, ← hPSpk, ← hPOpk, ← hPPq]
  cases bu.opkB?
  all_goals rfl

private theorem eFind_map_eval {α γ : Type} {K : ℕ} {L : List α} (f : α → γ)
    (p : γ → Bool) (p' : α → Bool) (hLen : L.length ≤ K) (hp : ∀ x, p (f x) = p' x) :
    ((L.map f).take K).find? p = (L.find? p').map f := by
  rw [take_map_of_le _ _ hLen, List.find?_map]
  congr 2
  funext x
  exact hp x

private theorem fsUpd_eval {S : Setup} {Δ : List (Ty pqSig)}
    (simE : Expr pqxdhOps Δ fgSimTy) (baseE : Expr pqxdhOps Δ authStateTy)
    (fgLE : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (rtLE : Expr pqxdhOps Δ (.list rootEntryTy)) (env : Env Δ)
    (sim : FgAuthSimState S) (base' : AuthState S)
    (fgL' : List FgPatchEntry) (rtL' : List FgRootEntry)
    (eSim : simE.eval env = fgSimToVal sim)
    (eBase : baseE.eval env = authStateToVal base')
    (eFgL : fgLE.eval env = fgL'.map fgPatchEntryToVal)
    (eRtL : rtLE.eval env = rtL'.map rootEntryToVal) :
    (fsUpd simE (base := baseE) (fgL := fgLE) (rootL := rtLE)).eval env =
      fgSimToVal
        { sim with
          base := base'
          fgL := fgL'
          fgRootL := rtL' } := by
  simp only [Expr.eval, eSim, eBase, eFgL, eRtL, fgSimToVal]

private theorem stUpd_send_eval {S : Setup} {Δ : List (Ty pqSig)}
    (stE : Expr pqxdhOps Δ authStateTy) (seE : Expr pqxdhOps Δ authSessionEntryTy)
    (sidE : Expr pqxdhOps Δ sessionIdTy) (env : Env Δ)
    (base : AuthState S) (se : AuthInitiatorEntry S) (sid : SessionId S)
    (eSt : stE.eval env = authStateToVal base)
    (eSe : seE.eval env = authSessionEntryToVal se)
    (eSid : sidE.eval env = sessionIdToVal sid) :
    (stUpd stE (sess := .listCons seE (stSess stE))
      (usedS := .listCons sidE (stUsedS stE))).eval env =
      authStateToVal
        { base with
          sessions := se :: base.sessions
          usedSendSessions := sid :: base.usedSendSessions } := by
  simp only [Expr.eval, eSt, eSe, eSid, authStateToVal]
  rfl

private theorem optU32Eq_eval (x y : Expr pqxdhOps Γ (.opt .u32)) (env : Env Γ) :
    (optU32Eq x y).eval env = (x.eval env == y.eval env) := by
  simp only [optU32Eq, eLet2, eLet, eCaseOpt, Expr.eval, Expr.eval_u32Beq, Env.get_vz, Env.get_vs,
    v, Ext.step_wk, Ext.refl_wk]
  cases x.eval env
  all_goals
    cases y.eval env
    all_goals rfl

private theorem sidAny_eval {S : Setup} (L : List (SessionId S)) (sid : SessionId S) (env : Env Γ) :
    (L.map sessionIdToVal).any
      (fun x => (sidEq (.var .vz) (.var (.vs .vz))).eval (.cons x (.cons (sessionIdToVal sid) env))) =
    L.contains sid := by
  rw [List.any_map, List.contains_eq_any_beq]
  congr 1
  funext x
  simp only [Function.comp_apply, sidEq, eLet2, eLet, eCaseSum, nat2Eq, nat3Eq, eval_natEq,
    Expr.eval, Env.get_vz, Env.get_vs, v, Ext.step_wk, Ext.refl_wk]
  rw [Bool.eq_iff_iff]
  cases x <;> cases sid <;>
    simp only [sessionIdToVal, sidV, beq_iff_eq, Bool.and_eq_true, Fin.ext_iff,
      SessionId.sendOPK.injEq, SessionId.sendNoOPK.injEq, SessionId.recvOPK.injEq,
      SessionId.recvNoOPK.injEq, reduceCtorEq, Bool.false_eq_true]
  all_goals tauto

private theorem kyberCheckE_eval_hs (K : ℕ)
    (used : Expr pqxdhOps Γ (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32))))))
    (entry : Expr pqxdhOps Γ (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))
    (env : Env Γ) (hU : (used.eval env).length ≤ K) :
    (kyberCheckE K used entry).eval env =
      checkAndMarkKyberBaseKeySeen (used.eval env) (entry.eval env).1 (entry.eval env).2.1
        (entry.eval env).2.2.1 (entry.eval env).2.2.2 := by
  simp only [kyberCheckE, eLet2, eLet, eAny, Expr.anyBounded, kyberEq, eval_natEq,
    Expr.eval_u32Beq, Expr.eval_bytesBeq, Expr.eval, Env.get_vz, Env.get_vs, v, Ext.step_wk,
    Ext.refl_wk, List.take_of_length_le hU, checkAndMarkKyberBaseKeySeen]
  rw [show (used.eval env).any (fun x => (entry.eval env).1 == x.1 &&
        ((entry.eval env).2.1 == x.2.1 &&
          ((entry.eval env).2.2.1 == x.2.2.1 && (entry.eval env).2.2.2 == x.2.2.2))) =
      (used.eval env).contains
        ((entry.eval env).1, (entry.eval env).2.1, (entry.eval env).2.2.1, (entry.eval env).2.2.2) by
    rw [List.contains_eq_any_beq]
    congr 1]

private theorem isSomeE_eval (e : Expr pqxdhOps Γ (.opt a)) (env : Env Γ) :
    (isSomeE e).eval env = (e.eval env).isSome := by
  simp only [isSomeE, Expr.eval]
  cases e.eval env
  all_goals rfl

private theorem bool_ite_true_eq_or {x y : Bool} {d : Decidable (x = true)} :
    @ite Bool (x = true) d true y = (x || y) := by
  cases d with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

private theorem eval_queryPrimC_id {tag : PTag} (arg : Expr pqxdhOps Γ tag.dom) (env : Env Γ)
    {m : OracleComp GdhSimSpec tag.cod.denote}
    (hId : (tag.dec (arg.eval env) <$> primGdhQ (tag.enc (arg.eval env))) = m) :
    (Comp.queryPrimC (C := gapDhDdhOracle) tag arg).eval env = m := by
  rw [eval_queryPrimC]
  exact hId

private theorem lift_eval_letV_of (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps pqGapDhIface (a :: Γ) b) (env : Env Γ)
    (cont : b.denote → OracleComp GdhSignSimSpec β) {val : a.denote} (hv : e.eval env = val) :
    (liftGdhToSign ((letV e k).eval env) >>= cont) =
      (liftGdhToSign ((k .vz).eval (.cons val env)) >>= cont) := by
  change (liftGdhToSign ((k .vz).eval (.cons (e.eval env) env)) >>= cont) = _
  rw [hv]

private theorem lift_eval_bindV (c : Comp pqxdhOps pqGapDhIface Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps pqGapDhIface (a :: Γ) b) (env : Env Γ)
    (cont : b.denote → OracleComp GdhSignSimSpec β) :
    (liftGdhToSign ((bindV c k).eval env) >>= cont) =
      (liftGdhToSign (c.eval env) >>= fun x => liftGdhToSign ((k .vz).eval (.cons x env)) >>= cont) := by
  simp only [bindV, Comp.eval, liftGdhToSign_bind, bind_assoc]

private theorem lift_eval_ret (e : Expr pqxdhOps Γ a) (env : Env Γ)
    (cont : a.denote → OracleComp GdhSignSimSpec β) :
    (liftGdhToSign ((Comp.ret (I := pqGapDhIface) e).eval env) >>= cont) = cont (e.eval env) := by
  simp only [Comp.eval, liftGdhToSign_pure, pure_bind]

private theorem lift_eval_iteC_of (c : Expr pqxdhOps Γ .bool)
    (t e : Comp pqxdhOps pqGapDhIface Γ a) (env : Env Γ)
    (cont : a.denote → OracleComp GdhSignSimSpec β) {val : Bool} (hv : c.eval env = val) :
    (liftGdhToSign ((Comp.iteC c t e).eval env) >>= cont) =
      if val = true then liftGdhToSign (t.eval env) >>= cont
      else liftGdhToSign (e.eval env) >>= cont := by
  by_cases h : val = true
  · simp [Comp.eval, hv, h]
  · simp [Comp.eval, hv, h]

private theorem lift_eval_caseOptV_of (e : Expr pqxdhOps Γ (.opt a))
    (cNone : Comp pqxdhOps pqGapDhIface Γ b)
    (cSome : Var (a :: Γ) a → Comp pqxdhOps pqGapDhIface (a :: Γ) b)
    (env : Env Γ) (cont : b.denote → OracleComp GdhSignSimSpec β)
    {val : Option a.denote} (hv : e.eval env = val) :
    (liftGdhToSign ((caseOptV e cNone cSome).eval env) >>= cont) =
      Option.casesOn val
        (liftGdhToSign (cNone.eval env) >>= cont)
        (fun x => liftGdhToSign ((cSome .vz).eval (.cons x env)) >>= cont) := by
  cases val with
  | none => simp [caseOptV, Comp.caseOptC, Comp.eval, hv]
  | some x => simp [caseOptV, Comp.caseOptC, Comp.eval, hv]

private theorem step_sampleBytes32
    {k : Var (B 32 :: Γ) (B 32) → Comp pqxdhOps pqGapDhIface (B 32 :: Γ) b}
    {env : Env Γ} {cont : b.denote → OracleComp GdhSignSimSpec β}
    {f : Bytes → OracleComp GdhSimSpec α} {kS : α → OracleComp GdhSignSimSpec β}
    (hk : ∀ x, (liftGdhToSign ((k .vz).eval (.cons x env)) >>= cont) =
      (liftGdhToSign (f x) >>= kS)) :
    (liftGdhToSign ((bindV .sampleBytes32C k).eval env) >>= cont) =
      (liftGdhToSign (unifGdh sampleScalar32 >>= f) >>= kS) := by
  rw [lift_eval_bindV, eval_sampleBytes32C, liftGdhToSign_bind, bind_assoc]
  exact bind_congr hk

private theorem primId_eq {tag : PTag} {x y : tag.dom.denote} (h : x = y)
    {m : OracleComp GdhSimSpec tag.cod.denote} (hm : (tag.dec y <$> primGdhQ (tag.enc y)) = m) :
    (tag.dec x <$> primGdhQ (tag.enc x)) = m := by
  subst h
  exact hm

private theorem step_primId {tag : PTag} {arg : Expr pqxdhOps Γ tag.dom}
    {k : Var (tag.cod :: Γ) tag.cod → Comp pqxdhOps pqGapDhIface (tag.cod :: Γ) b}
    {env : Env Γ} {cont : b.denote → OracleComp GdhSignSimSpec β}
    {m : OracleComp GdhSimSpec tag.cod.denote}
    (hm : (tag.dec (arg.eval env) <$> primGdhQ (tag.enc (arg.eval env))) = m)
    {f : tag.cod.denote → OracleComp GdhSimSpec α} {kS : α → OracleComp GdhSignSimSpec β}
    (hk : ∀ x, (liftGdhToSign ((k .vz).eval (.cons x env)) >>= cont) =
      (liftGdhToSign (f x) >>= kS)) :
    (liftGdhToSign ((bindV (.queryPrimC tag arg) k).eval env) >>= cont) =
      (liftGdhToSign (m >>= f) >>= kS) := by
  rw [lift_eval_bindV, eval_queryPrimC]
  change (liftGdhToSign (tag.dec (arg.eval env) <$> primGdhQ (tag.enc (arg.eval env))) >>= _) = _
  rw [hm, liftGdhToSign_bind, bind_assoc]
  exact bind_congr hk

private theorem step_bind_map {γ : Type} {c : Comp pqxdhOps pqGapDhIface Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqGapDhIface (a :: Γ) b}
    {env : Env Γ} {cont : b.denote → OracleComp GdhSignSimSpec β}
    {m : OracleComp GdhSimSpec γ} {g : γ → a.denote} (hc : c.eval env = g <$> m)
    {f : γ → OracleComp GdhSimSpec α} {kS : α → OracleComp GdhSignSimSpec β}
    (hk : ∀ x, (liftGdhToSign ((k .vz).eval (.cons (g x) env)) >>= cont) =
      (liftGdhToSign (f x) >>= kS)) :
    (liftGdhToSign ((bindV c k).eval env) >>= cont) =
      (liftGdhToSign (m >>= f) >>= kS) := by
  rw [lift_eval_bindV, hc, liftGdhToSign_map, bind_map_left, liftGdhToSign_bind, bind_assoc]
  exact bind_congr hk

private theorem step_bind_liftChal_id {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqGapDhIface (a :: Γ) b}
    {env : Env Γ} {cont : b.denote → OracleComp GdhSignSimSpec β}
    {m : OracleComp PrimBaseSpec a.denote} (hc : c.eval env = m)
    {f : a.denote → OracleComp GdhSimSpec α} {kS : α → OracleComp GdhSignSimSpec β}
    (hk : ∀ x, (liftGdhToSign ((k .vz).eval (.cons x env)) >>= cont) =
      (liftGdhToSign (f x) >>= kS)) :
    (liftGdhToSign ((bindV (Comp.liftChal (C := gapDhDdhOracle) c) k).eval env) >>= cont) =
      (liftGdhToSign (embedPrim m >>= f) >>= kS) := by
  rw [lift_eval_bindV, Comp.eval_liftChal, hc, ← agS_embedPrim_eq, liftGdhToSign_bind, bind_assoc]
  exact bind_congr hk

private theorem step_findHonestC {S : Setup} {K : ℕ} {Γ₁ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) [h₁ : Ext Γ₁ Γ] {ik : Expr pqxdhOps Γ (B 32)}
    {k : Var (.opt (.prod .nat principalEntryTy) :: Γ) (.opt (.prod .nat principalEntryTy)) →
      Comp pqxdhOps pqGapDhIface (.opt (.prod .nat principalEntryTy) :: Γ) b}
    {env : Env Γ} {cont : b.denote → OracleComp GdhSignSimSpec β}
    {s : AuthState S} {ikv : Bytes}
    (hst : env.get (h₁.wk st) = authStateToVal s) (hik : ik.eval env = ikv)
    (hPrin : s.principals.length ≤ K)
    {f : Option (ℕ × PrincipalEntry) → OracleComp GdhSimSpec α}
    {kS : α → OracleComp GdhSignSimSpec β}
    (hk : ∀ p?, (liftGdhToSign ((k .vz).eval
        (.cons (p?.map (Prod.map id principalEntryToVal)) env)) >>= cont) =
      (liftGdhToSign (f p?) >>= kS)) :
    (liftGdhToSign ((bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestC S K st ik)) k).eval env) >>=
      cont) =
      (liftGdhToSign (embedPrim (findHonestPrincipalPrim S s.principals ikv) >>= f) >>= kS) := by
  rw [lift_eval_bindV, Comp.eval_liftChal, findHonestC_eval (K := K) S env s st hst ik hPrin, hik,
    ← agFindHonest_eq, ← agS_embedPrim_eq, embedPrim_map, liftGdhToSign_map, bind_map_left,
    liftGdhToSign_bind, bind_assoc]
  exact bind_congr hk

private theorem step_twoSideC {qE : Expr pqxdhOps Γ quadTy}
    {k : Var (fgPosTy :: Γ) fgPosTy → Comp pqxdhOps pqGapDhIface (fgPosTy :: Γ) b}
    {env : Env Γ} {cont : b.denote → OracleComp GdhSignSimSpec β}
    {a1 b1 a2 b2 : Bytes} (hq : qE.eval env = (a1, (b1, (a2, b2))))
    {f : FgPoS → OracleComp GdhSimSpec α} {kS : α → OracleComp GdhSignSimSpec β}
    (hk : ∀ p, (liftGdhToSign ((k .vz).eval (.cons (fgPosToVal p) env)) >>= cont) =
      (liftGdhToSign (f p) >>= kS)) :
    (liftGdhToSign ((bindV (twoSideC qE) k).eval env) >>= cont) =
      (liftGdhToSign (computeTwoSideOrPairPos a1 b1 a2 b2 >>= f) >>= kS) :=
  step_bind_map (by rw [twoSideC_eval, hq]) hk

private theorem step_ite_split {c1 c2 : Bool} (hc : c1 = c2)
    {t1 e1 : OracleComp GdhSignSimSpec β} {t2 e2 : OracleComp GdhSimSpec α}
    {kS : α → OracleComp GdhSignSimSpec β}
    (ht : c1 = true → t1 = (liftGdhToSign t2 >>= kS))
    (he : c1 = false → e1 = (liftGdhToSign e2 >>= kS)) :
    (if c1 = true then t1 else e1) =
      (liftGdhToSign (if c2 = true then t2 else e2) >>= kS) := by
  subst hc
  cases c1 with
  | true => exact ht rfl
  | false => exact he rfl

private theorem step_iteC_ret {cE : Expr pqxdhOps Γ .bool} {rE : Expr pqxdhOps Γ a}
    {eE : Comp pqxdhOps pqGapDhIface Γ a} {env : Env Γ}
    {cont : a.denote → OracleComp GdhSignSimSpec β} {c c' : Bool}
    (hc : cE.eval env = c) (hEq : c = c') {noneVal : α} {elsComp : OracleComp GdhSimSpec α}
    {kS : α → OracleComp GdhSignSimSpec β}
    (hTrue : c = true → cont (rE.eval env) = kS noneVal)
    (hFalse : c = false → (liftGdhToSign (eE.eval env) >>= cont) =
      (liftGdhToSign elsComp >>= kS)) :
    (liftGdhToSign ((Comp.iteC cE (.ret rE) eE).eval env) >>= cont) =
      (liftGdhToSign (if c' = true then pure noneVal else elsComp) >>= kS) := by
  subst hEq
  rw [lift_eval_iteC_of cE (.ret rE) eE env cont hc]
  cases c with
  | true => simpa [lift_eval_ret, liftGdhToSign_pure, pure_bind] using hTrue rfl
  | false => simpa using hFalse rfl

private theorem step_bind_opt {c : Comp pqxdhOps pqGapDhIface Γ (.opt a)}
    {rE : Expr pqxdhOps (.opt a :: Γ) b}
    {cSome : Var (a :: .opt a :: Γ) a → Comp pqxdhOps pqGapDhIface (a :: .opt a :: Γ) b}
    {env : Env Γ} {cont : b.denote → OracleComp GdhSignSimSpec β}
    {m : OracleComp GdhSimSpec (Option a.denote)}
    {f : Option a.denote → OracleComp GdhSimSpec α} {noneVal : α}
    {kS : α → OracleComp GdhSignSimSpec β}
    (hc : c.eval env = m) (hRhsNone : f none = pure noneVal)
    (hNone : cont (rE.eval (.cons none env)) = kS noneVal)
    (hSome : ∀ y, (liftGdhToSign ((cSome .vz).eval (.cons y (.cons (some y) env))) >>= cont) =
      (liftGdhToSign (f (some y)) >>= kS)) :
    (liftGdhToSign ((bindV c fun x => caseOptV (v x) (.ret rE) cSome).eval env) >>= cont) =
      (liftGdhToSign (m >>= f) >>= kS) := by
  rw [lift_eval_bindV, hc, liftGdhToSign_bind, bind_assoc]
  refine bind_congr fun x? => ?_
  rw [lift_eval_caseOptV_of (v .vz) (.ret rE) cSome (.cons x? env) cont rfl]
  cases x? with
  | none =>
    rw [hRhsNone, lift_eval_ret, liftGdhToSign_pure, pure_bind]
    exact hNone
  | some y => exact hSome y

private theorem lift_ret_eq {e : Expr pqxdhOps Γ a} {env : Env Γ}
    {cont : a.denote → OracleComp GdhSignSimSpec β}
    {kS : α → OracleComp GdhSignSimSpec β} {val : α}
    (h : cont (e.eval env) = kS val) :
    (liftGdhToSign ((Comp.ret (I := pqGapDhIface) e).eval env) >>= cont) =
      (liftGdhToSign (pure val) >>= kS) := by
  rw [lift_eval_ret, liftGdhToSign_pure, pure_bind]
  exact h

end StepCombinators

private theorem koskBundleOkPowsC_kon_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (bu : Var Γ₃ preKeyBundleTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (s : AuthState S) (P : List (Bytes × Bytes)) (bv : PreKeyBundleInput)
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hp : Env.get env (h₂.wk pows) = P)
    (hbu : Env.get env (h₃.wk bu) = preKeyBundleToVal bv)
    (hPrin : s.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hSpk : s.spkBundles.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hOpk : s.opkEntries.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hP : P.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (koskBundleOkPowsC S (AuthKindFuels.ofBudget S b).K_on st pows bu).eval env =
      koskBundleOkPrim S s.principals s.spkBundles s.opkEntries P bv := by
  let K := (AuthKindFuels.ofBudget S b).K_on
  simp only [koskBundleOkPowsC, bindV, caseOptV, v, Comp.eval]
  rw [findHonestC_eval (K := K) S env s st hst _ hPrin]
  simp only [koskBundleOkPrim, agFindHonest_eq, agIsGameSpk_eq, agIsGameOpk_eq, bind_map_left,
    pure_bind]
  refine bind_congr' (by simp [Expr.eval, hbu]) fun r => ?_
  rw [isAdvPowsC_eval K _ P pows (by simpa using hp) hP]
  simp only [bind_assoc, pure_bind]
  refine bind_congr' (by
    simp only [Expr.eval, buIkB, Ext.step_wk, Env.get_vs]
    exact agPow8_congr (by simp [hbu])) fun _ => ?_
  rw [isGameSpkC_eval (K := K) S _ s st (by simpa using hst) _ hSpk]
  refine bind_congr' (by simp [Expr.eval, hbu]) fun spkG => ?_
  rw [isAdvPowsC_eval K _ P pows (by simpa using hp) hP]
  simp only [bind_assoc, pure_bind]
  refine bind_congr' (by
    simp only [Expr.eval, buSpkB, Ext.step_wk, Env.get_vs]
    exact agPow8_congr (by simp [hbu])) fun _ => ?_
  rcases bv with ⟨_, _, _, _, opkB?, _, _, _⟩
  simp only [Expr.eval, Ext.step_wk, Env.get_vs, hbu, preKeyBundleToVal,
    _root_.SignalPqxdh.LegacyCosted.bundleV]
  cases opkB? with
  | none =>
    simp only [Expr.eval, isSomeE_eval, Option.isSome_map, bool_ite_true_eq_or, Ext.refl_wk,
      Env.get_vs, Env.get_vz]
    cases spkG
    all_goals rfl
  | some _ =>
    simp only
    rw [isGameOpkC_eval (K := K) S _ s st (by simpa using hst) _ hOpk]
    refine bind_congr' (by simp [Expr.eval]) fun opkG => ?_
    rw [isAdvPowsC_eval K _ P pows (by simpa using hp) hP]
    simp only [bind_assoc, pure_bind]
    refine bind_congr' (by simp [Expr.eval]) fun _ => ?_
    simp only [Expr.eval, isSomeE_eval, Option.isSome_map, bool_ite_true_eq_or, Ext.refl_wk,
      Env.get_vs, Env.get_vz]
    cases spkG
    all_goals
      cases opkG
      all_goals rfl

private theorem koskSenderOkPowsC_kon_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) (s : AuthState S) (P : List (Bytes × Bytes))
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hp : Env.get env (h₂.wk pows) = P)
    (hPrin : s.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hP : P.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (koskSenderOkPowsC S (AuthKindFuels.ofBudget S b).K_on st pows ik).eval env =
      koskSenderOkPrim S s.principals P (ik.eval env) := by
  let K := (AuthKindFuels.ofBudget S b).K_on
  simp only [koskSenderOkPowsC, letV, bindV, v, Comp.eval_letC, Comp.eval, Expr.eval, Env.get_vz,
    Ext.step_wk, Ext.refl_wk]
  rw [findHonestC_eval (K := K) S _ s st (by simpa using hst) _ hPrin]
  simp only [koskSenderOkPrim, agFindHonest_eq, bind_map_left]
  refine bind_congr fun r => ?_
  rw [isAdvPowsC_eval K _ P pows (by simpa using hp) hP]
  simp only [Expr.eval, Env.get_vs, Env.get_vz, bind_assoc, pure_bind, isSomeE_eval,
    Option.isSome_map, bool_ite_true_eq_or]

private theorem anyML_embedPrim_congr {α β : Type} (f : α → β)
    (pL : β → OracleComp GdhSimSpec Bool) (pR : α → OracleComp PrimBaseSpec Bool)
    (hStep : ∀ x, pL (f x) = embedPrim (pR x)) (L : List α) :
    anyML pL (L.map f) = embedPrim (anyMPrim pR L) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons]
    dsimp only [anyML, anyMPrim]
    rw [hStep x, embedPrim_bind]
    refine bind_congr fun r => ?_
    cases r with
    | false => exact ih
    | true => rfl

private theorem checkBundleProvExactGdhC_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (env : Env Δ)
    (s : AuthState S) (bv : PreKeyBundleInput)
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hbu : Env.get env (h₂.wk bu) = preKeyBundleToVal bv)
    (hPrin : s.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hSpk : s.spkBundles.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hOpk : s.opkEntries.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (checkBundleProvExactGdhC S (AuthKindFuels.ofBudget S b) st bu).eval env =
      (fun r => (r.1, (r.2.1, r.2.2))) <$>
        embedPrim (spec := gapDhDdhOracle.spec)
          (checkBundleProvenanceExactPrim S s.principals s.spkBundles s.opkEntries bv) := by
  simp only [checkBundleProvExactGdhC, bindV, letV, caseOptV, eAny, Expr.anyBounded, anyMV,
    Comp.anyBoundedM, Comp.eval_letC, Comp.eval, Comp.eval_liftChal,
    checkBundleProvenanceExactPrim]
  rw [findHonestC_eval (K := (AuthKindFuels.ofBudget S b).K_on) S env s st hst _ hPrin,
    ← agS_embedPrim_eq, show (buIkB (v bu)).eval env = bv.ikB by simp [v, Expr.eval, hbu],
    embedPrim_map, embedPrim_bind, map_bind, bind_map_left]
  refine bind_congr fun f => ?_
  cases f with
  | none => rfl
  | some p =>
    rcases p with ⟨k, pE⟩
    rcases bv with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
    simp only [Option.map_some, v, Expr.eval, Env.get_vs, Env.get_vz, Ext.step_wk, Ext.refl_wk,
      hst, hbu, authStateToVal, preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV,
      List.take_of_length_le hSpk, (AuthKindFuels.min_K_on_N_dh S b).symm, ← List.map_take,
      take_min_of_le _ hOpk, List.any_map, Function.comp_def, Prod.map, id_eq, eval_natEq,
      Expr.eval_bytesBeq, sbSpkPk, sbPqspkPk, buSpkB, buPqspkB, spkBundleEntryToVal]
    cases opkB? with
    | none => simp only [embedPrim_pure, map_pure, pure_bind]
    | some o =>
      rcases o with ⟨oid, opkPk⟩
      simp only [embedPrim_bind, map_bind]
      refine bind_congr' (anyML_embedPrim_congr _ _ _ (fun ⟨⟨u, j, oo⟩, oE⟩ => by
        simp only [queryPrimC_pow8_eval, Expr.eval, oeOpkPk, opkEntryToVal, Env.get_vz,
          Env.get_vs, Prod.map, embedPrim_bind, embedPrim_pure]
        refine bind_congr fun _ => bind_congr fun _ => rfl) _)
        fun _ => by simp [map_pure]

private theorem checkBundleSpkHonIdealGdhC_eval (S : Setup) (b : QueryBudget)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (env : Env Δ)
    (s : AuthState S) (bv : PreKeyBundleInput)
    (hst : Env.get env (h₁.wk st) = authStateToVal s)
    (hbu : Env.get env (h₂.wk bu) = preKeyBundleToVal bv)
    (hPrin : s.principals.length ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hSpk : s.spkBundles.length ≤ (AuthKindFuels.ofBudget S b).K_on) :
    (checkBundleSpkHonIdealGdhC S (AuthKindFuels.ofBudget S b) st bu).eval env =
      embedPrim (spec := gapDhDdhOracle.spec)
        (checkBundleSpkHonIdealPrim S s.principals s.spkBundles bv) := by
  simp only [checkBundleSpkHonIdealGdhC, bindV, letV, caseOptV, anyMV, Comp.anyBoundedM,
    Comp.eval_letC, Comp.eval, Comp.eval_liftChal, checkBundleSpkHonIdealPrim]
  rw [findHonestC_eval (K := (AuthKindFuels.ofBudget S b).K_on) S env s st hst _ hPrin,
    ← agS_embedPrim_eq, show (buIkB (v bu)).eval env = bv.ikB by simp [v, Expr.eval, hbu],
    embedPrim_map, embedPrim_bind, bind_map_left]
  refine bind_congr fun f => ?_
  cases f with
  | none => rfl
  | some p =>
    rcases p with ⟨k, pE⟩
    simp only [Option.map_some, v, Expr.eval, Env.get_vs, Env.get_vz, Ext.step_wk, Ext.refl_wk,
      hst, authStateToVal, (AuthKindFuels.min_K_on_N_dh S b).symm, ← List.map_take,
      take_min_of_le _ hSpk, Prod.map, id_eq]
    exact anyML_embedPrim_congr _ _ _ (fun ⟨⟨u, j⟩, b_e⟩ => by
      simp only [queryPrimC_pow8_eval, Expr.eval, sbSpkPk, buSpkB, principalEntryToVal,
        Env.get_vz, Env.get_vs, eval_natEq, Expr.eval_bytesBeq, Prod.map, id_eq,
        embedPrim_bind, embedPrim_pure]
      refine bind_congr fun p1 => ?_
      rw [show (env.get (Ext.wk bu)).2.2.1 = bv.spkB by simp [hbu]]
      refine bind_congr fun p2 => ?_
      dsimp only [spkBundleEntryToVal]
      by_cases hC : (pE.corrupted && (p1 == p2)) = true
      · simp [hC]
      · simp [hC]) _

private theorem couple_shadow_triple {α β A B C A' B' : Type}
    {mA : OracleComp GdhSimSpec (A × B × C)} {mS : OracleComp GdhSimSpec (A' × B')}
    {gA : A' → A} {gB : B' → B} {P : B → C → Prop}
    (hMap : (fun r => (r.1, r.2.1)) <$> mA = Prod.map gA gB <$> mS)
    (hSup : ∀ r ∈ support mA, P r.2.1 r.2.2)
    (hInjA : Function.Injective gA) (hInjB : Function.Injective gB)
    {kA : A × B × C → OracleComp GdhSignSimSpec β}
    {f : A' × B' → OracleComp GdhSimSpec α}
    {kS : α → OracleComp GdhSignSimSpec β}
    (hK : ∀ rS cVal, P (gB rS.2) cVal →
      kA (gA rS.1, (gB rS.2, cVal)) = (liftGdhToSign (f rS) >>= kS)) :
    (liftGdhToSign mA >>= kA) = (liftGdhToSign (mS >>= f) >>= kS) := by
  rw [liftGdhToSign_bind, bind_assoc]
  have hMapSign : (fun r => (r.1, r.2.1)) <$> liftGdhToSign mA =
      Prod.map gA gB <$> liftGdhToSign mS := by
    rw [← liftGdhToSign_map, ← liftGdhToSign_map, hMap]
  refine bind_congr_of_map_eq_inj hMapSign
    (fun _ _ _ _ h => (hInjA.prodMap hInjB) h)
    fun rA hrA rS _ hEq => ?_
  rcases rA with ⟨aVal, bVal, cVal⟩
  have hS := hSup (aVal, (bVal, cVal)) (mem_support_liftGdhToSign hrA)
  simp only [Prod.map, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  exact hK rS cVal hS

private def recvUpdBase {S : Setup} (opk : Bool) (kVal jVal oVal : ℕ)
    (opkSrc : AuthState S) (base : AuthState S)
    (usedTriples' : List (ℕ × KeyId × KeyId × Bytes)) : AuthState S :=
  if opk then
    { base with
      opkEntries := opkSrc.opkEntries.map (fun (idx, e) =>
        if idx == (kVal, jVal, oVal) then (idx, { e with consumed := true }) else (idx, e))
      usedRecvOPK := (kVal, jVal, oVal) :: base.usedRecvOPK
      seenKyberBaseKeys := usedTriples' }
  else
    { base with
      usedRecvNoOPK := (kVal, jVal, oVal) :: base.usedRecvNoOPK
      seenKyberBaseKeys := usedTriples' }

private def recvAddRespRec {S : Setup} (kVal jVal : ℕ) (msg : PreKeyMsg)
    (sim : FgAuthSimState S) : FgAuthSimState S :=
  { sim with
    respRecs := if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32
      then
        { bKey := (kVal, jVal)
          ikAPk := msg.hdr.ikAPk
          ekAPk := msg.hdr.ekAPk } ::
        sim.respRecs
      else sim.respRecs }

/-! ## `send` arm simulation (`sendOPK` and `sendNoOPK`) -/

section SendRecvSim

variable {S : Setup} {b : QueryBudget} {β : Type}

private theorem OnlineStepCtx.patchFg_couple (ctx : OnlineStepCtx S b β) {Γ₁ Δ₁ : List (Ty pqSig)}
    (k₁ : Var Γ₁ patchKeyTy) [hExt₁ : Ext Γ₁ Δ₁]
    (fgLE₁ : Expr pqxdhOps Δ₁ (.list fgPatchEntryTy))
    (fgSessE₁ : Expr pqxdhOps Δ₁ (.list seqFgEntryTy)) (fgCtrE₁ : Expr pqxdhOps Δ₁ .nat)
    (env₁ : Env Δ₁) (p1 p2 p3 : FgPoS) (p4? : Option FgPoS) (ss : Bytes)
    (hk : Env.get env₁ (hExt₁.wk k₁) =
      (fgPosToVal p1, (fgPosToVal p2, (fgPosToVal p3, (p4?.map fgPosToVal, ss)))))
    (hL : fgLE₁.eval env₁ = ctx.stSh.sim.fgL.map fgPatchEntryToVal)
    (hS : fgSessE₁.eval env₁ = (sauxOfAtom ctx.stAtom).1)
    (hC : fgCtrE₁.eval env₁ = (sauxOfAtom ctx.stAtom).2.1) {α : Type}
    {kA : (drKeyTy.denote × (List fgPatchEntryTy.denote × (List seqFgEntryTy.denote × ℕ))) →
      OracleComp GdhSignSimSpec β}
    {f : DRKey × List FgPatchEntry → OracleComp GdhSimSpec α}
    {kS : α → OracleComp GdhSignSimSpec β}
    (hK : ∀ rS sess ctr,
      FgTableShadow S b (ctx.c 0 + 1) (ctx.c 1)
        (embedVal (.list fgPatchEntryTy) (rS.2.map fgPatchEntryToVal))
        (auxFgRoAvl ctx.stAtom.1.2) (embedVal (.list seqFgEntryTy) sess) ctr →
      kA (drKeyToVal rS.1, (rS.2.map fgPatchEntryToVal, (sess, ctr))) =
        (liftGdhToSign (f rS) >>= kS)) :
    (liftGdhToSign ((patchWithShadowC (AuthKindFuels.ofBudget S b).K_ro
        k₁ fgLE₁ fgSessE₁ fgCtrE₁).eval env₁) >>= kA) =
      (liftGdhToSign (fgPatch b.q_total p1 p2 p3 p4? ss ctx.stSh.sim.fgL >>= f) >>= kS) := by
  let env₂ : Env [patchKeyTy, .list fgPatchEntryTy] :=
    .cons (fgPosToVal p1, (fgPosToVal p2, (fgPosToVal p3, (p4?.map fgPosToVal, ss))))
      (.cons (ctx.stSh.sim.fgL.map fgPatchEntryToVal) .nil)
  have hCap := (ctx.hInv.shadow_inv.counter_inv.online_step_bounds ctx.hon ctx.hroom).2.1
  obtain ⟨hMap1, hSup1⟩ := patchWithShadowC_sim (S := S) (b := b) (nOn := ctx.c 0) (nRo := ctx.c 1)
    k₁ (.vz : Var [patchKeyTy, .list fgPatchEntryTy] _)
    fgLE₁ fgSessE₁ fgCtrE₁ (.var (.vs .vz)) env₁ env₂ (auxFgRoAvl ctx.stAtom.1.2) hk hL hCap
    (hL ▸ hS ▸ hC ▸ ctx.hInv.fgShadow_saux)
  have hMap2 : (patchC b.q_total (.vz : Var [patchKeyTy, .list fgPatchEntryTy] _)
      (.var (.vs .vz))).eval env₂ =
      Prod.map drKeyToVal (List.map fgPatchEntryToVal) <$>
        fgPatch b.q_total p1 p2 p3 p4? ss ctx.stSh.sim.fgL := by
    rw [patchC_eval]
    simp only [env₂, Ext.wk, Env.get, Expr.eval, valToFgPos_fgPosToVal]
    erw [agList_fgPatchEntry_roundtrip', Option.map_map]
    rw [show valToFgPos ∘ fgPosToVal = id from funext valToFgPos_fgPosToVal, Option.map_id]
    rfl
  exact couple_shadow_triple
    (P := fun fgVal sc => FgTableShadow S b (ctx.c 0 + 1) (ctx.c 1)
      (embedVal (.list fgPatchEntryTy) fgVal) (auxFgRoAvl ctx.stAtom.1.2)
      (embedVal (.list seqFgEntryTy) sc.1) sc.2)
    (hMap1.trans hMap2) hSup1 drKeyToVal_inj (List.map_injective_iff.mpr fgPatchEntryToVal_inj)
    (fun rS ⟨sess, ctr⟩ hSh => hK rS sess ctr hSh)

private theorem OnlineStepCtx.patchRoot_couple (ctx : OnlineStepCtx S b β) {Δ₁ : List (Ty pqSig)}
    (rkE₁ : Expr pqxdhOps Δ₁ (B 32)) (posE₁ : Expr pqxdhOps Δ₁ fgPosTy)
    (rootLE₁ : Expr pqxdhOps Δ₁ (.list rootEntryTy))
    (rootSessE₁ : Expr pqxdhOps Δ₁ (.list seqRootEntryTy)) (rootCtrE₁ : Expr pqxdhOps Δ₁ .nat)
    (env₁ : Env Δ₁) (rk : Bytes) (pos : FgPoS)
    (hrk : rkE₁.eval env₁ = rk) (hpos : posE₁.eval env₁ = fgPosToVal pos)
    (hL : rootLE₁.eval env₁ = ctx.stSh.sim.fgRootL.map rootEntryToVal)
    (hS : rootSessE₁.eval env₁ = (sauxOfAtom ctx.stAtom).2.2.1)
    (hC : rootCtrE₁.eval env₁ = (sauxOfAtom ctx.stAtom).2.2.2) {α : Type}
    {kA : ((Bytes × Bytes) × (List rootEntryTy.denote × (List seqRootEntryTy.denote × ℕ))) →
      OracleComp GdhSignSimSpec β}
    {f : (Bytes × Bytes) × List FgRootEntry → OracleComp GdhSimSpec α}
    {kS : α → OracleComp GdhSignSimSpec β}
    (hK : ∀ rS sess ctr,
      RootTableShadow S b (ctx.c 0 + 1) (ctx.c 2)
        (embedVal (.list rootEntryTy) (rS.2.map rootEntryToVal))
        (auxFgRootRoAvl ctx.stAtom.1.2) (embedVal (.list seqRootEntryTy) sess) ctr →
      kA (rS.1, (rS.2.map rootEntryToVal, (sess, ctr))) = (liftGdhToSign (f rS) >>= kS)) :
    (liftGdhToSign ((rootPatchWithShadowC (AuthKindFuels.ofBudget S b).K_ro
        rkE₁ posE₁ rootLE₁ rootSessE₁ rootCtrE₁).eval env₁) >>= kA) =
      (liftGdhToSign (fgRootPatch b.q_total rk pos ctx.stSh.sim.fgRootL >>= f) >>= kS) := by
  let env₂ : Env [B 32, fgPosTy, .list rootEntryTy] :=
    .cons rk (.cons (fgPosToVal pos) (.cons (ctx.stSh.sim.fgRootL.map rootEntryToVal) .nil))
  have hCap := (ctx.hInv.shadow_inv.counter_inv.online_step_bounds ctx.hon ctx.hroom).2.2.1
  obtain ⟨hMap1, hSup1⟩ := rootPatchWithShadowC_sim (S := S) (b := b) (nOn := ctx.c 0)
    (nRoot := ctx.c 2) rkE₁ posE₁ rootLE₁ rootSessE₁ rootCtrE₁
    (.var .vz) (.var (.vs .vz)) (.var (.vs (.vs .vz))) env₁ env₂ (auxFgRootRoAvl ctx.stAtom.1.2)
    hrk hpos hL hCap (hL ▸ hS ▸ hC ▸ ctx.hInv.rootShadow_saux)
  have hMap2 : (rootPatchC b.q_total (.var .vz) (.var (.vs .vz)) (.var (.vs (.vs .vz)))).eval env₂ =
      Prod.map id (List.map rootEntryToVal) <$> fgRootPatch b.q_total rk pos ctx.stSh.sim.fgRootL := by
    rw [rootPatchC_eval]
    simp only [env₂, Expr.eval, Env.get, valToFgPos_fgPosToVal]
    erw [agList_rootEntry_roundtrip']
    rfl
  exact couple_shadow_triple
    (P := fun rtVal sc => RootTableShadow S b (ctx.c 0 + 1) (ctx.c 2)
      (embedVal (.list rootEntryTy) rtVal) (auxFgRootRoAvl ctx.stAtom.1.2)
      (embedVal (.list seqRootEntryTy) sc.1) sc.2)
    (hMap1.trans hMap2) hSup1 Function.injective_id
    (List.map_injective_iff.mpr rootEntryToVal_inj)
    (fun rS ⟨sess, ctr⟩ hSh => hK rS sess ctr hSh)

private theorem recvHandle_send_leg_sim (ctx : OnlineStepCtx S b β) (opk : Bool) (sid : SessionId S)
    (u : Fin S.N_id) (iVal : ℕ) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hSid : (if opk then (Sum.inl (u.val, iVal) : sidT.denote)
             else Sum.inr (Sum.inl (u.val, iVal))) = sessionIdToVal sid) :
    let F := AuthKindFuels.ofBudget S b
    (liftGdhToSign ((fgM5RecvSendShadowLegC S F opk).eval
      (.cons (fgSimToVal ctx.stSh.sim,
        (sauxOfAtom ctx.stAtom,
          ((ctx.stSh.idealSessions.map idealAuthSessionToVal, ctx.stSh.sendRecs),
            (u.val, (iVal, (preKeyBundleToVal bu, (m0, m1))))))) .nil)) >>=
        fun r => ctx.kA (sendWrapA ctx.stAtom r)) =
      (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, ctx.stSh)
       else liftGdhToSign (fgAuthM5RecvSendGdh S b.q_total sid u bu m0 m1 ctx.stSh)) >>= ctx.kS := by
  intro F
  have hRetNone : ctx.kA (sendWrapA ctx.stAtom (authRespToVal .noneResp, (fgSimToVal ctx.stSh.sim,
      (sauxOfAtom ctx.stAtom,
        (ctx.stSh.idealSessions.map idealAuthSessionToVal, ctx.stSh.sendRecs))))) =
      ctx.kS (.noneResp, ctx.stSh) :=
    ctx.mkWrap_k .noneResp ctx.stSh (sauxOfAtom ctx.stAtom) _ (projVal_embedVal m5RecvExtraTy _)
  have hUsedSLen : ctx.stSh.sim.base.usedSendSessions.length ≤ F.K_on :=
    (List.length_map _).symm ▸ ctx.hInv.base_kon.usedSendSessions_le
  dsimp only [fgM5RecvSendShadowLegC, fgM5RecvSendShadowC]
  rw [lift_eval_letV_of (val := fgSimToVal ctx.stSh.sim) _ _ _ _ rfl,
      lift_eval_letV_of (val := sauxOfAtom ctx.stAtom) _ _ _ _ rfl,
      lift_eval_letV_of (val := (ctx.stSh.idealSessions.map idealAuthSessionToVal,
        ctx.stSh.sendRecs)) _ _ _ _ rfl,
      lift_eval_letV_of (val := (u.val, (iVal, (preKeyBundleToVal bu, (m0, m1))))) _ _ _ _ rfl,
      lift_eval_letV_of (val := authStateToVal ctx.stSh.sim.base) _ _ _ _ rfl,
      lift_eval_letV_of (val := ctx.stSh.sim.advKeyPows) _ _ _ _ rfl,
      lift_eval_letV_of (val := u.val) _ _ _ _ rfl,
      lift_eval_letV_of (val := iVal) _ _ _ _ rfl,
      lift_eval_letV_of (val := preKeyBundleToVal bu) _ _ _ _ rfl,
      lift_eval_letV_of (val := m0) _ _ _ _ rfl,
      lift_eval_letV_of (val := m1) _ _ _ _ rfl,
      lift_eval_letV_of (val := sessionIdToVal sid) _ _ _ _ (by
        cases opk
        all_goals exact hSid),
      lift_eval_iteC_of (val := if opk then bu.opkB?.isNone else bu.opkB?.isSome) _ _ _ _ _ (by
        rcases bu with ⟨_, _, _, _, opkB?, _, _, _⟩
        cases opk
        all_goals
          cases opkB?
          all_goals rfl)]
  by_cases hG : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) = true
  · simp only [hG, ↓reduceIte, pure_bind]
    exact hRetNone
  simp only [hG, Bool.false_eq_true, ↓reduceIte]
  unfold fgAuthM5RecvSendGdh
  dsimp only
  refine step_iteC_ret (c := !(m0.length == m1.length)) rfl rfl (fun _ => hRetNone) fun _ => ?_
  refine step_iteC_ret
    (hc := by
      simp only [eAny, Expr.anyBounded, Expr.eval, stUsedS, authStateToVal, v, Ext.step_wk,
        Ext.refl_wk, Env.get_vz, Env.get_vs, take_map_of_le _ _ hUsedSLen]
      exact sidAny_eval ctx.stSh.sim.base.usedSendSessions sid _)
    rfl (fun _ => hRetNone) fun _ => ?_
  rw [lift_eval_caseOptV_of _ _ _ _ _ (by
    simpa only [eFind, Expr.findBounded, Expr.eval, stPrin, eval_natEq, v, Ext.step_wk,
      Ext.refl_wk, Env.get_vz, Env.get_vs, authStateToVal] using
      eFind_map_eval (Prod.map id principalEntryToVal) (fun e => e.1 == u.val)
        (fun (idx, _) => idx == u.val) ctx.hInv.prin_le_kon (fun _ => rfl))]
  cases ctx.stSh.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact lift_ret_eq hRetNone
  | some uP =>
  rcases uP with ⟨_, uEntry⟩
  refine step_findHonestC _ rfl rfl ctx.hInv.prin_le_kon fun peerPrincipal? => ?_
  let isFreshPeer : Bool := match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none => false
  rw [lift_eval_letV_of (val := isFreshPeer) _ _ _ _ (by
    cases peerPrincipal?
    all_goals rfl)]
  refine step_iteC_ret (c := !isFreshPeer && !(m0 == m1)) rfl rfl (fun _ => hRetNone) fun _ => ?_
  refine step_bind_liftChal_id
    (hc := koskBundleOkPowsC_kon_eval S b _ _ _ _ ctx.stSh.sim.base ctx.stSh.sim.advKeyPows bu
      rfl rfl rfl ctx.hInv.prin_le_kon ctx.hInv.spk_le_kon ctx.hInv.opk_le_kon ctx.hInv.pows_le_kon)
    fun koskOk => ?_
  refine step_iteC_ret (hc := rfl) rfl (fun _ => hRetNone) fun _ => ?_
  refine step_sampleBytes32 fun ekASk => step_sampleBytes32 fun kemCoins =>
    step_sampleBytes32 fun ephASk => step_sampleBytes32 fun spqrCoins => ?_
  refine step_bind_liftChal_id
    (hc := by
      rw [resolveSigPkC_eval (K := F.K_on) S _ ctx.stSh.sim.base _ rfl _ ctx.hInv.prin_le_kon]
      exact (agResolveSigPk_eq S ctx.stSh.sim.base.principals bu.ikB).symm)
    fun sigPkB => ?_
  refine step_primId (primId_eq (y := (sigPkB, (encodeEC bu.spkB, bu.spkSig)))
      (Prod.ext rfl (Prod.ext (encEC_eval _ _) rfl)) (id_map _)) fun v1 => ?_
  refine step_primId (primId_eq (y := (sigPkB, (encodeKEM bu.pqspkB, bu.pqspkSig)))
      (Prod.ext rfl (Prod.ext (encKEM_eval _ _) rfl)) (id_map _)) fun v2 => ?_
  refine step_iteC_ret (hc := rfl) rfl (fun _ => hRetNone) fun _ => ?_
  refine step_bind_opt (eval_queryPrimC_id _ _ (id_map _)) rfl (by exact hRetNone)
    fun ⟨ss, kemCt⟩ => ?_
  refine step_primId (id_map _) fun ekAPk => step_primId (id_map _) fun ephAPk => ?_
  refine step_bind_map
    (hc := checkBundleProvExactGdhC_eval S b _ _ _ ctx.stSh.sim.base bu rfl rfl
      ctx.hInv.prin_le_kon ctx.hInv.spk_le_kon ctx.hInv.opk_le_kon)
    fun prov => ?_
  rcases prov with ⟨spkHon, _opkHon, pqspkHon⟩
  refine step_bind_map (g := id)
    (hc := by
      rw [id_map]
      exact checkBundleSpkHonIdealGdhC_eval S b _ _ _ ctx.stSh.sim.base bu rfl rfl
        ctx.hInv.prin_le_kon ctx.hInv.spk_le_kon)
    fun spkHonIdeal => ?_
  let isIdeal : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let msgPlain : Bytes := if isFreshPeer then (if ctx.stSh.sim.base.secb then m1 else m0) else m0
  rw [lift_eval_letV_of (val := isIdeal) _ _ _ _ (by
    simp only [Expr.eval, isSomeE_eval, Option.isSome_map, bool_ite_true_eq_or, id_eq, v,
      Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, isIdeal, Bool.and_assoc]),
    lift_eval_letV_of (val := msgPlain) _ _ _ _ (by
      dsimp only [Expr.eval, stSecb, v, Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs,
        authStateToVal, msgPlain]
      cases isFreshPeer
      all_goals
        cases ctx.stSh.sim.base.secb
        all_goals rfl)]
  let se : AuthInitiatorEntry S :=
    { sid := sid
      peerIkPk := bu.ikB
      peerSpkPk := bu.spkB
      peerOpkPk? := bu.opkB?.map Prod.snd
      peerPqspkPk := bu.pqspkB
      spkHonest := spkHon
      opkHonest := false
      pqspkHonest := pqspkHon
      ekASk := ekASk
      ephASk := ephASk
      fresh := isFreshPeer
      challenged := isFreshPeer && (m0 != m1) }
  let base' : AuthState S :=
    { ctx.stSh.sim.base with
      sessions := se :: ctx.stSh.sim.base.sessions
      usedSendSessions := sid :: ctx.stSh.sim.base.usedSendSessions }
  have hBaseAtom' : AuthBaseAtomOnlineBounded (ctx.c 0 + 1)
      (embedVal authStateTy (authStateToVal base')) :=
    (AuthBaseAtomOnlineBounded.iff_embedVal (authStateToVal base')).mpr
      { ctx.hInv.base_online_val.mono (Nat.le_succ _) with
        sessions_le := Nat.succ_le_succ ctx.hInv.base_online_val.sessions_le
        usedSendSessions_le := Nat.succ_le_succ ctx.hInv.base_online_val.usedSendSessions_le }
  have hGrowBase : AGrow ctx.stSh.sim { ctx.stSh.sim with base := base' } :=
    agrow_mk (h4 := Nat.le_refl _) (h5 := Nat.le_refl _)
  rw [lift_eval_iteC_of (val := isIdeal) _ _ _ _ _ rfl]
  refine step_ite_split (c1 := isIdeal)
    (by
      cases peerPrincipal? with
      | none => rfl
      | some _ => rfl)
    (fun _ => ?_) (fun _ => ?_)
  · -- Ideal send branch
    refine step_bind_map (by
      rw [eval_sampleDrKey96C]
      simp only [unifGdh, embedUnif, _root_.SignalPqxdh.Security.embedUnif,
        _root_.SignalPqxdh.Security.embedPrim, liftComp_map]
      rfl) fun drKey => ?_
    refine step_sampleBytes32 fun rk1 => step_sampleBytes32 fun ck1_0 =>
      step_sampleBytes32 fun mkSeed => step_sampleBytes32 fun ck1_1 =>
      step_bind_opt (eval_queryPrimC_id _ _ (id_map _)) rfl (by exact hRetNone)
        fun ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩ => ?_
    refine step_bind_map (g := msgKeysToVal) rfl fun mk => ?_
    let ad := firstMsgAD uEntry.ikAPk bu.ikB ephAPk pqRatchetMsg
    rw [lift_eval_letV_of (val := ad) _ _ _ _ (firstMsgADE_evalHs _ _ _ _ _)]
    refine step_primId (id_map _) fun aeadCt => ?_
    let wm := mkSendPreKeyMsg uEntry bu ekAPk kemCt ephAPk pqRatchetMsg aeadCt
    let idealE : IdealAuthSession S :=
      { sid := sid
        ikAPk := uEntry.ikAPk
        peerIkPk := bu.ikB
        peerSpkPk := bu.spkB
        peerOpkPk? := bu.opkB?.map Prod.snd
        ekAPk := ekAPk
        peerPqspkPk := bu.pqspkB
        kemCt := kemCt
        ephAPk := ephAPk
        spqrSalt? := spqrSalt?
        pqRatchetMsg := pqRatchetMsg
        ad := ad
        aeadCt := aeadCt
        msgPlain := msgPlain
        drKey := drKey
        rk1 := rk1
        ck1_0 := ck1_0
        mkSeed := mkSeed
        ck1_1 := ck1_1
        deriveMessageKeys := mk }
    refine (lift_eval_letV_of (val := preKeyMsgToVal wm) _ _ _ _
      (wm_send_eval _ _ uEntry bu ekAPk kemCt ephAPk pqRatchetMsg aeadCt
        rfl rfl rfl rfl rfl rfl rfl)).trans ?_
    refine (lift_eval_letV_of (val := authSessionEntryToVal se) _ _ _ _
      (se_send_eval _ _ bu se m0 m1 rfl rfl rfl rfl rfl rfl rfl rfl rfl)).trans ?_
    refine (lift_eval_letV_of (val := idealAuthSessionToVal idealE) _ _ _ _
      (idealE_send_eval _ _ bu idealE
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)).trans ?_
    rw [lift_eval_ret]
    let stSh' : FgAuthM5RecvSimState S :=
      { ctx.stSh with
        sim := { ctx.stSh.sim with base := base' }
        idealSessions := idealE :: ctx.stSh.idealSessions }
    refine ret_wrap_eq
      (r := if peerPrincipal?.isSome then .sendFreshResp wm else .sendUnfreshResp drKey rk1 ck1_1 wm)
      (st := stSh')
      (sendWrapA_eq_mkWrapA ctx.stAtom
        (eCaseOpt_authResp_eval peerPrincipal? (Prod.map id principalEntryToVal) rfl rfl
          (fun _ => rfl))
        (fsUpd_eval _ _ _ _ _ ctx.stSh.sim base' ctx.stSh.sim.fgL ctx.stSh.sim.fgRootL rfl
          (stUpd_send_eval _ _ _ _ ctx.stSh.sim.base se sid rfl rfl rfl) rfl rfl) rfl rfl)
      (opt_ite_pure peerPrincipal? _ _ stSh')
      (ctx.mkWrap_k _ stSh' (sauxOfAtom ctx.stAtom) _ (projVal_embedVal m5RecvExtraTy _)
        (hBaseAtom' := hBaseAtom') (hGrow := hGrowBase)
        (hIdealLen' := Nat.succ_le_succ ctx.hInv.ideal_len))
  · -- Non-ideal send branch
    rw [lift_eval_letV_of (val := (u.val, bu.spkB) :: ctx.stSh.sendRecs) _ _ _ _ rfl]
    refine step_bind_liftChal_id (lookupSpkSkC_eval S F.K_on _ ctx.stSh.sim.base _
      ctx.stSh.sim.advKeyPows _ rfl rfl ctx.hInv.pows_le_kon _ ctx.hInv.spk_le_kon) fun spkSk => ?_
    refine step_twoSideC rfl fun p1 => step_twoSideC rfl fun p2 => step_twoSideC rfl fun p3 => ?_
    refine step_bind_map (g := Option.map fgPosToVal)
      (hc := by
        rw [twoSideOptC_eval]
        rcases bu with ⟨_, _, _, _, opkB?, _, _, _⟩
        cases opkB?
        all_goals rfl)
      fun p4? => ?_
    rw [lift_eval_letV_of (val := (fgPosToVal p1, (fgPosToVal p2,
        (fgPosToVal p3, (p4?.map fgPosToVal, ss))))) _ _ _ _ rfl, lift_eval_bindV]
    refine ctx.patchFg_couple _ _ _ _ _ p1 p2 p3 p4? ss rfl rfl rfl rfl
      fun drS drSess drCtr hFgSh' => ?_
    refine step_primId (id_map _) fun dhR => ?_
    refine step_bind_map (mkSecretPosC_eval _ _) fun posR => ?_
    rw [lift_eval_bindV]
    refine ctx.patchRoot_couple _ _ _ _ _ _ drS.1.rootKey posR rfl rfl rfl rfl rfl
      fun rkS rkSess rkCtr hRtSh' => ?_
    let sauxP : sessAuxLegTy.denote := (drSess, (drCtr, (rkSess, rkCtr)))
    let stShP : FgAuthM5RecvSimState S :=
      { ctx.stSh with
        sim :=
          { ctx.stSh.sim with
            fgL := drS.2
            fgRootL := rkS.2 }
        sendRecs := (u.val, bu.spkB) :: ctx.stSh.sendRecs }
    refine step_primId (id_map _) fun mkSeed => step_primId (id_map _) fun ck1_1 =>
      step_bind_opt (eval_queryPrimC_id _ _ (id_map _)) rfl (by
        exact (congrArg ctx.kA (sendWrapA_eq_mkWrapA ctx.stAtom rfl
            (fsUpd_eval _ _ _ _ _ ctx.stSh.sim ctx.stSh.sim.base drS.2 rkS.2 rfl rfl rfl rfl)
            rfl rfl)).trans
          (ctx.mkWrap_k .noneResp stShP sauxP _ (projVal_embedVal m5RecvExtraTy _)
            (hFgSh' := hFgSh') (hRtSh' := hRtSh')
            (hSendRecsLen' := Nat.succ_le_succ ctx.hInv.sendRecs_len)))
        fun ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩ => ?_
    refine step_bind_map (g := msgKeysToVal) rfl fun mk => ?_
    let ad := firstMsgAD uEntry.ikAPk bu.ikB ephAPk pqRatchetMsg
    rw [lift_eval_letV_of (val := ad) _ _ _ _ (firstMsgADE_evalHs _ _ _ _ _)]
    refine step_primId (id_map _) fun aeadCt => ?_
    let wm := mkSendPreKeyMsg uEntry bu ekAPk kemCt ephAPk pqRatchetMsg aeadCt
    refine (lift_eval_letV_of (val := preKeyMsgToVal wm) _ _ _ _
      (wm_send_eval _ _ uEntry bu ekAPk kemCt ephAPk pqRatchetMsg aeadCt
        rfl rfl rfl rfl rfl rfl rfl)).trans ?_
    refine (lift_eval_letV_of (val := authSessionEntryToVal se) _ _ _ _
      (se_send_eval _ _ bu se m0 m1 rfl rfl rfl rfl rfl rfl rfl rfl rfl)).trans ?_
    rw [lift_eval_ret]
    let stSh' : FgAuthM5RecvSimState S :=
      { stShP with
        sim :=
          { ctx.stSh.sim with
            base := base'
            fgL := drS.2
            fgRootL := rkS.2 } }
    have hGrow' : AGrow ctx.stSh.sim stSh'.sim :=
      agrow_mk (h4 := Nat.le_refl _) (h5 := Nat.le_refl _)
    refine ret_wrap_eq
      (r := if peerPrincipal?.isSome then .sendFreshResp wm
        else .sendUnfreshResp drS.1 rkS.1.1 ck1_1 wm)
      (st := stSh')
      (by
        exact sendWrapA_eq_mkWrapA ctx.stAtom
          (eCaseOpt_authResp_eval peerPrincipal? (Prod.map id principalEntryToVal)
            (rSome := .sendFreshResp wm) (rNone := .sendUnfreshResp drS.1 rkS.1.1 ck1_1 wm)
            rfl rfl (fun _ => rfl))
          (fsUpd_eval _ _ _ _ _ ctx.stSh.sim base' drS.2 rkS.2 rfl
            (stUpd_send_eval _ _ _ _ ctx.stSh.sim.base se sid rfl rfl rfl) rfl rfl) rfl rfl)
      (opt_ite_pure peerPrincipal? _ _ stSh')
      (by
        exact ctx.mkWrap_k _ stSh' sauxP _ (projVal_embedVal m5RecvExtraTy _)
          (hBaseAtom' := hBaseAtom') (hGrow := hGrow') (hFgSh' := hFgSh') (hRtSh' := hRtSh')
          (hSendRecsLen' := Nat.succ_le_succ ctx.hInv.sendRecs_len))

/-! ## `recv` arm simulation (`recvOPK` and `recvNoOPK`) -/

private theorem findM_matchIdeal_eval (K : ℕ)
    {Γ1 Γ2 Γ3 Γ4 Γ5 Γ6 Δ : List (Ty pqSig)}
    (ikB : Var Γ1 (B 32)) (spkB : Var Γ2 (B 32)) (opkB? : Var Γ3 (.opt (B 32)))
    (pqspkB : Var Γ4 (B 1568)) (hdrV : Var Γ5 handshakeHdrTy)
    (extraV : Var Γ6 m5RecvExtraTy)
    [h1 : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ1 Δ]
    [h2 : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ2 Δ]
    [h3 : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ3 Δ]
    [h4 : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ4 Δ]
    [h5 : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ5 Δ]
    [h6 : Ext Γ6 Δ]
    (env : Env Δ) (ikBv spkBv : Bytes) (opkBv? : Option Bytes) (pqspkBv : Bytes)
    (hdrv : HandshakeHdr) (L : List (IdealAuthSession S)) (sRecs : List (ℕ × Bytes))
    (e1 : Env.get env (h1.wk ikB) = ikBv) (e2 : Env.get env (h2.wk spkB) = spkBv)
    (e3 : Env.get env (h3.wk opkB?) = opkBv?) (e4 : Env.get env (h4.wk pqspkB) = pqspkBv)
    (e5 : Env.get env (h5.wk hdrV) = handshakeHdrToVal hdrv)
    (e6 : Env.get env (h6.wk extraV) = (L.map idealAuthSessionToVal, sRecs))
    (hL : L.length ≤ K) :
    (findMV (min K S.N_send_tot) (.fst (v extraV)) fun s =>
        Comp.liftChal (C := gapDhDdhOracle)
          (matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdrV s)).eval env =
      Option.map idealAuthSessionToVal <$>
        embedPrim (spec := gapDhDdhOracle.spec)
          (findMPrim (matchIdealAuthHandshakePrim ikBv spkBv opkBv? pqspkBv hdrv)
            (L.take S.N_send_tot)) := by
  simp only [findMV, Comp.findBoundedM, Comp.eval, Expr.eval, v, e6, ← List.map_take,
    take_min_of_le _ hL, agFindML_eq_findMGdh]
  generalize L.take S.N_send_tot = M
  induction M with
  | nil => rfl
  | cons s xs ih =>
    rw [List.map_cons]
    dsimp only [findMGdh, findMPrim]
    rw [Comp.eval_liftChal,
      matchIdealAuthHandshakeC_eval S ikB spkB opkB? pqspkB hdrV
        (.vz : Var (idealAuthSessionTy :: Δ) _) (.cons (idealAuthSessionToVal s) env)
        ikBv spkBv opkBv? pqspkBv hdrv s e1 e2 e3 e4 e5 rfl,
      ← agS_embedPrim_eq, embedPrim_bind, map_bind]
    refine bind_congr fun matched => ?_
    cases matched with
    | false => exact ih
    | true => simp [map_pure]

private def pos4Comp (ekAPk : Bytes) :
    Option (Bytes × Bytes) → OracleComp GdhSimSpec (Option FgPoS)
  | none => pure none
  | some (sk, pk) => some <$> computeTwoSideOrPairPos [] sk ekAPk pk

private def fgAuthM5RecvUnifGdh (S : Setup) (maxLen : ℕ) (opk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (oVal : ℕ) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == (if opk then some (UInt32.ofNat oVal) else none) &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if (if opk then base.usedRecvOPK else base.usedRecvNoOPK).contains (k.val, j.val, oVal) then
    return (.noneResp, st)
  let senderOk ← embedPrim (spec := gapDhDdhOracle.spec)
    (koskSenderOkPrim S base.principals st.sim.advKeyPows msg.hdr.ikAPk)
  if !senderOk then return (.noneResp, st)
  let some (_, kEntry) := base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let oChk : Option (Option (Bytes × Bytes)) :=
    if opk then
      match base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, oVal)) with
      | none => none
      | some (_, oEntry) => if oEntry.consumed then none else some (some (oEntry.opkSk, oEntry.opkPk))
    else some none
  let some oKey := oChk | return (.noneResp, st)
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId
      msg.hdr.ekAPk
  let canon ← primGdhQ (.isCanonical msg.hdr.ekAPk)
  let canonEph ← primGdhQ (.isCanonical msg.ephAPk)
  if !replayOk || !canon || !canonEph then return (.noneResp, st)
  let some ss ← primGdhQ (.kemDecaps bEntry.pqspkSk msg.hdr.kemCt)
    | return (.noneResp, st)
  let pos4? ← pos4Comp msg.hdr.ekAPk oKey
  fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry (oKey.map Prod.snd) ss pos4?
    (fun b => recvUpdBase opk k.val j.val oVal base b usedTriples') st

private theorem fgAuthM5RecvUnifGdh_true (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    fgAuthM5RecvUnifGdh S maxLen true k j o.val msg st =
      fgAuthM5RecvOPKGdh S maxLen k j o msg st := by
  unfold fgAuthM5RecvUnifGdh fgAuthM5RecvOPKGdh
  simp only [↓reduceIte]
  split_ifs
  all_goals try rfl
  refine bind_congr fun _ => ?_
  split_ifs
  · rfl
  · cases st.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rfl
    | some _ =>
      cases st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rfl
      | some _ =>
        cases st.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => rfl
        | some p =>
          rcases p with ⟨_, oE⟩
          dsimp only
          by_cases hC : oE.consumed = true
          · simp [hC]
          · simp only [hC]
            refine bind_congr fun _ => bind_congr fun _ => ?_
            split_ifs
            · rfl
            · refine bind_congr fun ss? => ?_
              cases ss? with
              | none => rfl
              | some _ =>
                simp only [pos4Comp, bind_map_left, Option.map_some, recvUpdBase, ↓reduceIte]

private theorem fgAuthM5RecvUnifGdh_false (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    fgAuthM5RecvUnifGdh S maxLen false k j l.val msg st =
      fgAuthM5RecvNoOPKGdh S maxLen k j l msg st := by
  unfold fgAuthM5RecvUnifGdh fgAuthM5RecvNoOPKGdh
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs
  all_goals rfl

private theorem recv_used_any_eval {L : List (ℕ × ℕ × ℕ)} (kVal jVal oVal : ℕ) :
    (L.map fun (a, b, c) => (a, (b, c))).any
        (fun e => (e.1 == kVal) && ((e.2.1 == jVal) && (e.2.2 == oVal))) =
      L.contains (kVal, jVal, oVal) := by
  rw [List.any_map, List.contains_eq_any_beq]
  congr 1
  funext ⟨a1, a2, a3⟩
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_def, beq_iff_eq, Bool.and_eq_true, Prod.mk.injEq]
  tauto

private theorem recv_updBase_eval {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (K : ℕ) (opk : Bool) (kVal jVal oVal : ℕ) (base : AuthState S)
    (kc : Bool × List (ℕ × KeyId × KeyId × Bytes))
    (stV : Var Γ₁ authStateTy) (kjoV : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    (kcV : Var Γ₃ (.prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))))
    [h1 : Ext Γ₁ Δ] [h2 : Ext Γ₂ Δ] [h3 : Ext Γ₃ Δ] (env : Env Δ)
    (eSt : env.get (h1.wk stV) = authStateToVal base)
    (eKjo : env.get (h2.wk kjoV) = (kVal, (jVal, oVal)))
    (eKc : env.get (h3.wk kcV) = (kc.1, kc.2)) (hOpkLen : base.opkEntries.length ≤ K) :
    ((if opk then
        stUpd (v stV)
          (opks := eMap K (stOpks (v stV)) fun e =>
            .ite (nat3Eq (.fst (v e)) (v kjoV))
              (.pair (.fst (v e)) (oeUpd (.snd (v e)) (consumed := .litBool true))) (v e))
          (usedO := .listCons (v kjoV) (stUsedO (v stV))) (kyb := .snd (v kcV))
      else
        stUpd (v stV) (usedN := .listCons (v kjoV) (stUsedN (v stV)))
          (kyb := .snd (v kcV))) : Expr pqxdhOps Δ authStateTy).eval env =
    authStateToVal (recvUpdBase opk kVal jVal oVal base base kc.2) := by
  have hKybId : ∀ l : List (ℕ × KeyId × KeyId × Bytes),
      l.map (fun (k, a, b, c) => (k, (a, (b, c)))) = l := fun l =>
    List.map_id'' (fun ⟨_, _, _, _⟩ => rfl) l
  cases opk with
  | false =>
    simp only [recvUpdBase, Bool.false_eq_true, ↓reduceIte, stUpd, stUsedN, Expr.eval, v, eSt,
      eKjo, eKc, authStateToVal, hKybId, map_nat3Tuple_id]
  | true =>
    have hOpkMap : ((base.opkEntries.map (Prod.map (fun (k, j, o) => (k, (j, o)))
        opkEntryToVal)).map fun e =>
        if (e.1.1 == kVal) && ((e.1.2.1 == jVal) && (e.1.2.2 == oVal)) then
          (e.1, (e.2.1, (e.2.2.1, true)))
        else e) =
        (base.opkEntries.map fun (idx, e) =>
          if idx == (kVal, jVal, oVal) then (idx, { e with consumed := true }) else (idx, e)).map
          (Prod.map (fun (k, j, o) => (k, (j, o))) opkEntryToVal) := by
      simp only [List.map_map]
      congr 1
      funext ⟨⟨a1, a2, a3⟩, oE⟩
      have hb : ((a1 == kVal) && ((a2 == jVal) && (a3 == oVal))) =
          ((a1, a2, a3) == (kVal, jVal, oVal)) := by
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
      simp only [Function.comp_def, Prod.map, opkEntryToVal, hb]
      split_ifs
      all_goals rfl
    simp only [recvUpdBase, ↓reduceIte, stUpd, stOpks, stUsedO, eMap, Expr.mapBounded, nat3Eq,
      nat2Eq, eval_natEq, oeUpd, Expr.eval, v, Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs,
      eSt, eKjo, eKc, authStateToVal, take_map_of_le _ _ hOpkLen, hOpkMap, hKybId,
      map_nat3Tuple_id]

private theorem recv_base_upd_props {U V : Bytes} {uIdx bIdx : ℕ} {c : Fin 4 → ℕ}
    {stAtom : a1g2RecvShadowStTy.denote} {stSh : FgAuthM5RecvSimState S}
    (opk : Bool) (kVal jVal oVal : ℕ) (msg : PreKeyMsg)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    let kc := checkAndMarkKyberBaseKeySeen stSh.sim.base.seenKyberBaseKeys kVal
      msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    let base' := recvUpdBase opk kVal jVal oVal stSh.sim.base stSh.sim.base kc.2
    (∀ rL, AGrow stSh.sim
      { stSh.sim with
        base := base'
        respRecs := rL }) ∧
      AuthBaseAtomOnlineBounded (c 0 + 1) (embedVal authStateTy (authStateToVal base')) := by
  intro kc base'
  have hKybLen : kc.2.length ≤ stSh.sim.base.seenKyberBaseKeys.length + 1 := by
    dsimp only [kc, checkAndMarkKyberBaseKeySeen]
    split_ifs
    · exact Nat.le_succ _
    · simp
  have hKybLe : kc.2.length ≤ c 0 + 1 := by
    have h1 := hInv.base_online_val.seenKyberBaseKeys_le
    simp only [authStateToVal, List.length_map] at h1
    omega
  cases opk with
  | true =>
    refine ⟨fun _ => agrow_mk (h3 := by simp [base', recvUpdBase]) (h6 := Nat.le_refl _)
        (h8 := hKybLen),
      (AuthBaseAtomOnlineBounded.iff_embedVal (authStateToVal base')).mpr
        { hInv.base_online_val.mono (Nat.le_succ _) with
          opkEntries_le := by
            simpa [authStateToVal, base', recvUpdBase] using
              Nat.le_succ_of_le hInv.base_online_val.opkEntries_le
          usedRecvOPK_le := Nat.succ_le_succ hInv.base_online_val.usedRecvOPK_le
          seenKyberBaseKeys_le := by simpa [authStateToVal, base', recvUpdBase] using hKybLe }⟩
  | false =>
    refine ⟨fun _ => agrow_mk (h7 := Nat.le_refl _) (h8 := hKybLen),
      (AuthBaseAtomOnlineBounded.iff_embedVal (authStateToVal base')).mpr
        { hInv.base_online_val.mono (Nat.le_succ _) with
          usedRecvNoOPK_le := Nat.succ_le_succ hInv.base_online_val.usedRecvNoOPK_le
          seenKyberBaseKeys_le := by simpa [authStateToVal, base', recvUpdBase] using hKybLe }⟩

private theorem recvHandle_recv_leg_sim (ctx : OnlineStepCtx S b β) (opk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (oVal : ℕ) (msg : PreKeyMsg) :
    let F := AuthKindFuels.ofBudget S b
    let simR := recvAddRespRec k.val j.val msg ctx.stSh.sim
    let stShR : FgAuthM5RecvSimState S := { ctx.stSh with sim := simR }
    (liftGdhToSign ((fgM5RecvShadowB S F opk).eval
      (.cons (fgSimToVal ctx.stSh.sim,
        (sauxOfAtom ctx.stAtom,
          ((ctx.stSh.idealSessions.map idealAuthSessionToVal, ctx.stSh.sendRecs),
            (k.val, (j.val, (oVal, preKeyMsgToVal msg)))))) .nil)) >>=
        fun r => ctx.kA (recvWrapA ctx.stAtom r)) =
      (liftGdhToSign (fgAuthM5RecvUnifGdh S b.q_total opk k j oVal msg stShR) >>= ctx.kS) := by
  intro F simR stShR
  have hRespLen' : simR.respRecs.length ≤ ctx.stSh.sim.respRecs.length + 1 := by
    dsimp only [simR, recvAddRespRec]
    split_ifs
    · simp
    · exact Nat.le_succ _
  have hRetNoneR : ctx.kA (recvWrapA ctx.stAtom (authRespToVal .noneResp,
      (fgSimToVal simR, sauxOfAtom ctx.stAtom))) = ctx.kS (.noneResp, stShR) :=
    ctx.mkWrap_k .noneResp stShR (sauxOfAtom ctx.stAtom) ctx.stAtom.2 ctx.hInv.extra_eq
      (hRespLen' := hRespLen')
  have hUsedOLen : ctx.stSh.sim.base.usedRecvOPK.length ≤ F.K_on :=
    (List.length_map _).symm ▸ ctx.hInv.base_kon.usedRecvOPK_le
  have hUsedNLen : ctx.stSh.sim.base.usedRecvNoOPK.length ≤ F.K_on :=
    (List.length_map _).symm ▸ ctx.hInv.base_kon.usedRecvNoOPK_le
  have hKybLen : ctx.stSh.sim.base.seenKyberBaseKeys.length ≤ F.K_on :=
    (List.length_map _).symm ▸ ctx.hInv.base_kon.seenKyberBaseKeys_le
  have hIdealLenKon : ctx.stSh.idealSessions.length ≤ F.K_on :=
    ctx.hInv.ideal_len.trans ctx.hInv.c0_le_kon
  dsimp only [fgM5RecvShadowB, fgM5RecvShadowC]
  rw [lift_eval_letV_of (val := fgSimToVal ctx.stSh.sim) _ _ _ _ rfl,
      lift_eval_letV_of (val := sauxOfAtom ctx.stAtom) _ _ _ _ rfl,
      lift_eval_letV_of (val := (ctx.stSh.idealSessions.map idealAuthSessionToVal,
        ctx.stSh.sendRecs)) _ _ _ _ rfl,
      lift_eval_letV_of (val := (k.val, (j.val, (oVal, preKeyMsgToVal msg)))) _ _ _ _ rfl,
      lift_eval_letV_of (val := handshakeHdrToVal msg.hdr) _ _ _ _ rfl,
      lift_eval_letV_of (val := fgSimToVal simR) _ _ _ _ (by
        simp only [hdIkAPk, hdEkAPk, eval_natEq, Expr.eval_bytesLen, Expr.eval, v,
          Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, handshakeHdrToVal, hdrV, fgSimToVal,
          simR, recvAddRespRec]
        cases (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32)
        all_goals rfl),
      lift_eval_letV_of (val := authStateToVal ctx.stSh.sim.base) _ _ _ _ rfl,
      lift_eval_letV_of (val := ctx.stSh.sim.advKeyPows) _ _ _ _ rfl,
      lift_eval_letV_of (val := preKeyMsgToVal msg) _ _ _ _ rfl,
      lift_eval_letV_of (val := handshakeHdrToVal msg.hdr) _ _ _ _ rfl,
      lift_eval_letV_of (val := (k.val, (j.val, oVal))) _ _ _ _ rfl]
  unfold fgAuthM5RecvUnifGdh
  dsimp only
  refine step_iteC_ret
    (hc := by
      simp only [Expr.eval, Expr.eval_u32Beq, Expr.eval_bytesLen, optU32Eq_eval, eval_natEq,
        hdSpkId, hdPqspkId, hdOpkId, hdIkAPk, hdEkAPk, pmEphAPk, v, Ext.step_wk, Ext.refl_wk,
        Env.get_vz, Env.get_vs, handshakeHdrToVal, preKeyMsgToVal, hdrV]
      cases opk
      all_goals rfl)
    rfl (fun _ => hRetNoneR) fun _ => ?_
  refine step_iteC_ret
    (hc := by
      cases opk
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte, eAny, Expr.anyBounded, stUsedN, stUsedO,
          nat3Eq, nat2Eq, eval_natEq, Expr.eval, v, Ext.step_wk, Ext.refl_wk, Env.get_vz,
          Env.get_vs, authStateToVal, take_map_of_le _ _ hUsedNLen, take_map_of_le _ _ hUsedOLen]
        exact recv_used_any_eval k.val j.val oVal)
    rfl (fun _ => hRetNoneR) fun _ => ?_
  refine step_bind_liftChal_id
    (hc := koskSenderOkPowsC_kon_eval S b _ _ _ _ ctx.stSh.sim.base ctx.stSh.sim.advKeyPows
      rfl rfl ctx.hInv.prin_le_kon ctx.hInv.pows_le_kon)
    fun senderOk => ?_
  refine step_iteC_ret (hc := rfl) rfl (fun _ => hRetNoneR) fun _ => ?_
  dsimp only [stShR, simR, recvAddRespRec]
  rw [lift_eval_caseOptV_of _ _ _ _ _ (by
    simpa only [eFind, Expr.findBounded, Expr.eval, stPrin, eval_natEq, v, Ext.step_wk,
      Ext.refl_wk, Env.get_vz, Env.get_vs, authStateToVal] using
      eFind_map_eval (Prod.map id principalEntryToVal) (fun e => e.1 == k.val)
        (fun (idx, _) => idx == k.val) ctx.hInv.prin_le_kon (fun _ => rfl))]
  cases ctx.stSh.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => exact lift_ret_eq hRetNoneR
  | some kP =>
  rcases kP with ⟨_, kEntry⟩
  dsimp only [Option.map_some]
  rw [lift_eval_caseOptV_of _ _ _ _ _ (by
    simpa only [eFind, Expr.findBounded, Expr.eval, stSpks, nat2Eq, eval_natEq, v, Ext.step_wk,
      Ext.refl_wk, Env.get_vz, Env.get_vs, authStateToVal] using
      eFind_map_eval (Prod.map id spkBundleEntryToVal)
        (fun e => (e.1.1 == k.val) && (e.1.2 == j.val))
        (fun (idx, _) => idx == (k.val, j.val)) ctx.hInv.spk_le_kon (fun _ => rfl))]
  cases ctx.stSh.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
  | none => exact lift_ret_eq hRetNoneR
  | some bP =>
  rcases bP with ⟨_, bEntry⟩
  dsimp only [Option.map_some]
  let oChk : Option (Option (Bytes × Bytes)) :=
    if opk then
      match ctx.stSh.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, oVal)) with
      | none => none
      | some (_, oEntry) => if oEntry.consumed then none else some (some (oEntry.opkSk, oEntry.opkPk))
    else some none
  rw [lift_eval_bindV]
  refine (congrArg (fun m => liftGdhToSign m >>= _) (a₂ := pure oChk) ?_).trans ?_
  · cases opk with
    | false => rfl
    | true =>
      have hFindO := eFind_map_eval (K := F.K_on) (Prod.map (fun (k, j, o) => (k, (j, o)))
        opkEntryToVal) (fun e => (e.1.1 == k.val) && ((e.1.2.1 == j.val) && (e.1.2.2 == oVal)))
        (fun (idx, _) => idx == (k.val, j.val, oVal)) ctx.hInv.opk_le_kon
        (fun ⟨⟨_, _, _⟩, _⟩ => rfl)
      simp only [oChk, ↓reduceIte, caseOptV, Comp.caseOptC, eFind, Expr.findBounded, stOpks,
        nat3Eq, nat2Eq, eval_natEq, oeConsumed, oeOpkSk, oeOpkPk, Comp.eval, Expr.eval, v,
        Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, authStateToVal, hFindO]
      cases ctx.stSh.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, oVal)) with
      | none => rfl
      | some p =>
        rcases p with ⟨_, oE⟩
        cases oE.consumed
        all_goals rfl
  rw [liftGdhToSign_pure, pure_bind, lift_eval_caseOptV_of (val := oChk) _ _ _ _ _ rfl]
  cases hO : oChk with
  | none =>
    dsimp only [oChk] at hO
    rw [hO]
    exact lift_ret_eq hRetNoneR
  | some oKey =>
  dsimp only [oChk] at hO
  rw [hO]
  dsimp only
  let kc := checkAndMarkKyberBaseKeySeen ctx.stSh.sim.base.seenKyberBaseKeys k.val
    msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
  rw [lift_eval_letV_of (val := (kc.1, kc.2)) _ _ _ _ (by
    rw [kyberCheckE_eval_hs F.K_on _ _ _ (by
      simpa only [stKyb, authStateToVal, Expr.eval, v, Ext.step_wk, Ext.refl_wk, Env.get_vz,
        Env.get_vs, List.length_map] using hKybLen)]
    simp only [kc, Expr.eval, v, Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs,
      authStateToVal, handshakeHdrToVal, hdrV]
    rw [List.map_id'' (fun (x : ℕ × KeyId × KeyId × Bytes) => rfl)])]
  refine step_primId (id_map _) fun canon => step_primId (id_map _) fun canonEph => ?_
  refine step_iteC_ret (c := !kc.1 || !canon || !canonEph)
    (hc := by
      cases kc.1
      all_goals
        cases canon
        all_goals
          cases canonEph
          all_goals rfl)
    rfl (fun _ => hRetNoneR) fun _ => ?_
  refine step_bind_opt (eval_queryPrimC_id _ _ (id_map _)) rfl (by exact hRetNoneR) fun ss => ?_
  refine step_bind_map
    (by
      rw [twoSideOptC_eval]
      cases oKey
      all_goals rfl)
    fun pos4? => ?_
  rw [lift_eval_letV_of (val := principalEntryToVal kEntry) _ _ _ _ rfl,
      lift_eval_letV_of (val := spkBundleEntryToVal bEntry) _ _ _ _ rfl,
      lift_eval_letV_of (val := kEntry.ikAPk) _ _ _ _ rfl,
      lift_eval_letV_of (val := bEntry.spkPk) _ _ _ _ rfl,
      lift_eval_letV_of (val := oKey.map Prod.snd) _ _ _ _ (by
        cases oKey
        all_goals rfl),
      lift_eval_letV_of (val := bEntry.pqspkPk) _ _ _ _ rfl]
  unfold fgAuthM5RecvFinishGdh
  dsimp only
  refine step_bind_map
    (hc := findM_matchIdeal_eval F.K_on _ _ _ _ _ _ _ kEntry.ikAPk bEntry.spkPk (oKey.map Prod.snd)
      bEntry.pqspkPk msg.hdr ctx.stSh.idealSessions ctx.stSh.sendRecs rfl rfl rfl rfl rfl rfl
      hIdealLenKon)
    fun matched? => ?_
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  rw [lift_eval_letV_of (val := ad) _ _ _ _ (firstMsgADE_evalHs _ _ _ _ _),
    lift_eval_caseOptV_of (val := matched?.map idealAuthSessionToVal) _ _ _ _ _ rfl]
  let base' := recvUpdBase opk k.val j.val oVal ctx.stSh.sim.base ctx.stSh.sim.base kc.2
  obtain ⟨hGrowBase, hBaseAtom'⟩ := recv_base_upd_props opk k.val j.val oVal msg ctx.hInv
  cases matched? with
  | some s =>
    dsimp only [Option.map_some]
    refine step_primId (id_map _) fun pEph1 => step_primId (id_map _) fun pEph2 => ?_
    refine step_iteC_ret (c := !(pEph1 == pEph2)) rfl rfl (fun _ => hRetNoneR) fun _ => ?_
    refine step_bind_opt (eval_queryPrimC_id _ _ (id_map _)) rfl (by exact hRetNoneR)
      fun ⟨_pqrStB, spqrSalt?⟩ => ?_
    refine (lift_eval_iteC_of (val := sameSaltKey spqrSalt? s.spqrSalt? &&
        ad == s.ad && msg.aeadCt == s.aeadCt) _ _ _ _ _ ?_).trans ?_
    · simp only [Expr.eval, sameSaltKeyE_eval, Expr.eval_bytesBeq, iasAdG, iasAeadCtG,
        iasSpqrSalt?, pmAeadCt, v, Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs,
        idealAuthSessionToVal, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
    refine step_ite_split (c1 := sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad &&
        msg.aeadCt == s.aeadCt) rfl (fun _ => ?_) (fun _ => ?_)
    · refine step_findHonestC _ rfl rfl ctx.hInv.prin_le_kon fun senderP? => ?_
      rw [lift_eval_letV_of (val := authStateToVal base') _ _ _ _
        (recv_updBase_eval F.K_on opk k.val j.val oVal ctx.stSh.sim.base kc _ _ _ _
          rfl rfl rfl ctx.hInv.opk_le_kon), lift_eval_ret]
      let stSh' : FgAuthM5RecvSimState S := { stShR with sim := { simR with base := base' } }
      refine ret_wrap_eq
        (r := if senderP?.isSome then .recvHonestResp
          else .recvUnfreshResp s.drKey s.rk1 s.ck1_1 s.msgPlain)
        (st := stSh')
        (by
          exact recvWrapA_eq_mkWrapA ctx.stAtom
            (eCaseOpt_authResp_eval senderP? (Prod.map id principalEntryToVal)
              (rSome := .recvHonestResp)
              (rNone := .recvUnfreshResp s.drKey s.rk1 s.ck1_1 s.msgPlain)
              rfl rfl (fun _ => rfl))
            rfl rfl)
        (by
          cases senderP?
          all_goals rfl)
        (ctx.mkWrap_k _ stSh' (sauxOfAtom ctx.stAtom) ctx.stAtom.2 ctx.hInv.extra_eq
          (hBaseAtom' := hBaseAtom') (hRespLen' := hRespLen') (hGrow := hGrowBase simR.respRecs))
    · exact lift_ret_eq hRetNoneR
  | none =>
    dsimp only [Option.map_none]
    refine step_twoSideC rfl fun p1 => step_twoSideC rfl fun p2 => step_twoSideC rfl fun p3 => ?_
    rw [lift_eval_letV_of (val := (fgPosToVal p1, (fgPosToVal p2,
        (fgPosToVal p3, (pos4?.map fgPosToVal, ss))))) _ _ _ _ rfl, lift_eval_bindV]
    refine ctx.patchFg_couple _ _ _ _ _ p1 p2 p3 pos4? ss rfl rfl rfl rfl
      fun dkS dkSess dkCtr hFgSh' => ?_
    refine step_twoSideC rfl fun posR => ?_
    rw [lift_eval_bindV]
    refine ctx.patchRoot_couple _ _ _ _ _ _ dkS.1.rootKey posR rfl rfl rfl rfl rfl
      fun rkS rkSess rkCtr hRtSh' => ?_
    let stShP : FgAuthM5RecvSimState S :=
      { stShR with
        sim :=
          { simR with
            fgL := dkS.2
            fgRootL := rkS.2 } }
    let sauxP : sessAuxLegTy.denote := (dkSess, (dkCtr, (rkSess, rkCtr)))
    rw [lift_eval_letV_of (val := fgSimToVal stShP.sim) _ _ _ _ rfl,
      lift_eval_letV_of (val := sauxP) _ _ _ _ rfl]
    have hRetNoneP : ctx.kA (recvWrapA ctx.stAtom (authRespToVal .noneResp,
        (fgSimToVal stShP.sim, sauxP))) = ctx.kS (.noneResp, stShP) :=
      ctx.mkWrap_k .noneResp stShP sauxP ctx.stAtom.2 ctx.hInv.extra_eq
        (hRespLen' := hRespLen') (hFgSh' := hFgSh') (hRtSh' := hRtSh')
    refine step_findHonestC _ rfl rfl ctx.hInv.prin_le_kon fun senderP? => ?_
    refine step_iteC_ret
      (hc := by
        cases senderP? with
        | none => rfl
        | some _ => rfl)
      rfl (fun _ => hRetNoneP) fun _ => ?_
    unfold fgAuthM5RecvFinishNonIdealGdh
    refine step_primId (id_map _) fun mkSeed => step_primId (id_map _) fun ck1_1 =>
      step_bind_opt (eval_queryPrimC_id _ _ (id_map _)) rfl (by exact hRetNoneP)
        fun ⟨_pqrStB, spqrSalt?⟩ => ?_
    refine step_bind_map (g := msgKeysToVal) rfl fun mk => ?_
    refine step_bind_opt (eval_queryPrimC_id _ _ (id_map _)) rfl (by exact hRetNoneP) fun pt => ?_
    rw [lift_eval_letV_of (val := authStateToVal base') _ _ _ _
      (recv_updBase_eval F.K_on opk k.val j.val oVal ctx.stSh.sim.base kc _ _ _ _
        rfl rfl rfl ctx.hInv.opk_le_kon), lift_eval_ret]
    let stSh' : FgAuthM5RecvSimState S := { stShP with sim := { stShP.sim with base := base' } }
    refine ret_wrap_eq
      (r := if senderP?.isSome then .recvHonestResp
        else .recvUnfreshResp dkS.1 rkS.1.1 ck1_1 pt)
      (st := stSh')
      (by
        exact recvWrapA_eq_mkWrapA ctx.stAtom
          (eCaseOpt_authResp_eval senderP? (Prod.map id principalEntryToVal)
            (rSome := .recvHonestResp)
            (rNone := .recvUnfreshResp dkS.1 rkS.1.1 ck1_1 pt)
            rfl rfl (fun _ => rfl))
          rfl rfl)
      (by
        cases senderP?
        all_goals rfl)
      (ctx.mkWrap_k _ stSh' sauxP ctx.stAtom.2 ctx.hInv.extra_eq (hBaseAtom' := hBaseAtom')
        (hRespLen' := hRespLen') (hGrow := hGrowBase simR.respRecs)
        (hFgSh' := hFgSh') (hRtSh' := hRtSh'))

/-! ## Shared halt-guard lift for `send` and `recv`, unified step, and extractor -/

private theorem recvHandle_halt_lift_sim (ctx : OnlineStepCtx S b β)
    {X : Ty pqAtomicSig} {argT outT : Ty pqSig}
    (xVal : X.denote) (argVal : argT.denote) (legC : Comp pqxdhOps pqGapDhIface [argT] outT)
    (argE : Expr pqAtomicOps [X, a1g2RecvShadowStTy, authQueryAtomicTy] (embedTy argT))
    (retE : Expr pqAtomicOps (embedTy outT :: [X, a1g2RecvShadowStTy, authQueryAtomicTy])
      (.prod authRespAtomicTy a1g2RecvShadowStTy))
    (wrapA : outT.denote → authRespAtomicTy.denote × a1g2RecvShadowStTy.denote)
    (hProj : projVal argT
      (argE.eval (.cons xVal (.cons ctx.stAtom (.cons ((authCodec S).qenc ctx.t) .nil)))) = argVal)
    (hWrap : ∀ a : outT.denote,
      retE.eval (.cons (embedVal outT a)
        (.cons xVal (.cons ctx.stAtom (.cons ((authCodec S).qenc ctx.t) .nil)))) = wrapA a)
    (hLeg : (liftGdhToSign (legC.eval (.cons argVal .nil)) >>= fun r => ctx.kA (wrapA r)) =
      (fgAuthM5RecvStep ctx.uIdx ctx.bIdx S b.q_total ctx.U ctx.V ctx.t ctx.stSh >>= ctx.kS)) :
    let F := AuthKindFuels.ofBudget S b
    ((Comp.ite (I := pqAuthSigAndDdhIface)
      (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
      (.ret (.pair aNoneAtomicE .v1)) (.bind (liftGdh1 legC argE) (.ret retE))).eval
        (.cons xVal (.cons ctx.stAtom (.cons ((authCodec S).qenc ctx.t) .nil))) >>= ctx.kA) =
      (fgAuthM5RecvStepHalt ctx.uIdx ctx.bIdx S b.q_total ctx.U ctx.V ctx.t ctx.stSh >>= ctx.kS) := by
  intro F
  let ρ : Env [X, a1g2RecvShadowStTy, authQueryAtomicTy] :=
    .cons xVal (.cons ctx.stAtom (.cons ((authCodec S).qenc ctx.t) .nil))
  change (if (a1gHaltGuard2E F.K_on _ _).eval ρ = true then _ else _) >>= ctx.kA = _
  have hGuard :
      (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1))))
          (.snd (.fst (.fst (.fst .v1))))).eval ρ =
        isTargetPrinCorrupted ctx.uIdx ctx.stSh.sim :=
    a1gHaltGuard2E_eval_corrupted _ _ ρ ctx.hInv.pa_eq ctx.hInv.sim_eq ctx.hInv.shadow_inv
  rw [hGuard]
  unfold fgAuthM5RecvStepHalt
  by_cases hCorr : isTargetPrinCorrupted ctx.uIdx ctx.stSh.sim = true
  · simp only [hCorr, ↓reduceIte, Comp.eval, Expr.eval, Expr.v1, Env.get, aNoneAtomicE, pure_bind]
    exact ctx.hK (Sum.inl (), ctx.stAtom) (.noneResp, ctx.stSh) rfl
      (ctx.hInv.bump_unchanged ctx.t ctx.hroom)
  · simp only [hCorr, Bool.false_eq_true, ↓reduceIte, Comp.eval, bind_assoc,
      liftGdh1_eval_sign, bind_map_left]
    change (liftGdhToSign (legC.eval (.cons (projVal argT (argE.eval ρ)) .nil)) >>= _) = _
    rw [hProj]
    refine (bind_congr fun a => ?_).trans hLeg
    rw [pure_bind, hWrap a]

attribute [local irreducible] fgM5RecvSendShadowLegC fgM5RecvShadowB in
private theorem recvHandle_step_sim {U V : Bytes} {uIdx bIdx : ℕ} {c : Fin 4 → ℕ}
    {stAtom : a1g2RecvShadowStTy.denote} {stSh : FgAuthM5RecvSimState S} (t : AuthQuery S)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    (kA : authRespAtomicTy.denote × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec β)
    (kS : AuthResponse × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      RecvSimInv S b U V uIdx bIdx (bumpPred (authSimPred S) c t) pA.2 pS.2 →
      kA pA = kS pS) :
    ((a1g2RecvKindProg S b).handle.eval (.cons stAtom (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
      (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V t stSh >>= kS) := by
  by_cases hNS : isNonSessQ t = true
  · exact recvHandle_nonSess_sim t hNS hc hroom hInv kA kS hK
  rw [a1g2RecvKindHandle_eval S b stAtom t]
  let mkCtx (hon : authSimPred S 0 t) : OnlineStepCtx S b β :=
    ⟨U, V, uIdx, bIdx, c, stAtom, stSh, t, hon, hroom, hInv, kA, kS, hK⟩
  have hSendWrap : ∀ (opk : Bool) (u : Fin S.N_id) (iVal : ℕ) (bu : PreKeyBundleInput)
      (m0 m1 : Bytes) (sid : SessionId S),
      (if opk then (Sum.inl (u.val, iVal) : sidT.denote)
       else Sum.inr (Sum.inl (u.val, iVal))) = sessionIdToVal sid →
      authSimPred S 0 t →
      fgAuthM5RecvStep uIdx bIdx S b.q_total U V t stSh =
        (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, stSh)
         else liftGdhToSign (fgAuthM5RecvSendGdh S b.q_total sid u bu m0 m1 stSh)) →
      ((a1gRecvArm_send S (AuthKindFuels.ofBudget S b) opk).eval
        (.cons (u.val, (iVal, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
          (.cons stAtom (.cons ((authCodec S).qenc t) .nil))) >>= kA) =
      (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V t stSh >>= kS) := by
    intro opk u iVal bu m0 m1 sid hSid hon hStep
    dsimp only [a1gRecvArm_send]
    refine recvHandle_halt_lift_sim (mkCtx hon)
      _ (fgSimToVal stSh.sim, (sauxOfAtom stAtom,
          ((stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs),
            (u.val, (iVal, (preKeyBundleToVal bu, (m0, m1)))))))
      _ _ _ (sendWrapA stAtom) ?_ ?_ ?_
    · exact Prod.ext hInv.sim_eq (Prod.ext rfl (Prod.ext hInv.extra_eq
        (Prod.ext rfl (Prod.ext rfl (Prod.ext (by
          rcases bu with ⟨_, _, _, _, opkB?, _, _, _⟩
          cases opkB?
          all_goals rfl) rfl)))))
    · intro _
      rcases stAtom with ⟨⟨_, ⟨_, _, _, _, _, _, _⟩⟩, _⟩
      rfl
    · rw [hStep]
      exact recvHandle_send_leg_sim (mkCtx hon) opk sid u iVal bu m0 m1 hSid
  have hRecvWrap : ∀ (opk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (oVal : ℕ) (msg : PreKeyMsg),
      authSimPred S 0 t →
      fgAuthM5RecvStep uIdx bIdx S b.q_total U V t stSh =
        liftGdhToSign (fgAuthM5RecvUnifGdh S b.q_total opk k j oVal msg
          { stSh with sim := recvAddRespRec k.val j.val msg stSh.sim }) →
      ((a1gRecvArm_recv S (AuthKindFuels.ofBudget S b) opk).eval
        (.cons (k.val, (j.val, (oVal, preKeyMsgV msg)))
          (.cons stAtom (.cons ((authCodec S).qenc t) .nil))) >>= kA) =
      (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V t stSh >>= kS) := by
    intro opk k j oVal msg hon hStep
    dsimp only [a1gRecvArm_recv]
    refine recvHandle_halt_lift_sim (mkCtx hon)
      _ (fgSimToVal stSh.sim, (sauxOfAtom stAtom,
          ((stSh.idealSessions.map idealAuthSessionToVal, stSh.sendRecs),
            (k.val, (j.val, (oVal, preKeyMsgToVal msg))))))
      _ _ _ (recvWrapA stAtom) ?_ ?_ ?_
    · exact Prod.ext hInv.sim_eq (Prod.ext rfl (Prod.ext hInv.extra_eq
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by
          rcases msg with ⟨⟨_, _, _, opkId?, _, _⟩, _, _, _⟩
          cases opkId?
          all_goals rfl))))))
    · intro _
      rcases stAtom with ⟨⟨_, ⟨_, _, _, _, _, _, _⟩⟩, _⟩
      rfl
    · rw [hStep]
      exact recvHandle_recv_leg_sim (mkCtx hon) opk k j oVal msg
  dsimp only [dispatchAuthQEval]
  cases t with
  | sendOPK u i bu m0 m1 =>
    exact hSendWrap true u i.val bu m0 m1 (.sendOPK u i) rfl trivial rfl
  | sendNoOPK u i bu m0 m1 =>
    exact hSendWrap false u i.val bu m0 m1 (.sendNoOPK u i) rfl trivial rfl
  | recvOPK k j o msg =>
    exact hRecvWrap true k j o.val msg trivial
      (congrArg liftGdhToSign (fgAuthM5RecvUnifGdh_true b.q_total k j o msg _).symm)
  | recvNoOPK k j l msg =>
    exact hRecvWrap false k j l.val msg trivial
      (congrArg liftGdhToSign (fgAuthM5RecvUnifGdh_false b.q_total k j l msg _).symm)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
    exact absurd rfl hNS

private theorem a1g2RecvKindFinish_eval_eq {U V : Bytes} {uIdx bIdx : ℕ} {c : Fin 4 → ℕ}
    {stAtom : a1g2RecvShadowStTy.denote} {stSh : FgAuthM5RecvSimState S} (a : Bool)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh) :
    (a1g2RecvKindProg S b).finish.eval (.cons stAtom (.cons a .nil)) =
      liftGdhToSign (extractCdhFromAuthM5Recv S b.q_total U V stSh) := by
  let F := AuthKindFuels.ofBudget S b
  have hLogLen : stSh.sim.advRoLog.length ≤ F.M_off := hInv.log_len.trans (by
    have := hInv.shadow_inv.counter_inv.ro_le
    dsimp only [F, AuthKindFuels.ofBudget]
    omega)
  have hSendRecsLen : stSh.sendRecs.length ≤ F.K_on := hInv.sendRecs_len.trans hInv.c0_le_kon
  have hRespLen : stSh.sim.respRecs.length ≤ F.K_on := hInv.resp_len.trans hInv.c0_le_kon
  change (a1g2RecvKindFinish S b).eval (.cons stAtom (.cons a .nil)) = _
  unfold a1g2RecvKindFinish
  rw [liftGdh1_eval_sign, show (embedVal (B 32) : Bytes → Bytes) = id from rfl, id_map]
  refine congrArg liftGdhToSign ?_
  have hSnd : projVal (.list (.prod .nat (B 32))) stAtom.2.2 = stSh.sendRecs :=
    congrArg Prod.snd hInv.extra_eq
  rw [show projVal (.prod gs2Ty (.list (.prod .nat (B 32))))
      ((Expr.pair (O := pqAtomicOps) (.fst (.fst (.fst .v0))) (.snd (.snd .v0))).eval
        (.cons stAtom (.cons a .nil) : Env [a1g2RecvShadowStTy, .bool])) =
      ((pa2Val S U V true uIdx bIdx, fgSimToVal stSh.sim), stSh.sendRecs) from
    Prod.ext (Prod.ext hInv.pa_eq hInv.sim_eq) hSnd]
  change (fgExtractM5RecvK S F).eval _ = _
  simp only [fgExtractM5RecvK, extractCdhFromAuthM5Recv, letV, bindV, caseOptV, eFind,
    Expr.findBounded, Comp.eval_letC, Comp.eval, queryPrimC_pow8_eval, v, Expr.eval,
    Expr.eval_bytesBeq, Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, pa2U, pa2V, pa2Val,
    fsPows, fgSimToVal]
  refine bind_congr fun powU => ?_
  have hPowsTake : stSh.sim.advKeyPows.take F.K_on = stSh.sim.advKeyPows :=
    List.take_of_length_le hInv.pows_le_kon
  rw [hPowsTake, List.take_of_length_le (hInv.pows_le_kon.trans (AuthKindFuels.K_on_le_q_total S b))]
  cases stSh.sim.advKeyPows.find? (fun e => e.2 == powU) with
  | some _ =>
    dsimp only
    rw [queryPrimC_x25519_eval]
    rfl
  | none =>
    -- Clause 2: `logScan2C F.M_off`
    simp only [logScan2C, findMV, eMap, Expr.mapBounded, Comp.findBoundedM, Comp.eval, Expr.eval,
      Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, v, fsLog,
      List.take_of_length_le hLogLen, List.take_of_length_le (hLogLen.trans (Nat.min_le_right _ _)),
      take_map_of_le _ _ hLogLen, agFindML_eq_findMGdh, slice32, eval_queryDdh,
      Expr.eval_bytesTakeK, Expr.eval_bytesDrop, pa2U, pa2V]
    refine bind_congr fun f1 => ?_
    cases f1 with
    | some _ => rfl
    | none =>
      -- Clause 3: `spkPows` + `sendRecs`
      have hPrinKon : stSh.sim.base.principals.length ≤ F.K_on := hInv.prin_le_kon
      have hSpkKon : stSh.sim.base.spkBundles.length ≤ F.K_on := hInv.spk_le_kon
      have hMdhEq : F.M_dh = min F.K_on S.N_dh := (AuthKindFuels.min_K_on_N_dh S b).symm
      simp only [mapMV, Comp.mapBoundedM, Comp.eval, Expr.eval, Env.get_vz, Env.get_vs,
        stSpks, fsBase, authStateToVal, hMdhEq, ← List.map_take, take_min_of_le _ hSpkKon]
      refine Eq.trans (congrFun (congrArg (· >>= ·) ?_) _)
        (bind_congr_of_forall_mem_support _ fun spkPows hSpkPowsMem => ?_)
      · rw [agSpkPows_eq]
        simp only [queryPrimC_pow8_eval, Expr.eval, sbSpkPk, Env.get_vz]
      have hSpkPowsLen : spkPows.length ≤ F.M_dh := by
        rw [agSpkPows_eq] at hSpkPowsMem
        have hL := agMemSupport_mapML_length _ _ spkPows hSpkPowsMem
        rw [List.length_map, List.length_take] at hL
        rw [hMdhEq]
        omega
      simp only [findMap2C, foldMV, Comp.foldBoundedM, Comp.eval, Expr.eval, Ext.step_wk,
        Ext.refl_wk, Env.get_vz, Env.get_vs, v, take_min_of_le _ hSendRecsLen]
      refine bind_congr' ?_ fun f2 => ?_
      · conv_lhs => rw [(List.map_id (stSh.sendRecs.take S.N_dh)).symm]
        refine agFoldML_findMap_map id
          (initSendRecDh1CandWithPowsGdh stSh.sim.base.principals spkPows stSh.sim.advKeyPows)
          U V _ (fun rec => ?_) (fun _ _ => by rfl) _
        simp only [caseOptV, bindV, letV, eCaseOpt, eFind, initSendRecDh1CandK,
          initSendRecDh1CandWithPowsGdh, Expr.findBounded, Comp.eval_letC, Comp.eval,
          queryPrimC_pow8_eval, queryPrimC_x25519_eval, Expr.eval, Env.get_vz, Env.get_vs,
          Ext.step_wk, Ext.refl_wk, v, stPrin, fsBase, fsPows, peIkAPk,
          List.take_of_length_le hSpkPowsLen, hPowsTake, take_map_of_le _ _ hPrinKon,
          lookupAuthSpkSkFromPows, lookupSenderIkPk, bytesEmpty, Expr.eval_litBytes, pa2U, pa2V,
          eval_natEq, Expr.eval_bytesBeq, eval_queryDdh, bind_assoc]
        refine bind_congr fun w => bind_congr' (agS_x25519_congr ?_ ?_) fun _ => rfl
        · rw [show spkPows.find? (fun e => !(e.1 == []) && (e.2 == w)) =
              spkPows.find? (fun (sk, wB) => !sk.isEmpty && wB == w) from
            congrArg (spkPows.find? ·) (funext fun ⟨sk, _⟩ => by rw [agBytes_beq_nil])]
          cases spkPows.find? (fun (sk, wB) => !sk.isEmpty && wB == w) with
          | none =>
            cases stSh.sim.advKeyPows.find? (fun (_, wPk) => wPk == w)
            all_goals rfl
          | some _ => rfl
        · rw [List.find?_map]
          simp only [Function.comp_def, Prod.map, id_eq]
          cases stSh.sim.base.principals.find? (fun (idx, _) => idx == rec.1)
          all_goals rfl
      cases f2 with
      | some _ => rfl
      | none =>
        -- Clause 4: `respRecs`
        have hMsessEq : F.M_sess = min F.K_on S.N_sess_tot :=
          congrArg (min · _) (AuthKindFuels.K_on_eq_M_on S b).symm
        simp only [hMsessEq, ← List.map_take, take_min_of_le _ hRespLen]
        refine bind_congr' ?_ fun f3 => ?_
        · refine agFoldML_findMap_map respRecToVal
            (respAuthDh1CandGdh S stSh.sim.base.spkBundles) U V _ (fun r => ?_)
            (fun _ _ => by rfl) _
          simp only [caseOptV, bindV, respCand2C, eCaseOpt, eFind, Expr.findBounded,
            queryPrimC_x25519_eval, Comp.eval, Expr.eval, Env.get_vz, Env.get_vs, Ext.step_wk,
            Ext.refl_wk, v, stSpks, fsBase, sbSpkSk, nat2Eq, Expr.eval_litBytes, respRecToVal,
            respAuthDh1CandGdh, agRespCand_eq, pa2U, pa2V, eval_queryDdh]
          refine bind_congr' (agS_x25519_congr ?_ rfl) fun _ => rfl
          simp only [eval_natEq, Expr.eval, Env.get_vz, Env.get_vs, ← List.map_take,
            take_min_of_le _ hSpkKon, List.find?_map, Function.comp_def, Prod.map, id_eq]
          cases (stSh.sim.base.spkBundles.take S.N_dh).find?
              (fun x => x.1.1 == r.bKey.1 && x.1.2 == r.bKey.2)
          all_goals rfl
        cases f3
        all_goals rfl

end SendRecvSim

/-! ## Whole-run induction and initializer decomposition -/

section WholeRun

variable (S : Setup) (b : QueryBudget)

private theorem run_eq_of_recvSimInv (U V : Bytes) (uIdx bIdx : ℕ)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (c : Fin 4 → ℕ)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hB : ∀ j, oa.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j))
      (authSimBounds b j - c j))
    (stAtom : a1g2RecvShadowStTy.denote) (stSh : FgAuthM5RecvSimState S)
    (hInv : RecvSimInv S b U V uIdx bIdx c stAtom stSh)
    (fAtom : α × a1g2RecvShadowStTy.denote → OracleComp GdhSignSimSpec Bytes)
    (fSh : α × FgAuthM5RecvSimState S → OracleComp GdhSignSimSpec Bytes)
    (hFin : ∀ (a : α) (c' : Fin 4 → ℕ) (sA : a1g2RecvShadowStTy.denote)
      (sS : FgAuthM5RecvSimState S),
      RecvSimInv S b U V uIdx bIdx c' sA sS → fAtom (a, sA) = fSh (a, sS)) :
    ((simulateQ (handlerImpl (C := authCodec S) (a1g2RecvKindProg S b).handle) oa).run stAtom >>=
        fAtom) =
      (runWithGdhSignStep (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) oa stSh >>= fSh) := by
  induction oa using OracleComp.inductionOn generalizing c stAtom stSh with
  | pure a =>
    change pure (a, stAtom) >>= fAtom = pure (a, stSh) >>= fSh
    rw [pure_bind, pure_bind]
    exact hFin a c stAtom stSh hInv
  | query_bind q k ih =>
    rcases q with uq | t
    · rw [simulateQ_query_bind]
      erw [StateT.run_bind]
      change (((liftM (OracleSpec.query
          (spec := PrimBaseSpec + _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec)
          (Sum.inl (Sum.inl uq))) >>= fun u => pure (u, stAtom)) >>= fun x =>
          (simulateQ (handlerImpl (C := authCodec S) (a1g2RecvKindProg S b).handle)
            (k x.1)).run x.2) >>= fAtom) =
        ((liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl uq))) >>= fun u =>
          runWithGdhSignStep (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) (k u) stSh) >>= fSh)
      erw [bind_assoc, bind_assoc, bind_assoc]
      simp only [pure_bind]
      refine congrArg (liftM (OracleSpec.query
          (spec := PrimBaseSpec + _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec)
          (Sum.inl (Sum.inl uq))) >>= ·) (funext fun u => ih u c hc (fun j => by
        have hj := hB j
        rw [isQueryBoundP_query_bind_iff] at hj
        simpa [isGamePred] using hj.2 u) stAtom stSh hInv)
    · have hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j := fun j hjt => by
        have hj := hB j
        rw [isQueryBoundP_query_bind_iff] at hj
        have hPos : 0 < authSimBounds b j - c j := hj.1.resolve_left (not_not.mpr hjt)
        omega
      have hc' : ∀ j, bumpPred (authSimPred S) c t j ≤ authSimBounds b j := fun j => by
        simp only [bumpPred]
        split_ifs with hp
        · exact hroom j hp
        · exact hc j
      rw [simulateQ_query_bind]
      erw [StateT.run_bind]
      change (((do
          let p ← (a1g2RecvKindProg S b).handle.eval (.cons stAtom (.cons ((authCodec S).qenc t) .nil))
          pure ((authCodec S).rdec t p.1, p.2)) >>= fun x =>
          (simulateQ (handlerImpl (C := authCodec S) (a1g2RecvKindProg S b).handle)
            (k x.1)).run x.2) >>= fAtom) =
        ((fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V t stSh >>= fun p =>
          runWithGdhSignStep (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) (k p.1) p.2) >>= fSh)
      simp only [bind_assoc, pure_bind]
      erw [bind_assoc]
      refine recvHandle_step_sim t hc hroom hInv _ _ fun pA pS hR hInv' => ?_
      rw [hR]
      refine ih pS.1 (bumpPred (authSimPred S) c t) hc' (fun j => by
        have hj := hB j
        rw [isQueryBoundP_query_bind_iff] at hj
        refine (hj.2 pS.1).mono ?_
        by_cases hp : authSimPred S j t
        all_goals
          simp only [isGamePred, bumpPred, hp, ↓reduceIte]
          omega) pA.2 pS.2 hInv'

private def sampleRoleRecv2Prob : ProbComp a1gRole2Ty.denote :=
  if S.N_id = 0 then
    pure (.inl 0)
  else do
    let uT ← sampleIndexRange S.N_id
    pure (.inl uT)

private def roleRecvIdx : a1gRole2Ty.denote → ℕ
  | .inl u => u
  | .inr _ => 0

private def spkFlatIdx : Option (ℕ × ℕ) → ℕ
  | none => 0
  | some (uS, jS) => uS * S.N_recv + jS

private theorem sampleRoleRecv2C_eval {Δ : List (Ty pqSig)} (env : Env Δ) :
    (sampleRoleRecv2C S).eval env = unifGdh (sampleRoleRecv2Prob S) := by
  unfold sampleRoleRecv2C sampleRoleRecv2Prob
  by_cases h0 : S.N_id = 0
  · simp [h0, Comp.eval, Expr.eval, unifGdh, embedUnif]
  · simp only [h0, ↓reduceIte, bindV, v, eval_sampleIndexC, Comp.eval, Expr.eval,
      Ext.refl_wk, Env.get_vz, unifGdh, embedUnif, _root_.SignalPqxdh.Security.embedUnif,
      liftComp_bind, liftComp_pure, embedPrim_bind, embedPrim_pure, ← agS_embedPrim_eq]

private theorem sampleSpkPair2C_eval_local {Δ : List (Ty pqSig)} (env : Env Δ) :
    (sampleSpkPair2C S).eval env = unifGdh (sampleSpkPair2Prob S) := by
  unfold sampleSpkPair2C sampleSpkPair2Prob
  by_cases h0 : S.N_spk_tot = 0
  · simp [h0, Comp.eval, Expr.eval, unifGdh, embedUnif]
  · simp only [h0, ↓reduceIte, bindV, v, eval_sampleIndexC, Comp.eval, Expr.eval, Ext.step_wk,
      Ext.refl_wk, Env.get_vs, Env.get_vz, unifGdh, embedUnif,
      _root_.SignalPqxdh.Security.embedUnif, liftComp_bind, liftComp_pure, embedPrim_bind,
      embedPrim_pure, ← agS_embedPrim_eq]
    rfl

private theorem a1g2RecvKindInit_eval (U V : Bytes) :
    (a1g2RecvKindProg S b).init.eval (.cons (U, V) .nil) =
      (unifGdhSign (sampleRoleRecv2Prob S) >>= fun role =>
        unifGdhSign (sampleSpkPair2Prob S) >>= fun spk =>
        unifGdhSign ($ᵗ Bool) >>= fun secb =>
        pure ((),
          ((embedVal a1g2StTy
              (((U, (V, (role, spk))), fgSimToVal (FgAuthSimState.empty S secb)),
                min b.q_total (min S.N_spk_tot S.N_recv)),
            emptyFgAuthShadowAuxE.eval .nil),
           ([], [])))) := by
  change (a1g2RecvKindInit S b).eval (.cons (U, V) .nil) = _
  unfold a1g2RecvKindInit
  simp only [Comp.eval]
  refine (congrArg (· >>= _)
    (mapComp_eval tlAuthSigDdh (a1g2RecvInitDsl S b.q_total)
      (comp_queries_zero_of_zero (fun _ => rfl) _) (.cons (U, V) .nil))).trans ?_
  erw [bind_map_left]
  simp only [a1g2RecvInitDsl, fgInitRecv2Dsl, bindV, v, emptySimE, emptyAuthStE, fsMk, stMk,
    Comp.eval, liftGdhComp_eval, sampleRoleRecv2C_eval, sampleSpkPair2C_eval_local,
    eval_sampleBoolC, unifGdhSign, liftGdhToSign_bind, liftGdhToSign_pure,
    bind_assoc, pure_bind, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_vs, Env.get_vz,
    FgAuthSimState.empty]
  rfl

private theorem boundedAdv_authSimBounds
    (A : BoundedAdv (AuthAdversary S) b) (j : Fin 4) :
    A.1.run.IsQueryBoundP (isGamePred (G := authSpec S) (authSimPred S j)) (authSimBounds b j) := by
  obtain ⟨hRo, _, _, hRoRoot, hTot, hOn⟩ := A.2
  have hTotSub : ∀ (p : AuthQuery S → Prop) [DecidablePred p],
      A.1.run.IsQueryBoundP (isGamePred (G := authSpec S) p) b.q_total := fun p _ =>
    isQueryBoundP_of_imp
      (fun q hq => Sum.casesOn q (fun _ h => h.elim) (fun _ _ => rfl) hq) hTot
  have hSub : ∀ {p : AuthQuery S → Prop} [DecidablePred p] {m : ℕ}
      {p₀ : (unifSpec + authSpec S).Domain → Prop} [DecidablePred p₀],
      (∀ t, p t → p₀ (Sum.inr t)) → A.1.run.IsQueryBoundP p₀ m →
      A.1.run.IsQueryBoundP (isGamePred (G := authSpec S) p) (min m b.q_total) :=
    fun himp hm => isQueryBoundP_min
      (isQueryBoundP_of_imp (fun q hq => Sum.casesOn q (fun _ h => h.elim) himp hq) hm) (hTotSub _)
  match j with
  | ⟨0, _⟩ => exact hSub (fun _ h => h) hOn
  | ⟨1, _⟩ => exact hSub (fun _ h => h) hRo
  | ⟨2, _⟩ => exact hSub (fun _ h => h) hRoRoot
  | ⟨3, _⟩ => exact hTotSub _

private theorem mem_support_unifGdhSign_iff {α : Type} {mx : ProbComp α} {x : α} :
    x ∈ support (unifGdhSign mx) ↔ x ∈ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    change x ∈ support (pure a : OracleComp GdhSignSimSpec α) ↔ _
    simp
  | query_bind n r ih =>
    change x ∈ support
      (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>=
        fun u => unifGdhSign (r u)) ↔ _
    simp only [MonadAttach.mem_support_bind, ih]
    exact exists_congr fun u =>
      and_congr_left' (iff_of_true (mem_support_query _ _) (mem_support_query _ _))

private theorem recvSimInv_empty (U V : Bytes) (uIdx bIdx : ℕ) (secb : Bool) :
    RecvSimInv S b U V uIdx bIdx 0
      ((embedVal a1g2StTy
          (((pa2Val S U V true uIdx bIdx), fgSimToVal (FgAuthSimState.empty S secb)),
            min b.q_total (min S.N_spk_tot S.N_recv)),
        emptyFgAuthShadowAuxE.eval .nil),
       ([], []))
      (FgAuthM5RecvSimState.empty S secb) :=
  { pa_eq := by
      dsimp only [embedVal]
      exact projVal_embedVal a1gParams2Ty _
    sim_eq := by
      dsimp only [embedVal]
      exact projVal_embedVal fgSimTy _
    sigB_eq := by simp [embedVal, FgAuthM5RecvSimState.empty, a1gClampedSigB]
    extra_eq := rfl
    shadow_inv :=
      { counter_inv := AuthCounterInv.zero b
        base_online := (AuthBaseAtomOnlineBounded.iff_embedVal
          (authStateToVal (AuthState.empty S secb))).mpr (by
            constructor
            all_goals simp [AuthState.empty, authStateToVal])
        pows_len := Nat.zero_le _
        resp_len := Nat.zero_le _
        log_len := Nat.zero_le _
        fg_shadow := ⟨[], ShadowRelB192.empty (drKeyT (ℓ := 0) (Pt := Empty)) (0 + 0)
          (AuthKindFuels.ofBudget S b).K_cap (fun (e : (embedTy fgPatchEntryTy).denote) => e.2.2.2.2.2)
          (.pair dfltDrKeyE (.nat 0)) .nil,
          Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩
        root_shadow := ⟨[], ShadowRelPair32.empty (.prod (PB 32) (PB 32)) (0 + 0)
          (AuthKindFuels.ofBudget S b).K_cap (fun (e : (embedTy rootEntryTy).denote) => e.2.2)
          (.pair dfltPbytesPair32E (.nat 0)) .nil,
          Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩
        raw_rel := RoCacheRelB192.empty (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total
          (AuthKindFuels.ofBudget S b).K_cap dfltDrKeyE .nil
        raw_len := Nat.zero_le _ }
    ag_inv := by
      simpa [FgAuthM5RecvSimState.empty, FgAuth1KeySimState.empty] using
        AgInv2.empty S b.q_total secb
    ideal_len := Nat.zero_le _
    sendRecs_len := Nat.zero_le _ }

private theorem role_spk_mem_support_spec
    {role : a1gRole2Ty.denote} {spk : Option (ℕ × ℕ)}
    (hRole : role ∈ support (sampleRoleRecv2Prob S))
    (hSpk : spk ∈ support (sampleSpkPair2Prob S)) :
    role = .inl (roleRecvIdx role) ∧ spk = paSpkOpt S (spkFlatIdx S spk) ∧
      (roleRecvIdx role, spkFlatIdx S spk) ∈ support (sampleIndexRange2 S.N_id S.N_spk_tot) := by
  have hRolePair : role = .inl (roleRecvIdx role) ∧
      roleRecvIdx role ∈ support (sampleIndexRange S.N_id) := by
    unfold sampleRoleRecv2Prob at hRole
    by_cases h0 : S.N_id = 0
    · simp only [h0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hRole
      subst hRole
      exact ⟨rfl, by simp [sampleIndexRange, roleRecvIdx, h0]⟩
    · simp only [h0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hRole
      rcases hRole with ⟨uT, huT, rfl⟩
      exact ⟨rfl, huT⟩
  have hSpkPair : spk = paSpkOpt S (spkFlatIdx S spk) ∧
      spkFlatIdx S spk ∈ support (sampleIndexRange S.N_spk_tot) := by
    unfold sampleSpkPair2Prob at hSpk
    by_cases h0 : S.N_spk_tot = 0
    · simp only [h0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hSpk
      subst hSpk
      exact ⟨by simp [paSpkOpt, h0], by simp [sampleIndexRange, spkFlatIdx, h0]⟩
    · simp only [h0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hSpk
      rcases hSpk with ⟨uS, huS, jS, hjS, rfl⟩
      have hPos : 0 < S.N_id * S.N_recv := Nat.pos_of_ne_zero h0
      have hRecvPos : 0 < S.N_recv := Nat.pos_of_mul_pos_left hPos
      have huLt := mem_support_sampleIndexRange_lt (Nat.pos_of_mul_pos_right hPos) huS
      have hjLt := mem_support_sampleIndexRange_lt hRecvPos hjS
      have hLt : uS * S.N_recv + jS < S.N_spk_tot := by
        change uS * S.N_recv + jS < S.N_id * S.N_recv
        nlinarith
      exact ⟨by
          simp only [paSpkOpt, spkFlatIdx, hLt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hRecvPos, Nat.div_eq_of_lt hjLt,
            Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjLt]
          exact ⟨rfl, rfl⟩,
        mem_support_sampleIndexRange_of_lt hLt⟩
  exact ⟨hRolePair.1, hSpkPair.1, MonadAttach.mem_support_bind.mpr
    ⟨roleRecvIdx role, hRolePair.2, MonadAttach.mem_support_bind.mpr
      ⟨spkFlatIdx S spk, hSpkPair.2, by simp⟩⟩⟩

/-- Pointwise `OracleComp` equivalence between `(a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V)`
and sampling `(role, spk)` followed by `fgAuthM5RecvGapDhRunAt`. -/
private theorem a1g2RecvKindProg_eval_eq_sampleAt
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    (a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V) =
      (unifGdhSign (sampleRoleRecv2Prob S) >>= fun role =>
        unifGdhSign (sampleSpkPair2Prob S) >>= fun spk =>
        fgAuthM5RecvGapDhRunAt (roleRecvIdx role) (spkFlatIdx S spk) S b A U V) := by
  unfold CostedReduction.eval CostedReduction.impl
  rw [a1g2RecvKindInit_eval S b U V]
  erw [bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun role hRole => ?_
  erw [bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun spk hSpk => ?_
  erw [bind_assoc]
  unfold fgAuthM5RecvGapDhRunAt
  refine bind_congr fun secb => ?_
  erw [pure_bind]
  obtain ⟨hR, hS, _⟩ := role_spk_mem_support_spec S
    (mem_support_unifGdhSign_iff.mp hRole) (mem_support_unifGdhSign_iff.mp hSpk)
  rw [show (U, (V, (role, spk))) = pa2Val S U V true (roleRecvIdx role) (spkFlatIdx S spk) from
    Prod.ext rfl (Prod.ext rfl (Prod.ext hR hS))]
  exact run_eq_of_recvSimInv S b U V (roleRecvIdx role) (spkFlatIdx S spk) A.1.run 0
    (fun _ => Nat.zero_le _) (fun j => by simpa using boundedAdv_authSimBounds S b A j)
    _ (FgAuthM5RecvSimState.empty S secb)
    (recvSimInv_empty S b U V (roleRecvIdx role) (spkFlatIdx S spk) secb)
    (fun p => (a1g2RecvKindProg S b).finish.eval (.cons p.2 (.cons p.1 .nil)))
    (fun p => liftGdhToSign (extractCdhFromAuthM5Recv S b.q_total U V p.2))
    (fun a _ _ _ hInv => a1g2RecvKindFinish_eval_eq a hInv)

/-! ## Distributional equality, `GapDhWithSign` equality, and `q_sig` bound -/

private theorem simulateQ_unifGdhSign_local {α : Type}
    (primImpl0 : QueryImpl primSpec ProbComp)
    (chalImpl : QueryImpl sigAndDdhSpec ProbComp)
    (mx : ProbComp α) :
    simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
      (unifGdhSign mx) = mx := by
  induction mx using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n r ih =>
    change simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
      (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>= fun u =>
        unifGdhSign (r u)) = _
    rw [simulateQ_bind]
    simp only [simulateQ_query, QueryImpl.add_apply, QueryImpl.ofLift_apply]
    exact bind_congr ih

private theorem evalDist_sampleSpkPair2Prob_bind_local
    (g : ℕ → ProbComp Bytes) (z : Bytes) :
    𝒟[sampleSpkPair2Prob S >>= fun spk => g (spkFlatIdx S spk)] {z} =
      𝒟[sampleIndexRange S.N_spk_tot >>= g] {z} := by
  unfold sampleSpkPair2Prob
  by_cases h0 : S.N_spk_tot = 0
  · simp [h0, sampleIndexRange, spkFlatIdx]
  · simp only [h0, ↓reduceIte, bind_assoc, pure_bind]
    have hPos : 0 < S.N_id * S.N_recv := Nat.pos_of_ne_zero h0
    have hM : 0 < S.N_id := Nat.pos_of_mul_pos_right hPos
    have hN : 0 < S.N_recv := Nat.pos_of_mul_pos_left hPos
    change 𝒟[sampleIndexRange S.N_id >>= fun u => sampleIndexRange S.N_recv >>= fun j =>
        g (spkFlatIdx S (some (u, j)))] {z} =
      𝒟[sampleIndexRange (S.N_id * S.N_recv) >>= g] {z}
    rw [evalDist_sampleIndexRange_bind hPos, evalDist_sampleIndexRange_bind hM,
      show ∑ sIdx ∈ Finset.range (S.N_id * S.N_recv),
          𝒟[g sIdx] {z} * ((S.N_id * S.N_recv : ℕ) : ℝ≥0∞)⁻¹ =
          ∑ sIdx ∈ Finset.range (S.N_id * S.N_recv),
          𝒟[g (sIdx / S.N_recv * S.N_recv + sIdx % S.N_recv)] {z} *
            ((S.N_id * S.N_recv : ℕ) : ℝ≥0∞)⁻¹ from
        Finset.sum_congr rfl fun sIdx _ => by rw [Nat.mul_comm (sIdx / S.N_recv), Nat.div_add_mod],
      sum_range_mul_div_mod_ennreal S.N_id S.N_recv
        (fun u j => 𝒟[g (u * S.N_recv + j)] {z} * ((S.N_id * S.N_recv : ℕ) : ℝ≥0∞)⁻¹)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [evalDist_sampleIndexRange_bind hN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)))
      (.inl (ENNReal.natCast_ne_top S.N_id)), mul_assoc, mul_comm (S.N_id : ℝ≥0∞)⁻¹]
    rfl

private theorem evalDist_sampleRoleRecv2Prob_bind
    (g : ℕ → ProbComp Bytes) (z : Bytes) :
    𝒟[sampleRoleRecv2Prob S >>= fun role => g (roleRecvIdx role)] {z} =
      𝒟[sampleIndexRange S.N_id >>= g] {z} := by
  unfold sampleRoleRecv2Prob
  by_cases h0 : S.N_id = 0
  · simp [h0, sampleIndexRange, roleRecvIdx]
  · simp only [h0, ↓reduceIte, bind_assoc, pure_bind, roleRecvIdx]

/-- Evaluating `a1g2RecvKindProg S b` induces the same output distribution as
`fgAuth1KeyGapDhRecvAdv S b A`. -/
private theorem a1g2RecvKindProg_evalDist_eq
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes)
    (primImpl0 : QueryImpl primSpec ProbComp)
    (chalImpl : QueryImpl sigAndDdhSpec ProbComp) :
    𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
        ((a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V))] =
      𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
        ((fgAuth1KeyGapDhRecvAdv S b A).run U V)] := by
  let impl := (QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl
  rw [a1g2RecvKindProg_eval_eq_sampleAt S b A U V]
  dsimp only [fgAuth1KeyGapDhRecvAdv]
  simp only [simulateQ_bind, simulateQ_unifGdhSign_local, sampleIndexRange2, bind_assoc, pure_bind]
  refine MeasureTheory.Measure.ext_of_singleton fun w => ?_
  rw [evalDist_sampleRoleRecv2Prob_bind S
    (fun uIdx => sampleSpkPair2Prob S >>= fun spk =>
      simulateQ impl (fgAuthM5RecvGapDhRunAt uIdx (spkFlatIdx S spk) S b A U V)) w]
  by_cases hId : S.N_id = 0
  · simp only [hId, sampleIndexRange, lt_self_iff_false, ↓reduceDIte, pure_bind]
    exact evalDist_sampleSpkPair2Prob_bind_local S
      (fun bIdx => simulateQ impl (fgAuthM5RecvGapDhRunAt 0 bIdx S b A U V)) w
  · have hPos : 0 < S.N_id := Nat.pos_of_ne_zero hId
    rw [evalDist_sampleIndexRange_bind hPos, evalDist_sampleIndexRange_bind hPos]
    exact Finset.sum_congr rfl fun uIdx _ => congrArg (· * _)
      (evalDist_sampleSpkPair2Prob_bind_local S
        (fun bIdx => simulateQ impl (fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V)) w)

private theorem primBaseImpl_eq_local (P : Primitives) :
    primBaseImpl P = QueryImpl.ofLift unifSpec ProbComp + primImpl P := by
  ext i
  cases i
  all_goals rfl

private theorem isQueryBoundP_unifGdhSign_zero {α : Type} (mx : ProbComp α)
    (P : GdhSignSimSpec.Domain → Prop) [DecidablePred P]
    (hUnif : ∀ n : ℕ, ¬ P (Sum.inl (Sum.inl n))) :
    IsQueryBoundP (unifGdhSign mx) P 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure P a 0
  | query_bind n r ih =>
    change IsQueryBoundP
      (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>=
        fun u => unifGdhSign (r u)) P 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hUnif n), fun u => (ih u).mono (Nat.zero_le _)⟩

private theorem isQueryBoundP_of_bind_support {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {mx : OracleComp spec α} {f : α → OracleComp spec β}
    {P : spec.Domain → Prop} [DecidablePred P] {N : ℕ}
    (h : IsQueryBoundP (mx >>= f) P N) :
    ∀ x ∈ support mx, IsQueryBoundP (f x) P N := by
  induction mx using OracleComp.inductionOn generalizing N with
  | pure a =>
    intro x hx
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simpa using h
  | query_bind t r ih =>
    intro x hx
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    rw [MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨u, _, hru⟩
    exact (ih u (h.2 u) x hru).mono (by
      split_ifs
      all_goals omega)

private theorem a1g2RecvKindProg_queryBound_of_support
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes)
    (P : GdhSignSimSpec.Domain → Prop) [DecidablePred P] (N : ℕ)
    (hUnif : ∀ n : ℕ, ¬ P (Sum.inl (Sum.inl n)))
    (hAt : ∀ role spk, role ∈ support (sampleRoleRecv2Prob S) →
      spk ∈ support (sampleSpkPair2Prob S) →
      IsQueryBoundP (fgAuthM5RecvGapDhRunAt (roleRecvIdx role) (spkFlatIdx S spk) S b A U V)
        P N) :
    IsQueryBoundP ((a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V)) P N := by
  rw [a1g2RecvKindProg_eval_eq_sampleAt S b A U V]
  refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ _ hUnif)
    fun role hRole => ?_).mono (Nat.zero_add _).le
  refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ _ hUnif)
    fun spk hSpk => ?_).mono (Nat.zero_add _).le
  exact hAt role spk (mem_support_unifGdhSign_iff.mp hRole) (mem_support_unifGdhSign_iff.mp hSpk)

end WholeRun

/-- `a1g2RecvKindProg S b` has the exact same `GapDhWithSign` advantage as
`fgAuth1KeyGapDhRecvAdv S b A`. -/
theorem a1g2RecvKindProg_gapDhWithSign_eq (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b)
    (q_ddh q_sig q_prim : ℕ) :
    GapDhWithSign P isValidDhTriple pow8
        ({ run := fun U V => (a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V)
           q_ddh := q_ddh, q_sig := q_sig, q_prim := q_prim } : GapDhWithSignAdv) =
      GapDhWithSign P isValidDhTriple pow8 (fgAuth1KeyGapDhRecvAdv S b A) := by
  simp only [GapDhWithSign]
  refine congrArg (fun (μ : MeasureTheory.Measure Bool) => μ {true}) ?_
  unfold gapDhWithSignExp
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  refine congrArg (𝒟[sampleScalar32].bind ·) (funext fun u => ?_)
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  refine congrArg (𝒟[sampleScalar32].bind ·) (funext fun v => ?_)
  dsimp only
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, primBaseImpl_eq_local]
  exact congrArg (fun μ : MeasureTheory.Measure Bytes => μ.bind _)
    (a1g2RecvKindProg_evalDist_eq S b A (P.x25519Base u) (P.x25519Base v) (primImpl P) _)

/-- Semantic signing query bound `2 * min S.N_spk_tot S.N_recv` for `a1g2RecvKindProg S b`. -/
theorem a1g2RecvKindProg_sig_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP ((a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V))
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) :=
  a1g2RecvKindProg_queryBound_of_support S b A U V _ _ (fun _ => by simp [isSigChalQuery])
    fun role spk hRole hSpk =>
      isQueryBoundP_of_bind_support (isQueryBoundP_fgAuth1KeyGapDhRecvAdv_sig S b A U V)
        (roleRecvIdx role, spkFlatIdx S spk)
        (mem_support_unifGdhSign_iff.mpr (role_spk_mem_support_spec S hRole hSpk).2.2)

/-- Transfer a uniform per-target query bound on `fgAuthM5RecvGapDhRunAt` directly to
`(a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V)`. -/
theorem a1g2RecvKindProg_queryBound_of_forall_sampleAt (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes)
    (P : GdhSignSimSpec.Domain → Prop) [DecidablePred P] (N : ℕ)
    (hUnif : ∀ n : ℕ, ¬ P (Sum.inl (Sum.inl n)))
    (hAt : ∀ uIdx bIdx, IsQueryBoundP (fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V) P N) :
    IsQueryBoundP ((a1g2RecvKindProg S b).eval (fun _ => A.1.run) (U, V)) P N :=
  a1g2RecvKindProg_queryBound_of_support S b A U V P N hUnif fun role spk _ _ =>
    hAt (roleRecvIdx role) (spkFlatIdx S spk)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvSim
