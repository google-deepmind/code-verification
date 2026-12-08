/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds and wrapFsRAMReds appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynFsMapsAt appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsWF_pub and fsWF_slot appear in public theorem signatures
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsCongr
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSimLSaltInst
import Computational.Proofs.WordRAM.Session.FsSimLWireInst
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsSimPubXQ
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.FsSimSlotWireInst
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs

/-!
# Dynamic 1-Stage FS Simulation & Congruence (`#30–#34`, Zero Residual) (`Session/DynFsCongr1Stage`)

**Not trusted.** Unconditionally closes dynamic Word-RAM simulation (`FsAgreeW`) and Word-RAM
congruence (`FsCongrW`) across the 5 one-stage FS reductions (`pubRed`, `slotSaltRed`, `lSaltRed`,
`slotWireRed`, `lWireRed`) for `wrapFsRAMReds w idA idB (dynFsCompiledReds …)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.DynFsCongr1Stage

open Classical OracleComp OracleSpec
open scoped ENNReal
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsCostedRedsInst_bounds)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLSaltRedAtomic fsLWireRedAtomic fsPubRedAtomic fsSlotSaltRedAtomic fsSlotWireRedAtomic)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compWkTop1 compilePureComp compilePureExpr compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (exprWkTop1)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl RestQ TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueriesIn.mono queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1 compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_R)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr ValFitsW gsupp numRegs regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (redQueriesIn_inlRed)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsCongr (reSampR_totalQueries_le reSampR_totalCost_le DynFsAdv1SimW DynFsAdv1SimW.advEqW ramAdv1CongrOK_of_dyn dynRamAdv1CongrOK_of_sim fsTblAdv_pure_false tyDflt dUnitE comp_renameM_eval_gen_local)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.DynFsTransfer (compReq_elimDynPhases_fs_le costedRed_eval_of_phase_map countLIdsC desInit_dynOneStage dynLSaltRed_gen_sum dynSlotWireRed_gen_sum elimDynFinish1_transfer elimDynHandle_transfer elimDynInit_transfer elimDynRed_handle lWire_handle_cDepth liftPadC liftPadC_elimDynFinish1_eval liftPadC_elimDynHandle_eval liftPadC_elimDynInit_eval serInit_dynOneStage slotAndLSalt_noLIds_and_niceIter slotSalt_encDecArm_nodes toUnitInRed)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey dynExtOps dynInTy elimDynRed instDynComp instDynRed prependIdsRed pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedExt dynFsLSaltRedExt_inst_fs dynFsLWireRed dynFsLWireRedExt dynFsLWireRedExt_inst_fs dynFsSlotSaltRed dynFsSlotSaltRedExt dynFsSlotSaltRedExt_inst_fs dynFsSlotWireRed dynFsSlotWireRedExt dynFsSlotWireRedExt_inst_fs fsLSaltRedAtomicExt fsLWireRedAtomicExt fsSlotSaltRedAtomicExt fsSlotWireRedAtomicExt lWireMacroBundleExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds dynFsPubCC dynFsSlotCC dynLWireRed_gen_session dynPubRed_gen_session dynSlotSaltRed_gen_session wrapFsRAMReds wrap_dynFsCompiledReds_toMaps_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth cDepth_inlR cDepth_renameM compReq_asm_le_cDepth eDepth reSampC_elimDynComp reSampC_instDynComp reSampC_renameM)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb cDepth_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds maxLIdsE maxLIdsE_eq_zero_of_noLIds pureOpEmbFs)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (lIdsRhsExtra)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPubAnsCap fsPubCC fsPubTD fsPubTS fsPubXMax fsWF_pub fsWF_slot fsWireAnsCap fsaeadPubQC saltPrfQC slotOtccaQC wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsCongrDsl (lSaltRed_dslRedWFit lWireRed_dslRedWFit pubRed_dslRedWFit slotSaltRed_dslRedWFit slotWireRed_dslRedWFit)
open Computational.Proofs.WordRAM.Session.FsCongrInst (RamAdv1CongrAt fsWF_pub_default fsWF_slot_default ramAdv1CongrOK_advEqW sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_R fsEMF fsEMF0 fsEMF0_extR fsEMF0_opTableOKSize)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum NatCodecHolesRBSum RedGenOK1Sum)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI fsPubQL_adm fsPubRTSer phaseDesAssoc6Code phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode phaseDesCode_length phaseDesLen slotQ_adm slotRTSer)
open Computational.Proofs.WordRAM.Session.FsQueryCaps (fsTblAdv_advCls0_false fsTblAdv_one_le_cost liftRed_advCls_queryBound)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compQFit_of_queriesIn desFin_oneStage desStep_pub fsClass_unpack fsCovPrimAns_dflt fsCovPrimAns_simAdv fsDelta gsuppFiniteAll_of_padA hmax_fs_fits pubHandle_nodes serFin_oneStage slotClass_unpack)
open Computational.Proofs.WordRAM.Session.FsSim2Base (liftE_of_qFree)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (inlR_renameM)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsCovPrimAns fsEMF0_extOKOn_false fsEMF_extOKOn_false fsPubPadA fsSaltPadA fsSlotPadA fsWirePadA fsaeadPub_ans_layEnc padDomCodec padPairCodec wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimLSaltInst (LSaltReach lSalt_finish_nodes lSalt_finish_ok lSalt_hChal lSalt_handle_nodes lSalt_hdflt lSalt_init_nodes lSalt_init_ok lSalt_phase_costs lSalt_step_ok saltE saltEC saltEC_extRC7 saltPadA_gsuppFinite saltPadI)
open Computational.Proofs.WordRAM.Session.FsSimLWireBase (encode_ids_len lWireQ lWireReach lWire_finish_cost lWire_finish_nodes lWire_handle_cost lWire_init_cost lWire_init_nodes serStep_slot_inl serStep_slot_inr wireGameFit_dec_len wireGameFit_enc_len)
open Computational.Proofs.WordRAM.Session.FsSimLWireInst (lWire_finish_ok lWire_hdflt lWire_init_ok lWire_step_ok)
open Computational.Proofs.WordRAM.Session.FsSimPubInst (pub_fitsStep pub_serStep)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (advDflt_congr_heq pubHandle_cost pub_xStep)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotRespOK desStep_slot exactX_le_dynX_slot fsEMF_extR7 layoutOK_of_compReq_le serStep_slot_of_respOK slotE slotEC slotEC_extRC7 slotPadA_gsuppFinite slotSiteD slotToHybridHopIndex_le valFitsW_slotQenc)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (slotPadA_hChal slotPadA_hdflt slotSaltNInit slotSaltRL0 slotSaltReach slotSalt_arith_side slotSalt_finish_cost slotSalt_finish_nodes slotSalt_hFinEq slotSalt_hHandleEq slotSalt_hInitEq slotSalt_handle_cost slotSalt_init_cost slotSalt_init_nodes)
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (SlotSaltReach SlotWireReach saltSlotOK_mono sessOK_of_eq slotLiftC_caseSum_qFree slotLiftC_slotSaltInitC_ok slotSaltRed_dynX_le_fsOtherXMax slotSaltRed_handle_sessOK)
open Computational.Proofs.WordRAM.Session.FsSimSlotWireInst (SessOKSum sessOKSum_of_cm_eq slotQIn slotWireHandlePost slotWireHandlePre slotWireRL0 slotWireReach slotWireRed_handle_okSum_at slotWire_arith_side slotWire_decArm_nodes slotWire_encArm_nodes slotWire_finish_cost slotWire_finish_nodes slotWire_hFinEq slotWire_hHandleEq slotWire_hInitEq slotWire_handle_cost slotWire_init_cost slotWire_init_nodes)
open Computational.Proofs.WordRAM.Session.FsSimW (RedHolesRBG)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubTargetIface_fwdU fsaeadPubWireBij saltPrfTargetIface_fwdU slotOtccaTargetIface_fwdU wireOtccaSurj wireOtccaTargetIface_fwdU)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsQueryFit sessQueryMaxSlot sessSendMaxSlot sessionClassesAbs sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW advCoin advEqW_true_iff wireGameFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP nativeRC)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (allGameQueries_true)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (liftC_renameM_eq)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (lWire)
open _root_.CryptoGames.Ratchet.LibsignalInst.Costed (eqSaltE lWireDecC lWireEncC lWireRedProg orE saltOfE)
open _root_.CryptoVerification.E2E (Bytes idsOf ratchetFsAdapterBudgetN v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_fs)
open _root_.CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SessPrimArgs SlotG WireG advDflt advWire fsQ gameOf sessionRAMTimeMax)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (fsSlotCount)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec GameWireCodec LawfulBitCodec OracleRangeCodec RAMMacros RAMSnapshot RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface OTCCATag Ops Sig Ty Var atomicFsOps atomicPureOps atomicSig fsaeadPubCodec fsaeadPubTargetIface saltPrfTargetIface slotOtccaCodec slotOtccaTargetIface wireOtccaTargetIface wireSaltCtOfV wireSignalHdrOfV)
open _root_.SessionPrim (sessPrimSpec)

/-! ## §1. Concrete 1-Stage Dynamic FS Simulations (`#30–#34`) -/

section ConcreteDynFsSimulations

private def SlotLenOK {Pt : Type} [BitCodec Pt] (ℓ : ℕ) (t : (SlotG Pt ℓ).Domain)
    (r : (slotOtccaCodec ℓ Pt).R.denote) : Prop :=
  match t with
  | .inl _ => match r with
    | .inl o => ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ 48 * ℓ + 2 ^ 24
    | .inr _ => False
  | .inr _ => match r with | .inl _ => False | .inr _ => True

private theorem fsLiftRest1_prependIdsRed_init_eval {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I)
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd .unit .unit .bool .bool) (idA idB : IdentityKey) :
    (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f (prependIdsRed R))).init.eval
        (.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) =
      (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).init.eval (.cons () .nil) := by
  let RL0 := fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)
  have hInitEq : (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f (prependIdsRed R))).init =
      Comp.bind (.ret (.snd .v0)) (RL0.init.renameM (fun ⦃_⦄ v => match v with | .zero => .zero | .succ a => nomatch a)) := by
    change Comp.inlR _ _ (liftC _ _ _ _ (reSampC _ (.bind (.ret (.snd .v0)) (R.init.renameM _)))) = _
    simp only [reSampC, liftC, liftE, guardQ, qFree, Expr.v0, ↓reduceIte, Comp.inlR]
    rw [reSampC_renameM, liftC_renameM_eq, ← inlR_renameM]
    congr 1; congr 1; funext _ v; cases v with | zero => rfl | succ a => exact nomatch a
  rw [hInitEq]; simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, pure_bind]
  exact comp_renameM_eval_gen_local RL0.init (fun ⦃_⦄ v => by cases v with | zero => rfl | succ v' => nomatch v')

private theorem liftPadC_instDynRed_heq {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I)
    {rIn aIn : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rIn aIn .bool .bool)
    {R_stat : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn .bool .bool}
    (hInst : instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB R_ext = R_stat) :
    let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W; let tbl := fsTblAdv ℓ Pt C encT W; let Rt := padRestL ℓ Pt W fsCov
    let RL0 := fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R_stat)
    HEq (liftPadC I f Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.init)) RL0.init ∧
    HEq (liftPadC I f Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.handle)) RL0.handle ∧
    HEq (liftPadC I f Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.finish)) RL0.finish := by
  subst hInst; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

private theorem fsOther_delta_of_cost_le {ℓ n q c : ℕ} (hc : c ≤ 2 ^ 14 * fsQ q + 2 ^ 28) :
    fsOtherTD ℓ n + (35 * c + fsOtherXMax ℓ n q) ≤ fsDelta ℓ n q := by
  unfold fsOtherTD fsOtherXMax fsDelta; generalize fsQ q = a at hc ⊢; omega

private theorem fsPub_delta_of_cost_le {ℓ n q c : ℕ} (hc : c ≤ 40 * ℓ + 2 ^ 18) :
    fsPubTD ℓ n + (35 * c + fsPubXMax ℓ n q) ≤ fsDelta ℓ n q := by
  unfold fsPubTD fsPubXMax fsDelta; generalize fsQ q = a at *; omega

private theorem cDepth_liftPadC_elimDynHandle_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (Rt : RestQ (atomicSig ℓ Pt) T') (idA idB : IdentityKey)
    {σ tQ tR : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I [σ, tQ] (.prod tR σ)) :
    cDepth (liftPadC I f Emb tbl Rt (elimDynRed_handle L c)) ≤
      4 * cDepth (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 16 := by
  dsimp only [elimDynRed_handle, liftPadC, reSampC, liftC]
  rw [cDepth_inlR, cDepth_inlR, liftE_of_qFree _ _ _ rfl, liftE_of_qFree _ _ _ rfl,
    liftE_of_qFree _ _ _ rfl, liftE_of_qFree _ _ _ rfl, reSampC_renameM, reSampC_elimDynComp, liftC_renameM_eq]
  have h1 := cDepth_liftC_elimDynComp_le emb (reSampI I f) Emb tbl (noStbl (reSampI I f)) hTbl idA idB (reSampC f c)
  rw [← reSampC_instDynComp] at h1; dsimp only [cDepth, Expr.v0, Expr.v2, Expr.v3, eDepth]; rw [cDepth_renameM]; omega

private theorem maxLIdsE_liftStaticE_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t) :
    maxLIdsE (DynIdBase.liftStaticE e) = 0 := by induction e <;> simp [DynIdBase.liftStaticE, maxLIdsE, *]

private theorem maxLIdsC_liftStaticC_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    maxLIdsC (DynIdBase.liftStaticC c) = 0 := by
  induction c <;> simp [DynIdBase.liftStaticC, maxLIdsC, maxLIdsE_liftStaticE_local, *]

private theorem maxLIdsE_renameM_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps O) Γ t), maxLIdsE (e.renameM ξ) = maxLIdsE e := by
  intro Γ Δ ξ t e; induction e generalizing Δ with
  | op o _ ih => rcases o with o | (isB | odd) <;> simp [Expr.renameM, maxLIdsE, ih]
  | _ => simp [Expr.renameM, maxLIdsE, *]

private theorem maxLIdsC_renameM_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps O) I Γ t), maxLIdsC (c.renameM ξ) = maxLIdsC c := by
  intro Γ Δ ξ t c; induction c generalizing Δ <;> simp [Comp.renameM, maxLIdsC, maxLIdsE_renameM_local, *]

private def srcMaxOpE {S : Sig} {O : Ops S} (w : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => srcMaxOpE w a
  | _, _, .op o a => srcMaxOpE w a + w o
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b => srcMaxOpE w a + srcMaxOpE w b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b => srcMaxOpE w c + max (srcMaxOpE w a) (srcMaxOpE w b)
  | _, _, .tset c a b => srcMaxOpE w c + srcMaxOpE w a + srcMaxOpE w b
  | _, _, .findB k l p | _, _, .anyB k l p | _, _, .mapB k l p => srcMaxOpE w l + k * srcMaxOpE w p
  | _, _, .foldrB k l z f => srcMaxOpE w l + srcMaxOpE w z + k * srcMaxOpE w f

private def srcMaxOpC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => srcMaxOpE w e
  | _, _, .bind c k => srcMaxOpC w c + srcMaxOpC w k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => srcMaxOpE w b + max (srcMaxOpC w c) (srcMaxOpC w d)
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body | _, _, .mapM n e body => srcMaxOpE w e + n * srcMaxOpC w body
  | _, _, .consumeFirstM k l p mk => srcMaxOpE w l + k * (srcMaxOpC w p + srcMaxOpE w mk)
  | _, _, .foldM k l z f => srcMaxOpE w l + srcMaxOpE w z + k * srcMaxOpC w f

private theorem maxLIdsE_compilePureExpr_le {S₁ : Sig} {ℓ : ℕ} {Pt : Type} {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (w : O₁.Op → ℕ) (hw : ∀ o, maxLIdsE (M.opMacro o) ≤ w o)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) : maxLIdsE (compilePureExpr M e) ≤ srcMaxOpE w e := by
  induction e with
  | op o _ ih => dsimp only [compilePureExpr, exprWkTop1, maxLIdsE, srcMaxOpE]; rw [maxLIdsE_renameM_local]; exact Nat.add_le_add ih (hw o)
  | _ => dsimp only [compilePureExpr, maxLIdsE, srcMaxOpE]; gcongr

private theorem maxLIdsC_compilePureComp_le {S₁ : Sig} {ℓ : ℕ} {Pt : Type} {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (w : O₁.Op → ℕ) (hw : ∀ o, maxLIdsE (M.opMacro o) ≤ w o)
    (hs : ∀ s, maxLIdsC (M.sampMacro s) = 0) (hq : ∀ g, maxLIdsC (M.queryMacro g) = 0)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) : maxLIdsC (compilePureComp M c) ≤ srcMaxOpC w c := by
  have hE := fun {Γ'} {t'} (e : Expr O₁ Γ' t') => maxLIdsE_compilePureExpr_le M w hw e
  induction c with
  | ret e => exact hE e
  | sample s e => dsimp only [compilePureComp, compWkTop1, maxLIdsC, srcMaxOpC]; rw [maxLIdsC_renameM_local, hs s, Nat.add_zero]; exact hE e
  | query g e => dsimp only [compilePureComp, compWkTop1, maxLIdsC, srcMaxOpC]; rw [maxLIdsC_renameM_local, hq g, Nat.add_zero]; exact hE e
  | _ => dsimp only [compilePureComp, maxLIdsC, srcMaxOpC]; gcongr <;> apply hE

private def swIdsOfW :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inr (.inr .idsOf) => 1
  | _ => 0

private theorem maxLIdsC_fsLWire_handle_le {Pt : Type} [DecidableEq Pt] [Zero Pt] (ℓ : ℕ) (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) :
    maxLIdsC (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT qR).handle ≤ 2 := by
  have hOp : ∀ o, maxLIdsE (swOpMacroExt (Pt := Pt) ℓ C encT o) ≤ swIdsOfW o := fun o => by
    by_cases h : Computational.Proofs.WordRAM.Session.DynFsTransfer.swNoIdsOf o = true
    · rw [maxLIdsE_eq_zero_of_noLIds _ (Computational.Proofs.WordRAM.Session.DynFsTransfer.noLIdsE_swOpMacroExt_of_noIdsOf C encT o h)]
      exact Nat.zero_le _
    · rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
      all_goals first | exact absurd rfl h | exact le_rfl
  dsimp only [fsLWireRedAtomicExt, compilePureRed, castHandle]
  refine (maxLIdsC_compilePureComp_le (lWireMacroBundleExt (Pt := Pt) ℓ C encT) swIdsOfW hOp
    (fun _ => maxLIdsC_liftStaticC_local _) (fun _ => maxLIdsC_liftStaticC_local _) _).trans ?_
  dsimp only [lWireRedProg, lWireEncC, lWireDecC, CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE,
    CryptoGames.Ratchet.LibsignalInst.Costed.queryWireEncC, CryptoGames.Ratchet.LibsignalInst.Costed.queryWireDecC,
    saltOfE, eqSaltE, CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE, CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE, CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE,
    orE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7, srcMaxOpC, srcMaxOpE, swIdsOfW]
  simp only [Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega

private theorem slot_handle_compReq_of_caseSum {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw64 : 64 ≤ w) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {σ : Ty (atomicSig ℓ Pt)}
    {h : Comp (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      [σ, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R σ)}
    {encArm : Comp (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (ReductionDsl.slotAdT.prod ReductionDsl.PlainT :: [σ, (slotOtccaCodec ℓ Pt).Q]) (.prod (slotOtccaCodec ℓ Pt).R σ)}
    {decArm : Comp (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (ReductionDsl.slotAdT.prod ReductionDsl.wireSaltCtT :: [σ, (slotOtccaCodec ℓ Pt).Q]) (.prod (slotOtccaCodec ℓ Pt).R σ)}
    {nE nD : ℕ} (hE : compNodes encArm ≤ nE) (hD : compNodes decArm ≤ nD)
    (hCase : h = .caseSum (.var (.succ .zero)) encArm decArm) (hb : 7 * nE + 3 ≤ 25000 ∧ 7 * nD + 3 ≤ 25000) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    compReq (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n) h ≤ 25000 := by
  intro _ _; let E0 := slotE ℓ Pt C encT w; let EC0 := slotEC ℓ Pt C encT w hw0 n
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT; have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hw0 C encT
  rw [hCase]
  have h1E := (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC encArm).trans (Nat.mul_le_mul_left 7 hE)
  have h1D := (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC decArm).trans (Nat.mul_le_mul_left 7 hD)
  change max 4 (max (1 + 1) (max (compReq E0 EC0 encArm + 3) (compReq E0 EC0 decArm + 3))) ≤ 25000; clear * - h1E h1D hb; omega

private theorem elimDynRed_liftPad_phases {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {I_src : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I_src)
    (R : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I_src G Cd .unit .unit .bool .bool) :
    let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W; let tbl := fsTblAdv ℓ Pt C encT W; let Rt := padRestL ℓ Pt W fsCov
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI I_src f) (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) R))
    RL.init = liftPadC I_src f Emb tbl Rt (DynFsTransfer.elimDynRed_init (pureOpLiftFs ℓ Pt C encT) R.init) ∧
    RL.handle = liftPadC I_src f Emb tbl Rt (elimDynRed_handle (pureOpLiftFs ℓ Pt C encT) R.handle) ∧
    RL.finish = liftPadC I_src f Emb tbl Rt (DynFsTransfer.elimDynRed_finish (pureOpLiftFs ℓ Pt C encT) R.finish) :=
  ⟨rfl, rfl, rfl⟩

private theorem lay_of_elim_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ₁ Γ₂ : List (Ty S)} {t₁ t₂ : Ty S} {ℓ n k : ℕ} (E : ExtCode O) (EC : ExtCodeC O I)
    (hExtR : ExtR 7 E) (hExtRC : ExtRC 7 EC) {cDyn cDyn0 : Comp O I Γ₁ t₁} {cStat0 cStat : Comp O I Γ₂ t₂}
    (hDyn : cDyn = cDyn0) (hReq : compReq E EC cDyn0 ≤ compReq E EC cStat0 + 32) (hEq : cStat0 = cStat)
    (hNd : compNodes cStat ≤ k) (hk : 7 * k + 32 ≤ 32764) :
    LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC cDyn) := by
  subst hDyn; subst hEq
  exact layoutOK_of_compReq_le <| (hReq.trans (Nat.add_le_add_right ((compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC cStat0).trans (Nat.mul_le_mul_left 7 hNd)) 32)).trans hk

private theorem compFitsW_of_eq_ret_var1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ : Ty (atomicSig ℓ Pt)} (A : AnsPred I) {c : Comp O I [σ, .bool] .bool}
    (hc : c = .ret (.var (.succ .zero))) (s : σ.denote) (b : Bool) :
    compFitsW w (aEnc ℓ Pt) A c (.cons s (.cons b .nil)) := by subst hc; trivial

private theorem exactX_bind_ret_zero_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t u : Ty S} (e₁ : Expr O Γ t) (e₂ : Expr O (t :: Γ) u)
    (h₁ : ∀ ρ, exprExtra E e₁ ρ = 0) (h₂ : ∀ ρ, exprExtra E e₂ ρ = 0) (ρ : Env Γ) :
    exactX A E EC (.bind (.ret e₁) (.ret e₂)) ρ = 0 := by
  dsimp only [exactX]; rw [h₁ ρ, Nat.zero_add]
  have hsub : ((fun x => exprExtra E e₂ (.cons x ρ)) '' gsupp I A (wireEval (.ret e₁) ρ)) = {0} := by
    ext v; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, _, hv⟩ => by rw [← hv, h₂], fun hv => ⟨e₁.eval ρ, by simp [wireEval, gsupp], by rw [hv, h₂]⟩⟩
  rw [hsub, csSup_singleton]

private theorem redQueriesIn_isLeft {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ιW κ : Type} {W : OracleSpec ιW} {I_R : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) I_R G Cd rIn aIn .bool .bool) :
    RedQueriesIn (fun g' : (fsPadIface ℓ Pt C encT W I_R).Tag => g'.isLeft = true) (fsLiftRest1 ℓ Pt C encT W I_R R) :=
  redQueriesIn_inlRed _ _ _ ⟨QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
    QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _), QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _)⟩

private theorem compFitsW_bind_ret_pair_unit_false {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) (ρ : Env [dynInTy .unit]) :
    compFitsW w (aEnc ℓ Pt) A (.bind (.ret (.snd .v0)) (.ret (.pair .unit (.bool false))) :
      Comp O I [dynInTy .unit] (.prod .unit .bool)) ρ :=
  ⟨trivial, fun _ h => by cases mem_gsupp_pure h; exact ⟨trivial, trivial, trivial⟩⟩

private theorem lIdsRhsExtra_fsEMF0_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    lIdsRhsExtra (pureOpLiftFs ℓ Pt C encT) (fsEMF0 ℓ Pt C encT w) idA idB ≤ 2 ^ 18 := by
  have hOK := fsEMF0_opTableOKSize ℓ Pt C encT w hw64
  have hLen : ∀ k : IdentityKey, k.serialize.length = 33 := fun k => by
    simp [IdentityKey.serialize, PublicKey.serialize, k.publicKey.bytes.toList_length]
  have hSer : ∀ k : IdentityKey, (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) k ≤ 52326 := fun k => by
    refine (hOK (.inl .idKeySerialize) (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB_covers ℓ Pt w hw64 .idKeySerialize rfl) k).trans ?_
    have hw_div : 274 / w ≤ 5 := Nat.div_le_of_le_mul (by omega)
    simp only [atomicFsOps, ReductionDsl.Ops.sum, Sum.elim_inl, compSz, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, atomicSig, ReductionDsl.AtomicSort.io, ReductionDsl.AtomicPureOp.eval, hLen k]; omega
  have hCat : ∀ k1 k2 : IdentityKey, (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesCat 33 33)) (k1.serialize, k2.serialize) ≤ 110160 := fun k1 k2 => by
    refine (hOK (.inl (.bytesCat 33 33)) (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB_covers ℓ Pt w hw64 (.bytesCat 33 33) rfl)
      (k1.serialize, k2.serialize)).trans ?_
    have hcost : (atomicFsOps ℓ Pt C encT).cost (.inl (.bytesCat 33 33)) = 66 := rfl
    have hcat_len : (k1.serialize ++ k2.serialize).length = 66 := by rw [List.length_append, hLen, hLen]
    rw [hcost]; simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, atomicSig, ReductionDsl.AtomicSort.io,
      ReductionDsl.AtomicPureOp.eval, hLen k1, hLen k2, hcat_len]; omega
  dsimp only [lIdsRhsExtra, pureOpLiftFs, exprExtra, Expr.eval, Env.get]
  have hA := hSer idA; have hB := hSer idB; have hC0 := hCat idA idB; have hC1 := hCat idB idA
  exact max_le ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl 0) hA) (Nat.add_le_add (le_refl 0) hB)) hC0).trans (by decide))
    ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl 0) hB) (Nat.add_le_add (le_refl 0) hA)) hC1).trans (by decide))

attribute [local irreducible] gsupp wireEval

private theorem dynPubRed_rbg {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin; let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0; let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI; let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let Q_in : (FsG Pt ℓ).Domain → Prop := fun t => fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t
    let E_pub := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC_pub := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw0) (fsaeadPubQC ℓ Pt C encT w hw0 n q) concreteCompMapCfmCode
    let RL_dyn : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
      fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
    RedHolesRBG 35 w RAMMacros.none (aEnc ℓ Pt) A Q_in E_pub EC_pub RL_dyn
      (nativeRC E_pub EC_pub RL_dyn (dynFsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q))
      ((advWire ℓ Pt (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT I_pad))
      (fun m snap s => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ m snap s) (fun _ _ => True) ((idA, idB), ()) (fsQ q) := by
  intro hw0 hI I_R I_pad _ _ A Q_in E_pub EC_pub RL_dyn
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF; have hw64 : 64 ≤ w := hWin.1; have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
  let cH := RL0.handle; have hcH : cH = RL0.handle := rfl
  let RD : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
    ⟨.bool, .bind (.ret (.snd .v0)) (.ret (.pair .unit (.bool false))), cH, .ret (.var (.succ .zero))⟩
  have hEq : RL_dyn = RD := by
    dsimp only [RL_dyn, RD, cH, RL0]
    rw [show dynFsPubRed (Pt := Pt) ℓ C encT = prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) by simp only [dynFsPubRed, hℓ, ↓reduceIte]]
    rfl
  rw [hEq]
  have hGen' : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E_pub EC_pub RD :=
    hEq ▸ dynPubRed_gen_session (qep := qep) hWin hPtL hPtF C encT hℓ hq32 hW
  have hFin : GsuppFiniteAll I_pad A := gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h)
    (fun g₀ => ⟨fsaeadPubCod_adm g₀, fsPubAnsCap ℓ q g₀, fun _ _ h => h.1⟩) (fun _ _ _ h => h)
  have hXI := compXB_exactX A E_pub EC_pub hFin RD.init; have hXS := compXB_exactX A E_pub EC_pub hFin RD.handle
  have hXF := compXB_exactX A E_pub EC_pub hFin RD.finish
  have hExtR : ExtR 7 E_pub := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT
  have hExtRC : ExtRC 7 EC_pub := asmExtRC _ _ _ (by decide) (fsAdvSampCode_R ℓ Pt C encT (FsPubG Pt ℓ) hw0 (by decide))
    ⟨by rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | exact (by decide : 1 + 2 ≤ 7)⟩ (concreteCompMapCfmCode_R le_rfl)
  let cI0 : Comp (atomicFsOps ℓ Pt C encT) I_pad [dynInTy .unit] (.prod .unit .bool) := .bind (.ret (.snd .v0)) (.ret (.pair .unit (.bool false)))
  let cF0 : Comp (atomicFsOps ℓ Pt C encT) I_pad [.bool, .bool] .bool := .ret (.var (.succ .zero))
  have hQAdm := adm_noTbl _ (fsPubQL_adm (ℓ := ℓ) (Pt := Pt))
  let qDes := phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hQAdm
  let qDesLen := phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hQAdm
  let hqD := phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hQAdm
  let rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕ TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [] :=
    .inr (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w [])
  have hTD16 : 2 ^ 16 ≤ fsPubTD ℓ n := by unfold fsPubTD; omega
  have hTD17 : 2 ^ 17 ≤ fsPubTD ℓ n := by unfold fsPubTD; omega
  have hTS10 : 2 ^ 10 ≤ fsPubTS ℓ n q := by unfold fsPubTS; omega
  let cd0 := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
  have hStepCodeEq : compilePhase w E_pub EC_pub (nativeRC E_pub EC_pub RD (dynFsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)).step cH =
      compilePhase w cd0.pubRed.E cd0.pubRed.EC (nativeRC cd0.pubRed.E cd0.pubRed.EC RL0 (fsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)).step RL0.handle := by dsimp only [RD, nativeRC]; rw [hcH]; rfl
  exact RedHolesRBG.ofRB (NatCodecHolesRB.toRB
    { hw0 := hw0, extOK := fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide), gen := fun _ _ => hGen'
      xInit := ⟨_, hXI, (exactX_bind_ret_zero_local A E_pub EC_pub (.snd .v0 : Expr _ [dynInTy .unit] .unit) (.pair .unit (.bool false)) (fun _ => rfl) (fun _ => rfl) _).le.trans (Nat.zero_le _)⟩
      xStep := ⟨_, hXS, fun _ t _ ended _ ⟨hqf, hNat⟩ _ _ => by dsimp only [RD]; rw [hcH]; exact pub_xStep hw0 hWin.2 C idA idB encT ended t hqf hWin hℓ hW hNat⟩
      xFin := ⟨_, hXF, fun _ _ s b _ _ _ => (rfl : exactX A E_pub EC_pub cF0 (.cons s (.cons b .nil)) = 0).le.trans (Nat.zero_le _)⟩
      layInit := layoutOK_of_compReq_le <| ((compReq_le_nodes E_pub EC_pub (by decide : 4 ≤ 7) hExtR hExtRC cI0).trans (Nat.mul_le_mul_left 7 (Nat.le_of_ble_eq_true (rfl : Nat.ble (compNodes cI0) 30 = true)))).trans (by decide)
      layStep := by dsimp only [RD]; rw [hcH]; exact layoutOK_of_compReq_le <| ((compReq_le_nodes E_pub EC_pub (by decide : 4 ≤ 7) hExtR hExtRC RL0.handle).trans (Nat.mul_le_mul_left 7 (pubHandle_nodes (Pt := Pt) (ℓ := ℓ) hw0 C encT))).trans (by decide)
      layFin := layoutOK_of_compReq_le <| ((compReq_le_nodes E_pub EC_pub (by decide : 4 ≤ 7) hExtR hExtRC cF0).trans (Nat.mul_le_mul_left 7 (Nat.le_of_ble_eq_true (rfl : Nat.ble (compNodes cF0) 20 = true)))).trans (by decide)
      width := hmax_fs_fits hWin hℓ hW (le_rfl : fsPubTS ℓ n q ≤ _)
      ΔInit := fsPub_delta_of_cost_le ((Nat.le_of_ble_eq_true (rfl : Nat.ble cI0.cost 30 = true)).trans ((by decide : 30 ≤ 2 ^ 18).trans (Nat.le_add_left _ (40 * ℓ))))
      ΔStep := by dsimp only [RD]; rw [hcH]; exact fsPub_delta_of_cost_le ((pubHandle_cost hw0 C encT).trans (Nat.add_le_add_left (by decide : 2 ^ 17 ≤ 2 ^ 18) (40 * ℓ)))
      ΔFin := fsPub_delta_of_cost_le ((Nat.le_of_ble_eq_true (rfl : Nat.ble cF0.cost 20 = true)).trans ((by decide : 20 ≤ 2 ^ 18).trans (Nat.le_add_left _ (40 * ℓ))))
      desInit := desInit_dynOneStage hI (gameOf (FsG Pt ℓ)) hWin hPtEq hℓ hW E_pub EC_pub RD qDes qDesLen hqD rSer (fsPubTD ℓ n) (fsPubTS ℓ n q) (fsPubXMax ℓ n q) hTD17 idA idB
      desStep := desStep_pub hWin hPtEq hℓ hW E_pub EC_pub (toUnitInRed (dUnitE C encT) RD)
      desFin := desFin_oneStage hI (gameOf (FsG Pt ℓ)) hWin hPtEq hℓ hW E_pub EC_pub (toUnitInRed (dUnitE C encT) RD) qDes qDesLen hqD rSer (fsPubTD ℓ n) (fsPubTS ℓ n q) (fsPubXMax ℓ n q) hTD16
      serInit := serInit_dynOneStage hI (gameOf (FsG Pt ℓ)) hWin E_pub EC_pub RD qDes qDesLen hqD rSer (fsPubTD ℓ n) (fsPubTS ℓ n q) (fsPubXMax ℓ n q) hTS10 (hGen'.init hXI).1
      serStep := fun m t s hm hQ _ => by
        obtain ⟨P_out, Out, hP, hSer0, hDec0⟩ := pub_serStep (qep := qep) (Δ := fsDelta ℓ n q) hWin hPtL hPtF C idA idB encT hℓ hq32 hW m t s hm hQ trivial
        refine ⟨P_out, Out, by dsimp only [RD]; rw [hcH]; exact hP, ?_, by dsimp only [RD]; rw [hcH]; exact hDec0⟩
        change SerNatOKP (spec := wireSpec I_pad) w RAMMacros.none (aEnc ℓ Pt)
          (compilePhase w E_pub EC_pub (nativeRC E_pub EC_pub RD (dynFsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)).step cH)
          ((dynFsPubCC ℓ Pt w hw0 n q).desLen (fsaeadPubCodec ℓ Pt).Q + 5 + compLen E_pub EC_pub cH + 7 + 2)
          ((dynFsPubCC ℓ Pt w hw0 n q).serLen (fsaeadPubCodec ℓ Pt).R) (fsHB ℓ n) (Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q))
          (dynFsPubCC ℓ Pt w hw0 n q).tS (fsaeadPubCodec ℓ Pt).R P_out
          (fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs regHp) c.data.mem (fsaeadPubCodec ℓ Pt).Q ((fsaeadPubCodec ℓ Pt).qenc t) (c.data.mem (fsFB ℓ n + 1))) Out
        rw [hStepCodeEq, hcH]; exact hSer0
      serFin := fun _ _ _ _ _ =>
        let ⟨P_out, Out, hP, hSer, hDec⟩ := serFin_oneStage hI (gameOf (FsG Pt ℓ)) hWin A E_pub EC_pub (toUnitInRed (dUnitE C encT) RD) qDes qDesLen hqD rSer (fsPubTD ℓ n) (fsPubTS ℓ n q) (fsPubXMax ℓ n q) hTS10 (hGen'.finish hXF).1
        ⟨P_out, Out, fun v _ => hP v, hSer, fun bs v _ hO => hDec bs v hO⟩
      fitsInit := compFitsW_bind_ret_pair_unit_false A _
      fitsStep := fun m t snap s hm hQ hInv _ => by dsimp only [RD]; rw [hcH]; exact pub_fitsStep (qep := qep) (Δ := fsDelta ℓ n q) hWin C encT hℓ hW m t snap s hm hQ hInv trivial
      fitsFin := fun _ _ s b _ _ _ => compFitsW_of_eq_ret_var1 A rfl s b
      reachInit := fun _ _ => trivial, reachStep := fun _ _ _ _ _ _ _ _ => trivial } (by decide) hwB)

/-- `#30`: Dynamic 1-stage simulation for `dynFsPubRed`. -/
private theorem dynPubRed_simW {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin; let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    DynFsAdv1SimW P (fsWF_pub Pt ℓ w q) (fsaeadPubWireSurjR ℓ Pt w hw0) (gameOf (FsG Pt ℓ))
      Kc.fs idA idB w (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) cd.pubRed
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ P.C P.encT)) (reSampR (fsSampFn ℓ Pt w hw0) R0.pubRed) := by
  intro hw0 cd R0 Kc; let C := P.C; let encT := P.encT
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  let hI := fsaeadPubWireSurjR ℓ Pt w hw0; let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
  let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI; let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let A := fsPubPadA ℓ Pt C encT w hw0 n q
  let Q_in : (FsG Pt ℓ).Domain → Prop := fun t => fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t
  let Q : ∀ g' : I_pad.Tag, (I_pad.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let RL_dyn : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
    fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
  have hRD : dynFsPubRed (Pt := Pt) ℓ C encT = prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) := by simp only [dynFsPubRed, hℓ, ↓reduceIte]
  have hR0 : R0.pubRed = fsPubRedAtomic (Pt := Pt) C ℓ encT := by simp only [R0, C, encT, fsCostedRedsInst, hℓ, ↓reduceIte]
  have hAnsChal : ∀ g₀ x', True → ∀ y, fsWF_pub Pt ℓ w q (hI.toQ g₀ x') y → A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y) := fun g₀ x' _ y hWF => by
    have hcap := hWF.2.1; have hofQ : ((fsaeadPubWireBij ℓ Pt).ofQ (hI.toQ g₀ x')).1 = g₀ := congrArg Sigma.fst ((fsaeadPubWireBij ℓ Pt).ofQ_toQ g₀ x')
    rw [hofQ] at hcap
    have hlay := fsaeadPub_ans_layEnc g₀ x' ((fsaeadPubWireBij ℓ Pt).ansBack g₀ x' y); rw [(fsaeadPubWireBij ℓ Pt).fwd_back g₀ x' y] at hlay
    exact ⟨hlay.symm ▸ hcap, hWF.2.2 g₀ x' rfl, hWF.1 g₀ x' rfl⟩
  have hAnsDflt : ∀ g' x', g'.isLeft = true → A g' x' (I_pad.dec g' x' (advDflt ℓ Pt (FsPubG Pt ℓ) (I_pad.enc g' x'))) := by
    rintro ((o | ⟨_, hs⟩ | g₀) | _) x' _
    · exact fsCovPrimAns_dflt o x'
    · exact nomatch hs
    · rw [advDflt_congr_heq ℓ Pt (FsPubG Pt ℓ) ((fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) _ hI).enc_eq _ x') _ _
        ((fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) _ hI).dec_heq _ x')]
      exact hAnsChal g₀ x' trivial default (fsWF_pub_default ℓ w q _)
    · exact Bool.noConfusion ‹_›
  have hQ_red := redQueriesIn_isLeft (W := FsPubG Pt ℓ) (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) (qep + 1)).1
  have hInitEv := fsLiftRest1_prependIdsRed_init_eval (FsPubG Pt ℓ) (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT) idA idB
  let RD_l := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT)))
  let R0_l := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
  refine ⟨(by decide : 28 ≤ 35), hwB, fun Adv => by
      change (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))).eval Adv ((idA, idB), ()) =
        (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) R0.pubRed)).eval Adv ()
      rw [hRD, hR0]
      exact costedRed_eval_of_phase_map RD_l R0_l id ((idA, idB), ()) ()
        (by dsimp only [RD_l, R0_l]; rw [hInitEv]; exact (id_map _).symm) (fun _ _ => (id_map _).symm) (fun _ _ => rfl) Adv,
    ⟨aEnc ℓ Pt, A, Q_in, Q, fun m snap s => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ m snap s, fun _ _ => True,
     dynPubRed_rbg hWin hPtL hPtF C idA idB encT qep q hℓ hq32 hW,
     compQFit_of_queriesIn _ _ hQ_red.init, fun _ _ _ _ _ _ => compQFit_of_queriesIn _ _ hQ_red.handle,
     fun _ _ _ _ _ => compQFit_of_queriesIn _ _ hQ_red.finish, hAnsDflt,
     fun o x' _ u hu => fsCovPrimAns_simAdv hℓ P (FsPubG Pt ℓ) o x' u hu, fun _ _ h => Bool.noConfusion h,
     fun g₀ x' _ y hWF => hAnsChal g₀ x' trivial y hWF, fun X hX => ?_⟩⟩
  obtain ⟨hQ, hG⟩ := fsClass_unpack hX
  exact ⟨hQ, hG, liftRed_advCls_queryBound (I := I_R) _ (fsTblAdv_one_le_cost P.C P.encT _) (fsTblAdv_advCls0_false P.C P.encT _)
    (fsaeadPubTargetIface_fwdU ℓ Pt) (reSampR (fsSampFn ℓ Pt w hw0) R0.pubRed)
    (reSampR_totalQueries_le (fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) R0.pubRed hb.2.2.1)
    (reSampR_totalCost_le (fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) R0.pubRed hb.1) (fun _ => X) () (fun _ => hQ)⟩

/-- Shared parametric 1-stage dynamic slot-codec bridge for `#31`–`#34`. -/
private theorem dynSlot1Stage_simW {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    (WF : ∀ t : W.Domain, W.Range t → Prop) (I_src : Iface (atomicSig ℓ Pt) (unifSpec + W)) (f : SampFn I_src)
    (hI : WireSurj W (reSampI I_src f))
    (hfwdU : ∀ u, I_src.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (A : AnsPred (fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)))
    (hFin : GsuppFiniteAll (fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)) A)
    (Q : ∀ g' : (fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)).Tag, ((fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)).dom g').denote → Prop)
    (E0 : ExtCode (atomicFsOps ℓ Pt P.C P.encT))
    (EC0 : ExtCodeC (atomicFsOps ℓ Pt P.C P.encT) (fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)))
    (hExtOK : ExtOKOn (fun _ : (atomicFsOps ℓ Pt P.C P.encT).Op => False) w RAMMacros.none (aEnc ℓ Pt) 35 E0)
    (R_ext : CostedReduction (dynExtOps (atomicFsOps ℓ Pt P.C P.encT)) I_src (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool)
    (R_stat : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I_src (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool)
    (hInst : instDynRed (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext = R_stat)
    (sDflt : R_ext.σ.denote) (Reach0 : ℕ → R_ext.σ.denote → Prop)
    (hReach0_fit : ∀ k s, Reach0 k s → ValFitsW w (aEnc ℓ Pt) R_ext.σ s)
    (hGenX :
      let I_R := reSampI I_src f; let _ := padDomCodec ℓ Pt P.C P.encT W I_R hI; let _ := padPairCodec ℓ Pt P.C P.encT W I_R hI
      let RL_dyn := fsLiftRest1 ℓ Pt P.C P.encT W I_R (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt P.C P.encT) R_ext))
      (RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E0 EC0 RL_dyn ∧
        (∃ XI, CompXB A E0 EC0 RL_dyn.init XI ∧ XI (.cons ((idA, idB), ()) .nil) ≤ fsOtherXMax ℓ n q) ∧
        (∃ XS, CompXB A E0 EC0 RL_dyn.handle XS ∧ ∀ rem t sd, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) sd →
            XS (.cons (sd, (idA, idB)) (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
        (∃ XF, CompXB A E0 EC0 RL_dyn.finish XF ∧ ∀ rem sd b, rem ≤ fsQ q → Reach0 rem sd →
            XF (.cons (sd, (idA, idB)) (.cons b .nil)) ≤ fsOtherXMax ℓ n q)) ∨
      (RedGenOK1Sum 35 w RAMMacros.none (aEnc ℓ Pt) A E0 EC0 RL_dyn ∧
        (∃ XI, CompXBSum A E0 EC0 RL_dyn.init XI ∧ XI (.cons ((idA, idB), ()) .nil) ≤ fsOtherXMax ℓ n q) ∧
        (∃ XS, CompXBSum A E0 EC0 RL_dyn.handle XS ∧ ∀ rem t sd, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) sd →
            XS (.cons (sd, (idA, idB)) (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
        (∃ XF, CompXBSum A E0 EC0 RL_dyn.finish XF ∧ ∀ rem sd b, rem ≤ fsQ q → Reach0 rem sd →
            XF (.cons (sd, (idA, idB)) (.cons b .nil)) ≤ fsOtherXMax ℓ n q)))
    (hLayI : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 (fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I_src f) (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt P.C P.encT) R_ext))).init))
    (hLayS : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 (fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I_src f) (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt P.C P.encT) R_ext))).handle))
    (hLayF : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 (fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I_src f) (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt P.C P.encT) R_ext))).finish))
    (hCostI : (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.init)).cost + 12 * maxLIdsC R_ext.init + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28)
    (hCostS : (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.handle)).cost + 12 * maxLIdsC R_ext.handle + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28)
    (hCostF : (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.finish)).cost + 12 * maxLIdsC R_ext.finish + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28)
    (hFitsI : compFitsW w (aEnc ℓ Pt) A (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.init)) (.cons () .nil))
    (hFitsS : ∀ rem t s, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) s →
      compFitsW w (aEnc ℓ Pt) A (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.handle)) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)))
    (hFitsF : ∀ rem s b, rem ≤ fsQ q → Reach0 rem s →
      compFitsW w (aEnc ℓ Pt) A (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.finish)) (.cons s (.cons b .nil)))
    (hReachI : ∀ v ∈ gsupp (fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)) A (wireEval (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.init)) (.cons () .nil)), Reach0 (fsQ q) v.2)
    (hReachS : ∀ rem s, rem < fsQ q → Reach0 (rem + 1) s → ∀ t, slotQIn (Pt := Pt) ℓ w n t →
      ∀ v ∈ gsupp (fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)) A (wireEval (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.handle)) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))), Reach0 rem v.2)
    (hResp :
      (∀ rem t s, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) s →
        ∀ v ∈ gsupp (fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)) A (wireEval (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.handle)) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))), SlotRespOK ℓ t v.1) ∨
      (∀ rem t s, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) s →
        ∀ v ∈ gsupp (fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)) A (wireEval (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.handle)) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))), SlotLenOK ℓ t v.1))
    (hQFit :
      (∀ g x, Q g x ↔ g.isLeft = true) ∨
      (compQFit A Q (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.init)) (.cons () .nil) ∧
       (∀ rem t s, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) s →
         compQFit A Q (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.handle)) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
       (∀ rem s b, rem ≤ fsQ q → Reach0 rem s →
         compQFit A Q (liftPadC I_src f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (padRestL ℓ Pt W fsCov) (instDynComp (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext.finish)) (.cons s (.cons b .nil)))))
    (hdflt : ∀ g x', Q g x' → A g x' ((fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)).dec g x' (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W (reSampI I_src f)).enc g x'))))
    (hPrim : ∀ o x' v, fsCovPrimAns ℓ Pt n o v → A (.inl (.inl o)) x' v)
    (hQ_r : ∀ g x, Q (.inr g) x → False)
    (hChal : ∀ (g₀ : (reSampI I_src f).Tag) x', Q (.inl (.inr (.inr g₀))) x' → ∀ y, WF (hI.toQ g₀ x') y → A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    (hqOut : R_stat.totalQueries (fun _ => 1) (fun _ => 0) (fsQ q) ≤ fsQ q)
    (hcc : R_stat.totalCost (fsQ q) ≤ ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := reSampI I_src f
    let RL_dyn := fsLiftRest1 ℓ Pt P.C P.encT W I_R (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt P.C P.encT) R_ext))
    DynFsAdv1SimW P WF hI (gameOf (SlotG Pt ℓ)) (sessionClassesAbs Pt ℓ w n q).slot idA idB w (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      { B := 35, E := E0, EC := EC0, rc := nativeRC E0 EC0 RL_dyn (dynFsSlotCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) }
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt P.C P.encT) R_ext)) (reSampR f R_stat) := by
  subst hInst; rcases R_ext with ⟨σ, cI, cH, cF⟩; intro hw0 I_R RL_dyn
  let C := P.C; let encT := P.encT; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  let I_pad := fsPadIface ℓ Pt C encT W I_R
  let _ := padDomCodec ℓ Pt C encT W I_R hI; let _ := padPairCodec ℓ Pt C encT W I_R hI
  let Q_in := slotQIn (Pt := Pt) ℓ w n
  let emb := pureOpEmbFs ℓ Pt C encT; let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let tbl := fsTblAdv ℓ Pt C encT W; let Rt := padRestL ℓ Pt W fsCov
  let RL0 := fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB ⟨σ, cI, cH, cF⟩))
  have hTrI := elimDynInit_transfer emb hWin I_src f Emb tbl (fsTblAdv_pure_false W) Rt A Q hFin E0 EC0 idA idB cI ()
  have hTrS := fun s qv => elimDynHandle_transfer emb hWin I_src f Emb tbl (fsTblAdv_pure_false W) Rt A Q hFin E0 EC0 idA idB cH s qv
  have hTrF := fun s b => elimDynFinish1_transfer emb hWin I_src f Emb tbl (fsTblAdv_pure_false W) Rt A Q hFin E0 EC0 idA idB cF s b
  have hEvalEq : ∀ Adv, RL_dyn.eval Adv ((idA, idB), ()) = RL0.eval Adv () := fun Adv =>
    costedRed_eval_of_phase_map RL_dyn RL0 (fun s => (s, (idA, idB))) ((idA, idB), ()) ()
      (liftPadC_elimDynInit_eval emb I_src f Emb tbl (fsTblAdv_pure_false W) Rt idA idB cI ())
      (fun s qv => liftPadC_elimDynHandle_eval emb I_src f Emb tbl (fsTblAdv_pure_false W) Rt idA idB cH s qv)
      (fun s b => liftPadC_elimDynFinish1_eval emb I_src f Emb tbl (fsTblAdv_pure_false W) Rt idA idB cF s b) Adv
  have ⟨hlI, hlS, hlF⟩ : (∀ offs dst o, ((compileComp w E0 EC0 RL_dyn.init) offs dst o).length = compLen E0 EC0 RL_dyn.init) ∧
      (∀ offs dst o, ((compileComp w E0 EC0 RL_dyn.handle) offs dst o).length = compLen E0 EC0 RL_dyn.handle) ∧
      (∀ offs dst o, ((compileComp w E0 EC0 RL_dyn.finish) offs dst o).length = compLen E0 EC0 RL_dyn.finish) := by
    rcases hGenX with ⟨hG, ⟨_, hXI, _⟩, ⟨_, hXS, _⟩, ⟨_, hXF, _⟩⟩ | ⟨hG, ⟨_, hXI, _⟩, ⟨_, hXS, _⟩, ⟨_, hXF, _⟩⟩
    · exact ⟨(hG.init hXI).1, (hG.handle hXS).1, (hG.finish hXF).1⟩
    · exact ⟨(hG.init hXI).1, (hG.handle hXS).1, (hG.finish hXF).1⟩
  let ReachD : ℕ → RL_dyn.σ.denote → Prop := fun rem sd => Reach0 rem sd.1 ∧ sd.2 = (idA, idB)
  have hQAdm := adm_noTbl _ (slotQ_adm (ℓ := ℓ) (Pt := Pt))
  let qDes := phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (slotOtccaCodec ℓ Pt).Q hQAdm
  let qDesLen := phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (slotOtccaCodec ℓ Pt).Q hQAdm
  let hqD := phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 (slotOtccaCodec ℓ Pt).Q hQAdm
  let rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕ TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [] := .inl (slotRTSer (ℓ := ℓ) (Pt := Pt) w)
  have hTD16 : 2 ^ 16 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  have hTD17 : 2 ^ 17 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  have hTS10 : 2 ^ 10 ≤ fsOtherTS ℓ q := by unfold fsOtherTS; omega
  have hdesI := desInit_dynOneStage hI (gameOf (SlotG Pt ℓ)) hWin hPtEq hℓ hW E0 EC0 RL_dyn qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ q) (fsOtherXMax ℓ n q) hTD17 idA idB
  have hdesS := desStep_slot hI hWin hPtEq hℓ hW E0 EC0 (toUnitInRed (dUnitE C encT) RL_dyn)
  have hdesF := desFin_oneStage hI (gameOf (SlotG Pt ℓ)) hWin hPtEq hℓ hW E0 EC0 (toUnitInRed (dUnitE C encT) RL_dyn) qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ q) (fsOtherXMax ℓ n q) hTD16
  have hserI := serInit_dynOneStage (n := n) (q := q) hI (gameOf (SlotG Pt ℓ)) hWin E0 EC0 RL_dyn qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ q) (fsOtherXMax ℓ n q) hTS10 hlI
  have hserS : ∀ rem t sd, rem < fsQ q → Q_in t → ReachD (rem + 1) sd →
      ∃ (P_out : (slotOtccaCodec ℓ Pt).R.denote → Prop) (Out : List Bool → (slotOtccaCodec ℓ Pt).R.denote → Prop),
        (∀ v ∈ gsupp I_pad A (wireEval RL_dyn.handle (.cons sd (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))), P_out v.1) ∧
        SerNatOKP (spec := wireSpec I_pad) w RAMMacros.none (aEnc ℓ Pt)
          (compilePhase w E0 EC0 (nativeRC E0 EC0 RL_dyn (dynFsSlotCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)).step RL_dyn.handle)
          ((dynFsSlotCC ℓ Pt w hw0 n q).desLen (slotOtccaCodec ℓ Pt).Q + 5 + compLen E0 EC0 RL_dyn.handle + 7 + 2)
          ((dynFsSlotCC ℓ Pt w hw0 n q).serLen (slotOtccaCodec ℓ Pt).R) (fsHB ℓ n) (Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q))
          (dynFsSlotCC ℓ Pt w hw0 n q).tS (slotOtccaCodec ℓ Pt).R P_out
          (fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs regHp) c.data.mem (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) (c.data.mem (fsFB ℓ n + 1))) Out ∧
        ∀ bs v, v ∈ gsupp I_pad A (wireEval RL_dyn.handle (.cons sd (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) →
          Out bs v.1 → ((advWire ℓ Pt W (gameOf (SlotG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT I_pad)).game.decR t bs = (slotOtccaCodec ℓ Pt).rdec t v.1 := by
    rintro rem t ⟨s, ids⟩ hrem hQt ⟨hR, rfl⟩
    have hTrans : ∀ {P : (slotOtccaCodec ℓ Pt).R.denote → Prop},
        (∀ v ∈ gsupp I_pad A (wireEval (liftPadC I_src f Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cH)) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))), P v.1) →
        ∀ v ∈ gsupp I_pad A (wireEval RL_dyn.handle (.cons (s, (idA, idB)) (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))), P v.1 := fun hP v hv => by
      rcases (hTrS s ((slotOtccaCodec ℓ Pt).qenc t)).1 ▸ hv with ⟨⟨r0, s0⟩, hm0, rfl⟩; exact hP (r0, s0) hm0
    rcases hResp with hRespOK | hLenOK
    · exact serStep_slot_of_respOK hI hWin hPtL A E0 EC0 (toUnitInRed (dUnitE C encT) RL_dyn) hlS t (s, (idA, idB)) (hTrans (hRespOK rem t s hrem hQt hR))
    · have hpost := hTrans (hLenOK rem t s hrem hQt hR)
      rcases t with ⟨a, m⟩ | ⟨a, c⟩
      · obtain ⟨hSer, hDec⟩ := FsSimLWireBase.serStep_slot_inl hI hWin hPtL E0 EC0 (toUnitInRed (dUnitE C encT) RL_dyn) hlS a m (Δ := fsDelta ℓ n q) (n := n) (q := q)
        exact ⟨_, _, hpost, hSer, fun bs v hv hO => hDec bs v.1 (hpost v hv) hO⟩
      · obtain ⟨hSer, hDec⟩ := FsSimLWireBase.serStep_slot_inr hI hWin hPtL E0 EC0 (toUnitInRed (dUnitE C encT) RL_dyn) hlS a c (Δ := fsDelta ℓ n q) (n := n) (q := q)
        exact ⟨_, _, hpost, hSer, fun bs v hv hO => hDec bs v.1 (hpost v hv) hO⟩
  have hserF : ∀ rem sd b, rem ≤ fsQ q → ReachD rem sd →
      ∃ (P_out : Bool → Prop) (Out : List Bool → Bool → Prop),
        (∀ v ∈ gsupp I_pad A (wireEval RL_dyn.finish (.cons sd (.cons b .nil))), P_out v) ∧
        SerNatOKP (spec := wireSpec I_pad) w RAMMacros.none (aEnc ℓ Pt)
          (compilePhase w E0 EC0 (nativeRC E0 EC0 RL_dyn (dynFsSlotCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)).fin RL_dyn.finish)
          ((dynFsSlotCC ℓ Pt w hw0 n q).desLen .bool + 5 + compLen E0 EC0 RL_dyn.finish + 3 + 2)
          ((dynFsSlotCC ℓ Pt w hw0 n q).serLen .bool) (fsHB ℓ n) (Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q)) (dynFsSlotCC ℓ Pt w hw0 n q).tS .bool P_out (fun _ => True) Out ∧
        ∀ bs v, v ∈ gsupp I_pad A (wireEval RL_dyn.finish (.cons sd (.cons b .nil))) →
          Out bs v → ((advWire ℓ Pt W (gameOf (SlotG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT I_pad)).cOut.decodeOut bs = v := fun _ _ _ _ _ =>
    let ⟨P_out, Out, hP, hSer, hDec⟩ := serFin_oneStage (n := n) (q := q) hI (gameOf (SlotG Pt ℓ)) hWin A E0 EC0 (toUnitInRed (dUnitE C encT) RL_dyn) qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ q) (fsOtherXMax ℓ n q) hTS10 hlF
    ⟨P_out, Out, fun v _ => hP v, hSer, fun bs v _ hO => hDec bs v hO⟩
  have hΔI := fsOther_delta_of_cost_le (ℓ := ℓ) (n := n) (q := q) (hTrI.2.2.2.1.trans hCostI)
  have hΔS := fsOther_delta_of_cost_le (ℓ := ℓ) (n := n) (q := q) ((hTrS sDflt (tyDflt encT (slotOtccaCodec ℓ Pt).Q rfl)).2.2.2.1.trans hCostS)
  have hΔF := fsOther_delta_of_cost_le (ℓ := ℓ) (n := n) (q := q) ((hTrF sDflt false).2.2.2.1.trans hCostF)
  have hFitsI' : compFitsW w (aEnc ℓ Pt) A RL_dyn.init (.cons ((idA, idB), ()) .nil) := hTrI.2.1 trivial hFitsI
  have hFitsS' : ∀ rem t (snap : RAMSnapshot numRegs) sd, rem < fsQ q → Q_in t → InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ (rem + 1) snap sd → ReachD (rem + 1) sd →
      compFitsW w (aEnc ℓ Pt) A RL_dyn.handle (.cons sd (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) := by
    rintro rem t _ ⟨s, ids⟩ hrem hQt _ ⟨hR, rfl⟩
    exact (hTrS s ((slotOtccaCodec ℓ Pt).qenc t)).2.1 (hReach0_fit _ _ hR) (valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2) (hFitsS rem t s hrem hQt hR)
  have hFitsF' : ∀ rem (snap : RAMSnapshot numRegs) sd b, rem ≤ fsQ q → InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ rem snap sd → ReachD rem sd →
      compFitsW w (aEnc ℓ Pt) A RL_dyn.finish (.cons sd (.cons b .nil)) := by
    rintro rem _ ⟨s, ids⟩ b hrem _ ⟨hR, rfl⟩; exact (hTrF s b).2.1 (hReach0_fit _ _ hR) trivial (hFitsF rem s b hrem hR)
  have hReachI' : ∀ v ∈ gsupp I_pad A (wireEval RL_dyn.init (.cons ((idA, idB), ()) .nil)), ReachD (fsQ q) v.2 := fun v hv => by
    rcases hTrI.1 ▸ hv with ⟨⟨r0, s0⟩, hm0, rfl⟩; exact ⟨hReachI (r0, s0) hm0, rfl⟩
  have hReachS' : ∀ rem sd (_ : rem < fsQ q), ReachD (rem + 1) sd → ∀ t, Q_in t →
      ∀ v ∈ gsupp I_pad A (wireEval RL_dyn.handle (.cons sd (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))), ReachD rem v.2 := by
    rintro rem ⟨s, ids⟩ hrem ⟨hR, rfl⟩ t hQt v hv
    rcases (hTrS s ((slotOtccaCodec ℓ Pt).qenc t)).1 ▸ hv with ⟨⟨r0, s0⟩, hm0, rfl⟩; exact ⟨hReachS rem s hrem hR t hQt (r0, s0) hm0, rfl⟩
  have hW_fs := hmax_fs_fits (tS := fsOtherTS ℓ q) hWin hℓ hW (Nat.add_le_add_right (Nat.le_add_left _ (220 * n)) _)
  have hRBG : RedHolesRBG 35 w RAMMacros.none (aEnc ℓ Pt) A Q_in E0 EC0 RL_dyn
      (nativeRC E0 EC0 RL_dyn (dynFsSlotCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q))
      ((advWire ℓ Pt W (gameOf (SlotG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT I_pad))
      (fun step snap sd => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ step snap sd) ReachD ((idA, idB), ()) (fsQ q) := by
    rcases hGenX with ⟨hG, ⟨XI, hXI, hXI_le⟩, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩⟩ | ⟨hG, ⟨XI, hXI, hXI_le⟩, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩⟩
    · exact RedHolesRBG.ofRB (NatCodecHolesRB.toRB
        { hw0 := hw0, extOK := hExtOK, gen := fun _ _ => hG, xInit := ⟨XI, hXI, hXI_le⟩
          xStep := ⟨XS, hXS, by rintro rem t _ ⟨s, ids⟩ hrem hQt _ ⟨hR, rfl⟩; exact hXS_le rem t s hrem hQt hR⟩
          xFin := ⟨XF, hXF, by rintro rem _ ⟨s, ids⟩ b hrem _ ⟨hR, rfl⟩; exact hXF_le rem s b hrem hR⟩
          layInit := hLayI, layStep := hLayS, layFin := hLayF, width := hW_fs, ΔInit := hΔI, ΔStep := hΔS, ΔFin := hΔF
          desInit := hdesI, desStep := hdesS, desFin := hdesF, serInit := hserI, serStep := hserS, serFin := hserF
          fitsInit := hFitsI', fitsStep := hFitsS', fitsFin := hFitsF', reachInit := hReachI', reachStep := hReachS' } (by decide) hwB)
    · exact NatCodecHolesRBSum.toRBG
        { hw0 := hw0, extOK := hExtOK, gen := fun _ _ => hG, xInit := ⟨XI, hXI, hXI_le⟩
          xStep := ⟨XS, hXS, by rintro rem t _ ⟨s, ids⟩ hrem hQt _ ⟨hR, rfl⟩; exact hXS_le rem t s hrem hQt hR⟩
          xFin := ⟨XF, hXF, by rintro rem _ ⟨s, ids⟩ b hrem _ ⟨hR, rfl⟩; exact hXF_le rem s b hrem hR⟩
          layInit := hLayI, layStep := hLayS, layFin := hLayF, width := hW_fs, ΔInit := hΔI, ΔStep := hΔS, ΔFin := hΔF
          desInit := hdesI, desStep := hdesS, desFin := hdesF, serInit := hserI, serStep := hserS, serFin := hserF
          fitsInit := hFitsI', fitsStep := hFitsS', fitsFin := hFitsF', reachInit := hReachI', reachStep := hReachS' } (by decide) hwB
  have ⟨hQI', hQS', hQF'⟩ : compQFit A Q RL_dyn.init (.cons ((idA, idB), ()) .nil) ∧
      (∀ rem t sd, rem < fsQ q → Q_in t → ReachD (rem + 1) sd → compQFit A Q RL_dyn.handle (.cons sd (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ rem sd b, rem ≤ fsQ q → ReachD rem sd → compQFit A Q RL_dyn.finish (.cons sd (.cons b .nil))) := by
    rcases hQFit with hIsoL | ⟨hI0, hS0, hF0⟩
    · have hQr := redQueriesIn_isLeft (W := W) (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) ⟨σ, cI, cH, cF⟩))
      have hQEq : Q = fun g' _ => g'.isLeft = true := funext fun g' => funext fun x' => propext (hIsoL g' x')
      rw [hQEq]
      exact ⟨compQFit_of_queriesIn _ _ hQr.init, fun _ _ _ _ _ _ => compQFit_of_queriesIn _ _ hQr.handle, fun _ _ _ _ _ => compQFit_of_queriesIn _ _ hQr.finish⟩
    · exact ⟨hTrI.2.2.1 hI0, by rintro rem t ⟨s, ids⟩ hrem hQt ⟨hR, rfl⟩; exact (hTrS s _).2.2.1 (hS0 rem t s hrem hQt hR),
        by rintro rem ⟨s, ids⟩ b hrem ⟨hR, rfl⟩; exact (hTrF s b).2.2.1 (hF0 rem s b hrem hR)⟩
  refine ⟨(by decide : 28 ≤ 35), hwB, hEvalEq,
    ⟨aEnc ℓ Pt, A, Q_in, Q, fun step snap sd => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ step snap sd,
     ReachD, hRBG, hQI', hQS', hQF', hdflt, fun o x' _ u hu => hPrim o x' _ (fsCovPrimAns_simAdv hℓ P W o x' u hu),
     fun r x' h _ _ => (hQ_r r x' h).elim, hChal, fun X hX => ?_⟩⟩
  obtain ⟨hQ, hG⟩ := slotClass_unpack hX
  exact ⟨hQ, hG, liftRed_advCls_queryBound (I := I_R) _ (fsTblAdv_one_le_cost P.C P.encT _) (fsTblAdv_advCls0_false P.C P.encT _)
    hfwdU (reSampR f (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB ⟨σ, cI, cH, cF⟩))
    (reSampR_totalQueries_le I_src f _ hqOut) (reSampR_totalCost_le I_src f _ hcc) (fun _ => X) () (fun _ => hQ)⟩

/-- `#31`: Dynamic 1-stage simulation for `dynFsSlotSaltRed`. -/
private theorem dynSlotSaltRed_simW {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (j : ℕ) (hj : j < fsSlotCount (fsQ q)) :
    let hw0 := pos_of_ramWordWindow hWin; let m := slotToHybridHopIndex (fsQ q) j
    let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynFsAdv1SimW P (fsWF_slot Pt ℓ w) (slotOtccaWireSurjR ℓ Pt w hw0) (gameOf (SlotG Pt ℓ))
      (sessionClassesAbs Pt ℓ w n q).slot idA idB w (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) (cd.slotSaltRed m)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ P.C P.encT (fsQ q) m)) (reSampR (fsSampFn ℓ Pt w hw0) (R0.slotSaltRed m)) := by
  intro hw0 m cd R0; let C := P.C; let encT := P.encT; obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF; have hw64 : 64 ≤ w := hWin.1
  have hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1) := slotToHybridHopIndex_le (fsQ q) j hj
  obtain ⟨hqR32, hk32, hN64, hxInitCap, _, _, _, _, _, _⟩ := slotSalt_arith_side (ℓ := ℓ) (n := n) (q := q) (m := m) hq32 hm_le
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let I_src := slotOtccaTargetIface ℓ Pt; let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI; let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let A := fsSlotPadA ℓ Pt C encT w hw0 n; let Q : ∀ g' : I_pad.Tag, (I_pad.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let E0 := slotE ℓ Pt C encT w; let EC0 := slotEC ℓ Pt C encT w hw0 n
  let R_ext := fsSlotSaltRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m; let RL0 := slotSaltRL0 ℓ w hw0 C idA idB encT q m
  let RL_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
  have hRExt_eq : dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m = R_ext := by unfold dynFsSlotSaltRedExt; simp only [hℓ, hm_le, and_self, ↓reduceIte]; rfl
  have hRD_eq : dynFsSlotSaltRed (Pt := Pt) ℓ P.C P.encT (fsQ q) m = elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext := by dsimp only [dynFsSlotSaltRed, C, encT]; rw [hRExt_eq]
  have hcd_eq : cd.slotSaltRed m = { B := 35, E := E0, EC := EC0, rc := nativeRC E0 EC0 RL_dyn (dynFsSlotCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) } := by
    dsimp only [cd, dynFsCompileCodeInst, E0, slotE, EC0, slotEC, RL_dyn, C, encT, I_R]; rw [hRD_eq]
  have hGen0 := dynSlotSaltRed_gen_session (qep := qep) hWin hPtL hPtF C encT hℓ hW m; rw [hRD_eq] at hGen0
  have hR0_eq : R0.slotSaltRed m = fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by simp only [R0, C, encT, fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  rw [hcd_eq, hRD_eq, hR0_eq]
  have hInst_eq : instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB R_ext = fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m :=
    (congrArg _ hRExt_eq.symm).trans ((dynFsSlotSaltRedExt_inst_fs ℓ C encT idA idB (fsQ q) m).trans hR0_eq)
  have hNoNice := (slotAndLSalt_noLIds_and_niceIter (Pt := Pt) (ℓ := ℓ) C encT (fsQ q) m).1
  have hL0 := And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.init hNoNice.1) (And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.handle hNoNice.2.1) (maxLIdsC_eq_zero_of_noLIds R_ext.finish hNoNice.2.2.1))
  have hFin : GsuppFiniteAll I_pad A := slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT
  let emb := pureOpEmbFs ℓ Pt C encT; let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ); let Rt := padRestL ℓ Pt (SlotG Pt ℓ) fsCov
  have hTrI := elimDynInit_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt A Q hFin E0 EC0 idA idB R_ext.init ()
  have hTrS := fun s qv => elimDynHandle_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt A Q hFin E0 EC0 idA idB R_ext.handle s qv
  have hTrF := fun s b => elimDynFinish1_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt A Q hFin E0 EC0 idA idB R_ext.finish s b
  have hRL0_ph := liftPadC_instDynRed_heq (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw0) idA idB R_ext hInst_eq
  have hRL0_eq : liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.init) = RL0.init ∧
      liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.handle) = RL0.handle ∧
      liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.finish) = RL0.finish :=
    ⟨eq_of_heq hRL0_ph.1, eq_of_heq hRL0_ph.2.1, eq_of_heq hRL0_ph.2.2⟩
  have hReqPh := compReq_elimDynPhases_fs_le hw64 C encT I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0) (slotOtccaQC ℓ Pt C encT w hw0 n) idA idB
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT; have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hw0 C encT
  have hInitOK : SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n) (fun ρ : Env [.unit] => ρ = .cons () .nil) RL0.init (fun _ y => SlotSaltReach (fsQ q) (fsQ q) y.2) (6 + slotSaltNInit (fsQ q) m * 6) :=
    sessOK_of_eq hw0 C encT (slotSalt_hInitEq hw0 C idA idB encT q m) (slotLiftC_slotSaltInitC_ok (Pt := Pt) (ℓ := ℓ) (n := n) hWin hw0 C encT (idsOf idA idB) (slotSaltNInit (fsQ q) m) (fsQ q) hN64 (Γ := [.unit]))
  have hStepOK : ∀ rem t (s : RL0.σ.denote), slotQIn (Pt := Pt) ℓ w n t → slotSaltReach w (fsQ q) (rem + 1) s →
      SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n) (fun ρ : Env [RL0.σ, (slotOtccaCodec ℓ Pt).Q] => ρ = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) RL0.handle
        (fun _ y => SlotSaltReach (fsQ q) rem y.2 ∧ SlotRespOK ℓ t y.1) (340 * sessQueryMaxSlot ℓ n + 40000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 30) := fun rem t s hQt hR =>
    sessOK_of_eq hw0 C encT (slotSalt_hHandleEq hw0 C idA idB encT q m) (slotSaltRed_handle_sessOK hWin hw0 hPtLe hPtEq hℓ hW C encT (idsOf idA idB) (m / 2) (fsQ q) rem hk32 hqR32 hR.1 t hQt.1 s hR.2.2)
  have hFinEq := slotSalt_hFinEq (Pt := Pt) (ℓ := ℓ) hw0 C idA idB encT q m
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) (qep + 1)).2.2.2.1 j hj; rw [hR0_eq] at hb
  obtain ⟨hArmE, hArmD⟩ := slotSalt_encDecArm_nodes (Pt := Pt) (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) (m / 2)
  have hDynPh := elimDynRed_liftPad_phases (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw0) R_ext
  refine dynSlot1Stage_simW hWin hPtL hPtF P idA idB qep q hℓ hW (fsWF_slot Pt ℓ w) I_src (fsSampFn ℓ Pt w hw0) hI (slotOtccaTargetIface_fwdU ℓ Pt) A hFin Q E0 EC0
    (fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide)) R_ext (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m) hInst_eq (tyDflt encT R_ext.σ rfl)
    (slotSaltReach w (fsQ q)) (fun _ _ h => h.2.1)
    (Or.inl ⟨hGen0,
      ⟨_, compXB_exactX A E0 EC0 hFin RL_dyn.init, by have hex := hTrI.2.2.2.2.2.2.1; rw [hRL0_eq.1, hL0.1, Nat.mul_zero, Nat.add_zero] at hex; exact hex.trans ((exactX_le_dynX_slot (n := n) hw0 C encT RL0.init _).trans ((hInitOK.dyn _ rfl ⟨trivial, trivial⟩).trans hxInitCap))⟩,
      ⟨_, compXB_exactX A E0 EC0 hFin RL_dyn.handle, fun rem t s _ hQt hR => by have hex := (hTrS s ((slotOtccaCodec ℓ Pt).qenc t)).2.2.2.2.2.2.1; rw [hRL0_eq.2.1, hL0.2.1, Nat.mul_zero, Nat.add_zero] at hex; exact hex.trans ((exactX_le_dynX_slot (n := n) hw0 C encT RL0.handle _).trans (((hStepOK rem t s hQt hR).dyn _ rfl ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩).trans (slotSaltRed_dynX_le_fsOtherXMax ℓ n q hℓ)))⟩,
      ⟨_, compXB_exactX A E0 EC0 hFin RL_dyn.finish, fun _ s b _ _ => by have hex := (hTrF s b).2.2.2.2.2.2.1; rw [hRL0_eq.2.2, hL0.2.2, Nat.mul_zero, Nat.add_zero] at hex; exact hex.trans (((congrArg (fun c => exactX A E0 EC0 c (.cons s (.cons b .nil))) hFinEq).trans rfl).le.trans (Nat.zero_le _))⟩⟩)
    (by dsimp only [E0, slotE, EC0, slotEC]; exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.1 (hReqPh.1 R_ext.init hNoNice.1) hRL0_eq.1 (by dsimp only [RL0, slotSaltRL0]; exact slotSalt_init_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m) (by decide))
    (layoutOK_of_compReq_le <| by rw [hDynPh.2.1]; dsimp only [E0, slotE, EC0, slotEC]; exact ((hRL0_eq.2.1 ▸ hReqPh.2.1 R_ext.handle hNoNice.2.1).trans (Nat.add_le_add_right (slot_handle_compReq_of_caseSum (n := n) hw64 hw0 C encT hArmE hArmD ((slotSalt_hHandleEq hw0 C idA idB encT q m).trans (slotLiftC_caseSum_qFree (Pt := Pt) (ℓ := ℓ) hw0 C encT (.var (.succ .zero)) _ _ rfl)) (by decide)) 32)).trans (by decide))
    (by dsimp only [E0, slotE, EC0, slotEC]; exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.2.2 (hReqPh.2.2.1 R_ext.finish hNoNice.2.2.1) hRL0_eq.2.2 (by dsimp only [RL0, slotSaltRL0]; exact slotSalt_finish_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m) (by decide))
    (by rw [hRL0_eq.1, hL0.1]; dsimp only [RL0, slotSaltRL0]; exact (Nat.add_le_add_right (Nat.add_le_add_right (slotSalt_init_cost hw0 hℓ C encT (idsOf idA idB) (fsQ q) m) _) _).trans (by generalize fsQ q = a; omega))
    (by rw [hRL0_eq.2.1, hL0.2.1]; dsimp only [RL0, slotSaltRL0]; exact (Nat.add_le_add_right (Nat.add_le_add_right (slotSalt_handle_cost hw0 hℓ C encT (idsOf idA idB) (fsQ q) m hm_le) _) _).trans (by generalize fsQ q = a; omega))
    (by rw [hRL0_eq.2.2, hL0.2.2]; dsimp only [RL0, slotSaltRL0]; exact (Nat.add_le_add_right (Nat.add_le_add_right (slotSalt_finish_cost (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m) _) _).trans (by generalize fsQ q = a; omega))
    (by rw [hRL0_eq.1]; exact hInitOK.fits _ rfl ⟨trivial, trivial⟩)
    (fun rem t s _ hQt hR => by rw [hRL0_eq.2.1]; exact (hStepOK rem t s hQt hR).fits _ rfl ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩)
    (fun _ s b _ _ => by rw [hRL0_eq.2.2]; exact compFitsW_of_eq_ret_var1 A hFinEq s b)
    (fun v hv => by rw [hRL0_eq.1] at hv; exact ⟨le_rfl, (hInitOK.valFitsW rfl ⟨trivial, trivial⟩ hv).2, hInitOK.post _ rfl ⟨trivial, trivial⟩ v hv⟩)
    (fun rem s _ hR t hQt v hv => by
      rw [hRL0_eq.2.1] at hv; have hEnv : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) := ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
      exact ⟨Nat.le_of_succ_le hR.1, ((hStepOK rem t s hQt hR).valFitsW rfl hEnv hv).2, ((hStepOK rem t s hQt hR).post _ rfl hEnv v hv).1⟩)
    (Or.inl fun rem t s _ hQt hR v hv => by rw [hRL0_eq.2.1] at hv; exact ((hStepOK rem t s hQt hR).post _ rfl ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩ v hv).2)
    (Or.inl fun _ _ => Iff.rfl) (slotPadA_hdflt (ℓ := ℓ) (n := n) hw0 C encT) (fun _ _ _ h => h) (fun _ _ h => Bool.noConfusion h)
    (fun g₀ x' _ y hWF => slotPadA_hChal (ℓ := ℓ) (n := n) hw0 C encT g₀ x' trivial y hWF) hb.2.2.1 hb.1

/-- `#32`: Dynamic 1-stage simulation for `dynFsLSaltRed`. -/
private theorem dynLSaltRed_simW {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin; let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynFsAdv1SimW P (fun _ _ => True) (saltPrfWireSurjR ℓ Pt w hw0) (gameOf (SlotG Pt ℓ))
      (sessionClassesAbs Pt ℓ w n q).slot idA idB w (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) cd.lSaltRed
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ P.C P.encT)) (reSampR (fsSampFn ℓ Pt w hw0) R0.lSaltRed) := by
  intro hw0 cd R0; let C := P.C; let encT := P.encT; have hw64 : 64 ≤ w := hWin.1
  let hI := saltPrfWireSurjR ℓ Pt w hw0; let I_src := saltPrfTargetIface ℓ Pt; let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
  let I_pad := saltPadI ℓ Pt C encT w hw0
  let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI; let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
  let A := fsSaltPadA ℓ Pt C encT w hw0 n; let Q : ∀ g' : I_pad.Tag, (I_pad.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let E0 := saltE ℓ Pt C encT w; let EC0 := saltEC ℓ Pt C encT w hw0 n; let R_ext := fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
  let RL_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
  let RL0_at := fun iA iB => fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB)))
  have hRExt_eq : dynFsLSaltRedExt (Pt := Pt) ℓ C encT = R_ext := by unfold dynFsLSaltRedExt; simp only [hℓ, ↓reduceIte]; rfl
  have hRD_eq : dynFsLSaltRed (Pt := Pt) ℓ P.C P.encT = elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext := by dsimp only [dynFsLSaltRed, C, encT]; rw [hRExt_eq]
  have hcd_eq : cd.lSaltRed = { B := 35, E := E0, EC := EC0, rc := nativeRC E0 EC0 RL_dyn (dynFsSlotCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) } := by
    dsimp only [cd, dynFsCompileCodeInst, E0, saltE, EC0, saltEC, RL_dyn, C, encT, I_R]; rw [hRD_eq]
  have hGen0 := dynLSaltRed_gen_sum (qep := qep) hWin hPtL hPtF C encT hℓ hW; rw [hRD_eq] at hGen0
  have hR0_eq : ∀ iA iB, (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf iA iB) (fsQ q)).lSaltRed = fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) := fun iA iB => by simp only [fsCostedRedsInst, hℓ, ↓reduceIte]
  rw [hcd_eq, hRD_eq, show R0.lSaltRed = fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) from hR0_eq idA idB]
  have hInst_eq : ∀ iA iB, instDynRed (pureOpLiftFs ℓ Pt C encT) iA iB R_ext = fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) := fun iA iB =>
    (congrArg _ hRExt_eq.symm).trans ((dynFsLSaltRedExt_inst_fs ℓ C encT iA iB (fsQ q)).trans (hR0_eq iA iB))
  have hNoNice := (slotAndLSalt_noLIds_and_niceIter (Pt := Pt) (ℓ := ℓ) C encT (fsQ q) 0).2.2
  have hL0 := And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.init hNoNice.1) (And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.handle hNoNice.2.1) (maxLIdsC_eq_zero_of_noLIds R_ext.finish hNoNice.2.2.1))
  have hFin : GsuppFiniteAll I_pad A := saltPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT
  let emb := pureOpEmbFs ℓ Pt C encT; let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
  let tbl := fsTblAdv ℓ Pt C encT SaltPrfG; let Rt := padRestL ℓ Pt SaltPrfG fsCov
  have hTrI := elimDynInit_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false SaltPrfG) Rt A Q hFin E0 EC0 idA idB R_ext.init ()
  have hTrS := elimDynHandle_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false SaltPrfG) Rt A Q hFin E0 EC0 idA idB R_ext.handle (tyDflt encT R_ext.σ rfl) (tyDflt encT (slotOtccaCodec ℓ Pt).Q rfl)
  have hTrF := elimDynFinish1_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false SaltPrfG) Rt A Q hFin E0 EC0 idA idB R_ext.finish (tyDflt encT R_ext.σ rfl) false
  have hRL0_ph : ∀ iA iB,
      liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB R_ext.init) = (RL0_at iA iB).init ∧
      liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB R_ext.handle) = (RL0_at iA iB).handle ∧
      liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB R_ext.finish) = (RL0_at iA iB).finish := fun iA iB =>
    let h := liftPadC_instDynRed_heq SaltPrfG (fsSampFn ℓ Pt w hw0) iA iB R_ext (hInst_eq iA iB)
    ⟨eq_of_heq h.1, eq_of_heq h.2.1, eq_of_heq h.2.2⟩
  have hInitAll := fun iA iB => lSalt_init_ok (ℓ := ℓ) (n := n) hw0 hPtL hWin C encT (idsOf iA iB)
  have hStepAll := fun iA iB => lSalt_step_ok (ℓ := ℓ) (n := n) (qep := qep) (q := q) hWin hw0 hPtL hPtF hℓ hW C encT (idsOf iA iB)
  have hFinAll := fun iA iB => lSalt_finish_ok (ℓ := ℓ) (n := n) hw0 hPtL hWin C encT (idsOf iA iB)
  have hReqPh := compReq_elimDynPhases_fs_le hw64 C encT I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false SaltPrfG) Rt (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0) (saltPrfQC ℓ Pt C encT w hw0 n) idA idB
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT; have hExtRC := saltEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hw0 C encT
  obtain ⟨hcInit0, hcStep0, hcFin0⟩ := lSalt_phase_costs hw0 hℓ C encT (idsOf idA idB)
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) (qep + 1)).2.2.2.2.1; rw [hR0_eq idA idB] at hb
  have hDynPh := elimDynRed_liftPad_phases SaltPrfG (fsSampFn ℓ Pt w hw0) R_ext
  refine dynSlot1Stage_simW hWin hPtL hPtF P idA idB qep q hℓ hW (fun _ _ => True) I_src (fsSampFn ℓ Pt w hw0) hI (saltPrfTargetIface_fwdU ℓ Pt) A hFin Q E0 EC0
    (fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide)) R_ext (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)) (hInst_eq idA idB)
    (tyDflt encT R_ext.σ rfl) (LSaltReach (Pt := Pt) ℓ w) (fun _ _ h => h.1)
    (Or.inr ⟨hGen0,
      ⟨_, hTrI.2.2.2.2.2.2.2 hNoNice.1 hNoNice.2.2.2.1 (fun iA iB => (hInitAll iA iB).1.choose) (fun iA iB => (hRL0_ph iA iB).1.symm ▸ (hInitAll iA iB).1.choose_spec.1),
       (hInitAll idA idB).1.choose_spec.2.trans (by change 6 ≤ fsOtherXMax ℓ n q; unfold fsOtherXMax; omega)⟩,
      ⟨_, hTrS.2.2.2.2.2.2.2 hNoNice.2.1 hNoNice.2.2.2.2.1 (fun iA iB => (hStepAll iA iB).choose) (fun iA iB => (hRL0_ph iA iB).2.1.symm ▸ (hStepAll iA iB).choose_spec.1),
       fun _ t s _ hQt hR => (((hStepAll idA idB).choose_spec.2 t s hQt hR).2.1).trans (Nat.sub_le _ _)⟩,
      ⟨_, hTrF.2.2.2.2.2.2.2 hNoNice.2.2.1 hNoNice.2.2.2.2.2 (fun iA iB => (hFinAll iA iB).1.choose) (fun iA iB => (hRL0_ph iA iB).2.2.symm ▸ (hFinAll iA iB).1.choose_spec.1),
       fun _ _ _ _ _ => ((hFinAll idA idB).1.choose_spec.2 _).trans (Nat.zero_le _)⟩⟩)
    (by dsimp only [E0, saltE, EC0, saltEC]; exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.1 (hReqPh.1 R_ext.init hNoNice.1) (hRL0_ph idA idB).1 (by dsimp only [RL0_at, I_R]; exact lSalt_init_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB)) (by decide))
    (by dsimp only [E0, saltE, EC0, saltEC]; exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.2.1 (hReqPh.2.1 R_ext.handle hNoNice.2.1) (hRL0_ph idA idB).2.1 (by dsimp only [RL0_at, I_R]; exact lSalt_handle_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB)) (by decide))
    (by dsimp only [E0, saltE, EC0, saltEC]; exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.2.2 (hReqPh.2.2.1 R_ext.finish hNoNice.2.2.1) (hRL0_ph idA idB).2.2 (by dsimp only [RL0_at, I_R]; exact lSalt_finish_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB)) (by decide))
    (by rw [(hRL0_ph idA idB).1, hL0.1]; dsimp only [RL0_at, I_R]; exact (Nat.add_le_add_right (Nat.add_le_add_right hcInit0 _) _).trans (by generalize fsQ q = a; omega))
    (by rw [(hRL0_ph idA idB).2.1, hL0.2.1]; dsimp only [RL0_at, I_R]; exact (Nat.add_le_add_right (Nat.add_le_add_right hcStep0 _) _).trans (by generalize fsQ q = a; omega))
    (by rw [(hRL0_ph idA idB).2.2, hL0.2.2]; dsimp only [RL0_at, I_R]; exact (Nat.add_le_add_right (Nat.add_le_add_right hcFin0 _) _).trans (by generalize fsQ q = a; omega))
    (by rw [(hRL0_ph idA idB).1]; exact (hInitAll idA idB).2.1)
    (fun _ t s _ hQt hR => by rw [(hRL0_ph idA idB).2.1]; exact ((hStepAll idA idB).choose_spec.2 t s hQt hR).1)
    (fun _ s b _ hR => by rw [(hRL0_ph idA idB).2.2]; exact (hFinAll idA idB).2 s b hR.1)
    (fun v hv => by rw [(hRL0_ph idA idB).1] at hv; exact (hInitAll idA idB).2.2 (fsQ q) v hv)
    (fun _ s _ hR t hQt v hv => by rw [(hRL0_ph idA idB).2.1] at hv; exact (((hStepAll idA idB).choose_spec.2 t s hQt hR).2.2 v hv).2)
    (Or.inr fun _ t s _ hQt hR v hv => by
      rw [(hRL0_ph idA idB).2.1] at hv; rcases v with ⟨r0, s0⟩; have hp := (((hStepAll idA idB).choose_spec.2 t s hQt hR).2.2 (r0, s0) hv).1
      rcases t with _ | _ <;> rcases r0 with o | o <;> [exact fun ct hct => (hp ct hct).trans (by omega); exact hp; exact hp; exact hp])
    (Or.inl fun _ _ => Iff.rfl) (lSalt_hdflt (ℓ := ℓ) (n := n) hw0 C encT) (fun _ _ _ h => h) (fun _ _ h => Bool.noConfusion h)
    (fun g₀ x' _ y _ => lSalt_hChal (ℓ := ℓ) (n := n) hw0 C encT g₀ x' y) hb.2.2.1 hb.1

/-- `#33`: Dynamic 1-stage simulation for `dynFsSlotWireRed`. -/
private theorem dynSlotWireRed_simW {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (j : ℕ) (hj : j < fsSlotCount (fsQ q)) :
    let hw0 := pos_of_ramWordWindow hWin; let m := slotToHybridHopIndex (fsQ q) j
    let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynFsAdv1SimW P (fsWF_slot Pt ℓ w) (slotOtccaWireSurjR ℓ Pt w hw0) (gameOf (SlotG Pt ℓ))
      (sessionClassesAbs Pt ℓ w n q).slot idA idB w (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) (cd.slotWireRed m)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotWireRed (Pt := Pt) ℓ P.C P.encT (fsQ q) m)) (reSampR (fsSampFn ℓ Pt w hw0) (R0.slotWireRed m)) := by
  intro hw0 m cd R0; let C := P.C; let encT := P.encT; obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF; have hw64 : 64 ≤ w := hWin.1
  have hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1) := slotToHybridHopIndex_le (fsQ q) j hj
  obtain ⟨hqR32, hqR1_32, hk32, _, _, _, _, _⟩ := slotWire_arith_side (ℓ := ℓ) (n := n) (q := q) (m := m) hq32 hm_le
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let I_src := slotOtccaTargetIface ℓ Pt; let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI; let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let A := fsSlotPadA ℓ Pt C encT w hw0 n; let Q : ∀ g' : I_pad.Tag, (I_pad.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let E0 := slotE ℓ Pt C encT w; let EC0 := slotEC ℓ Pt C encT w hw0 n; let R_ext := fsSlotWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m
  let RL_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
  let RL0_at := fun iA iB => slotWireRL0 ℓ w hw0 C iA iB encT q m; let RL0 := RL0_at idA idB
  have hRExt_eq : dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m = R_ext := by unfold dynFsSlotWireRedExt; simp only [hℓ, hm_le, and_self, ↓reduceIte]; rfl
  have hRD_eq : dynFsSlotWireRed (Pt := Pt) ℓ P.C P.encT (fsQ q) m = elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext := by dsimp only [dynFsSlotWireRed, C, encT]; rw [hRExt_eq]
  have hcd_eq : cd.slotWireRed m = { B := 35, E := E0, EC := EC0, rc := nativeRC E0 EC0 RL_dyn (dynFsSlotCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) } := by
    dsimp only [cd, dynFsCompileCodeInst, E0, slotE, EC0, slotEC, RL_dyn, C, encT, I_R]; rw [hRD_eq]
  have hGen0 := dynSlotWireRed_gen_sum (qep := qep) hWin hPtL hPtF C encT hℓ hW m; rw [hRD_eq] at hGen0
  have hR0_eq : ∀ iA iB, (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf iA iB) (fsQ q)).slotWireRed m = fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) m := fun iA iB => by simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  rw [hcd_eq, hRD_eq, show R0.slotWireRed m = fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m from hR0_eq idA idB]
  have hInst_eq : ∀ iA iB, instDynRed (pureOpLiftFs ℓ Pt C encT) iA iB R_ext = fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) m := fun iA iB =>
    (congrArg _ hRExt_eq.symm).trans ((dynFsSlotWireRedExt_inst_fs ℓ C encT iA iB (fsQ q) m).trans (hR0_eq iA iB))
  have hNoNice := (slotAndLSalt_noLIds_and_niceIter (Pt := Pt) (ℓ := ℓ) C encT (fsQ q) m).2.1
  have hL0 := And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.init hNoNice.1) (And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.handle hNoNice.2.1) (maxLIdsC_eq_zero_of_noLIds R_ext.finish hNoNice.2.2.1))
  have hFin : GsuppFiniteAll I_pad A := slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT
  let emb := pureOpEmbFs ℓ Pt C encT; let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ); let Rt := padRestL ℓ Pt (SlotG Pt ℓ) fsCov
  have hTrI := elimDynInit_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt A Q hFin E0 EC0 idA idB R_ext.init ()
  have hTrS := elimDynHandle_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt A Q hFin E0 EC0 idA idB R_ext.handle (tyDflt encT R_ext.σ rfl) (tyDflt encT (slotOtccaCodec ℓ Pt).Q rfl)
  have hTrF := fun s b => elimDynFinish1_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt A Q hFin E0 EC0 idA idB R_ext.finish s b
  have hRL0_ph : ∀ iA iB,
      liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB R_ext.init) = (RL0_at iA iB).init ∧
      liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB R_ext.handle) = (RL0_at iA iB).handle ∧
      liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB R_ext.finish) = (RL0_at iA iB).finish := fun iA iB =>
    let h := liftPadC_instDynRed_heq (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw0) iA iB R_ext (hInst_eq iA iB)
    ⟨eq_of_heq h.1, eq_of_heq h.2.1, eq_of_heq h.2.2⟩
  have hStepAll : ∀ iA iB, SessOKSum hw0 n C encT (slotWireHandlePre ℓ n (fsQ q)) (RL0_at iA iB).handle (slotWireHandlePost ℓ n (fsQ q)) (fsOtherXMax ℓ n q - 2 ^ 20) := fun iA iB =>
    sessOKSum_of_cm_eq hw0 C encT (slotWire_hHandleEq hw0 C iA iB encT q m) (slotWireRed_handle_okSum_at hWin hw0 hPtL hPtLe hPtEq hℓ hW C encT (idsOf iA iB) (m / 2) (fsQ q) hk32 hqR32 hqR1_32)
  have hStepAt : ∀ rem, rem < fsQ q → SessOKSum hw0 n C encT (slotWireHandlePre ℓ n (fsQ q - (rem + 1))) RL0.handle (slotWireHandlePost ℓ n (fsQ q - (rem + 1))) (fsOtherXMax ℓ n q - 2 ^ 20) := fun rem hrem =>
    sessOKSum_of_cm_eq hw0 C encT (slotWire_hHandleEq hw0 C idA idB encT q m) (slotWireRed_handle_okSum_at hWin hw0 hPtL hPtLe hPtEq hℓ hW C encT (idsOf idA idB) (m / 2) (fsQ q - (rem + 1)) hk32 hqR32 (by omega))
  have hReqPh := compReq_elimDynPhases_fs_le hw64 C encT I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0) (slotOtccaQC ℓ Pt C encT w hw0 n) idA idB
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT; have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hw0 C encT
  have hInitOK : SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n) (fun ρ : Env [.unit] => ρ = .cons () .nil) RL0.init (fun _ y => SlotWireReach (fsQ q) (fsQ q) y.2) 0 :=
    sessOK_of_eq hw0 C encT (slotWire_hInitEq (Pt := Pt) (ℓ := ℓ) hw0 C idA idB encT q m)
      (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩)
        (fun _ _ _ => ⟨fun _ => ⟨trivial, by change 0 ≤ fsQ q - fsQ q; omega⟩, fun _ => ⟨trivial, by change 0 ≤ fsQ q - fsQ q; omega⟩⟩) (fun _ _ _ => le_refl 0))
  have hFinOK : SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n) (fun _ : Env [RL0.σ, .bool] => True) RL0.finish (fun _ _ => True) 0 :=
    sessOK_of_eq hw0 C encT (slotWire_hFinEq (Pt := Pt) (ℓ := ℓ) hw0 C idA idB encT q m) (SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) (qep + 1)).2.2.2.2.2.1 j hj; rw [hR0_eq idA idB] at hb
  have hDynPh := elimDynRed_liftPad_phases (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw0) R_ext
  refine dynSlot1Stage_simW hWin hPtL hPtF P idA idB qep q hℓ hW (fsWF_slot Pt ℓ w) I_src (fsSampFn ℓ Pt w hw0) hI (slotOtccaTargetIface_fwdU ℓ Pt) A hFin Q E0 EC0
    (fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide)) R_ext (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m) (hInst_eq idA idB)
    (tyDflt encT R_ext.σ rfl) (slotWireReach w (fsQ q)) (fun _ _ h => h.2.1)
    (Or.inr ⟨hGen0,
      ⟨_, CompXBSum.of_compXB (compXB_exactX A E0 EC0 hFin RL_dyn.init), by have hex := hTrI.2.2.2.2.2.2.1; rw [(hRL0_ph idA idB).1, hL0.1, Nat.mul_zero, Nat.add_zero] at hex; exact hex.trans ((exactX_le_dynX_slot (n := n) hw0 C encT RL0.init _).trans ((hInitOK.dyn _ rfl ⟨trivial, trivial⟩).trans (Nat.zero_le _)))⟩,
      ⟨_, hTrS.2.2.2.2.2.2.2 hNoNice.2.1 hNoNice.2.2.2.2.1 (fun iA iB => (hStepAll iA iB).xb.choose) (fun iA iB => (hRL0_ph iA iB).2.1.symm ▸ (hStepAll iA iB).xb.choose_spec.1),
       fun _ t s _ hQt hR => ((hStepAll idA idB).xb.choose_spec.2 (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ⟨fun i => saltSlotOK_mono (Nat.sub_le _ _) (hR.2.2.1 i), fun i => saltSlotOK_mono (Nat.sub_le _ _) (hR.2.2.2 i), t, hQt.1, rfl⟩ ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩).trans (Nat.sub_le _ _)⟩,
      ⟨_, CompXBSum.of_compXB (compXB_exactX A E0 EC0 hFin RL_dyn.finish), fun _ s b _ hR => by have hex := (hTrF s b).2.2.2.2.2.2.1; rw [(hRL0_ph idA idB).2.2, hL0.2.2, Nat.mul_zero, Nat.add_zero] at hex; exact hex.trans ((exactX_le_dynX_slot (n := n) hw0 C encT RL0.finish _).trans ((hFinOK.dyn (.cons s (.cons b .nil)) trivial ⟨hR.2.1, trivial, trivial⟩).trans (Nat.zero_le _)))⟩⟩)
    (by dsimp only [E0, slotE, EC0, slotEC]; exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.1 (hReqPh.1 R_ext.init hNoNice.1) (hRL0_ph idA idB).1 (by dsimp only [RL0_at, slotWireRL0]; exact slotWire_init_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m) (by decide))
    (layoutOK_of_compReq_le <| by rw [hDynPh.2.1]; dsimp only [E0, slotE, EC0, slotEC]; exact (((hRL0_ph idA idB).2.1 ▸ hReqPh.2.1 R_ext.handle hNoNice.2.1).trans (Nat.add_le_add_right (slot_handle_compReq_of_caseSum (n := n) hw64 hw0 C encT (slotWire_encArm_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) (m / 2)) (slotWire_decArm_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) (m / 2)) ((slotWire_hHandleEq hw0 C idA idB encT q m).trans (slotLiftC_caseSum_qFree (Pt := Pt) (ℓ := ℓ) hw0 C encT (.var (.succ .zero)) _ _ rfl)) (by decide)) 32)).trans (by decide))
    (by dsimp only [E0, slotE, EC0, slotEC]; exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.2.2 (hReqPh.2.2.1 R_ext.finish hNoNice.2.2.1) (hRL0_ph idA idB).2.2 (by dsimp only [RL0_at, slotWireRL0]; exact slotWire_finish_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m) (by decide))
    (by rw [(hRL0_ph idA idB).1, hL0.1]; dsimp only [RL0_at, slotWireRL0]; exact (Nat.add_le_add_right (Nat.add_le_add_right (slotWire_init_cost (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m) _) _).trans (by generalize fsQ q = a; omega))
    (by rw [(hRL0_ph idA idB).2.1, hL0.2.1]; dsimp only [RL0_at, slotWireRL0]; exact (Nat.add_le_add_right (Nat.add_le_add_right (slotWire_handle_cost hw0 hℓ C encT (idsOf idA idB) (fsQ q) m hm_le) _) _).trans (by generalize fsQ q = a; omega))
    (by rw [(hRL0_ph idA idB).2.2, hL0.2.2]; dsimp only [RL0_at, slotWireRL0]; exact (Nat.add_le_add_right (Nat.add_le_add_right (slotWire_finish_cost (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m) _) _).trans (by generalize fsQ q = a; omega))
    (by rw [(hRL0_ph idA idB).1]; exact hInitOK.fits _ rfl ⟨trivial, trivial⟩)
    (fun rem t s hrem hQt hR => by rw [(hRL0_ph idA idB).2.1]; exact (hStepAt rem hrem).fits _ ⟨hR.2.2.1, hR.2.2.2, t, hQt.1, rfl⟩ ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩)
    (fun _ s b _ hR => by rw [(hRL0_ph idA idB).2.2]; exact hFinOK.fits _ trivial ⟨hR.2.1, trivial, trivial⟩)
    (fun v hv => by rw [(hRL0_ph idA idB).1] at hv; exact ⟨le_rfl, (hInitOK.valFitsW rfl ⟨trivial, trivial⟩ hv).2, hInitOK.post _ rfl ⟨trivial, trivial⟩ v hv⟩)
    (fun rem s hrem hR t hQt v hv => by
      rw [(hRL0_ph idA idB).2.1] at hv
      have hEnv : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) := ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
      have hPre : slotWireHandlePre ℓ n (fsQ q - (rem + 1)) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) := ⟨hR.2.2.1, hR.2.2.2, t, hQt.1, rfl⟩
      have hPost := (hStepAt rem hrem).post _ hPre hEnv v hv; have hSubEq : fsQ q - (rem + 1) + 1 = fsQ q - rem := by omega
      exact ⟨Nat.le_of_succ_le hrem, ((hStepAt rem hrem).valFitsW hw0 C encT hPre hEnv hv).2, ⟨fun i => hSubEq ▸ hPost.1 i, fun i => hSubEq ▸ hPost.2.1 i⟩⟩)
    (Or.inl fun rem t s hrem hQt hR v hv => by
      rw [(hRL0_ph idA idB).2.1] at hv
      exact ((hStepAt rem hrem).post (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ⟨hR.2.2.1, hR.2.2.2, t, hQt.1, rfl⟩ ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩ v hv).2.2 t hQt.1 rfl)
    (Or.inl fun _ _ => Iff.rfl) (slotPadA_hdflt (ℓ := ℓ) (n := n) hw0 C encT) (fun _ _ _ h => h) (fun _ _ h => Bool.noConfusion h)
    (fun g₀ x' _ y hWF => slotPadA_hChal (ℓ := ℓ) (n := n) hw0 C encT g₀ x' trivial y hWF) hb.2.2.1 hb.1

/-- `#34`: Dynamic 1-stage simulation for `dynFsLWireRed`. -/
private theorem dynLWireRed_simW {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin; let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynFsAdv1SimW P (wireGameFit (lWire P.C protoSignalCodec ℓ)) (wireOtccaSurjR ℓ Pt w hw0) (gameOf (SlotG Pt ℓ))
      (sessionClassesAbs Pt ℓ w n q).slot idA idB w (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) cd.lWireRed
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ P.C P.encT (fsQ q))) (reSampR (fsSampFn ℓ Pt w hw0) R0.lWireRed) := by
  intro hw0 cd R0; let C := P.C; let encT := P.encT; let idOf := idsOf idA idB; have hw64 : 64 ≤ w := hWin.1
  let hI := wireOtccaSurjR ℓ Pt w hw0; let I_src := wireOtccaTargetIface ℓ Pt; let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
  let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI; let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
  let A := fsWirePadA ℓ Pt C encT w hw0 n; let Q := lWireQ (Pt := Pt) ℓ w n hw0 C encT
  let E0 := fsEMF0 ℓ Pt C encT w
  let EC0 : ExtCodeC (atomicFsOps ℓ Pt C encT) I_pad := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0) (wireOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
  let R_ext : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I_src (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool := fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q)
  let R_stat := fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q)
  let RL_dyn := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
  let RL0 := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) R_stat)
  have hRExt_eq : dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q) = R_ext := by unfold dynFsLWireRedExt; simp only [hℓ, ↓reduceIte]; rfl
  have hRD_eq : dynFsLWireRed (Pt := Pt) ℓ P.C P.encT (fsQ q) = elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext := by dsimp only [dynFsLWireRed, C, encT]; rw [hRExt_eq]
  have hR0_eq : R0.lWireRed = R_stat := by simp only [R0, R_stat, C, encT, fsCostedRedsInst, hℓ, ↓reduceIte]; rfl
  have hInst_eq : instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB R_ext = R_stat := (congrArg _ hRExt_eq.symm).trans ((dynFsLWireRedExt_inst_fs ℓ C encT idA idB (fsQ q)).trans hR0_eq)
  have hcd_eq : cd.lWireRed = { B := 35, E := E0, EC := EC0, rc := nativeRC E0 EC0 RL_dyn (dynFsSlotCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) } := by
    dsimp only [cd, dynFsCompileCodeInst, E0, EC0, RL_dyn, I_R, C, encT]; rw [hRD_eq]
  have hGen0 := dynLWireRed_gen_session (qep := qep) hWin hPtL hPtF C encT hℓ hW; rw [hRD_eq] at hGen0; rw [hcd_eq, hRD_eq, hR0_eq]
  have hFin : GsuppFiniteAll I_pad A := gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h) (fun g₀ => ⟨wireOtccaCod_adm g₀, fsWireAnsCap ℓ n g₀, fun _ _ h => h⟩) (fun _ _ _ h => h)
  let emb := pureOpEmbFs ℓ Pt C encT; let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (WireG ℓ); let Rt := padRestL ℓ Pt (WireG ℓ) fsCov
  have hTrI := elimDynInit_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (WireG ℓ)) Rt A Q hFin E0 EC0 idA idB R_ext.init ()
  have hTrS := fun s qv => elimDynHandle_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (WireG ℓ)) Rt A Q hFin E0 EC0 idA idB R_ext.handle s qv
  have hTrF := fun s b => elimDynFinish1_transfer emb hWin I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (WireG ℓ)) Rt A Q hFin E0 EC0 idA idB R_ext.finish s b
  have hRL0_ph := liftPadC_instDynRed_heq (WireG ℓ) (fsSampFn ℓ Pt w hw0) idA idB R_ext hInst_eq
  have hRL0_eq : liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.init) = RL0.init ∧
      liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.handle) = RL0.handle ∧
      liftPadC I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.finish) = RL0.finish :=
    ⟨eq_of_heq hRL0_ph.1, eq_of_heq hRL0_ph.2.1, eq_of_heq hRL0_ph.2.2⟩
  have hMaxLIds_H := maxLIdsC_fsLWire_handle_le ℓ C encT (fsQ q)
  have hExtR0 : ExtR 7 E0 := fsEMF0_extR ℓ Pt C encT w hw64
  have hExtRC0 : ExtRC 7 EC0 := asmExtRC _ _ _ (by decide) (fsAdvSampCode_R ℓ Pt C encT (WireG ℓ) hw0 (by decide))
    ⟨by rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | exact (by decide : 1 + 2 ≤ 7)⟩ (concreteCompMapCfmCode_R le_rfl)
  have hExtraLe := lIdsRhsExtra_fsEMF0_le (ℓ := ℓ) (Pt := Pt) hw64 C encT idA idB
  have hInit := lWire_init_ok (Pt := Pt) (ℓ := ℓ) (n := n) (q := q) hWin C encT idOf
  have hStep := fun rem t st hQt hReach => lWire_step_ok hWin hPtF hℓ hq32 hW C idA idB encT rem t st hQt hReach
  have hFinOK := fun s b => lWire_finish_ok (ℓ := ℓ) (n := n) (q := q) hWin C encT idOf s b
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT idOf (fsQ q) (qep + 1)).2.2.2.2.2.2.1; rw [hR0_eq] at hb
  refine dynSlot1Stage_simW hWin hPtL hPtF P idA idB qep q hℓ hW (wireGameFit (lWire P.C protoSignalCodec ℓ)) I_src (fsSampFn ℓ Pt w hw0) hI
    (wireOtccaTargetIface_fwdU ℓ Pt) A hFin Q E0 EC0 (fsEMF0_extOKOn_false ℓ Pt C encT (by decide)) R_ext R_stat hInst_eq (tyDflt encT R_ext.σ rfl)
    (fun k s => lWireReach q k s ∧ ValFitsW w (aEnc ℓ Pt) R_ext.σ s) (fun _ _ h => h.2)
    (Or.inl ⟨hGen0,
      ⟨_, compXB_exactX A E0 EC0 hFin RL_dyn.init, by have hex := hTrI.2.2.2.2.2.2.1; rw [hRL0_eq.1, show maxLIdsC R_ext.init = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hex; exact hex.trans (hInit.1.trans (Nat.sub_le _ _))⟩,
      ⟨_, compXB_exactX A E0 EC0 hFin RL_dyn.handle, fun rem t s _ hQt hR => by
        have hex := (hTrS s ((slotOtccaCodec ℓ Pt).qenc t)).2.2.2.2.2.2.1; rw [hRL0_eq.2.1] at hex
        have hpos : 2 ^ 24 ≤ fsOtherXMax ℓ n q := by unfold fsOtherXMax; omega
        exact hex.trans ((Nat.add_le_add (hStep rem t s hQt hR.1).1 ((Nat.mul_le_mul hExtraLe hMaxLIds_H).trans (by decide))).trans (Nat.sub_add_cancel hpos).le)⟩,
      ⟨_, compXB_exactX A E0 EC0 hFin RL_dyn.finish, fun _ s b _ _ => by have hex := (hTrF s b).2.2.2.2.2.2.1; rw [hRL0_eq.2.2, show maxLIdsC R_ext.finish = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hex; exact hex.trans ((hFinOK s b).1.trans (Nat.sub_le _ _))⟩⟩)
    (layoutOK_of_compReq_le <| by
      have hnd := hTrI.2.2.2.2.2.1; rw [hRL0_eq.1, show countLIdsC R_ext.init = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hnd
      exact ((compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR0 hExtRC0 RL_dyn.init).trans (Nat.mul_le_mul_left 7 (hnd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (lWire_init_nodes (ℓ := ℓ) hw0 C encT idOf (fsQ q))) 28)))).trans (by decide))
    (layoutOK_of_compReq_le <| by
      have hreq := compReq_asm_le_cDepth E0 hExtR0 (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0) (wireOtccaQC ℓ Pt C encT w hw0 n)
        (fun s => Nat.le_of_add_le_add_right ((fsAdvSampCode_R ℓ Pt C encT (WireG ℓ) (J := I_R) hw0 (by decide : 3 ≤ 7)).req_le s))
        (by rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | exact (by decide : 1 ≤ 5)) RL_dyn.handle
      have hcd1 := cDepth_liftPadC_elimDynHandle_le emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (WireG ℓ)) Rt idA idB R_ext.handle
      rw [hRL0_eq.2.1] at hcd1
      exact (hreq.trans (Nat.mul_le_mul_left 7 (hcd1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (lWire_handle_cDepth (ℓ := ℓ) hw0 C encT idOf (fsQ q))) 16)))).trans (by decide))
    (layoutOK_of_compReq_le <| by
      have hnd := (hTrF (tyDflt encT R_ext.σ rfl) false).2.2.2.2.2.1; rw [hRL0_eq.2.2, show countLIdsC R_ext.finish = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hnd
      exact ((compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR0 hExtRC0 RL_dyn.finish).trans (Nat.mul_le_mul_left 7 (hnd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (lWire_finish_nodes (ℓ := ℓ) hw0 C encT idOf (fsQ q))) 28)))).trans (by decide))
    (by rw [hRL0_eq.1, show maxLIdsC R_ext.init = 0 from rfl]; exact (Nat.add_le_add_right (Nat.add_le_add_right (lWire_init_cost (ℓ := ℓ) hw0 C encT idOf (fsQ q)) _) _).trans (by generalize fsQ q = a; omega))
    (by rw [hRL0_eq.2.1]; exact (Nat.add_le_add_right (Nat.add_le_add (lWire_handle_cost (ℓ := ℓ) hw0 hℓ C encT idOf (fsQ q)) (Nat.mul_le_mul_left 12 hMaxLIds_H)) _).trans (by generalize fsQ q = a; omega))
    (by rw [hRL0_eq.2.2, show maxLIdsC R_ext.finish = 0 from rfl]; exact (Nat.add_le_add_right (Nat.add_le_add_right (lWire_finish_cost (ℓ := ℓ) hw0 C encT idOf (fsQ q)) _) _).trans (by generalize fsQ q = a; omega))
    (by rw [hRL0_eq.1]; exact hInit.2.1)
    (fun rem t s _ hQt hR => by rw [hRL0_eq.2.1]; exact (hStep rem t s hQt hR.1).2.1)
    (fun _ s b _ _ => by rw [hRL0_eq.2.2]; exact (hFinOK s b).2.1)
    (fun v hv => by rw [hRL0_eq.1] at hv; exact ⟨hInit.2.2.2 v hv, (compFitsW_val w (aEnc ℓ Pt) A RL0.init (.cons () .nil) ⟨trivial, trivial⟩ hInit.2.1 v hv).2⟩)
    (fun rem s _ hR t hQt v hv => by
      rw [hRL0_eq.2.1] at hv
      exact ⟨((hStep rem t s hQt hR.1).2.2.2 v hv).2, (compFitsW_val w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ⟨hR.2, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩ (hStep rem t s hQt hR.1).2.1 v hv).2⟩)
    (Or.inr fun rem t s _ hQt hR v hv => by
      rw [hRL0_eq.2.1] at hv; rcases v with ⟨r0, s0⟩; have hp := ((hStep rem t s hQt hR.1).2.2.2 (r0, s0) hv).1
      rcases t with _ | _ <;> rcases r0 with o | o <;> [exact fun ct hct => (hp ct hct).trans (by omega); exact hp; exact hp; exact hp])
    (Or.inr ⟨by rw [hRL0_eq.1]; exact hInit.2.2.1, fun rem t s _ hQt hR => by rw [hRL0_eq.2.1]; exact (hStep rem t s hQt hR.1).2.2.1, fun _ s b _ _ => by rw [hRL0_eq.2.2]; exact (hFinOK s b).2.2⟩)
    (lWire_hdflt hw0 C encT) (fun _ _ _ h => h) (fun _ _ h => h.elim)
    (fun (g₀ : OTCCATag) x' hQ' y hWF => by
      have hlay := wireOtcca_ans_layEnc g₀ x' ((wireOtccaSurj ℓ Pt).ansBack g₀ x' y); rw [(wireOtccaSurj ℓ Pt).fwd_back g₀ x' y] at hlay
      dsimp only [A, fsWirePadA] at hlay ⊢; erw [hlay]
      cases g₀ with
      | enc =>
        rcases x' with ⟨ids, hdr, m⟩
        have hfit := wireGameFit_enc_len C (ReductionDsl.fitBytesN 66 ids) (wireSignalHdrOfV hdr) m y hWF
        have hids_len := encode_ids_len (ReductionDsl.fitBytesN 66 ids)
        change (BitCodec.encode (wireSignalHdrOfV hdr)).length + (BitCodec.encode m).length ≤ sessSendMaxSlot ℓ + 328 at hQ'
        simp only [encode_prod_len] at hfit; change (BitCodec.encode (α := Option (List (BitVec 8) × BitVec 64)) y).length ≤ fsWireAnsCap ℓ n .enc
        dsimp only [sessSendMaxSlot, fsWireAnsCap] at hQ' ⊢; omega
      | dec =>
        rcases x' with ⟨ids, ser, tag⟩
        have hfit := wireGameFit_dec_len C (ReductionDsl.fitBytesN 66 ids) ser tag y hWF
        have hids_len := encode_ids_len (ReductionDsl.fitBytesN 66 ids); have htag_len : (BitCodec.encode tag).length = 64 := encode_bitVec_length tag
        change (BitCodec.encode ser).length ≤ sessQueryMaxSlot ℓ n at hQ'
        simp only [encode_prod_len] at hfit; change (BitCodec.encode (α := Option (CryptoGames.LibsignalSession.SignalHeader × List (BitVec 8))) y).length ≤ fsWireAnsCap ℓ n .dec
        dsimp only [fsWireAnsCap]; omega)
    hb.2.2.1 hb.1

private theorem elimDyn_ramAdv1CongrAt {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w qF qOut cc : ℕ} (hw64 : 64 ≤ w) {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hI : WireSurj W (reSampI I f)) (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W) {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {g : GameWireCodec G}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_dsl : G.Domain → Prop}
    {K_in : OracleComp (unifSpec + G) Bool → Prop} {idA idB : IdentityKey} {cd : FsAdv1Code ℓ Pt P.C P.encT W (reSampI I f)}
    (R_ext : CostedReduction (dynExtOps (atomicFsOps ℓ Pt P.C P.encT)) I G Cd .unit .unit .bool .bool)
    {R_stat : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool}
    (hInst : instDynRed (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext = R_stat)
    (hSim : DynFsAdv1SimW P WFit hI g K_in idA idB w qF qOut cc cd (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt P.C P.encT) R_ext)) (reSampR f R_stat))
    (hQIn : ∀ X, K_in X → AllGameQueries Q_dsl X) (hFit : OuterDFCongrW.DslRedWFit WFit WF_in Q_dsl qF R_stat)
    (hqOut : R_stat.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut) (hcc : R_stat.totalCost qF ≤ cc) :
    RamAdv1CongrAt P W WFit WF_in K_in g w qF qOut cc
      (PrependConstIds.prependConstIds w (BitCodec.encode (idA, idB)) (cd.compile ℓ Pt P.C P.encT w (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt P.C P.encT) R_ext)))) := by
  subst hInst
  obtain ⟨Q_ram, hQRam, hDyn⟩ := dynRamAdv1CongrOK_of_sim (P := P) (WFit := WFit) (WF_in := WF_in)
    (RD := elimDynRed (pureOpLiftFs ℓ Pt P.C P.encT) R_ext) (RS := instDynRed (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_ext)
    hf hI hIU hCoin (fun s : R_ext.σ.denote => (s, (idA, idB)))
    (liftPadC_elimDynInit_eval (pureOpEmbFs ℓ Pt P.C P.encT) I f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (fsTblAdv_pure_false W) (padRestL ℓ Pt W fsCov) idA idB R_ext.init ())
    (fun s qv => liftPadC_elimDynHandle_eval (pureOpEmbFs ℓ Pt P.C P.encT) I f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (fsTblAdv_pure_false W) (padRestL ℓ Pt W fsCov) idA idB R_ext.handle s qv)
    hSim hQIn hFit hqOut hcc
  exact ⟨Q_ram, hQRam, ramAdv1CongrOK_of_dyn hw64 (by change 6 ≤ numRegs; decide) hDyn⟩

/-- **Dynamic 1-stage FS congruence & agreement (`#30–#34`: `pubRed`, `slotSaltRed`, `lSaltRed`,
`slotWireRed`, `lWireRed`)** on `(wrapFsRAMReds … (dynFsCompiledReds …)).toMaps` (`0` residual). -/
theorem wrapDynFs_oneStage_congr_and_agree {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let Kc := sessionClassesAbs Pt ℓ w n q
    let qR := min (2 * q) (q + 2)
    let wf_fs := sharedWF_fs Pt ℓ w n q
    let wf_pub := fsWF_pub Pt ℓ w q
    let wf_slot := fsWF_slot Pt ℓ w
    let wf_wire := wireGameFit (lWire C protoSignalCodec ℓ)
    let M_fs := (wrapFsRAMReds w idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)).toMaps
      P w (fsQ q) (qep + 1)
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)
    (∀ {X X'}, Kc.fs X' → AdvEqW wf_fs X X' → AdvEqW wf_pub (M_fs.pubRed X) (M_fs.pubRed X')) ∧
    (∀ j < fsSlotCount qR, ∀ {X X'}, Kc.slot X' → AdvEqW wf_slot X X' →
      AdvEqW wf_slot (M_fs.slotSaltRed (slotToHybridHopIndex qR j) X)
        (M_fs.slotSaltRed (slotToHybridHopIndex qR j) X')) ∧
    (∀ {X X'}, Kc.slot X' → AdvEqW wf_slot X X' → AdvEq (M_fs.lSaltRed X) (M_fs.lSaltRed X')) ∧
    (∀ j < fsSlotCount qR, ∀ {X X'}, Kc.slot X' → AdvEqW wf_slot X X' →
      AdvEqW wf_slot (M_fs.slotWireRed (slotToHybridHopIndex qR j) X)
        (M_fs.slotWireRed (slotToHybridHopIndex qR j) X')) ∧
    (∀ {X X'}, Kc.slot X' → AdvEqW wf_slot X X' →
      AdvEqW wf_wire (M_fs.lWireRed X) (M_fs.lWireRed X')) ∧
    (∀ X, Kc.fs X → AdvEqW wf_pub (M_fs.pubRed X) (M_cl.fs.pubRed X)) ∧
    (∀ j < fsSlotCount qR, ∀ X, Kc.slot X →
      AdvEqW wf_slot (M_fs.slotSaltRed (slotToHybridHopIndex qR j) X)
        (M_cl.fs.slotSaltRed (slotToHybridHopIndex qR j) X)) ∧
    (∀ X, Kc.slot X → AdvEq (M_fs.lSaltRed X) (M_cl.fs.lSaltRed X)) ∧
    (∀ j < fsSlotCount qR, ∀ X, Kc.slot X →
      AdvEqW wf_slot (M_fs.slotWireRed (slotToHybridHopIndex qR j) X)
        (M_cl.fs.slotWireRed (slotToHybridHopIndex qR j) X)) ∧
    (∀ X, Kc.slot X → AdvEqW wf_wire (M_fs.lWireRed X) (M_cl.fs.lWireRed X)) := by
  intro hw0 P Kc qR wf_fs wf_pub wf_slot wf_wire M_fs M_cl
  have hw64 : 64 ≤ w := hWin.1
  let R0 := fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)
  have hb := fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) (qep + 1)
  have hMcl_eq : M_cl.fs = fsDslMaps qR R0 := by
    change fsDslMaps qR (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fs = _; rw [v1SessionRedsHaltedClamped_fs]; rfl
  have hToMaps := wrap_dynFsCompiledReds_toMaps_eq (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hw64 n q (fsQ q) (qep + 1) idA idB
  have hPubSim := dynPubRed_simW hWin hPtL hPtF P idA idB qep q hℓ hq32 hW
  have hSSSim := fun j hj => dynSlotSaltRed_simW hWin hPtL hPtF P idA idB qep q hℓ hq32 hW j hj
  have hLSSim := dynLSaltRed_simW hWin hPtL hPtF P idA idB qep q hℓ hW
  have hSWSim := fun j hj => dynSlotWireRed_simW hWin hPtL hPtF P idA idB qep q hℓ hq32 hW j hj
  have hLWSim := dynLWireRed_simW hWin hPtL hPtF P idA idB qep q hℓ hq32 hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hRD_eq : dynFsPubRed (Pt := Pt) ℓ C encT = prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) := by simp only [dynFsPubRed, hℓ, ↓reduceIte]
    have hR0_eq : R0.pubRed = fsPubRedAtomic (Pt := Pt) C ℓ encT := by simp only [R0, fsCostedRedsInst, hℓ, ↓reduceIte]
    have hPubSim' := hPubSim; dsimp only [P] at hPubSim'; rw [hRD_eq, hR0_eq] at hPubSim'
    have hFitPub := pubRed_dslRedWFit hWin hℓ hq32 hW C idA idB encT (fsQ q); rw [hR0_eq] at hFitPub
    have hb1 := hb.1; rw [hR0_eq] at hb1
    obtain ⟨_, hQRam, hDyn⟩ := dynRamAdv1CongrOK_of_sim (P := P) (WFit := wf_pub) (WF_in := wf_fs)
      (RD := prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT)) (RS := fsPubRedAtomic (Pt := Pt) C ℓ encT)
      (atomicSampR_deq w hw0) (fsaeadPubWireSurjR ℓ Pt w hw0) (fsaeadPubTargetIface_fwdU ℓ Pt) rfl id
      ((fsLiftRest1_prependIdsRed_init_eval (FsPubG Pt ℓ) (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT) idA idB).trans (id_map _).symm)
      (fun _ _ => (id_map _).symm) hPubSim' (fun _ hX => hX.2.1) hFitPub hb1.2.2.1 hb1.1
    have hCompEq : (wrapFsRAMReds w idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)).pubRed =
        PrependConstIds.prependConstIds w (BitCodec.encode (idA, idB))
          ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw0) (prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT)))) := by
      change PrependConstIds.prependConstIds w (BitCodec.encode (idA, idB)) ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))) = _
      rw [hRD_eq]
    have hPubCongr : RamAdv1CongrAt P (FsPubG Pt ℓ) wf_pub wf_fs Kc.fs (gameOf (FsG Pt ℓ)) w (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) (wrapFsRAMReds w idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)).pubRed := by
      rw [hCompEq]; exact ⟨_, hQRam, ramAdv1CongrOK_of_dyn hw64 (by change 6 ≤ numRegs; decide) hDyn⟩
    exact fun {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := hPubCongr; ramAdv1CongrOK_advEqW hOK (sharedWF_fs_default ℓ w n q) (hQ _ hX') hXX'
  · intro j hj; rw [show qR = fsQ q from rfl]; let m := slotToHybridHopIndex (fsQ q) j
    have h := elimDyn_ramAdv1CongrAt hw64 (P := P) (fsSampFn ℓ Pt w hw0) (atomicSampR_deq w hw0) (slotOtccaWireSurjR ℓ Pt w hw0) (slotOtccaTargetIface_fwdU ℓ Pt) rfl
      (cd := (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m) (dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m) (dynFsSlotSaltRedExt_inst_fs ℓ C encT idA idB (fsQ q) m)
      (hSSSim j hj) (fun _ _ => allGameQueries_true _) (slotSaltRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q) m) (hb.2.2.2.1 j hj).2.2.1 (hb.2.2.2.1 j hj).1
    exact fun {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := h; ramAdv1CongrOK_advEqW hOK (fsWF_slot_default ℓ w) (hQ _ hX') hXX'
  · have h := elimDyn_ramAdv1CongrAt hw64 (P := P) (fsSampFn ℓ Pt w hw0) (atomicSampR_deq w hw0) (saltPrfWireSurjR ℓ Pt w hw0) (saltPrfTargetIface_fwdU ℓ Pt) rfl
      (cd := (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lSaltRed) (dynFsLSaltRedExt (Pt := Pt) ℓ C encT) (dynFsLSaltRedExt_inst_fs ℓ C encT idA idB (fsQ q))
      hLSSim (fun _ _ => allGameQueries_true _) (lSaltRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q)) hb.2.2.2.2.1.2.2.1 hb.2.2.2.2.1.1
    exact fun {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := h; advEqW_true_iff.mp (ramAdv1CongrOK_advEqW hOK (fsWF_slot_default ℓ w) (hQ _ hX') hXX')
  · intro j hj; rw [show qR = fsQ q from rfl]; let m := slotToHybridHopIndex (fsQ q) j
    have h := elimDyn_ramAdv1CongrAt hw64 (P := P) (fsSampFn ℓ Pt w hw0) (atomicSampR_deq w hw0) (slotOtccaWireSurjR ℓ Pt w hw0) (slotOtccaTargetIface_fwdU ℓ Pt) rfl
      (cd := (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotWireRed m) (dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m) (dynFsSlotWireRedExt_inst_fs ℓ C encT idA idB (fsQ q) m)
      (hSWSim j hj) (fun _ _ => allGameQueries_true _) (slotWireRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q) m) (hb.2.2.2.2.2.1 j hj).2.2.1 (hb.2.2.2.2.2.1 j hj).1
    exact fun {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := h; ramAdv1CongrOK_advEqW hOK (fsWF_slot_default ℓ w) (hQ _ hX') hXX'
  · have h := elimDyn_ramAdv1CongrAt hw64 (P := P) (fsSampFn ℓ Pt w hw0) (atomicSampR_deq w hw0) (wireOtccaSurjR ℓ Pt w hw0) (wireOtccaTargetIface_fwdU ℓ Pt) rfl
      (cd := (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lWireRed) (dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q)) (dynFsLWireRedExt_inst_fs ℓ C encT idA idB (fsQ q))
      hLWSim (fun _ hX => hX.2.1) (lWireRed_dslRedWFit (n := n) hw64 hℓ C idA idB encT (fsQ q)) hb.2.2.2.2.2.2.1.2.2.1 hb.2.2.2.2.2.2.1.1
    exact fun {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := h; ramAdv1CongrOK_advEqW hOK (fsWF_slot_default ℓ w) (hQ _ hX') hXX'
  · intro X hX; rw [hMcl_eq, hToMaps.1 X]; exact hPubSim.advEqW (atomicSampR_deq w hw0) _ (fsaeadPubTargetIface_fwdU ℓ Pt) rfl hX
  · intro j hj X hX; rw [hMcl_eq, hToMaps.2.2.2.1 _ X]; exact (hSSSim j hj).advEqW (atomicSampR_deq w hw0) _ (slotOtccaTargetIface_fwdU ℓ Pt) rfl hX
  · intro X hX; rw [hMcl_eq, hToMaps.2.2.2.2.1 X]; exact advEqW_true_iff.mp (hLSSim.advEqW (atomicSampR_deq w hw0) _ (saltPrfTargetIface_fwdU ℓ Pt) rfl hX)
  · intro j hj X hX; rw [hMcl_eq, hToMaps.2.2.2.2.2.1 _ X]; exact (hSWSim j hj).advEqW (atomicSampR_deq w hw0) _ (slotOtccaTargetIface_fwdU ℓ Pt) rfl hX
  · intro X hX; rw [hMcl_eq, hToMaps.2.2.2.2.2.2.1 X]; exact hLWSim.advEqW (atomicSampR_deq w hw0) _ (wireOtccaTargetIface_fwdU ℓ Pt) rfl hX

end ConcreteDynFsSimulations

end Computational.Proofs.WordRAM.Session.DynFsCongr1Stage
