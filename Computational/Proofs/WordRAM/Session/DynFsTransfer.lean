/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted  -- proof-setup: allow-public-import used in public slotSalt_encDecArm_nodes signature
public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.ReductionDsl.FsAtomicMacros  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.Spec
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Native.Layout  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Native.SessAnsBridge  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Native.SessLay  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Native.SessQuerySer  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.ElimDynTransfer  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsCodeDefs
public import Computational.Proofs.WordRAM.Session.FsCongrClose  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsIterSum  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsPhaseCodec  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsReSamp  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsSim1Inst  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsSim2Base
public import Computational.Proofs.WordRAM.Session.FsSimBase
public import Computational.Proofs.WordRAM.Session.FsSimSlotBase
public import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsSimSlotStep  -- proof-setup: allow-public-import slotLiftCOpq and slotCompileC appear in public slotSalt_encDecArm_nodes signature
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.WireSurjIso  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight
import Computational.Proofs.WordRAM.Session.FsQueryCaps
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimLSaltInst
import Computational.Proofs.WordRAM.Session.FsSimLWireInst
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.FsSimSlotWireInst
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs

/-!
# Dynamic FS Phase Transfer, `RedGenOK*Sum`, & `1`-Lipschitz `compReq` (`Session/DynFsTransfer`)

**Not trusted.** Provides the generic and FS-instantiated dynamic-ID phase-transfer machinery
(`§2B.1–§2B.5a`) consumed by `Session/DynFsCongrClose`:
- `noLIds` depth & `2× + 16 * countLIds` node bounds,
- `CompXBSum` transfer through `elimDynComp` (`niceIterC`),
- 1-stage & 2-stage phase transfer (`elimDyn{Init,Handle,Finish1,HandlePre,Resume,Finish2}_transfer`),
- dynamic 1-stage/2-stage codec helpers (`desInit_dynOneStage`, `serInit_dynOneStage`,
  `redHoles2NYBT_fsRatchet_dyn`) and `RedGenOK*Sum` certificates (`#31–#38`),
- `1`-Lipschitz `compReq` transfer (`compReq_elimDynPhases_fs_le`), source `noLIdsC`/`niceIterC`
  certificates, and sharp `cDepth` for `lWireRed.handle`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (idsOf)
open CryptoVerification.E2E.RAM (WireG SaltPrfG SlotG advWire fsQ sessionRAMTimeMax)
open MainSecurity (BitCodec GameWireCodec LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicPureOp B UniformSamplerTag coinOnlyBaseIface handlerImpl iterM saltPrfTargetIface slotOtccaTargetIface Comp CostedReduction Env Expr GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty Var atomicFsOps atomicSig fsaeadPubCodec liftRen runFuel slotOtccaCodec)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsLWireRedAtomic lWireMacroBundle slotSwMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureExpr compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec eqSaltExpr eqWireSignalHdrExpr fitPlainExpr lHeaderExpr lIdsExpr opPtEncPk opPure optBytesEqExpr pkLitExpr saltOfSlotAdExpr)
open Computational.Proofs.ReductionDsl.OpQuery (inlRed Comp.inlR Comp.inlR_eval Iface.addRest OpQTbl RestQ SampQTbl TEmbed guardQ liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_time_le flatTimeConst regQ_ge13 sEnc_eq_aEnc tyFlat)
open Computational.Proofs.WordRAM.Session.DynIdBase (botVar IdsT PureOpLift appendEnv defaultIdKey defaultIdOf dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed elimDynRed2 instDynComp instDynExpr liftStaticC noLIdsC noLIdsE pureOpLiftFs qFree_elimDynExpr_eq ren2 ren3 ren4)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedR_ops dynFsMultiRed dynFsMultiRedAuth dynFsMultiRedAuthR_ops dynFsMultiRedR_ops dynFsPrgRedAuth dynFsPrgRedAuthR_ops dynFsPrgRedZero dynFsPrgRedZeroR_ops dynFsSlotWireRed dynFsSlotWireRedR_ops lSaltMacroBundleExt multiMacroBundleExt prgZeroMacroBundleExt slotSwMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsLiftRest2 fsPadIface fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsDst fsFB fsHB serNatOKP_of_nwTSerCode)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode_ok35 fsCoinSampCode_ok35 fsEMF)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum RedGenOK1Sum RedGenOKSum envRen iterSum sumInl_gen2_of_asmOn_ops_sum sumInl_gen_of_asmOn_ops_sum)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI flatNSer ofNSerI oneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.FsReSamp (wireOtccaTargetIfaceR fsLiftCoin2R fsSampFn saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (fsDelta inOK_of_len_le_slot)
open Computational.Proofs.WordRAM.Session.FsSimBase (coinDomCodecR coinPairCodecR flatDesConst fsCoinPadA fsCoinQC_ok fsPure_extOK35 fsSaltPadA fsSlotPadA padDomCodec padPairCodec phaseDesCode_desOK_flat redQueriesIn2_liftRestRed2_isLeft redQueriesIn_liftRestRed_isLeft saltPrfQC_ok slotOtccaQC_ok)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (exprNoOp)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKeyPair_length)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_initN_des blockAt_initN_ser nativeRC)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth cDepth_inlR cDepth_renameM compFitsW_inlR_iff compFitsW_renameM_iff compNodes_inlR compNodes_renameM compQFit_inlR_iff compQFit_renameM_iff cost_inlR eDepth eDepth_renameM exactX_inlR_eq exactX_le_of_compXB exactX_renameM_eq exprExtra_renameM_eq exprNodes_renameM gsupp_inlR_eq reSampC_elimDynComp reSampC_instDynComp reSampC_renameM unpadEC wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb compQFit_liftC_elimDynComp_iff cost_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds maxLIdsE_eq_zero_of_noLIds pureOpEmbFs wireEval_liftC_elimDynComp_eq wireEval_liftE_elimDynExpr_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp exactX_liftC_elimDynComp_le exactX_liftE_elimDynExpr_le exprExtra_elimDynExpr_le lIdsRhsExtra)

namespace Computational.Proofs.WordRAM.Session.DynFsTransfer

open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compWkTop1)
open Computational.Proofs.ReductionDsl.FsAtomicOps (sampleIdealComp sampleU64Comp)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (swOpMacro)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynIdKeyE dynPartyIdKeyE instDynExpr_renameM liftStaticE)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt aeadRDecExprExt aeadREncExprExt hybOpMacroExt hybOpsOf swOpMacroExt)


section LocalDynCongrHelpers

@[simp] private theorem env_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

private theorem expr_renameM_cost {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) : (e.renameM ξ).cost = e.cost := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]

private theorem comp_renameM_cost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    (c.renameM ξ).cost = c.cost := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.cost, expr_renameM_cost, *]

private theorem nat_sSup_le {S : Set ℕ} {M : ℕ} (h : ∀ v ∈ S, v ≤ M) : sSup S ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact csSup_le hne h

private theorem cons_appendEnv {S : Sig} {u : Ty S} {Γ Δ : List (Ty S)}
    (x : u.denote) (ρ : Env Γ) (δ : Env Δ) :
    Env.cons x (appendEnv ρ δ) = appendEnv (.cons x ρ) δ := rfl

private theorem postE_eDepth {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {o : O.Op}
    (io : Computational.Proofs.ReductionDsl.OpQuery.OpQ O T' o) (Γ : List (Ty S)) :
    eDepth (io.postE Γ) = eDepth io.post := eDepth_renameM _ _

private theorem postE_exprNodes {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {o : O.Op}
    (io : Computational.Proofs.ReductionDsl.OpQuery.OpQ O T' o) (Γ : List (Ty S)) :
    exprNodes (io.postE Γ) = exprNodes io.post := exprNodes_renameM _ _

private theorem mem_gsupp_bind_local {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (k : α → OracleComp (unifSpec + wireSpec I) β) (b : β) :
    b ∈ gsupp I A (oa >>= k) ↔ ∃ a ∈ gsupp I A oa, b ∈ gsupp I A (k a) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM, mem_support_bind_iff]
  refine ⟨fun ⟨o, ho, hb⟩ => ?_, fun ⟨a, ha, hb⟩ => ⟨some a, ha, hb⟩⟩
  rcases o with _ | a
  · simp at hb
  · exact ⟨a, ho, hb⟩

private theorem liftE_of_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (hq : qFree tbl e = true) :
    liftE I Emb tbl stbl e = .ret e := by
  cases e with
  | op o a =>
    have hq' := hq; simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq
    simp only [liftE, hq.1, Bool.false_eq_true, ↓reduceDIte, guardQ, hq', ↓reduceIte]
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte]

private theorem cast_op_qFree {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} (o : O.Op) {d c : Ty S} (hd : O.dom o = d) (hc : O.cod o = c)
    (a : Expr O Γ d) (ho : (tbl o).isSome = false) :
    qFree tbl (hc ▸ Expr.op o (hd ▸ a)) = qFree tbl a := by subst hd; subst hc; simp [qFree, ho]

private theorem cast_op_liftE_not_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ Γ' : List (Ty S)} (o : O.Op) {d c : Ty S} (hd : O.dom o = d) (hc : O.cod o = c) (hΓ : d :: Γ = Γ')
    (a : Expr O Γ d) (z : Expr O Γ' d) (hz : z = hΓ ▸ .var .zero)
    (ho : (tbl o).isSome = false) (ha : qFree tbl a = false) :
    liftE I Emb tbl stbl (hc ▸ Expr.op o (hd ▸ a)) =
      .bind (liftE I Emb tbl stbl a) (.ret (hΓ ▸ (hc ▸ Expr.op o (hd ▸ z)))) := by
  subst hd; subst hc; subst hΓ; subst hz; simp [liftE, guardQ, qFree, ho, ha]

private theorem eDepth_mkPure {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O}
    (emb : PureOpEmb ℓ Pt O L) (p : AtomicPureOp) {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr O Γ (p.dom ℓ Pt)) :
    eDepth (L.mkPure p a) = eDepth a + 1 := by
  have aux : ∀ {d c} (hd : O.dom (emb.toOp p) = d) (hc : O.cod (emb.toOp p) = c) (a' : Expr O Γ d), eDepth (hc ▸ Expr.op (emb.toOp p) (hd ▸ a')) = eDepth a' + 1 := by rintro _ _ rfl rfl _; rfl
  rw [emb.mkPure_eq]; exact aux (emb.hdom p) (emb.hcod p) a

private theorem exprNodes_mkPure {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O}
    (emb : PureOpEmb ℓ Pt O L) (p : AtomicPureOp) {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr O Γ (p.dom ℓ Pt)) :
    exprNodes (L.mkPure p a) = 1 + exprNodes a := by
  have aux : ∀ {d c} (hd : O.dom (emb.toOp p) = d) (hc : O.cod (emb.toOp p) = c) (a' : Expr O Γ d), exprNodes (hc ▸ Expr.op (emb.toOp p) (hd ▸ a')) = 1 + exprNodes a' := by rintro _ _ rfl rfl _; rfl
  rw [emb.mkPure_eq]; exact aux (emb.hdom p) (emb.hcod p) a

private theorem exprReq_mkPure {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O}
    (emb : PureOpEmb ℓ Pt O L) (E : ExtCode O) (p : AtomicPureOp) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr O Γ (p.dom ℓ Pt)) :
    exprReq E (L.mkPure p a) = E.opReq (emb.toOp p) (exprReq E a) := by
  have aux : ∀ {d c} (hd : O.dom (emb.toOp p) = d) (hc : O.cod (emb.toOp p) = c) (a' : Expr O Γ d), exprReq E (hc ▸ Expr.op (emb.toOp p) (hd ▸ a')) = E.opReq (emb.toOp p) (exprReq E a') := by rintro _ _ rfl rfl _; rfl
  rw [emb.mkPure_eq]; exact aux (emb.hdom p) (emb.hcod p) a

private theorem exprReq_renameM {S : Sig} {O : Ops S} (E : ExtCode O) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) : exprReq E (e.renameM ξ) = exprReq E e :=
  Computational.Proofs.WordRAM.Session.FsSimSlotBase.exprReq_renameM E ξ e

private theorem compReq_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (E : ExtCode O) (EC : ExtCodeC O I) {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) : compReq E EC (c.renameM ξ) = compReq E EC c :=
  Computational.Proofs.WordRAM.Session.FsSimSlotBase.compReq_renameM E EC ξ c

private theorem compReq_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (E : ExtCode O) (EC : ExtCodeC O (Iface.addRest I Rt)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compReq E EC (Comp.inlR I Rt c) = compReq E (unpadEC I Rt EC) c := by
  intro Γ t c; induction c <;> simp only [Comp.inlR, compReq, unpadEC, *] <;> rfl

private theorem emb_qFree_pure {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O}
    (emb : PureOpEmb ℓ Pt O L) {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (p : AtomicPureOp) :
    qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true := by
  rw [emb.mkPure_eq, cast_op_qFree tbl (emb.toOp p) (emb.hdom p) (emb.hcod p) _ (hTbl p)]; rfl

private theorem eDepth_pos {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ eDepth e := by
  intro Γ t e; cases e <;> simp [eDepth]

private theorem cDepth_withOpQ_query_s {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (s : I.smp.Samp) (hs : (stbl s).isSome = true) {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) :
    cDepth (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) e) = 1 + eDepth (t := I.smp.sDom s) e := by
  dsimp only [cDepth, withOpQ, Sum.elim]; omega

private theorem cDepth_withOpQ_sample {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (s : I.smp.Samp) {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) :
    cDepth (Comp.sample (I := withOpQ I Emb tbl stbl) s e) = 1 + eDepth (t := I.smp.sDom s) e := by
  dsimp only [cDepth, withOpQ, Sum.elim]; omega

private theorem cDepth_withOpQ_query_g {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (g : I.Tag) {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) :
    cDepth (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) e) = 1 + eDepth (t := I.dom g) e := by
  dsimp only [cDepth, withOpQ, Sum.elim]; omega

private theorem compNodes_withOpQ_query_s {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (s : I.smp.Samp) (hs : (stbl s).isSome = true) {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) :
    compNodes (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) e) = 1 + exprNodes (t := I.smp.sDom s) e := rfl

private theorem compNodes_withOpQ_sample {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (s : I.smp.Samp) {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) :
    compNodes (Comp.sample (I := withOpQ I Emb tbl stbl) s e) = 1 + exprNodes (t := I.smp.sDom s) e := rfl

private theorem compNodes_withOpQ_query_g {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (g : I.Tag) {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) :
    compNodes (Comp.query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) e) = 1 + exprNodes (t := I.dom g) e := rfl

private theorem eDepth_withOpQ_postE {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (o : O.Op) (ho : (tbl o).isSome = true) (Γ : List (Ty S)) :
    eDepth (t := O.cod o) (Γ := (withOpQ I Emb tbl stbl).cod (.inl ⟨o, ho⟩) :: O.dom o :: Γ)
      (((tbl o).get ho).postE Γ) = eDepth ((tbl o).get ho).post := postE_eDepth ((tbl o).get ho) Γ

private theorem exprNodes_withOpQ_postE {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (o : O.Op) (ho : (tbl o).isSome = true) (Γ : List (Ty S)) :
    exprNodes (t := O.cod o) (Γ := (withOpQ I Emb tbl stbl).cod (.inl ⟨o, ho⟩) :: O.dom o :: Γ)
      (((tbl o).get ho).postE Γ) = exprNodes ((tbl o).get ho).post := postE_exprNodes ((tbl o).get ho) Γ

private def lidsRhsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    (odd : Bool) (Γ : List (Ty (atomicSig ℓ Pt))) : Expr O (.unit :: (Γ ++ [IdsT ℓ Pt])) (B 66) :=
  let vIds : Expr O (.unit :: (Γ ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ))
  L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize (if odd then .fst vIds else .snd vIds))
    (L.mkPure .idKeySerialize (if odd then .snd vIds else .fst vIds)))

private theorem exprNodes_lidsRhsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O}
    (emb : PureOpEmb ℓ Pt O L) (odd : Bool) (Γ : List (Ty (atomicSig ℓ Pt))) :
    exprNodes (lidsRhsExpr L odd Γ) = 8 := by
  unfold lidsRhsExpr; cases odd <;> (dsimp only [↓reduceIte, Bool.false_eq_true]; erw [exprNodes_mkPure emb (.bytesCat 33 33)]; dsimp only [exprNodes]; rw [exprNodes_mkPure emb .idKeySerialize, exprNodes_mkPure emb .idKeySerialize]; rfl)

private theorem qFree_lidsRhsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (odd : Bool) (Γ : List (Ty (atomicSig ℓ Pt))) : qFree tbl (lidsRhsExpr L odd Γ) = true := by
  unfold lidsRhsExpr; dsimp only []; erw [L.qFree_mkPure tbl hPure (.bytesCat 33 33)]
  change (qFree tbl (L.mkPure .idKeySerialize _) && qFree tbl (L.mkPure .idKeySerialize _)) = true
  rw [L.qFree_mkPure tbl hPure .idKeySerialize, L.qFree_mkPure tbl hPure .idKeySerialize]; cases odd <;> rfl

private theorem liftE_mkPure_not_qFree {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O}
    (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (p : AtomicPureOp)
    {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr O Γ (p.dom ℓ Pt)) (ha : qFree tbl a = false) :
    liftE I Emb tbl stbl (L.mkPure p a) = .bind (liftE I Emb tbl stbl a) (.ret (L.mkPure p (.var .zero))) := by
  rw [emb.mkPure_eq p a, emb.mkPure_eq p (.var .zero)]
  exact cast_op_liftE_not_qFree I Emb tbl stbl (emb.toOp p) (emb.hdom p) (emb.hcod p) rfl a (.var .zero) rfl (hTbl p) ha

private theorem liftE_letE_rhs_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {u v : Ty S} (a : Expr O Γ u) (b : Expr O (u :: Γ) v)
    (ha : qFree tbl a = false) (hb : qFree tbl b = true) :
    liftE I Emb tbl stbl (.letE a b) = .bind (liftE I Emb tbl stbl a) (.ret b) := by
  simp [liftE, guardQ, qFree, ha, hb, liftE_of_qFree I Emb tbl stbl b hb]

end LocalDynCongrHelpers


section DynamicFsSimAndCongr
/-! ### §2B.1 Tight `noLIds` Depth & `2× + 16 * countLIds` Node Bounds -/

@[expose] def countLIdsE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr (dynExtOps O) Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => countLIdsE a
  | _, _, .op (Sum.inl _) a | _, _, .op (Sum.inr (.idKey _)) a => countLIdsE a
  | _, _, .op (Sum.inr (.lIds66 _)) a => countLIdsE a + 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => countLIdsE a + countLIdsE b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => countLIdsE c + countLIdsE a + countLIdsE b

@[expose] def countLIdsC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Comp (dynExtOps O) I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => countLIdsE e
  | _, _, .bind c k => countLIdsC c + countLIdsC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => countLIdsE b + countLIdsC c + countLIdsC d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => countLIdsE e + countLIdsC b
  | _, _, .consumeFirstM _ l p mk => countLIdsE l + countLIdsC p + countLIdsE mk
  | _, _, .foldM _ l z f => countLIdsE l + countLIdsE z + countLIdsC f

theorem countLIdsE_eq_zero_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true → countLIdsE e = 0 := by
  intro Γ t e; induction e with
  | op o a ih => rcases o with _ | (_ | _) <;> simp_all [noLIdsE, countLIdsE]
  | _ => simp_all [noLIdsE, countLIdsE]

theorem countLIdsC_eq_zero_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC c = true → countLIdsC c = 0 := by
  intro Γ t c; induction c <;> simp_all [noLIdsC, countLIdsC, countLIdsE_eq_zero_of_noLIds]

theorem eDepth_elimDynExpr_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true → eDepth (elimDynExpr L e) ≤ eDepth (instDynExpr L idA idB e) := by
  intro Γ t e; induction e with
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · intro h; have := iha h; simp only [elimDynExpr, instDynExpr, eDepth]; omega
    · intro h; have := iha h; have := eDepth_pos (instDynExpr L idA idB a)
      dsimp only [elimDynExpr, instDynExpr]; rw [eDepth, eDepth_mkPure emb, eDepth_mkPure emb]
      cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, eDepth] <;> omega
    · intro h; exact Bool.noConfusion h
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    intro h; simp only [noLIdsE, Bool.and_eq_true] at h; have := iha h.1; have := ihb h.2; simp only [elimDynExpr, instDynExpr, eDepth]; omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb | tset c a b ihc iha ihb | foldrB _ c a b ihc iha ihb =>
    intro h; simp only [noLIdsE, Bool.and_eq_true] at h; have := ihc h.1.1; have := iha h.1.2; have := ihb h.2; simp only [elimDynExpr, instDynExpr, eDepth]; omega
  | _ => intro h; simp_all [noLIdsE, elimDynExpr, instDynExpr, eDepth]

theorem cDepth_liftE_elimDynExpr_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true →
      cDepth (liftE I Emb tbl stbl (elimDynExpr L e)) ≤ cDepth (liftE I Emb tbl stbl (instDynExpr L idA idB e)) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact le_rfl
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha | inl a iha
  | inr a iha | some a iha | len a iha | tconst a iha =>
    intro h; have := iha h; have := eDepth_elimDynExpr_le_of_noLIds emb idA idB a h
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte, cDepth, eDepth] <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    intro h; simp only [noLIdsE, Bool.and_eq_true] at h
    have := iha h.1; have := ihb h.2; have := eDepth_elimDynExpr_le_of_noLIds emb idA idB a h.1; have := eDepth_elimDynExpr_le_of_noLIds emb idA idB b h.2
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte, cDepth, eDepth, Comp.wk1, cDepth_renameM] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | foldrB _ c a b ihc iha ihb | tset c a b ihc iha ihb =>
    intro h; simp only [noLIdsE, Bool.and_eq_true] at h
    have := ihc h.1.1; have := iha h.1.2; have := ihb h.2
    have := eDepth_elimDynExpr_le_of_noLIds emb idA idB c h.1.1; have := eDepth_elimDynExpr_le_of_noLIds emb idA idB a h.1.2; have := eDepth_elimDynExpr_le_of_noLIds emb idA idB b h.2
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte, cDepth, eDepth, Comp.wk1, Comp.wk2, cDepth_renameM] <;> omega
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · intro h; have := iha h; have := eDepth_elimDynExpr_le_of_noLIds emb idA idB a h
      dsimp only [dynExtOps] at a this ⊢; dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, cDepth, eDepth_withOpQ_postE I Emb tbl stbl o ho, eDepth]; omega
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte, guardQ, qFree, Bool.not_false, Bool.true_and, qFree_elimDynExpr_eq L tbl hPure idA idB]
        split_ifs <;> simp only [cDepth, eDepth] <;> omega
    · intro h; have := iha h
      by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq), liftE_of_qFree I Emb tbl stbl _ hq]
        have := eDepth_elimDynExpr_le_of_noLIds emb idA idB (.op (Sum.inr (.idKey isB)) a) h; dsimp only [cDepth]; omega
      · have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          have hqF := Bool.eq_false_iff.mpr hq; dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        dsimp only [elimDynExpr, instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _ ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (by cases isB <;> rfl),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _ (by rwa [L.qFree_mkPure tbl hPure]),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        dsimp only [cDepth]; rw [eDepth_mkPure emb, eDepth_mkPure emb]; cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, eDepth] <;> omega
    · intro h; exact Bool.noConfusion h

theorem cDepth_liftC_elimDynComp_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC c = true →
      cDepth (liftC I Emb tbl stbl (elimDynComp L c)) ≤ cDepth (liftC I Emb tbl stbl (instDynComp L idA idB c)) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t c; induction c with
  | ret e => exact cDepth_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl idA idB e
  | bind _ _ ihc ihk => intro h; simp only [noLIdsC, Bool.and_eq_true] at h; have := ihc h.1; have := ihk h.2; simp only [elimDynComp, instDynComp, liftC, cDepth]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    intro h; simp only [noLIdsC, Bool.and_eq_true] at h
    have := eDepth_elimDynExpr_le_of_noLIds emb idA idB b h.1.1; have := cDepth_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl idA idB b h.1.1
    have := ihc h.1.2; have := ihd h.2; simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM] <;> omega
  | sample s e =>
    intro h; have := eDepth_elimDynExpr_le_of_noLIds emb idA idB e h; have := cDepth_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl idA idB e h
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    by_cases hs : (stbl s).isSome = true <;> simp only [hs, Bool.false_eq_true, ↓reduceDIte] <;>
      (by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
       · simp only [hq, ↓reduceIte]; (first | erw [cDepth_withOpQ_query_s, cDepth_withOpQ_query_s] | erw [cDepth_withOpQ_sample, cDepth_withOpQ_sample]); omega
       · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth]; omega)
  | query g e =>
    intro h; have := eDepth_elimDynExpr_le_of_noLIds emb idA idB e h; have := cDepth_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl idA idB e h
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte]; erw [cDepth_withOpQ_query_g, cDepth_withOpQ_query_g]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    intro h; simp only [noLIdsC, Bool.and_eq_true] at h
    have := eDepth_elimDynExpr_le_of_noLIds emb idA idB e h.1; have := cDepth_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl idA idB e h.1; have := ih h.2
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp only [cDepth, cDepth_renameM, eDepth] <;> omega
  | consumeFirstM _ l _ mk ih =>
    intro h; simp only [noLIdsC, Bool.and_eq_true] at h
    have := eDepth_elimDynExpr_le_of_noLIds emb idA idB l h.1.1; have := cDepth_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl idA idB l h.1.1
    have := ih h.1.2; have := eDepth_elimDynExpr_le_of_noLIds emb idA idB mk h.2; have := cDepth_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl idA idB mk h.2
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp only [cDepth, cDepth_renameM, eDepth] <;> omega
  | foldM _ l z _ ih =>
    intro h; simp only [noLIdsC, Bool.and_eq_true] at h
    have := eDepth_elimDynExpr_le_of_noLIds emb idA idB l h.1.1; have := cDepth_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl idA idB l h.1.1
    have := eDepth_elimDynExpr_le_of_noLIds emb idA idB z h.1.2; have := cDepth_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl idA idB z h.1.2; have := ih h.2
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp only [cDepth, Comp.wk1, cDepth_renameM, eDepth] <;> omega

theorem exprNodes_elimDynExpr_le_two_mul {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      exprNodes (elimDynExpr L e) ≤ 2 * exprNodes (instDynExpr L idA idB e) + 8 * countLIdsE e := by
  intro Γ t e; induction e with
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · simp only [elimDynExpr, instDynExpr, exprNodes, countLIdsE]; omega
    · dsimp only [elimDynExpr, instDynExpr, countLIdsE]; rw [exprNodes, exprNodes_mkPure emb, exprNodes_mkPure emb]
      cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, exprNodes] <;> omega
    · change exprNodes (.letE (elimDynExpr L a) (lidsRhsExpr L odd _)) ≤ 2 * exprNodes (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) + 8 * (countLIdsE a + 1)
      dsimp only [instDynExpr]; rw [exprNodes, exprNodes_lidsRhsExpr emb, exprNodes_mkPure emb (.bytesLit 66 _)]; omega
  | _ => simp only [elimDynExpr, instDynExpr, exprNodes, countLIdsE]; omega

theorem compNodes_liftE_elimDynExpr_le_two_mul {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      compNodes (liftE I Emb tbl stbl (elimDynExpr L e)) ≤
        2 * compNodes (liftE I Emb tbl stbl (instDynExpr L idA idB e)) + 16 * countLIdsE e := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp only [elimDynExpr, instDynExpr, liftE, compNodes, exprNodes, countLIdsE]; omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha | inl a iha
  | inr a iha | some a iha | len a iha | tconst a iha =>
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB a
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, countLIdsE, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes] <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB a; have := exprNodes_elimDynExpr_le_two_mul emb idA idB b
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, countLIdsE, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes, Comp.wk1, compNodes_renameM] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | foldrB _ c a b ihc iha ihb | tset c a b ihc iha ihb =>
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB c; have := exprNodes_elimDynExpr_le_two_mul emb idA idB a; have := exprNodes_elimDynExpr_le_two_mul emb idA idB b
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, countLIdsE, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes, Comp.wk1, Comp.wk2, compNodes_renameM] <;> omega
  | @op Γ₀ o a iha =>
    rcases o with o | (isB | odd)
    · have := exprNodes_elimDynExpr_le_two_mul emb idA idB a
      dsimp only [dynExtOps] at a iha this ⊢; dsimp only [elimDynExpr, instDynExpr, liftE, countLIdsE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, compNodes, exprNodes_withOpQ_postE I Emb tbl stbl o ho, exprNodes]; omega
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte, guardQ, qFree, Bool.not_false, Bool.true_and, qFree_elimDynExpr_eq L tbl hPure idA idB]
        split_ifs <;> simp only [compNodes, exprNodes] <;> omega
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq), liftE_of_qFree I Emb tbl stbl _ hq]
        have := exprNodes_elimDynExpr_le_two_mul emb idA idB (.op (Sum.inr (.idKey isB)) a); dsimp only [compNodes, countLIdsE] at this ⊢; omega
      · have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          have hqF := Bool.eq_false_iff.mpr hq; dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        dsimp only [elimDynExpr, instDynExpr, countLIdsE]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _ ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (by cases isB <;> rfl),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _ (by rwa [L.qFree_mkPure tbl hPure]),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        dsimp only [compNodes]; rw [exprNodes_mkPure emb, exprNodes_mkPure emb]; cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, exprNodes] <;> omega
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq), liftE_of_qFree I Emb tbl stbl _ hq]
        have := exprNodes_elimDynExpr_le_two_mul emb idA idB (.op (Sum.inr (.lIds66 odd)) a); dsimp only [compNodes, countLIdsE] at this ⊢; omega
      · have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          have hqF := Bool.eq_false_iff.mpr hq; dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure] at hqF
        change compNodes (liftE I Emb tbl stbl (.letE (elimDynExpr L a) (lidsRhsExpr L odd _))) ≤
          2 * compNodes (liftE I Emb tbl stbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a))) + 16 * (countLIdsE a + 1)
        dsimp only [instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _ ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (qFree_lidsRhsExpr L tbl hPure odd _),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        dsimp only [compNodes]; rw [exprNodes_lidsRhsExpr emb, exprNodes_mkPure emb (.bytesLit 66 _), exprNodes]; omega

theorem compNodes_liftC_elimDynComp_le_two_mul {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      compNodes (liftC I Emb tbl stbl (elimDynComp L c)) ≤
        2 * compNodes (liftC I Emb tbl stbl (instDynComp L idA idB c)) + 16 * countLIdsC c := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t c; induction c with
  | ret e => exact compNodes_liftE_elimDynExpr_le_two_mul emb I Emb tbl stbl hTbl idA idB e
  | bind _ _ ihc ihk => simp only [elimDynComp, instDynComp, liftC, compNodes, countLIdsC]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB b; have := compNodes_liftE_elimDynExpr_le_two_mul emb I Emb tbl stbl hTbl idA idB b
    simp only [elimDynComp, instDynComp, liftC, countLIdsC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp only [compNodes, exprNodes, Comp.wk1, compNodes_renameM] <;> omega
  | sample s e =>
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB e; have := compNodes_liftE_elimDynExpr_le_two_mul emb I Emb tbl stbl hTbl idA idB e
    simp only [elimDynComp, instDynComp, liftC, countLIdsC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    by_cases hs : (stbl s).isSome = true <;> simp only [hs, Bool.false_eq_true, ↓reduceDIte] <;>
      (by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
       · simp only [hq, ↓reduceIte]; (first | erw [compNodes_withOpQ_query_s, compNodes_withOpQ_query_s] | erw [compNodes_withOpQ_sample, compNodes_withOpQ_sample]); omega
       · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega)
  | query g e =>
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB e; have := compNodes_liftE_elimDynExpr_le_two_mul emb I Emb tbl stbl hTbl idA idB e
    simp only [elimDynComp, instDynComp, liftC, countLIdsC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte]; erw [compNodes_withOpQ_query_g, compNodes_withOpQ_query_g]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB e; have := compNodes_liftE_elimDynExpr_le_two_mul emb I Emb tbl stbl hTbl idA idB e
    simp only [elimDynComp, instDynComp, liftC, countLIdsC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp only [compNodes, compNodes_renameM, exprNodes] <;> omega
  | consumeFirstM _ l _ mk ih =>
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB l; have := compNodes_liftE_elimDynExpr_le_two_mul emb I Emb tbl stbl hTbl idA idB l
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB mk; have := compNodes_liftE_elimDynExpr_le_two_mul emb I Emb tbl stbl hTbl idA idB mk
    simp only [elimDynComp, instDynComp, liftC, countLIdsC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp only [compNodes, compNodes_renameM, exprNodes] <;> omega
  | foldM _ l z _ ih =>
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB l; have := compNodes_liftE_elimDynExpr_le_two_mul emb I Emb tbl stbl hTbl idA idB l
    have := exprNodes_elimDynExpr_le_two_mul emb idA idB z; have := compNodes_liftE_elimDynExpr_le_two_mul emb I Emb tbl stbl hTbl idA idB z
    simp only [elimDynComp, instDynComp, liftC, countLIdsC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp only [compNodes, Comp.wk1, compNodes_renameM, exprNodes] <;> omega


/-! ### §2B.2 Zero-Overhead `CompXBSum` Transfer Under `noLIdsC` (`splitIdsEnv`) -/

@[expose] def splitIdsEnv {ℓ : ℕ} {Pt : Type} :
    (Γ : List (Ty (atomicSig ℓ Pt))) → Env (Γ ++ [IdsT ℓ Pt]) → (IdentityKey × IdentityKey) × Env Γ
  | [], .cons ids .nil => (ids, .nil)
  | _ :: Γ, .cons x ρ => let p := splitIdsEnv Γ ρ; (p.1, .cons x p.2)

@[simp] private theorem splitIdsEnv_cons {ℓ : ℕ} {Pt : Type} {a : Ty (atomicSig ℓ Pt)}
    (Γ : List (Ty (atomicSig ℓ Pt))) (x : a.denote) (ρ' : Env (Γ ++ [IdsT ℓ Pt])) :
    splitIdsEnv (a :: Γ) (.cons x ρ') = ((splitIdsEnv Γ ρ').1, .cons x (splitIdsEnv Γ ρ').2) := rfl

@[simp] private theorem splitIdsEnv_appendEnv {ℓ : ℕ} {Pt : Type} :
    ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (ρ : Env Γ) (ids : IdentityKey × IdentityKey),
      splitIdsEnv Γ (appendEnv ρ (.cons (t := IdsT ℓ Pt) ids .nil)) = (ids, ρ)
  | [], .nil, _ => rfl
  | _ :: Γ, .cons x ρ, ids => by rw [← cons_appendEnv, splitIdsEnv_cons, splitIdsEnv_appendEnv Γ ρ ids]

@[simp] private theorem splitIdsEnv_cons_appendEnv {ℓ : ℕ} {Pt : Type} {a : Ty (atomicSig ℓ Pt)}
    (Γ : List (Ty (atomicSig ℓ Pt))) (x : a.denote) (ρ : Env Γ) (ids : IdentityKey × IdentityKey) :
    splitIdsEnv (a :: Γ) (.cons x (appendEnv ρ (.cons (t := IdsT ℓ Pt) ids .nil))) = (ids, .cons x ρ) := by
  rw [splitIdsEnv_cons, splitIdsEnv_appendEnv]

private theorem appendEnv_splitIdsEnv {ℓ : ℕ} {Pt : Type} :
    ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (ρ' : Env (Γ ++ [IdsT ℓ Pt])),
      appendEnv (splitIdsEnv Γ ρ').2 (.cons (t := IdsT ℓ Pt) (splitIdsEnv Γ ρ').1 .nil) = ρ'
  | [], .cons _ .nil => rfl
  | _ :: Γ, .cons x ρ => by rw [splitIdsEnv_cons, ← cons_appendEnv]; exact congrArg (Env.cons x) (appendEnv_splitIdsEnv Γ ρ)

private theorem eq_appendEnv_of_splitIdsEnv {ℓ : ℕ} {Pt : Type}
    (Γ : List (Ty (atomicSig ℓ Pt))) (ρ' : Env (Γ ++ [IdsT ℓ Pt])) :
    ρ' = appendEnv (splitIdsEnv Γ ρ').2 (.cons (t := IdsT ℓ Pt) ((splitIdsEnv Γ ρ').1.1, (splitIdsEnv Γ ρ').1.2) .nil) := by
  conv_lhs => rw [← appendEnv_splitIdsEnv Γ ρ']

theorem exprExtra_elimDynExpr_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (E : ExtCode O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t)
    (he : noLIdsE e = true) (ρ : Env Γ) :
    exprExtra E (elimDynExpr L e) (appendEnv ρ (.cons (idA, idB) .nil)) ≤ exprExtra E (instDynExpr L idA idB e) ρ := by
  have h := exprExtra_elimDynExpr_le emb E idA idB e ρ
  rwa [maxLIdsE_eq_zero_of_noLIds e he, Nat.mul_zero, Nat.add_zero] at h

@[expose] def hasNoIter {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => hasNoIter c && hasNoIter k
  | _, _, .iter _ _ _ => false
  | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _
  | _, _, .foldM _ _ _ b => hasNoIter b

private theorem hasNoIter_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      hasNoIter (c.renameM ξ) = hasNoIter c := by
  intro Γ Δ ξ t c; induction c generalizing Δ <;> simp only [Comp.renameM, hasNoIter, *]

private theorem hasNoIter_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) (Rt : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), hasNoIter (Comp.inlR I Rt c) = hasNoIter c := by
  intro Γ t c; induction c <;> simp only [Comp.inlR, hasNoIter, *]

private theorem hasNoIter_liftE {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), hasNoIter (liftE I Emb tbl stbl e) = true := by
  have hg : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O (withOpQ I Emb tbl stbl) Γ t),
      hasNoIter c = true → hasNoIter (guardQ tbl e c) = true := fun e c hc => by unfold guardQ; split_ifs <;> [rfl; exact hc]
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    dsimp only [liftE]; by_cases ho : (tbl o).isSome = true
    · simp only [ho, ↓reduceDIte, hasNoIter, Bool.and_true, ih]
    · simp only [ho, Bool.false_eq_true, ↓reduceDIte]; exact hg _ _ (by simp [hasNoIter, ih])
  | _ => exact hg _ _ (by simp [hasNoIter, Comp.wk1, Comp.wk2, hasNoIter_renameM, *])

private theorem compXB_of_compXBSum_noIter {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXBSum A E EC cm X) (hno : hasNoIter cm = true) : CompXB A E EC cm X := by
  induction hX with
  | ret e X h => exact .ret e X h
  | bind c k Xc Xk X _ _ h ihc ihk => simp only [hasNoIter, Bool.and_eq_true] at hno; exact .bind c k Xc Xk X (ihc hno.1) (ihk hno.2) h
  | ite b c d Xc Xd X _ _ h ihc ihd => simp only [hasNoIter, Bool.and_eq_true] at hno; exact .ite b c d Xc Xd X (ihc hno.1) (ihd hno.2) h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs => simp only [hasNoIter, Bool.and_eq_true] at hno; exact .caseOpt e n s Xn Xs X (ihn hno.1) (ihs hno.2) h
  | caseSum e l r Xl Xr X _ _ h ihl ihr => simp only [hasNoIter, Bool.and_eq_true] at hno; exact .caseSum e l r Xl Xr X (ihl hno.1) (ihr hno.2) h
  | sample s e X h => exact .sample s e X h
  | query g e X h => exact .query g e X h
  | iterSum => exact Bool.noConfusion hno
  | findM K l p Xp X _ h ihp => exact .findM K l p Xp X (ihp hno) h
  | anyM K l p Xp X _ h ihp => exact .anyM K l p Xp X (ihp hno) h
  | mapM K l f Xf X _ h ihf => exact .mapM K l f Xf X (ihf hno) h
  | consumeFirstM K l p mk Xp X _ h ihp => exact .consumeFirstM K l p mk Xp X (ihp hno) h
  | foldM K l z f Xf Y X _ hY h ihf => exact .foldM K l z f Xf Y X (ihf hno) hY h

private theorem compXBSum_weaken {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X X' : Env Γ → ℕ}
    (hX : CompXBSum A E EC cm X) (hle : ∀ ρ, X ρ ≤ X' ρ) : CompXBSum A E EC cm X' := by
  cases hX with
  | ret e _ h => exact .ret e X' fun ρ => (h ρ).trans (hle ρ)
  | bind c k Xc Xk _ hc hk h => exact .bind c k Xc Xk X' hc hk fun ρ => ⟨(h ρ).1.trans (hle ρ), fun x hx => ((h ρ).2 x hx).trans (hle ρ)⟩
  | ite b c d Xc Xd _ hc hd h => exact .ite b c d Xc Xd X' hc hd fun ρ => (h ρ).trans (hle ρ)
  | caseOpt e n s Xn Xs _ hn hs h => exact .caseOpt e n s Xn Xs X' hn hs fun ρ => (h ρ).trans (hle ρ)
  | caseSum e l r Xl Xr _ hl hr h => exact .caseSum e l r Xl Xr X' hl hr fun ρ => (h ρ).trans (hle ρ)
  | sample s e _ h => exact .sample s e X' fun ρ => (h ρ).trans (hle ρ)
  | query g e _ h => exact .query g e X' fun ρ => (h ρ).trans (hle ρ)
  | iterSum n e body Xb Y _ hb hY h => exact .iterSum n e body Xb Y X' hb hY fun ρ => (h ρ).trans (hle ρ)
  | findM K l p Xp _ hp h => exact .findM K l p Xp X' hp fun ρ => (h ρ).trans (hle ρ)
  | anyM K l p Xp _ hp h => exact .anyM K l p Xp X' hp fun ρ => (h ρ).trans (hle ρ)
  | mapM K l f Xf _ hf h => exact .mapM K l f Xf X' hf fun ρ => (h ρ).trans (hle ρ)
  | consumeFirstM K l p mk Xp _ hp h => exact .consumeFirstM K l p mk Xp X' hp fun ρ => (h ρ).trans (hle ρ)
  | foldM K l z f Xf Y _ hf hY h => exact .foldM K l z f Xf Y X' hf hY fun ρ => (h ρ).trans (hle ρ)

private theorem gsuppFiniteAll_unpad {S : Sig} {ι : Type} {T : OracleSpec ι}
    (J : Iface S T) (Rt : RestQ S T) (A : AnsPred (Iface.addRest J Rt))
    (hfin : GsuppFiniteAll (Iface.addRest J Rt) A) : GsuppFiniteAll J (fun g x y => A (.inl g) x y) := by
  refine Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsupp_finite_of_ansFinite _ fun g x => ?_
  exact (@hfin _ (query (spec := unifSpec + wireSpec (Iface.addRest J Rt)) (.inr ⟨.inl g, x⟩))).subset
    fun y hy => Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query A (.inl g) x y hy

private theorem compXBSum_inlR_liftE_elimDynExpr_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (Rt : RestQ (atomicSig ℓ Pt) T')
    (A : AnsPred (Iface.addRest (withOpQ I Emb tbl stbl) Rt)) (hfin : GsuppFiniteAll _ A)
    (E : ExtCode O) (EC : ExtCodeC O _) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (he : noLIdsE e = true) (X₀ : IdentityKey → IdentityKey → Env Γ → ℕ)
    (hX₀ : ∀ idA idB, CompXBSum A E EC (Comp.inlR (withOpQ I Emb tbl stbl) Rt (liftE I Emb tbl stbl (instDynExpr L idA idB e))) (X₀ idA idB)) :
    CompXBSum A E EC (Comp.inlR (withOpQ I Emb tbl stbl) Rt (liftE I Emb tbl stbl (elimDynExpr L e)))
      (fun ρ' => let p := splitIdsEnv Γ ρ'; X₀ p.1.1 p.1.2 p.2) := by
  have hfin0 : GsuppFiniteAll (withOpQ I Emb tbl stbl) (fun g x => A (.inl g) x) := fun oa => gsuppFiniteAll_unpad (withOpQ I Emb tbl stbl) Rt A hfin oa
  refine compXBSum_weaken (CompXBSum.of_compXB (compXB_exactX A E EC hfin _)) fun ρ' => ?_
  rw [← appendEnv_splitIdsEnv Γ ρ']
  set idA := (splitIdsEnv Γ ρ').1.1; set idB := (splitIdsEnv Γ ρ').1.2; set ρ := (splitIdsEnv Γ ρ').2
  simp only [splitIdsEnv_appendEnv]; rw [exactX_inlR_eq]
  have hex := exactX_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl _ hfin0 E (unpadEC _ Rt EC) idA idB e ρ
  rw [maxLIdsE_eq_zero_of_noLIds e he, Nat.mul_zero, Nat.add_zero] at hex
  have hle := exactX_le_of_compXB (compXB_of_compXBSum_noIter (hX₀ idA idB) (by rw [hasNoIter_inlR]; exact hasNoIter_liftE _ _ _ _ _)) ρ
  rw [exactX_inlR_eq] at hle; exact hex.trans hle

private theorem hasNoIter_liftC {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), hasNoIter c = true → hasNoIter (liftC I Emb tbl stbl c) = true := by
  intro Γ t c hc; induction c with
  | ret e => exact hasNoIter_liftE I Emb tbl stbl e
  | iter _ _ _ => exact Bool.noConfusion hc
  | sample s e =>
    dsimp only [liftC]; by_cases hs : (stbl s).isSome = true <;> simp only [hs, Bool.false_eq_true, ↓reduceDIte] <;>
      (by_cases hq : qFree tbl e = true <;> simp [hq, hasNoIter, hasNoIter_liftE])
  | _ => (try simp only [hasNoIter, Bool.and_eq_true] at hc); (try rcases hc with ⟨h1, h2⟩); dsimp only [liftC]; (try split_ifs) <;> simp [hasNoIter, Comp.wk1, hasNoIter_renameM, hasNoIter_liftE, *]

private theorem hasNoIter_instDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      hasNoIter (instDynComp L idA idB c) = hasNoIter c := by
  intro Γ t c; induction c <;> simp only [instDynComp, hasNoIter, *]

private theorem compXBSum_inlR_liftC_elimDynComp_of_noLIds_noIter {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (Rt : RestQ (atomicSig ℓ Pt) T')
    (A : AnsPred (Iface.addRest (withOpQ I Emb tbl stbl) Rt)) (hfin : GsuppFiniteAll _ A)
    (E : ExtCode O) (EC : ExtCodeC O _) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (hc : noLIdsC c = true) (hno : hasNoIter c = true)
    (X₀ : IdentityKey → IdentityKey → Env Γ → ℕ)
    (hX₀ : ∀ idA idB, CompXBSum A E EC (Comp.inlR (withOpQ I Emb tbl stbl) Rt (liftC I Emb tbl stbl (instDynComp L idA idB c))) (X₀ idA idB)) :
    CompXBSum A E EC (Comp.inlR (withOpQ I Emb tbl stbl) Rt (liftC I Emb tbl stbl (elimDynComp L c)))
      (fun ρ' => let p := splitIdsEnv Γ ρ'; X₀ p.1.1 p.1.2 p.2) := by
  have hfin0 : GsuppFiniteAll (withOpQ I Emb tbl stbl) (fun g x => A (.inl g) x) := fun oa => gsuppFiniteAll_unpad (withOpQ I Emb tbl stbl) Rt A hfin oa
  refine compXBSum_weaken (CompXBSum.of_compXB (compXB_exactX A E EC hfin _)) fun ρ' => ?_
  rw [← appendEnv_splitIdsEnv Γ ρ']
  set idA := (splitIdsEnv Γ ρ').1.1; set idB := (splitIdsEnv Γ ρ').1.2; set ρ := (splitIdsEnv Γ ρ').2
  simp only [splitIdsEnv_appendEnv]; rw [exactX_inlR_eq]
  have hex := exactX_liftC_elimDynComp_le emb I Emb tbl stbl hTbl _ hfin0 E (unpadEC _ Rt EC) idA idB c ρ
  rw [maxLIdsC_eq_zero_of_noLIds c hc, Nat.mul_zero, Nat.add_zero] at hex
  have hnoI : hasNoIter (Comp.inlR (withOpQ I Emb tbl stbl) Rt (liftC I Emb tbl stbl (instDynComp L idA idB c))) = true := by
    rw [hasNoIter_inlR]; exact hasNoIter_liftC _ _ _ _ _ ((hasNoIter_instDynComp L idA idB c).trans hno)
  have hle := exactX_le_of_compXB (compXB_of_compXBSum_noIter (hX₀ idA idB) hnoI) ρ
  rw [exactX_inlR_eq] at hle; exact hex.trans hle

private def envTail {S : Sig} {a : Ty S} {Γ : List (Ty S)} : Env (a :: Γ) → Env Γ | .cons _ ρ => ρ

@[expose] def niceIterC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T} (tbl : OpQTbl O T') :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Comp (dynExtOps O) I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c₁ c₂ | _, _, .ite _ c₁ c₂ | _, _, .caseOpt _ c₁ c₂ | _, _, .caseSum _ c₁ c₂ => niceIterC L tbl c₁ && niceIterC L tbl c₂
  | _, _, .iter _ e body => qFree tbl (elimDynExpr L e) && niceIterC L tbl body
  | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => hasNoIter b

private theorem niceIterC_of_hasNoIter {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T} (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      hasNoIter c = true → niceIterC L tbl c = true := by
  intro Γ t c; induction c <;> simp_all [hasNoIter, niceIterC]

private def niceTreeC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => niceTreeC c && niceTreeC k
  | _, _, .iter _ _ b => niceTreeC b
  | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => hasNoIter b

private theorem niceTreeC_of_hasNoIter {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), hasNoIter c = true → niceTreeC c = true := by
  intro Γ t c; induction c <;> simp_all [hasNoIter, niceTreeC]

private theorem niceTreeC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      niceTreeC (c.renameM ξ) = niceTreeC c := by
  intro Γ Δ ξ t c; induction c generalizing Δ <;> simp only [Comp.renameM, niceTreeC, hasNoIter_renameM, *]

private theorem niceTreeC_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) (Rt : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), niceTreeC (Comp.inlR I Rt c) = niceTreeC c := by
  intro Γ t c; induction c <;> simp only [Comp.inlR, niceTreeC, hasNoIter_inlR, *]

private theorem niceTreeC_liftC_instDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      niceIterC L tbl c = true → niceTreeC (liftC I Emb tbl stbl (instDynComp L idA idB c)) = true := by
  have hLiftE : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      niceTreeC (liftE I Emb tbl stbl e) = true := fun e => niceTreeC_of_hasNoIter _ (hasNoIter_liftE I Emb tbl stbl e)
  intro Γ t c hc; induction c with
  | ret _ | sample _ _ | query _ _ => exact niceTreeC_of_hasNoIter _ (hasNoIter_liftC I Emb tbl stbl _ rfl)
  | bind c k ihc ihk => simp only [niceIterC, Bool.and_eq_true] at hc; simp [instDynComp, liftC, niceTreeC, ihc hc.1, ihk hc.2]
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    simp only [niceIterC, Bool.and_eq_true] at hc; dsimp only [instDynComp, liftC]
    split_ifs <;> simp [niceTreeC, Comp.wk1, niceTreeC_renameM, hLiftE, ihc hc.1, ihd hc.2]
  | iter _ e _ ihb =>
    simp only [niceIterC, Bool.and_eq_true] at hc; dsimp only [instDynComp, liftC]
    split_ifs <;> simp [niceTreeC, niceTreeC_renameM, hLiftE, ihb hc.2]
  | _ => exact niceTreeC_of_hasNoIter _ (hasNoIter_liftC I Emb tbl stbl _ ((hasNoIter_instDynComp L idA idB _).trans hc))

private theorem CompXBSum_unrenameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} (hfin : GsuppFiniteAll I A) {E : ExtCode O} {EC : ExtCodeC O I} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), niceTreeC cm = true →
      ∀ {Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : Env Γ → Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u) (ρ : Env Γ), (g ρ).get (ξ v) = ρ.get v) →
      ∀ {X : Env Δ → ℕ}, CompXBSum A E EC (cm.renameM ξ) X → CompXBSum A E EC cm (fun ρ => X (g ρ)) := by
  have hNoIter : ∀ {Γ Δ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), hasNoIter c = true →
      ∀ (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : Env Γ → Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u) (ρ : Env Γ), (g ρ).get (ξ v) = ρ.get v) →
      ∀ {X : Env Δ → ℕ}, CompXBSum A E EC (c.renameM ξ) X → CompXBSum A E EC c (fun ρ => X (g ρ)) := fun c hno ξ g hg _ hX =>
    compXBSum_weaken (CompXBSum.of_compXB (compXB_exactX A E EC hfin c)) fun ρ => by
      rw [← exactX_renameM_eq A E EC ξ c (fun _ v => hg v ρ)]
      exact exactX_le_of_compXB (compXB_of_compXBSum_noIter hX ((hasNoIter_renameM ξ c).trans hno)) (g ρ)
  have hLift : ∀ {Γ Δ : List (Ty S)} {u : Ty S} (ξ : ∀ ⦃w⦄, Var Γ w → Var Δ w) (g : Env Γ → Env Δ),
      (∀ ⦃w⦄ (v : Var Γ w) (ρ : Env Γ), (g ρ).get (ξ v) = ρ.get v) →
      ∀ ⦃w⦄ (v0 : Var (u :: Γ) w) (ρ1 : Env (u :: Γ)),
        (Env.cons (ρ1.get .zero) (g (envTail ρ1))).get (liftRen ξ v0) = ρ1.get v0 := fun ξ g hg _ v0 ρ1 => by
    cases ρ1 with | cons x ρ => cases v0 with | zero => rfl | succ w => exact hg w ρ
  intro Γ t cm hnice Δ ξ g hg X hX
  by_cases hno : hasNoIter cm = true
  · exact hNoIter cm hno ξ g hg hX
  · induction cm generalizing Δ with
    | ret _ | sample _ _ | query _ _ => exact absurd rfl hno
    | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _ | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => exact absurd hnice hno
    | @bind Γ₀ u _ c k ihc ihk =>
      simp only [niceTreeC, Bool.and_eq_true] at hnice; cases hX with | bind _ _ Xc Xk _ hc hk hb =>
      let g1 : Env (u :: Γ₀) → Env (u :: Δ) := fun ρ1 => .cons (ρ1.get .zero) (g (envTail ρ1))
      refine .bind c k _ _ _ (if h : hasNoIter c = true then hNoIter c h ξ g hg hc else ihc hnice.1 ξ g hg hc h)
        (if h : hasNoIter k = true then hNoIter k h (liftRen ξ) g1 (hLift ξ g hg) hk else ihk hnice.2 (liftRen ξ) g1 (hLift ξ g hg) hk h)
        fun ρ => ⟨(hb (g ρ)).1, fun x hx => by rw [← wireEval_renameM_eq ξ c (fun _ v => hg v ρ)] at hx; exact (hb (g ρ)).2 x hx⟩
    | ite b c d ihc ihd =>
      simp only [niceTreeC, Bool.and_eq_true] at hnice; cases hX with | ite _ _ _ Xc Xd _ hc hd hi =>
      refine .ite b c d _ _ _ (if h : hasNoIter c = true then hNoIter c h ξ g hg hc else ihc hnice.1 ξ g hg hc h)
        (if h : hasNoIter d = true then hNoIter d h ξ g hg hd else ihd hnice.2 ξ g hg hd h) fun ρ => by
        have h0 := hi (g ρ); rwa [exprExtra_renameM_eq E b (fun _ v => hg v ρ), Expr.renameM_eval b (fun _ v => hg v ρ)] at h0
    | @caseOpt Γ₀ u _ e n s ihn ihs =>
      simp only [niceTreeC, Bool.and_eq_true] at hnice; cases hX with | caseOpt _ _ _ Xn Xs _ hn hs hi =>
      let g1 : Env (u :: Γ₀) → Env (u :: Δ) := fun ρ1 => .cons (ρ1.get .zero) (g (envTail ρ1))
      refine .caseOpt e n s _ _ _ (if h : hasNoIter n = true then hNoIter n h ξ g hg hn else ihn hnice.1 ξ g hg hn h)
        (if h : hasNoIter s = true then hNoIter s h (liftRen ξ) g1 (hLift ξ g hg) hs else ihs hnice.2 (liftRen ξ) g1 (hLift ξ g hg) hs h) fun ρ => by
        have h0 := hi (g ρ); rwa [exprExtra_renameM_eq E e (fun _ v => hg v ρ), Expr.renameM_eval e (fun _ v => hg v ρ)] at h0
    | @caseSum Γ₀ u₁ u₂ _ e l r ihl ihr =>
      simp only [niceTreeC, Bool.and_eq_true] at hnice; cases hX with | caseSum _ _ _ Xl Xr _ hl hr hi =>
      let g1 : Env (u₁ :: Γ₀) → Env (u₁ :: Δ) := fun ρ1 => .cons (ρ1.get .zero) (g (envTail ρ1))
      let g2 : Env (u₂ :: Γ₀) → Env (u₂ :: Δ) := fun ρ1 => .cons (ρ1.get .zero) (g (envTail ρ1))
      refine .caseSum e l r _ _ _ (if h : hasNoIter l = true then hNoIter l h (liftRen ξ) g1 (hLift ξ g hg) hl else ihl hnice.1 (liftRen ξ) g1 (hLift ξ g hg) hl h)
        (if h : hasNoIter r = true then hNoIter r h (liftRen ξ) g2 (hLift ξ g hg) hr else ihr hnice.2 (liftRen ξ) g2 (hLift ξ g hg) hr h) fun ρ => by
        have h0 := hi (g ρ); rwa [exprExtra_renameM_eq E e (fun _ v => hg v ρ), Expr.renameM_eval e (fun _ v => hg v ρ)] at h0
    | @iter Γ₀ u n e body ihb =>
      simp only [niceTreeC] at hnice; cases hX with | iterSum _ _ _ Xb Y _ hb hY hi =>
      let g1 : Env (u :: Γ₀) → Env (u :: Δ) := fun ρ1 => .cons (ρ1.get .zero) (g (envTail ρ1))
      refine .iterSum n e body _ (fun k ρ => Y k (g ρ)) _
        (if h : hasNoIter body = true then hNoIter body h (liftRen ξ) g1 (hLift ξ g hg) hb else ihb hnice (liftRen ξ) g1 (hLift ξ g hg) hb h)
        (fun ρ k hk a ha => by
          have hbw : (fun a' => wireEval (body.renameM (liftRen ξ)) (.cons a' (g ρ))) = fun a' => wireEval body (.cons a' ρ) :=
            funext fun a' => wireEval_renameM_eq (liftRen ξ) body (fun _ v => hLift ξ g hg v (.cons a' ρ))
          exact hY (g ρ) k hk a (by rwa [hbw, Expr.renameM_eval e (fun _ v => hg v ρ)]))
        fun ρ => by have h0 := hi (g ρ); rwa [exprExtra_renameM_eq E e (fun _ v => hg v ρ)] at h0

private theorem envRen_cons {S : Sig} {Γ Δ : List (Ty S)} {a : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (x : a.denote) (ρ : Env Δ) :
    envRen (fun ⦃_⦄ v => (Var.succ (ξ v) : Var (a :: Δ) _)) (.cons x ρ) = envRen ξ ρ := by
  induction Γ with | nil => rfl | cons _ _ ih => exact congrArg (Env.cons _) (ih fun _ v => ξ (.succ v))

private theorem envRen_id {S : Sig} : ∀ {Γ : List (Ty S)} (ρ : Env Γ), envRen (fun ⦃_⦄ v => v) ρ = ρ
  | [], .nil => rfl
  | _ :: _, .cons x ρ => by dsimp only [envRen]; rw [envRen_cons (fun ⦃_⦄ v => v) x ρ, envRen_id ρ]; rfl

@[simp] private theorem envRen_wk1 {S : Sig} {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) :
    envRen (fun ⦃_⦄ (v : Var Γ _) => (Var.succ v : Var (a :: Γ) _)) (.cons x ρ) = ρ := by
  rw [envRen_cons (fun ⦃_⦄ v => v) x ρ, envRen_id]

@[simp] private theorem envRen_liftRen_wk1 {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (v : b.denote) (x : a.denote) (ρ : Env Γ) :
    envRen (liftRen (fun ⦃_⦄ (w : Var Γ _) => (Var.succ w : Var (a :: Γ) _))) (.cons v (.cons x ρ)) = .cons v ρ := by
  dsimp only [envRen, Env.get]
  change Env.cons v (envRen (fun ⦃_⦄ u => (Var.succ (Var.succ u) : Var (b :: a :: Γ) _)) (.cons v (.cons x ρ))) = .cons v ρ
  exact congrArg (Env.cons v) (by rw [envRen_cons (fun ⦃_⦄ w => (Var.succ w : Var (a :: Γ) _)) v (.cons x ρ), envRen_wk1])

private theorem hasNoIter_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), hasNoIter (reSampC f c) = hasNoIter c := by
  intro Γ t c; induction c <;> simp only [reSampC, hasNoIter, *]

private theorem niceIterC_reSampC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I) (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      niceIterC L tbl (reSampC (O := dynExtOps O) f c) = niceIterC L tbl c := by
  intro Γ t c; induction c <;> simp only [reSampC, niceIterC, hasNoIter_reSampC, *]

private theorem noLIdsC_reSampC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC (reSampC (O := dynExtOps O) f c) = noLIdsC c := by
  intro Γ t c; induction c <;> simp only [reSampC, noLIdsC, *] <;> rfl

private theorem countLIdsC_reSampC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      countLIdsC (reSampC (O := dynExtOps O) f c) = countLIdsC c := by
  intro Γ t c; induction c <;> simp only [reSampC, countLIdsC, *] <;> rfl

private theorem maxLIdsC_reSampC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      maxLIdsC (reSampC (O := dynExtOps O) f c) = maxLIdsC c := by
  intro Γ t c; induction c <;> simp only [reSampC, maxLIdsC, *] <;> rfl


theorem compXBSum_inlR_liftC_elimDynComp_of_noLIds {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T')
    (A : AnsPred (Iface.addRest (withOpQ I Emb tbl stbl) Rt))
    (hfin : GsuppFiniteAll (Iface.addRest (withOpQ I Emb tbl stbl) Rt) A)
    (E : ExtCode O) (EC : ExtCodeC O (Iface.addRest (withOpQ I Emb tbl stbl) Rt)) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC c = true → niceIterC L tbl c = true →
      ∀ (X₀ : IdentityKey → IdentityKey → Env Γ → ℕ),
        (∀ idA idB, CompXBSum A E EC (Comp.inlR (withOpQ I Emb tbl stbl) Rt (liftC I Emb tbl stbl (instDynComp L idA idB c))) (X₀ idA idB)) →
        CompXBSum A E EC (Comp.inlR (withOpQ I Emb tbl stbl) Rt (liftC I Emb tbl stbl (elimDynComp L c)))
          (fun ρ' => let p := splitIdsEnv Γ ρ'; X₀ p.1.1 p.1.2 p.2) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  let J := withOpQ I Emb tbl stbl
  have hinlR_ren : ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      {u : Ty (atomicSig ℓ Pt)} (d : Comp O (withOpQ I Emb tbl stbl) Γ₁ u),
      Comp.inlR (withOpQ I Emb tbl stbl) Rt (d.renameM ξ) = (Comp.inlR (withOpQ I Emb tbl stbl) Rt d).renameM ξ :=
    fun ξ _ d => (Computational.Proofs.WordRAM.Session.FsSimSlotBase.inlR_renameM (withOpQ I Emb tbl stbl) Rt ξ d).symm
  have hwev : ∀ {Γ₀ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (d : Comp (dynExtOps O) I Γ₀ u) (idA idB : IdentityKey) (ρ : Env Γ₀),
      gsupp (Iface.addRest J Rt) A (wireEval (Comp.inlR J Rt (liftC I Emb tbl stbl (elimDynComp L d))) (appendEnv ρ (.cons (idA, idB) .nil))) =
      gsupp (Iface.addRest J Rt) A (wireEval (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB d))) ρ) :=
    fun d idA idB ρ => by rw [gsupp_inlR_eq, gsupp_inlR_eq, wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB d ρ]
  have hwevE : ∀ {Γ₀ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps O) Γ₀ u) (idA idB : IdentityKey) (ρ : Env Γ₀),
      gsupp (Iface.addRest J Rt) A (wireEval (Comp.inlR J Rt (liftE I Emb tbl stbl (elimDynExpr L e))) (appendEnv ρ (.cons (idA, idB) .nil))) =
      gsupp (Iface.addRest J Rt) A (wireEval (Comp.inlR J Rt (liftE I Emb tbl stbl (instDynExpr L idA idB e))) ρ) :=
    fun e idA idB ρ => by rw [gsupp_inlR_eq, gsupp_inlR_eq, wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ]
  have hForall : ∀ {Γ₀ : List (Ty (atomicSig ℓ Pt))} (P : Env (Γ₀ ++ [IdsT ℓ Pt]) → Prop),
      (∀ idA idB (ρ : Env Γ₀), P (appendEnv ρ (.cons (idA, idB) .nil))) → ∀ ρ', P ρ' :=
    fun P h ρ' => by rw [eq_appendEnv_of_splitIdsEnv _ ρ']; exact h _ _ _
  have hUnren : ∀ {Γ₀ Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (d : Comp (dynExtOps O) I Γ₀ u) (hn : niceIterC L tbl d = true)
      (ξ : ∀ ⦃v⦄, Var Γ₀ v → Var Δ v) (g : Env Γ₀ → Env Δ)
      (_ : ∀ ⦃v⦄ (w : Var Γ₀ v) (ρ : Env Γ₀), (g ρ).get (ξ w) = ρ.get w)
      (idA idB : IdentityKey) {X : Env Δ → ℕ},
      CompXBSum A E EC ((Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB d))).renameM ξ) X →
      CompXBSum A E EC (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB d))) (fun ρ => X (g ρ)) :=
    fun d hn ξ g hg idA idB _ hX =>
      CompXBSum_unrenameM hfin _ (by rw [niceTreeC_inlR]; exact niceTreeC_liftC_instDynComp L I Emb tbl stbl idA idB d hn) ξ g hg hX
  intro Γ₀ t₀ c; induction c with
  | ret _ | sample _ _ | query _ _ =>
    intro hc _ X₀ hX₀; exact compXBSum_inlR_liftC_elimDynComp_of_noLIds_noIter emb I Emb tbl stbl hTbl Rt A hfin E EC _ hc rfl X₀ hX₀
  | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _ | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
    intro hc hnice X₀ hX₀; exact compXBSum_inlR_liftC_elimDynComp_of_noLIds_noIter emb I Emb tbl stbl hTbl Rt A hfin E EC _ hc hnice X₀ hX₀
  | @bind Γ u _ c k ihc ihk =>
    intro hc hnice X₀ hX₀; simp only [niceIterC, noLIdsC, Bool.and_eq_true] at hnice hc
    have hinv : ∀ idA idB, ∃ p : (Env Γ → ℕ) × (Env (u :: Γ) → ℕ),
        CompXBSum A E EC (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB c))) p.1 ∧
        CompXBSum A E EC (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB k))) p.2 ∧
        ∀ ρ, p.1 ρ ≤ X₀ idA idB ρ ∧ ∀ x ∈ gsupp (Iface.addRest J Rt) A (wireEval (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB c))) ρ), p.1 ρ + p.2 (.cons x ρ) ≤ X₀ idA idB ρ :=
      fun idA idB => by cases hX₀ idA idB with | bind _ _ Xc Xk _ h1 h2 h3 => exact ⟨(Xc, Xk), h1, h2, h3⟩
    dsimp only [elimDynComp, liftC, Comp.inlR]
    refine .bind _ _ _ _ _ (ihc hc.1 hnice.1 (fun a b => (hinv a b).choose.1) (fun a b => (hinv a b).choose_spec.1))
      (ihk hc.2 hnice.2 (fun a b => (hinv a b).choose.2) (fun a b => (hinv a b).choose_spec.2.1)) (hForall _ fun idA idB ρ => ?_)
    have hb := (hinv idA idB).choose_spec.2.2 ρ
    simp only [splitIdsEnv_appendEnv]; refine ⟨hb.1, fun x hx => ?_⟩
    rw [hwev c idA idB ρ] at hx; simp only [splitIdsEnv_cons_appendEnv]; exact hb.2 x hx
  | @ite Γ _ b c d ihc ihd =>
    intro hc hnice X₀ hX₀; simp only [niceIterC, noLIdsC, Bool.and_eq_true] at hnice hc
    have hq_all : ∀ idA idB, qFree tbl (instDynExpr L idA idB b) = qFree tbl (elimDynExpr L b) := fun idA idB => (qFree_elimDynExpr_eq L tbl hPure idA idB b).symm
    by_cases hqE : qFree tbl (elimDynExpr L b) = true
    · have hinv : ∀ idA idB, ∃ p : (Env Γ → ℕ) × (Env Γ → ℕ),
          CompXBSum A E EC (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB c))) p.1 ∧
          CompXBSum A E EC (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB d))) p.2 ∧
          ∀ ρ, exprExtra E (instDynExpr L idA idB b) ρ + (if (instDynExpr L idA idB b).eval ρ then p.1 ρ else p.2 ρ) ≤ X₀ idA idB ρ := fun idA idB => by
        have h0 := hX₀ idA idB; dsimp only [instDynComp, liftC] at h0; simp only [(hq_all idA idB).trans hqE, ↓reduceIte, Comp.inlR] at h0
        cases h0 with | ite _ _ _ Xc Xd _ h1 h2 h3 => exact ⟨(Xc, Xd), h1, h2, h3⟩
      dsimp only [elimDynComp, liftC]; simp only [hqE, ↓reduceIte, Comp.inlR]
      refine .ite _ _ _ _ _ _ (ihc hc.1.2 hnice.1 (fun a b => (hinv a b).choose.1) (fun a b => (hinv a b).choose_spec.1))
        (ihd hc.2 hnice.2 (fun a b => (hinv a b).choose.2) (fun a b => (hinv a b).choose_spec.2.1)) (hForall _ fun idA idB ρ => ?_)
      rw [splitIdsEnv_appendEnv, DynIdBase.elimDynExpr_eval L idA idB b ρ]; dsimp only
      have := exprExtra_elimDynExpr_le_of_noLIds emb E idA idB b hc.1.1 ρ; have hb := (hinv idA idB).choose_spec.2.2 ρ; split_ifs at hb ⊢ <;> omega
    · have hqEF := Bool.eq_false_iff.mpr hqE
      have hinv : ∀ idA idB, ∃ p : (Env Γ → ℕ) × (Env (.bool :: Γ) → ℕ) × (Env (.bool :: Γ) → ℕ) × (Env (.bool :: Γ) → ℕ),
          CompXBSum A E EC (Comp.inlR J Rt (liftE I Emb tbl stbl (instDynExpr L idA idB b))) p.1 ∧
          CompXBSum A E EC ((Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB c))).renameM fun _ v => .succ v) p.2.2.1 ∧
          CompXBSum A E EC ((Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB d))).renameM fun _ v => .succ v) p.2.2.2 ∧
          (∀ ρ1 : Env (.bool :: Γ), (if ρ1.get .zero then p.2.2.1 ρ1 else p.2.2.2 ρ1) ≤ p.2.1 ρ1) ∧
          (∀ ρ, p.1 ρ ≤ X₀ idA idB ρ ∧ ∀ x ∈ gsupp (Iface.addRest J Rt) A (wireEval (Comp.inlR J Rt (liftE I Emb tbl stbl (instDynExpr L idA idB b))) ρ), p.1 ρ + p.2.1 (.cons x ρ) ≤ X₀ idA idB ρ) := fun idA idB => by
        have h0 := hX₀ idA idB; dsimp only [instDynComp, liftC, Comp.wk1] at h0; simp only [(hq_all idA idB).trans hqEF, Bool.false_eq_true, ↓reduceIte, Comp.inlR, hinlR_ren] at h0
        cases h0 with | bind _ _ Xb Xk _ h1 hk hb => cases hk with | ite _ _ _ Xc Xd _ hc0 hd0 hi =>
        exact ⟨(Xb, Xk, Xc, Xd), h1, hc0, hd0, fun ρ1 => by have := hi ρ1; dsimp only [exprExtra, Expr.eval] at this; rwa [Nat.zero_add] at this, hb⟩
      dsimp only [elimDynComp, liftC, Comp.wk1]; simp only [hqEF, Bool.false_eq_true, ↓reduceIte, Comp.inlR, hinlR_ren]
      refine .bind _ _ _ (fun ρ1 => let p := splitIdsEnv (.bool :: Γ) ρ1; (hinv p.1.1 p.1.2).choose.2.1 p.2) _
        (compXBSum_inlR_liftE_elimDynExpr_of_noLIds emb I Emb tbl stbl hTbl Rt A hfin E EC b hc.1.1 (fun a b => (hinv a b).choose.1) (fun a b => (hinv a b).choose_spec.1))
        (.ite (.var .zero) _ _ _ _ _
          (FsIterSum.CompXBSum.renameM (Δ := .bool :: (Γ ++ [IdsT ℓ Pt]))
            (ihc hc.1.2 hnice.1 (fun a b ρ => (hinv a b).choose.2.2.1 (.cons true ρ))
              (fun a b => hUnren c hnice.1 (fun _ v => .succ v) (fun ρ => .cons true ρ) (fun _ _ _ => rfl) a b (hinv a b).choose_spec.2.1)) (fun _ v => .succ v))
          (FsIterSum.CompXBSum.renameM (Δ := .bool :: (Γ ++ [IdsT ℓ Pt]))
            (ihd hc.2 hnice.2 (fun a b ρ => (hinv a b).choose.2.2.2 (.cons false ρ))
              (fun a b => hUnren d hnice.2 (fun _ v => .succ v) (fun ρ => .cons false ρ) (fun _ _ _ => rfl) a b (hinv a b).choose_spec.2.2.1)) (fun _ v => .succ v))
          fun ρ1 => by
            cases ρ1 with | cons bv ρ' =>
              revert ρ'; refine hForall _ fun idA idB ρ => ?_
              have hi := (hinv idA idB).choose_spec.2.2.2.1 (.cons bv ρ)
              rw [splitIdsEnv_cons_appendEnv]; cases bv <;> (dsimp only [exprExtra, Expr.eval, Env.get] at hi ⊢; rw [Nat.zero_add, envRen_wk1, splitIdsEnv_appendEnv]; exact hi))
        (hForall _ fun idA idB ρ => ?_)
      have hb := (hinv idA idB).choose_spec.2.2.2.2 ρ; simp only [splitIdsEnv_appendEnv]
      refine ⟨hb.1, fun bv hbv => ?_⟩; rw [hwevE b idA idB ρ] at hbv; simp only [splitIdsEnv_cons_appendEnv]; exact hb.2 bv hbv
  | @caseOpt Γ a _ e n s ihn ihs =>
    intro hc hnice X₀ hX₀; simp only [niceIterC, noLIdsC, Bool.and_eq_true] at hnice hc
    have hq_all : ∀ idA idB, qFree tbl (instDynExpr L idA idB e) = qFree tbl (elimDynExpr L e) := fun idA idB => (qFree_elimDynExpr_eq L tbl hPure idA idB e).symm
    by_cases hqE : qFree tbl (elimDynExpr L e) = true
    · have hinv : ∀ idA idB, ∃ p : (Env Γ → ℕ) × (Env (a :: Γ) → ℕ),
          CompXBSum A E EC (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB n))) p.1 ∧
          CompXBSum A E EC (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB s))) p.2 ∧
          ∀ ρ, exprExtra E (instDynExpr L idA idB e) ρ + Option.elim ((instDynExpr L idA idB e).eval ρ) (p.1 ρ) (fun v => p.2 (.cons v ρ)) ≤ X₀ idA idB ρ := fun idA idB => by
        have h0 := hX₀ idA idB; dsimp only [instDynComp, liftC] at h0; simp only [(hq_all idA idB).trans hqE, ↓reduceIte, Comp.inlR] at h0
        cases h0 with | caseOpt _ _ _ Xn Xs _ h1 h2 h3 => exact ⟨(Xn, Xs), h1, h2, h3⟩
      dsimp only [elimDynComp, liftC]; simp only [hqE, ↓reduceIte, Comp.inlR]
      refine .caseOpt _ _ _ _ _ _ (ihn hc.1.2 hnice.1 (fun x y => (hinv x y).choose.1) (fun x y => (hinv x y).choose_spec.1))
        (ihs hc.2 hnice.2 (fun x y => (hinv x y).choose.2) (fun x y => (hinv x y).choose_spec.2.1)) (hForall _ fun idA idB ρ => ?_)
      rw [splitIdsEnv_appendEnv, DynIdBase.elimDynExpr_eval L idA idB e ρ]
      have := exprExtra_elimDynExpr_le_of_noLIds emb E idA idB e hc.1.1 ρ; have hb := (hinv idA idB).choose_spec.2.2 ρ
      rcases hEv : (instDynExpr L idA idB e).eval ρ with _ | v <;> (rw [hEv] at hb; simp only [Option.elim_none, Option.elim_some, splitIdsEnv_cons_appendEnv] at hb ⊢; omega)
    · have hqEF := Bool.eq_false_iff.mpr hqE
      have hinv : ∀ idA idB, ∃ p : (Env Γ → ℕ) × (Env (.opt a :: Γ) → ℕ) × (Env (.opt a :: Γ) → ℕ) × (Env (a :: .opt a :: Γ) → ℕ),
          CompXBSum A E EC (Comp.inlR J Rt (liftE I Emb tbl stbl (instDynExpr L idA idB e))) p.1 ∧
          CompXBSum A E EC ((Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB n))).renameM fun _ v => .succ v) p.2.2.1 ∧
          CompXBSum A E EC ((Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB s))).renameM (liftRen fun _ v => .succ v)) p.2.2.2 ∧
          (∀ ρ1 : Env (.opt a :: Γ), Option.elim (ρ1.get .zero) (p.2.2.1 ρ1) (fun v => p.2.2.2 (.cons v ρ1)) ≤ p.2.1 ρ1) ∧
          (∀ ρ, p.1 ρ ≤ X₀ idA idB ρ ∧ ∀ x ∈ gsupp (Iface.addRest J Rt) A (wireEval (Comp.inlR J Rt (liftE I Emb tbl stbl (instDynExpr L idA idB e))) ρ), p.1 ρ + p.2.1 (.cons x ρ) ≤ X₀ idA idB ρ) := fun idA idB => by
        have h0 := hX₀ idA idB; dsimp only [instDynComp, liftC, Comp.wk1] at h0; simp only [(hq_all idA idB).trans hqEF, Bool.false_eq_true, ↓reduceIte, Comp.inlR, hinlR_ren] at h0
        cases h0 with | bind _ _ Xe Xk _ h1 hk hb => cases hk with | caseOpt _ _ _ Xn Xs _ hn0 hs0 hi =>
        exact ⟨(Xe, Xk, Xn, Xs), h1, hn0, hs0, fun ρ1 => by have := hi ρ1; dsimp only [exprExtra, Expr.eval] at this; rwa [Nat.zero_add] at this, hb⟩
      dsimp only [elimDynComp, liftC, Comp.wk1]; simp only [hqEF, Bool.false_eq_true, ↓reduceIte, Comp.inlR, hinlR_ren]
      refine .bind _ _ _ (fun ρ1 => let p := splitIdsEnv (.opt a :: Γ) ρ1; (hinv p.1.1 p.1.2).choose.2.1 p.2) _
        (compXBSum_inlR_liftE_elimDynExpr_of_noLIds emb I Emb tbl stbl hTbl Rt A hfin E EC e hc.1.1 (fun x y => (hinv x y).choose.1) (fun x y => (hinv x y).choose_spec.1))
        (.caseOpt (.var .zero) _ _ _ _ _
          (FsIterSum.CompXBSum.renameM (Δ := .opt a :: (Γ ++ [IdsT ℓ Pt]))
            (ihn hc.1.2 hnice.1 (fun x y ρ => (hinv x y).choose.2.2.1 (.cons none ρ))
              (fun x y => hUnren n hnice.1 (fun _ v => .succ v) (fun ρ => .cons none ρ) (fun _ _ _ => rfl) x y (hinv x y).choose_spec.2.1)) (fun _ v => .succ v))
          (FsIterSum.CompXBSum.renameM (Δ := a :: .opt a :: (Γ ++ [IdsT ℓ Pt]))
            (ihs hc.2 hnice.2 (fun x y ρ1 => (hinv x y).choose.2.2.2 (.cons (ρ1.get .zero) (.cons (some (ρ1.get .zero)) (envTail ρ1))))
              (fun x y => hUnren s hnice.2 (liftRen fun _ v => .succ v) (fun ρ1 => .cons (ρ1.get .zero) (.cons (some (ρ1.get .zero)) (envTail ρ1)))
                (fun _ v ρ1 => by cases ρ1 with | cons _ _ => cases v <;> rfl) x y (hinv x y).choose_spec.2.2.1)) (liftRen fun _ v => .succ v))
          fun ρ1 => by
            cases ρ1 with | cons ov ρ' =>
              revert ρ'; refine hForall _ fun idA idB ρ => ?_
              have hi := (hinv idA idB).choose_spec.2.2.2.1 (.cons ov ρ)
              rw [splitIdsEnv_cons_appendEnv]; dsimp only [exprExtra, Expr.eval, env_get_zero] at hi ⊢; rw [Nat.zero_add]
              cases ov with
              | none => dsimp only [Option.elim_none] at hi ⊢; rw [envRen_wk1, splitIdsEnv_appendEnv]; exact hi
              | some v => dsimp only [Option.elim_some] at hi ⊢; rw [envRen_liftRen_wk1, splitIdsEnv_cons_appendEnv]; exact hi)
        (hForall _ fun idA idB ρ => ?_)
      have hb := (hinv idA idB).choose_spec.2.2.2.2 ρ; simp only [splitIdsEnv_appendEnv]
      refine ⟨hb.1, fun ov hov => ?_⟩; rw [hwevE e idA idB ρ] at hov; simp only [splitIdsEnv_cons_appendEnv]; exact hb.2 ov hov
  | @caseSum Γ a b _ e l r ihl ihr =>
    intro hc hnice X₀ hX₀; simp only [niceIterC, noLIdsC, Bool.and_eq_true] at hnice hc
    have hq_all : ∀ idA idB, qFree tbl (instDynExpr L idA idB e) = qFree tbl (elimDynExpr L e) := fun idA idB => (qFree_elimDynExpr_eq L tbl hPure idA idB e).symm
    by_cases hqE : qFree tbl (elimDynExpr L e) = true
    · have hinv : ∀ idA idB, ∃ p : (Env (a :: Γ) → ℕ) × (Env (b :: Γ) → ℕ),
          CompXBSum A E EC (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB l))) p.1 ∧
          CompXBSum A E EC (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB r))) p.2 ∧
          ∀ ρ, exprExtra E (instDynExpr L idA idB e) ρ + Sum.elim (fun a => p.1 (.cons a ρ)) (fun b => p.2 (.cons b ρ)) ((instDynExpr L idA idB e).eval ρ) ≤ X₀ idA idB ρ := fun idA idB => by
        have h0 := hX₀ idA idB; dsimp only [instDynComp, liftC] at h0; simp only [(hq_all idA idB).trans hqE, ↓reduceIte, Comp.inlR] at h0
        cases h0 with | caseSum _ _ _ Xl Xr _ h1 h2 h3 => exact ⟨(Xl, Xr), h1, h2, h3⟩
      dsimp only [elimDynComp, liftC]; simp only [hqE, ↓reduceIte, Comp.inlR]
      refine .caseSum _ _ _ _ _ _ (ihl hc.1.2 hnice.1 (fun x y => (hinv x y).choose.1) (fun x y => (hinv x y).choose_spec.1))
        (ihr hc.2 hnice.2 (fun x y => (hinv x y).choose.2) (fun x y => (hinv x y).choose_spec.2.1)) (hForall _ fun idA idB ρ => ?_)
      rw [splitIdsEnv_appendEnv, DynIdBase.elimDynExpr_eval L idA idB e ρ]
      have := exprExtra_elimDynExpr_le_of_noLIds emb E idA idB e hc.1.1 ρ; have hb := (hinv idA idB).choose_spec.2.2 ρ
      rcases hEv : (instDynExpr L idA idB e).eval ρ with va | vb <;> (rw [hEv] at hb; simp only [Sum.elim_inl, Sum.elim_inr, splitIdsEnv_cons_appendEnv] at hb ⊢; omega)
    · have hqEF := Bool.eq_false_iff.mpr hqE
      have hinv : ∀ idA idB, ∃ p : (Env Γ → ℕ) × (Env (.sum a b :: Γ) → ℕ) × (Env (a :: .sum a b :: Γ) → ℕ) × (Env (b :: .sum a b :: Γ) → ℕ),
          CompXBSum A E EC (Comp.inlR J Rt (liftE I Emb tbl stbl (instDynExpr L idA idB e))) p.1 ∧
          CompXBSum A E EC ((Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB l))).renameM (liftRen fun _ v => .succ v)) p.2.2.1 ∧
          CompXBSum A E EC ((Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB r))).renameM (liftRen fun _ v => .succ v)) p.2.2.2 ∧
          (∀ ρ1 : Env (.sum a b :: Γ), Sum.elim (fun a => p.2.2.1 (.cons a ρ1)) (fun b => p.2.2.2 (.cons b ρ1)) (ρ1.get .zero) ≤ p.2.1 ρ1) ∧
          (∀ ρ, p.1 ρ ≤ X₀ idA idB ρ ∧ ∀ x ∈ gsupp (Iface.addRest J Rt) A (wireEval (Comp.inlR J Rt (liftE I Emb tbl stbl (instDynExpr L idA idB e))) ρ), p.1 ρ + p.2.1 (.cons x ρ) ≤ X₀ idA idB ρ) := fun idA idB => by
        have h0 := hX₀ idA idB; dsimp only [instDynComp, liftC] at h0; simp only [(hq_all idA idB).trans hqEF, Bool.false_eq_true, ↓reduceIte, Comp.inlR, hinlR_ren] at h0
        cases h0 with | bind _ _ Xe Xk _ h1 hk hb => cases hk with | caseSum _ _ _ Xl Xr _ hl0 hr0 hi =>
        exact ⟨(Xe, Xk, Xl, Xr), h1, hl0, hr0, fun ρ1 => by have := hi ρ1; dsimp only [exprExtra, Expr.eval] at this; rwa [Nat.zero_add] at this, hb⟩
      dsimp only [elimDynComp, liftC]; simp only [hqEF, Bool.false_eq_true, ↓reduceIte, Comp.inlR, hinlR_ren]
      refine .bind _ _ _ (fun ρ1 => let p := splitIdsEnv (.sum a b :: Γ) ρ1; (hinv p.1.1 p.1.2).choose.2.1 p.2) _
        (compXBSum_inlR_liftE_elimDynExpr_of_noLIds emb I Emb tbl stbl hTbl Rt A hfin E EC e hc.1.1 (fun x y => (hinv x y).choose.1) (fun x y => (hinv x y).choose_spec.1))
        (.caseSum (.var .zero) _ _ _ _ _
          (FsIterSum.CompXBSum.renameM (Δ := a :: .sum a b :: (Γ ++ [IdsT ℓ Pt]))
            (ihl hc.1.2 hnice.1 (fun x y ρ1 => (hinv x y).choose.2.2.1 (.cons (ρ1.get .zero) (.cons (Sum.inl (ρ1.get .zero)) (envTail ρ1))))
              (fun x y => hUnren l hnice.1 (liftRen fun _ v => .succ v) (fun ρ1 => .cons (ρ1.get .zero) (.cons (Sum.inl (ρ1.get .zero)) (envTail ρ1)))
                (fun _ v ρ1 => by cases ρ1 with | cons _ _ => cases v <;> rfl) x y (hinv x y).choose_spec.2.1)) (liftRen fun _ v => .succ v))
          (FsIterSum.CompXBSum.renameM (Δ := b :: .sum a b :: (Γ ++ [IdsT ℓ Pt]))
            (ihr hc.2 hnice.2 (fun x y ρ1 => (hinv x y).choose.2.2.2 (.cons (ρ1.get .zero) (.cons (Sum.inr (ρ1.get .zero)) (envTail ρ1))))
              (fun x y => hUnren r hnice.2 (liftRen fun _ v => .succ v) (fun ρ1 => .cons (ρ1.get .zero) (.cons (Sum.inr (ρ1.get .zero)) (envTail ρ1)))
                (fun _ v ρ1 => by cases ρ1 with | cons _ _ => cases v <;> rfl) x y (hinv x y).choose_spec.2.2.1)) (liftRen fun _ v => .succ v))
          fun ρ1 => by
            cases ρ1 with | cons sv ρ' =>
              revert ρ'; refine hForall _ fun idA idB ρ => ?_
              have hi := (hinv idA idB).choose_spec.2.2.2.1 (.cons sv ρ)
              rw [splitIdsEnv_cons_appendEnv]; dsimp only [exprExtra, Expr.eval, env_get_zero] at hi ⊢; rw [Nat.zero_add]
              cases sv <;> (dsimp only [Sum.elim_inl, Sum.elim_inr] at hi ⊢; rw [envRen_liftRen_wk1, splitIdsEnv_cons_appendEnv]; exact hi))
        (hForall _ fun idA idB ρ => ?_)
      have hb := (hinv idA idB).choose_spec.2.2.2.2 ρ; simp only [splitIdsEnv_appendEnv]
      refine ⟨hb.1, fun sv hsv => ?_⟩; rw [hwevE e idA idB ρ] at hsv; simp only [splitIdsEnv_cons_appendEnv]; exact hb.2 sv hsv
  | @iter Γ t n e body ihb =>
    intro hc hnice X₀ hX₀; simp only [niceIterC, noLIdsC, Bool.and_eq_true] at hnice hc
    have hqI : ∀ idA idB, qFree tbl (instDynExpr L idA idB e) = true := fun idA idB => (qFree_elimDynExpr_eq L tbl hPure idA idB e).symm.trans hnice.1
    have hinv : ∀ idA idB, ∃ p : (Env (t :: Γ) → ℕ) × (ℕ → Env Γ → ℕ),
        CompXBSum A E EC (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB body))) p.1 ∧
        (∀ ρ k, k < n → ∀ a ∈ gsupp (Iface.addRest J Rt) A (iterM (fun a' => wireEval (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB body))) (.cons a' ρ)) k ((instDynExpr L idA idB e).eval ρ)), p.1 (.cons a ρ) ≤ p.2 k ρ) ∧
        (∀ ρ, exprExtra E (instDynExpr L idA idB e) ρ + iterSum (fun k => p.2 k ρ) n ≤ X₀ idA idB ρ) := fun idA idB => by
      have h0 := hX₀ idA idB; dsimp only [instDynComp, liftC] at h0; simp only [hqI idA idB, ↓reduceIte, Comp.inlR] at h0
      cases h0 with | iterSum _ _ _ Xb Y _ hb hY hi => exact ⟨(Xb, Y), hb, hY, hi⟩
    have hiter_gsupp : ∀ (idA idB : IdentityKey) (ρ : Env Γ) (k : ℕ),
        gsupp (Iface.addRest J Rt) A (iterM (fun a' => wireEval (Comp.inlR J Rt (liftC I Emb tbl stbl (elimDynComp L body))) (.cons a' (appendEnv ρ (.cons (idA, idB) .nil)))) k ((elimDynExpr L e).eval (appendEnv ρ (.cons (idA, idB) .nil)))) =
        gsupp (Iface.addRest J Rt) A (iterM (fun a' => wireEval (Comp.inlR J Rt (liftC I Emb tbl stbl (instDynComp L idA idB body))) (.cons a' ρ)) k ((instDynExpr L idA idB e).eval ρ)) := fun idA idB ρ k => by
      rw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; generalize (instDynExpr L idA idB e).eval ρ = x0
      induction k generalizing x0 with | zero => rfl | succ k ihk =>
        simp only [iterM]; ext b; rw [mem_gsupp_bind_local, mem_gsupp_bind_local]
        exact exists_congr fun a => by rw [cons_appendEnv, hwev body idA idB (.cons x0 ρ), ihk a]
    dsimp only [elimDynComp, liftC]; simp only [hnice.1, ↓reduceIte, Comp.inlR]
    refine .iterSum n _ _ _ (fun k ρ' => let p := splitIdsEnv Γ ρ'; (hinv p.1.1 p.1.2).choose.2 k p.2) _
      (ihb hc.2 hnice.2 (fun a b => (hinv a b).choose.1) (fun a b => (hinv a b).choose_spec.1))
      (hForall _ fun idA idB ρ k hk a ha => by rw [hiter_gsupp idA idB ρ k] at ha; simp only [splitIdsEnv_cons_appendEnv, splitIdsEnv_appendEnv]; exact (hinv idA idB).choose_spec.2.1 ρ k hk a ha)
      (hForall _ fun idA idB ρ => by
        simp only [splitIdsEnv_appendEnv]
        have := exprExtra_elimDynExpr_le_of_noLIds emb E idA idB e hc.1 ρ; have := (hinv idA idB).choose_spec.2.2 ρ; omega)


/-! ### §2B.3 `cDepth`, `noLIdsC`, `niceIterC` for FS Macro Bundles & Generic Phase Transfer -/

section FsPhaseTransfer

theorem eDepth_le_exprNodes {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), eDepth e ≤ exprNodes e := by
  intro Γ t e; induction e <;> simp only [eDepth, exprNodes] <;> omega

@[simp] private theorem noLIdsE_liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t), noLIdsE (liftStaticE e) = true := by
  intro Γ t e; induction e <;> simp [liftStaticE, noLIdsE, *]

@[simp] theorem noLIdsC_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t), noLIdsC (liftStaticC c) = true := by
  intro Γ t c; induction c <;> simp [liftStaticC, noLIdsC, noLIdsE_liftStaticE, *]

@[simp] private theorem noLIdsE_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps O) Γ t), noLIdsE (e.renameM ξ) = noLIdsE e := by
  intro Γ Δ ξ t e; induction e generalizing Δ with
  | op o a ih => rcases o with _ | (_ | _) <;> simp [Expr.renameM, noLIdsE, ih]
  | _ => simp [Expr.renameM, noLIdsE, *]

@[simp] private theorem noLIdsC_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps O) I Γ t), noLIdsC (c.renameM ξ) = noLIdsC c := by
  intro Γ Δ ξ t c; induction c generalizing Δ <;> simp [Comp.renameM, noLIdsC, noLIdsE_renameM, *]

@[expose] def srcOpCheckE {S : Sig} {O : Ops S} (p : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => srcOpCheckE p a
  | _, _, .op o a => p o && srcOpCheckE p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b | _, _, .letE a b => srcOpCheckE p a && srcOpCheckE p b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .foldrB _ c a b | _, _, .tset c a b => srcOpCheckE p c && srcOpCheckE p a && srcOpCheckE p b

@[expose] def srcOpCheckC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (p : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => srcOpCheckE p e
  | _, _, .bind c k => srcOpCheckC p c && srcOpCheckC p k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => srcOpCheckE p b && srcOpCheckC p c && srcOpCheckC p d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => srcOpCheckE p e && srcOpCheckC p b
  | _, _, .consumeFirstM _ l b mk => srcOpCheckE p l && srcOpCheckC p b && srcOpCheckE p mk
  | _, _, .foldM _ l z b => srcOpCheckE p l && srcOpCheckE p z && srcOpCheckC p b

theorem noLIdsE_compilePureExpr_of_check {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (p : O₁.Op → Bool)
    (hp : ∀ o, p o = true → noLIdsE (M.opMacro o) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      srcOpCheckE p e = true → noLIdsE (compilePureExpr M e) = true := by
  intro Γ t e he; induction e with
  | op o a iha => simp only [srcOpCheckE, Bool.and_eq_true] at he; dsimp only [compilePureExpr, Expr.wkTop1, noLIdsE]; rw [noLIdsE_renameM, iha he.2, hp o he.1]; rfl
  | _ => simp_all [srcOpCheckE, compilePureExpr, noLIdsE]

theorem noLIdsC_compilePureComp_of_check {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (p : O₁.Op → Bool)
    (hp : ∀ o, p o = true → noLIdsE (M.opMacro o) = true)
    (hs : ∀ s, noLIdsC (M.sampMacro s) = true) (hq : ∀ g, noLIdsC (M.queryMacro g) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      srcOpCheckC p c = true → noLIdsC (compilePureComp M c) = true := by
  intro Γ t c hc; induction c <;> simp_all [srcOpCheckC, compilePureComp, compWkTop1, noLIdsC, noLIdsC_renameM, noLIdsE_compilePureExpr_of_check M p hp]

private theorem qFree_renameM_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro Γ Δ ξ t e; induction e generalizing Δ <;> simp [Expr.renameM, qFree, *]

private theorem niceIterC_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T} (tbl : OpQTbl O T')
    (hPure : ∀ p, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true) :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps O) I Γ t), niceIterC L tbl (c.renameM ξ) = niceIterC L tbl c := by
  intro Γ Δ ξ t c; induction c generalizing Δ with
  | iter n e b ihb =>
    have hq : qFree tbl (elimDynExpr L (e.renameM ξ)) = qFree tbl (elimDynExpr L e) := by
      rw [qFree_elimDynExpr_eq L tbl hPure defaultIdKey defaultIdKey (e.renameM ξ),
          qFree_elimDynExpr_eq L tbl hPure defaultIdKey defaultIdKey e, instDynExpr_renameM, qFree_renameM_eq]
    simp only [Comp.renameM, niceIterC, hq, ihb (liftRen ξ)]
  | _ => simp only [Comp.renameM, niceIterC, hasNoIter_renameM, *]

@[expose] def srcNiceIterC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => srcNiceIterC c && srcNiceIterC k
  | _, _, .iter _ e b => exprNoOp e && srcNiceIterC b
  | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => false

private theorem qFree_elimDynExpr_compilePureExpr_of_exprNoOp {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O₂) {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (tbl : OpQTbl O₂ T') :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprNoOp e = true → qFree tbl (elimDynExpr L (compilePureExpr M e)) = true := by
  intro Γ t e he; induction e <;> simp_all [exprNoOp, compilePureExpr, elimDynExpr, qFree]

theorem niceIterC_compilePureComp_of_srcNiceIter {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O₂) {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (tbl : OpQTbl O₂ T')
    (hPure : ∀ p, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hsNice : ∀ s, niceIterC L tbl (M.sampMacro s) = true) (hqNice : ∀ g, niceIterC L tbl (M.queryMacro g) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      srcNiceIterC c = true → niceIterC L tbl (compilePureComp M c) = true := by
  intro Γ t c hc; induction c with
  | ret _ => rfl
  | sample s _ => dsimp only [compilePureComp, compWkTop1, niceIterC]; rw [niceIterC_renameM L tbl hPure, hsNice s]; rfl
  | query g _ => dsimp only [compilePureComp, compWkTop1, niceIterC]; rw [niceIterC_renameM L tbl hPure, hqNice g]; rfl
  | iter _ e body ih => simp_all [srcNiceIterC, compilePureComp, niceIterC, qFree_elimDynExpr_compilePureExpr_of_exprNoOp L M tbl]
  | _ => simp_all [srcNiceIterC, compilePureComp, niceIterC]

private theorem noLIdsE_aeadKEncExprExt {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (aeadKEncExprExt ℓ C encT) = true := by
  dsimp only [aeadKEncExprExt, dynPartyIdKeyE, dynIdKeyE, noLIdsE]; simp only [noLIdsE_liftStaticE, Bool.and_self]

private theorem noLIdsE_aeadKDecExprExt {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (aeadKDecExprExt ℓ C encT) = true := by
  dsimp only [aeadKDecExprExt, dynPartyIdKeyE, dynIdKeyE, noLIdsE]; simp only [noLIdsE_liftStaticE, Bool.and_self]

private theorem noLIdsE_aeadREncExprExt {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (aeadREncExprExt ℓ C encT) = true := by
  dsimp only [aeadREncExprExt, noLIdsE]; simp only [noLIdsE_liftStaticE, noLIdsE_renameM, noLIdsE_aeadKEncExprExt, Bool.and_self]

private theorem noLIdsE_aeadRDecExprExt {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (aeadRDecExprExt ℓ C encT) = true := by
  dsimp only [aeadRDecExprExt, noLIdsE]; simp only [noLIdsE_liftStaticE, noLIdsE_renameM, noLIdsE_aeadKDecExprExt, Bool.and_self]

theorem noLIdsE_hybOpMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) :
    ∀ o, noLIdsE (hybOpMacroExt (Pt := Pt) ℓ C encT o) = true
  | .inl .unit => noLIdsE_liftStaticE _
  | .inr .enc => noLIdsE_aeadREncExprExt C encT
  | .inr .dec => noLIdsE_aeadRDecExprExt C encT
  | .inr .saltOf | .inr .eqSalt => rfl
  | .inr .eqAD | .inr .eqM | .inr .eqC => noLIdsE_liftStaticE _

@[expose] def swNoIdsOf :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → Bool
  | .inr (.inr .idsOf) => false
  | _ => true

theorem noLIdsE_swOpMacroExt_of_noIdsOf {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) :
    ∀ o, swNoIdsOf o = true → noLIdsE (swOpMacroExt (Pt := Pt) ℓ C encT o) = true
  | .inl .enc, _ => noLIdsE_aeadKEncExprExt C encT
  | .inl .dec, _ => noLIdsE_aeadKDecExprExt C encT
  | .inr (.inl .enc), _ => noLIdsE_aeadREncExprExt C encT
  | .inr (.inl .dec), _ => noLIdsE_aeadRDecExprExt C encT
  | .inr (.inr .idsOf), h => Bool.noConfusion h
  | .inl .saltOf, _ | .inl .eqAD, _ | .inl .eqM, _ | .inl .eqC, _ | .inl .eqSalt, _
  | .inr (.inl .saltOf), _ | .inr (.inl .eqAD), _ | .inr (.inl .eqM), _ | .inr (.inl .eqC), _ | .inr (.inl .eqSalt), _
  | .inr (.inr .hdrOf), _ | .inr (.inr .eqHdr), _ | .inr (.inr .fitPlainOp), _ => noLIdsE_liftStaticE _

private theorem hasNoIter_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t), hasNoIter (liftStaticC c) = hasNoIter c := by
  intro Γ t c; induction c <;> simp only [liftStaticC, hasNoIter, *]

private theorem niceIterC_liftStaticC_of_noIter {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T} (tbl : OpQTbl O T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) (hc : hasNoIter c = true) :
    niceIterC L tbl (liftStaticC c) = true := niceIterC_of_hasNoIter L tbl _ ((hasNoIter_liftStaticC c).trans hc)

private theorem niceIterC_sampleIdealComp_liftStatic {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T}
    (tbl : OpQTbl (atomicFsOps ℓ Pt C encT) T') (hTbl : ∀ p, (tbl (.inl p)).isSome = false)
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ (Γ : List (Ty (atomicSig ℓ Pt))) b, hasNoIter (sampU (Γ := Γ) b) = true) :
    niceIterC (pureOpLiftFs ℓ Pt C encT) tbl (liftStaticC (sampleIdealComp ℓ Pt C encT sampU)) = true := by
  dsimp only [sampleIdealComp, sampleU64Comp, liftStaticC, niceIterC, opPure, liftStaticE, elimDynExpr, pureOpLiftFs, qFree]
  rw [hTbl (.bytesLit 32 [])]; simp only [niceIterC_liftStaticC_of_noIter _ _ _ (hU _ .bv128), Bool.not_false, Bool.and_self]

theorem hybMacroBundlesExt_niceIter {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) :
    (∀ s, niceIterC (pureOpLiftFs ℓ Pt C encT) (fsTblCoin ℓ Pt C encT) ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = true) ∧
    (∀ g, niceIterC (pureOpLiftFs ℓ Pt C encT) (fsTblCoin ℓ Pt C encT) ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = true) ∧
    (∀ s, niceIterC (pureOpLiftFs ℓ Pt C encT) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = true) ∧
    (∀ g, niceIterC (pureOpLiftFs ℓ Pt C encT) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = true) :=
  ⟨by rintro ((e | ⟨⟩) | (_ | _ | ⟨_ | _⟩))
      · exact nomatch e
      · exact niceIterC_sampleIdealComp_liftStatic C encT _ (fun _ => rfl) (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit) (fun _ _ => rfl)
      all_goals rfl,
   (fun g => nomatch g),
   by rintro (⟨⟩ | (_ | _ | ⟨_ | _⟩))
      · exact niceIterC_sampleIdealComp_liftStatic C encT _ (fun _ => rfl) (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit) (fun _ _ => rfl)
      all_goals rfl,
   by rintro (_ | _) <;> rfl⟩

theorem swMacroBundlesExt_niceIter {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) :
    (∀ s, niceIterC (pureOpLiftFs ℓ Pt C encT) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = true) ∧
    (∀ g, niceIterC (pureOpLiftFs ℓ Pt C encT) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = true) ∧
    (∀ s, niceIterC (pureOpLiftFs ℓ Pt C encT) (fsTblAdv ℓ Pt C encT SaltPrfG) ((lSaltMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = true) ∧
    (∀ g, niceIterC (pureOpLiftFs ℓ Pt C encT) (fsTblAdv ℓ Pt C encT SaltPrfG) ((lSaltMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = true) :=
  ⟨by rintro (⟨⟩ | (_ | _ | ⟨_ | _⟩))
      · exact niceIterC_sampleIdealComp_liftStatic C encT _ (fun _ => rfl) (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit) (fun _ _ => rfl)
      · rfl
      · rfl
      · rfl
      · exact niceIterC_liftStaticC_of_noIter _ _ _ rfl,
   by rintro (_ | _) <;> rfl,
   by rintro ((e | ⟨⟩) | (_ | _ | e))
      · exact nomatch e
      · exact niceIterC_sampleIdealComp_liftStatic C encT _ (fun _ => rfl) (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit) (fun _ _ => rfl)
      · rfl
      · rfl
      · exact (nomatch e),
   by rintro ⟨⟩; rfl⟩

/-! #### Generic Lifted Phase-Wrapper Transfer (`liftPadC` across `elimDynRed` & `elimDynRed2`) -/

@[expose] def liftPadC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (Rt : RestQ (atomicSig ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O I Γ t) :
    Comp O (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt) Γ t :=
  Comp.inlR (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt
    (liftC (reSampI I f) Emb tbl (noStbl (reSampI I f)) (reSampC f c))

private theorem liftPadC_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (Rt : RestQ (atomicSig ℓ Pt) T')
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    liftPadC I f Emb tbl Rt (c.renameM ξ) = (liftPadC I f Emb tbl Rt c).renameM ξ := by
  dsimp only [liftPadC]
  rw [reSampC_renameM,
    Computational.Proofs.WordRAM.Session.SpkSessOKLib.liftC_renameM_eq
      (reSampI I f) Emb tbl (noStbl (reSampI I f)) (reSampC f c) ξ,
    (Computational.Proofs.WordRAM.Session.FsSimSlotBase.inlR_renameM _ Rt ξ _).symm]

@[simp] private theorem liftPadC_bind {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (Rt : RestQ (atomicSig ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)}
    (c : Comp O I Γ u) (k : Comp O I (u :: Γ) v) :
    liftPadC I f Emb tbl Rt (.bind c k) =
      .bind (liftPadC I f Emb tbl Rt c) (liftPadC I f Emb tbl Rt k) := rfl

theorem wireEval_liftPadC_elimDynComp_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T')
    (A : AnsPred (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
    (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ) :
    gsupp _ A (wireEval (liftPadC I f Emb tbl Rt (elimDynComp L c))
        (appendEnv ρ (.cons (idA, idB) .nil))) =
      gsupp _ A (wireEval (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) ρ) := by
  dsimp only [liftPadC]
  rw [reSampC_elimDynComp, reSampC_instDynComp, gsupp_inlR_eq, gsupp_inlR_eq,
    wireEval_liftC_elimDynComp_eq emb (reSampI I f) Emb tbl (noStbl (reSampI I f)) hTbl idA idB
      (reSampC f c) ρ]

theorem compFitsW_liftPadC_elimDynComp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    (hWin : RAMWordWindow w)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T')
    (A : AnsPred (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
    (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ)
    (hStat : compFitsW w (aEnc ℓ Pt) A
      (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) ρ) :
    compFitsW w (aEnc ℓ Pt) A
      (liftPadC I f Emb tbl Rt (elimDynComp L c))
      (appendEnv ρ (.cons (idA, idB) .nil)) := by
  dsimp only [liftPadC] at hStat ⊢
  rw [reSampC_elimDynComp]
  rw [reSampC_instDynComp] at hStat
  rw [compFitsW_inlR_iff] at hStat ⊢
  exact compFitsW_liftC_elimDynComp emb hWin (reSampI I f) Emb tbl (noStbl (reSampI I f))
    hTbl _ idA idB (reSampC f c) ρ hStat

theorem compXBSum_liftPadC_elimDynComp_of_noLIds {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T')
    (A : AnsPred (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
    (hfin : GsuppFiniteAll _ A)
    (E : ExtCode O) (EC : ExtCodeC O _)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (hc : noLIdsC c = true) (hnice : niceIterC L tbl c = true)
    (X₀ : IdentityKey → IdentityKey → Env Γ → ℕ)
    (hX₀ : ∀ idA idB, CompXBSum A E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c))
      (X₀ idA idB)) :
    CompXBSum A E EC (liftPadC I f Emb tbl Rt (elimDynComp L c))
      (fun ρ' => let p := splitIdsEnv Γ ρ'; X₀ p.1.1 p.1.2 p.2) := by
  dsimp only [liftPadC]
  rw [reSampC_elimDynComp]
  refine compXBSum_inlR_liftC_elimDynComp_of_noLIds emb (reSampI I f) Emb tbl
    (noStbl (reSampI I f)) hTbl Rt A hfin E EC (reSampC f c)
    ((noLIdsC_reSampC f c).trans hc) ((niceIterC_reSampC L f tbl c).trans hnice) X₀
    fun idA idB => ?_
  rw [← reSampC_instDynComp]
  exact hX₀ idA idB

theorem cDepth_liftPadC_elimDynComp_le_of_noLIds {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T') (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (hc : noLIdsC c = true) :
    cDepth (liftPadC I f Emb tbl Rt (elimDynComp L c)) ≤
      cDepth (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) := by
  dsimp only [liftPadC]
  rw [cDepth_inlR, cDepth_inlR, reSampC_elimDynComp, reSampC_instDynComp]
  exact cDepth_liftC_elimDynComp_le_of_noLIds emb (reSampI I f) Emb tbl (noStbl (reSampI I f))
    hTbl idA idB (reSampC f c) ((noLIdsC_reSampC f c).trans hc)

theorem compNodes_liftPadC_elimDynComp_le_two_mul {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T') (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) :
    compNodes (liftPadC I f Emb tbl Rt (elimDynComp L c)) ≤
      2 * compNodes (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 16 * countLIdsC c := by
  dsimp only [liftPadC]
  rw [compNodes_inlR, compNodes_inlR, reSampC_elimDynComp, reSampC_instDynComp,
    ← countLIdsC_reSampC f c]
  exact compNodes_liftC_elimDynComp_le_two_mul emb (reSampI I f) Emb tbl (noStbl (reSampI I f))
    hTbl idA idB (reSampC f c)

theorem cost_liftPadC_elimDynComp_le {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T') (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) :
    (liftPadC I f Emb tbl Rt (elimDynComp L c)).cost ≤
      (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)).cost + 12 * maxLIdsC c := by
  dsimp only [liftPadC]
  rw [cost_inlR, cost_inlR, reSampC_elimDynComp, reSampC_instDynComp, ← maxLIdsC_reSampC f c]
  exact cost_liftC_elimDynComp_le emb (reSampI I f) Emb tbl (noStbl (reSampI I f)) hTbl
    idA idB (reSampC f c)

theorem exactX_liftPadC_elimDynComp_le {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T')
    (A : AnsPred (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
    (hfin : GsuppFiniteAll _ A)
    (E : ExtCode O) (EC : ExtCodeC O _)
    (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ) :
    exactX A E EC (liftPadC I f Emb tbl Rt (elimDynComp L c))
        (appendEnv ρ (.cons (idA, idB) .nil)) ≤
      exactX A E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) ρ +
        lIdsRhsExtra L E idA idB * maxLIdsC c := by
  have hfin0 : GsuppFiniteAll (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f)))
      (fun g x y => A (.inl g) x y) :=
    gsuppFiniteAll_unpad (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt A (@hfin)
  dsimp only [liftPadC]
  rw [reSampC_elimDynComp, reSampC_instDynComp, exactX_inlR_eq, exactX_inlR_eq,
    ← maxLIdsC_reSampC f c]
  exact exactX_liftC_elimDynComp_le emb (reSampI I f) Emb tbl (noStbl (reSampI I f)) hTbl
    _ hfin0 E _ idA idB (reSampC f c) ρ

theorem compQFit_liftPadC_elimDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T')
    (A : AnsPred (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
    (Q : ∀ g : (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt).Tag,
      ((Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt).dom g).denote →
        Prop)
    (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ) :
    compQFit A Q (liftPadC I f Emb tbl Rt (elimDynComp L c))
        (appendEnv ρ (.cons (idA, idB) .nil)) ↔
      compQFit A Q (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) ρ := by
  dsimp only [liftPadC]
  rw [reSampC_elimDynComp, reSampC_instDynComp, compQFit_inlR_iff, compQFit_inlR_iff]
  exact compQFit_liftC_elimDynComp_iff emb (reSampI I f) Emb tbl (noStbl (reSampI I f))
    hTbl _ _ idA idB (reSampC f c) ρ

/-! ### §2B.3b. Phase-Wrapper Transfer Lemmas across `elimDynRed` & `elimDynRed2` under `liftPadC` -/

private theorem compXBSum_ret_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ∀ ρ, exprExtra E e ρ = 0) :
    CompXBSum A E EC (.ret e) (fun _ => 0) :=
  .ret e (fun _ => 0) fun ρ => Nat.le_of_eq (he ρ)

private theorem compXBSum_bind_ret_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u)
    (he : ∀ ρ, exprExtra E e ρ = 0) {Xk : Env (t :: Γ) → ℕ}
    (hk : CompXBSum A E EC k Xk) :
    CompXBSum A E EC (.bind (.ret e) k) (fun ρ => Xk (.cons (e.eval ρ) ρ)) :=
  .bind (.ret e) k (fun _ => 0) Xk _ (compXBSum_ret_zero A E EC e he) hk fun ρ =>
    ⟨Nat.zero_le _, fun x hx => by
      cases mem_gsupp_pure hx
      simp only [Nat.zero_add]
      exact le_rfl⟩

private theorem compXBSum_bind_zero_tail {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    {Xc : Env Γ → ℕ} (hc : CompXBSum A E EC c Xc)
    (hk : CompXBSum A E EC k (fun _ => 0)) :
    CompXBSum A E EC (.bind c k) Xc :=
  .bind c k Xc (fun _ => 0) Xc hc hk fun _ =>
    ⟨le_rfl, fun _ _ => by simp only [Nat.add_zero]; exact le_rfl⟩

private theorem compXBSum_caseSum_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {a b t : Ty S} (e : Expr O Γ (.sum a b))
    (l : Comp O I (a :: Γ) t) (r : Comp O I (b :: Γ) t)
    (he : ∀ ρ, exprExtra E e ρ = 0)
    (hl : CompXBSum A E EC l (fun _ => 0)) (hr : CompXBSum A E EC r (fun _ => 0)) :
    CompXBSum A E EC (.caseSum e l r) (fun _ => 0) :=
  .caseSum e l r (fun _ => 0) (fun _ => 0) (fun _ => 0) hl hr fun ρ => by
    rw [he ρ]
    cases e.eval ρ <;> exact le_rfl

private theorem exactX_bind_ret_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u)
    (he : ∀ ρ, exprExtra E e ρ = 0) (ρ : Env Γ) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ exactX A E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactX]
  rw [he ρ, Nat.zero_add]
  refine nat_sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  cases mem_gsupp_pure hx
  exact le_rfl

private theorem exactX_bind_zero_tail {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (hk : ∀ x ρ, exactX A E EC k (.cons x ρ) = 0) (ρ : Env Γ) :
    exactX A E EC (.bind c k) ρ ≤ exactX A E EC c ρ := by
  dsimp only [exactX]
  refine (Nat.add_le_add_left (nat_sSup_le ?_) _).trans (Nat.add_zero _).le
  rintro _ ⟨x, _, rfl⟩
  exact Nat.le_of_eq (hk x ρ)

private theorem gsupp_bind_map_pure {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {α β : Type} (m : OracleComp (unifSpec + wireSpec I) α) (f : α → β) :
    gsupp I A (m >>= fun x => pure (f x)) = f '' gsupp I A m := by
  ext v
  simp only [FsSim2Base.mem_gsupp_bind_iff, Set.mem_image]
  refine ⟨fun ⟨x, hx, hv⟩ => ⟨x, hx, (mem_gsupp_pure hv).symm⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨x, hx, by simp [gsupp]⟩

private theorem compFitsW_bind_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t u : Ty S} {e : Expr O Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ) (hv : ValFitsW w enc t (e.eval ρ))
    (hk : compFitsW w enc A k (.cons (e.eval ρ) ρ)) :
    compFitsW w enc A (.bind (.ret e) k) ρ :=
  ⟨he, fun _ h => by cases mem_gsupp_pure h; exact ⟨hv, hk⟩⟩

private theorem compQFit_bind_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t u : Ty S} {e : Expr O Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ}
    (hk : compQFit A Q k (.cons (e.eval ρ) ρ)) :
    compQFit A Q (.bind (.ret e) k) ρ :=
  ⟨trivial, fun _ h => by cases mem_gsupp_pure h; exact hk⟩

section LiftPadCElimDynUnfold
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
  (tbl : OpQTbl O T') (Rt : RestQ (atomicSig ℓ Pt) T')

private theorem liftPadC_elimDynInit_eq {rIn aIn σ : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [rIn] (.prod aIn σ)) :
    liftPadC I f Emb tbl Rt
        (.bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
          (.bind (Comp.renameM ren2 (elimDynComp L c)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) :
          Comp O I [dynInTy rIn] (.prod aIn (.prod σ (IdsT ℓ Pt)))) =
      .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
        (.bind ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren2)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) := by
  simp only [liftPadC_bind, liftPadC_renameM]; rfl

private theorem liftPadC_elimDynHandle_eq {σ tQ tR : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, tQ] (.prod tR σ)) :
    liftPadC I f Emb tbl Rt
        (.bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
          (.bind (Comp.renameM ren3 (elimDynComp L c)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) :
          Comp O I [.prod σ (IdsT ℓ Pt), tQ] (.prod tR (.prod σ (IdsT ℓ Pt)))) =
      .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren3)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) := by
  simp only [liftPadC_bind, liftPadC_renameM]; rfl

private theorem liftPadC_elimDynFinish1_eq {σ aOut out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut] out) :
    liftPadC I f Emb tbl Rt
        (.bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
          (Comp.renameM ren3 (elimDynComp L c)))) :
          Comp O I [.prod σ (IdsT ℓ Pt), aOut] out) =
      .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren3))) := by
  simp only [liftPadC_bind, liftPadC_renameM]; rfl

private theorem liftPadC_elimDynHandlePre_eq {σ π tQ tR ch : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, tQ] (.sum (.prod tR σ) (.prod ch (.prod π σ)))) :
    liftPadC I f Emb tbl Rt
        (.bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
          (.bind (Comp.renameM ren3 (elimDynComp L c))
            (.caseSum .v0 (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
              (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) :
          Comp O I [.prod σ (IdsT ℓ Pt), tQ]
            (.sum (.prod tR (.prod σ (IdsT ℓ Pt))) (.prod ch (.prod π (.prod σ (IdsT ℓ Pt)))))) =
      .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren3)
          (.caseSum .v0 (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
            (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) := by
  simp only [liftPadC_bind, liftPadC_renameM]; rfl

private theorem liftPadC_elimDynResume_eq {σ π rIn2 tR : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, π, rIn2] (.prod tR σ)) :
    liftPadC I f Emb tbl Rt
        (.bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
          (.bind (Comp.renameM ren4 (elimDynComp L c)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) :
          Comp O I [.prod σ (IdsT ℓ Pt), π, rIn2] (.prod tR (.prod σ (IdsT ℓ Pt)))) =
      .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (.bind ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren4)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) := by
  simp only [liftPadC_bind, liftPadC_renameM]; rfl

private theorem liftPadC_elimDynFinish2_eq {σ aOut rIn2 out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut, rIn2] out) :
    liftPadC I f Emb tbl Rt
        (.bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
          (Comp.renameM ren4 (elimDynComp L c))))) :
          Comp O I [.prod σ (IdsT ℓ Pt), aOut, rIn2] out) =
      .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren4)))) := by
  simp only [liftPadC_bind, liftPadC_renameM]; rfl
end LiftPadCElimDynUnfold

private theorem ren2_get_env {ℓ : ℕ} {Pt : Type} {rIn : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (x : rIn.denote) :
    ∀ ⦃u⦄ (v : Var [rIn, IdsT ℓ Pt] u),
      (Env.cons x (.cons (idA, idB) (.cons ((idA, idB), x) .nil)) :
        Env [rIn, IdsT ℓ Pt, dynInTy rIn]).get (ren2 v) =
        (appendEnv (.cons x .nil) (.cons (idA, idB) .nil) : Env [rIn, IdsT ℓ Pt]).get v
  | _, .zero => rfl | _, .succ .zero => rfl

private theorem ren3_get_env {ℓ : ℕ} {Pt : Type} {σ a : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (s : σ.denote) (qv : a.denote) :
    ∀ ⦃u⦄ (v : Var [σ, a, IdsT ℓ Pt] u),
      (Env.cons s (.cons qv (.cons (idA, idB) (.cons (s, (idA, idB)) (.cons qv .nil)))) :
        Env [σ, a, IdsT ℓ Pt, .prod σ (IdsT ℓ Pt), a]).get (ren3 v) =
        (appendEnv (.cons s (.cons qv .nil)) (.cons (idA, idB) .nil) : Env [σ, a, IdsT ℓ Pt]).get v
  | _, .zero => rfl | _, .succ .zero => rfl | _, .succ (.succ .zero) => rfl

private theorem ren4_get_env {ℓ : ℕ} {Pt : Type} {σ π b : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (s : σ.denote) (pv : π.denote) (y : b.denote) :
    ∀ ⦃u⦄ (v : Var [σ, π, b, IdsT ℓ Pt] u),
      (Env.cons s (.cons pv (.cons y (.cons (idA, idB)
        (.cons (s, (idA, idB)) (.cons pv (.cons y .nil)))))) :
        Env [σ, π, b, IdsT ℓ Pt, .prod σ (IdsT ℓ Pt), π, b]).get (ren4 v) =
        (appendEnv (.cons s (.cons pv (.cons y .nil))) (.cons (idA, idB) .nil) :
          Env [σ, π, b, IdsT ℓ Pt]).get v
  | _, .zero => rfl | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl | _, .succ (.succ (.succ .zero)) => rfl

section ElimDynPhaseTransfer
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
  {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
  (hWin : RAMWordWindow w)
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
  (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
  (Rt : RestQ (atomicSig ℓ Pt) T')
  (A : AnsPred (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
  (Q : ∀ g : (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt).Tag,
    ((Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt).dom g).denote → Prop)
  (hfin : GsuppFiniteAll _ A) (E : ExtCode O) (EC : ExtCodeC O _)
  (idA idB : IdentityKey)
include emb hWin hTbl hfin

/-- Core renamed-computation transfer facts shared across all 6 `elimDyn*_transfer` phases. -/
private theorem elimDynCore_facts {Γ Δ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ τ) (ρ : Env Γ) (ρ' : Env Δ)
    (ren : ∀ ⦃u⦄, Var (Γ ++ [IdsT ℓ Pt]) u → Var Δ u)
    (hRenGet : ∀ ⦃u⦄ (v : Var (Γ ++ [IdsT ℓ Pt]) u),
      ρ'.get (ren v) = (appendEnv ρ (.cons (idA, idB) .nil)).get v) :
    let cCore := (liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren
    let cStat := liftPadC I f Emb tbl Rt (instDynComp L idA idB c)
    gsupp _ A (wireEval cCore ρ') = gsupp _ A (wireEval cStat ρ) ∧
    (compFitsW w (aEnc ℓ Pt) A cStat ρ → compFitsW w (aEnc ℓ Pt) A cCore ρ') ∧
    (compQFit A Q cStat ρ → compQFit A Q cCore ρ') ∧
    cCore.cost ≤ cStat.cost + 12 * maxLIdsC c ∧
    (noLIdsC c = true → cDepth cCore ≤ cDepth cStat) ∧
    compNodes cCore ≤ 2 * compNodes cStat + 16 * countLIdsC c ∧
    exactX A E EC cCore ρ' ≤ exactX A E EC cStat ρ + lIdsRhsExtra L E idA idB * maxLIdsC c :=
  ⟨by rw [wireEval_renameM_eq ren _ hRenGet]
      exact wireEval_liftPadC_elimDynComp_eq emb I f Emb tbl hTbl Rt A idA idB c ρ,
   fun hStat => (compFitsW_renameM_iff w (aEnc ℓ Pt) A ren _ hRenGet).mpr
     (compFitsW_liftPadC_elimDynComp emb hWin I f Emb tbl hTbl Rt A idA idB c ρ hStat),
   fun hQ => (compQFit_renameM_iff A Q ren _ hRenGet).mpr
     ((compQFit_liftPadC_elimDynComp emb I f Emb tbl hTbl Rt A Q idA idB c ρ).mpr hQ),
   by rw [comp_renameM_cost]; exact cost_liftPadC_elimDynComp_le emb I f Emb tbl hTbl Rt idA idB c,
   fun hno => by rw [cDepth_renameM]; exact cDepth_liftPadC_elimDynComp_le_of_noLIds emb I f Emb tbl hTbl Rt idA idB c hno,
   by rw [compNodes_renameM]; exact compNodes_liftPadC_elimDynComp_le_two_mul emb I f Emb tbl hTbl Rt idA idB c,
   by rw [exactX_renameM_eq A E EC ren _ hRenGet]
      exact exactX_liftPadC_elimDynComp_le emb I f Emb tbl hTbl Rt A hfin E EC idA idB c ρ⟩

/-- Full `init`-phase transfer (`gsupp`, `compFitsW`, `compQFit`, `cost`, `cDepth`, `compNodes`,
`exactX`, and zero-overhead `CompXBSum`) for `elimDynRed` / `elimDynRed2` under `liftPadC`. -/
theorem elimDynInit_transfer {rIn aIn σ : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [rIn] (.prod aIn σ)) (x : rIn.denote) :
    let cDyn := liftPadC I f Emb tbl Rt
      (.bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
        (.bind (Comp.renameM ren2 (elimDynComp L c)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) :
        Comp O I [dynInTy rIn] (.prod aIn (.prod σ (IdsT ℓ Pt))))
    let cStat := liftPadC I f Emb tbl Rt (instDynComp L idA idB c)
    gsupp _ A (wireEval cDyn (.cons ((idA, idB), x) .nil)) =
      (fun p => (p.1, (p.2, (idA, idB)))) '' gsupp _ A (wireEval cStat (.cons x .nil)) ∧
    (ValFitsW w (aEnc ℓ Pt) rIn x → compFitsW w (aEnc ℓ Pt) A cStat (.cons x .nil) →
      compFitsW w (aEnc ℓ Pt) A cDyn (.cons ((idA, idB), x) .nil)) ∧
    (compQFit A Q cStat (.cons x .nil) → compQFit A Q cDyn (.cons ((idA, idB), x) .nil)) ∧
    cDyn.cost ≤ cStat.cost + 12 * maxLIdsC c + 32 ∧
    (noLIdsC c = true → cDepth cDyn ≤ cDepth cStat + 12) ∧
    compNodes cDyn ≤ 2 * compNodes cStat + 16 * countLIdsC c + 28 ∧
    exactX A E EC cDyn (.cons ((idA, idB), x) .nil) ≤
      exactX A E EC cStat (.cons x (.nil)) + lIdsRhsExtra L E idA idB * maxLIdsC c ∧
    (noLIdsC c = true → niceIterC L tbl c = true →
      ∀ (X₀ : IdentityKey → IdentityKey → Env [rIn] → ℕ),
        (∀ iA iB, CompXBSum A E EC (liftPadC I f Emb tbl Rt (instDynComp L iA iB c)) (X₀ iA iB)) →
        CompXBSum A E EC cDyn (fun ρ' => X₀ (ρ'.get .zero).1.1 (ρ'.get .zero).1.2
          (.cons (ρ'.get .zero).2 .nil))) := by
  intro cDyn cStat
  have hUnf : cDyn = _ := liftPadC_elimDynInit_eq L I f Emb tbl Rt c
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := valFitsW_idsT (by have := hWin.1; omega) idA idB
  obtain ⟨hG, hF, hQ, hC, hD, hN, hX⟩ := elimDynCore_facts emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB
    c (.cons x .nil) (.cons x (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons (t := dynInTy rIn) ((idA, idB), x) .nil)))
    ren2 (ren2_get_env idA idB x)
  rw [hUnf]
  refine ⟨by simp only [wireEval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, pure_bind]; rw [gsupp_bind_map_pure, hG],
    fun hx hStat => compFitsW_bind_ret trivial hids (compFitsW_bind_ret trivial hx ⟨hF hStat, fun p hp => by
      erw [hG] at hp
      exact ⟨Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt) A cStat (.cons x .nil) ⟨hx, trivial⟩ hStat p hp,
        by simp [compFitsW, exprFitsW, Expr.v0, Expr.v2]⟩⟩),
    fun hQs => compQFit_bind_ret (compQFit_bind_ret ⟨hQ hQs, fun _ _ => trivial⟩),
    by dsimp only [cStat]; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega,
    fun hno => by have := hD hno; dsimp only [cStat]; simp only [cDepth, eDepth, Expr.v0, Expr.v1, Expr.v2]; omega,
    by dsimp only [cStat]; simp only [compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]; omega,
    (exactX_bind_ret_zero A E EC _ _ (fun _ => rfl) _).trans
      ((exactX_bind_ret_zero A E EC _ _ (fun _ => rfl) _).trans
        ((exactX_bind_zero_tail A E EC _ _ (fun _ _ => rfl) _).trans hX)),
    fun hno hnice X₀ hX₀ => CompXBSum.mono
      (compXBSum_bind_ret_zero _ _ (fun _ => rfl) (compXBSum_bind_ret_zero _ _ (fun _ => rfl)
        (compXBSum_bind_zero_tail _ _
          ((compXBSum_liftPadC_elimDynComp_of_noLIds emb I f Emb tbl hTbl Rt A hfin E EC c hno hnice X₀ hX₀).renameM _)
          (compXBSum_ret_zero A E EC _ fun _ => rfl)))) (fun _ => le_rfl)⟩

/-- Full `handle` / `handlePost`-phase transfer for `elimDynRed` / `elimDynRed2` under `liftPadC`. -/
theorem elimDynHandle_transfer {σ tQ tR : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, tQ] (.prod tR σ)) (s : σ.denote) (qv : tQ.denote) :
    let cDyn := liftPadC I f Emb tbl Rt
      (.bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (Comp.renameM ren3 (elimDynComp L c)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) :
        Comp O I [.prod σ (IdsT ℓ Pt), tQ] (.prod tR (.prod σ (IdsT ℓ Pt))))
    let cStat := liftPadC I f Emb tbl Rt (instDynComp L idA idB c)
    gsupp _ A (wireEval cDyn (.cons (s, (idA, idB)) (.cons qv .nil))) =
      (fun p => (p.1, (p.2, (idA, idB)))) '' gsupp _ A (wireEval cStat (.cons s (.cons qv .nil))) ∧
    (ValFitsW w (aEnc ℓ Pt) σ s → ValFitsW w (aEnc ℓ Pt) tQ qv →
      compFitsW w (aEnc ℓ Pt) A cStat (.cons s (.cons qv .nil)) →
      compFitsW w (aEnc ℓ Pt) A cDyn (.cons (s, (idA, idB)) (.cons qv .nil))) ∧
    (compQFit A Q cStat (.cons s (.cons qv .nil)) →
      compQFit A Q cDyn (.cons (s, (idA, idB)) (.cons qv .nil))) ∧
    cDyn.cost ≤ cStat.cost + 12 * maxLIdsC c + 32 ∧
    (noLIdsC c = true → cDepth cDyn ≤ cDepth cStat + 12) ∧
    compNodes cDyn ≤ 2 * compNodes cStat + 16 * countLIdsC c + 28 ∧
    exactX A E EC cDyn (.cons (s, (idA, idB)) (.cons qv .nil)) ≤
      exactX A E EC cStat (.cons s (.cons qv .nil)) + lIdsRhsExtra L E idA idB * maxLIdsC c ∧
    (noLIdsC c = true → niceIterC L tbl c = true →
      ∀ (X₀ : IdentityKey → IdentityKey → Env [σ, tQ] → ℕ),
        (∀ iA iB, CompXBSum A E EC (liftPadC I f Emb tbl Rt (instDynComp L iA iB c)) (X₀ iA iB)) →
        CompXBSum A E EC cDyn (fun ρ' => X₀ (ρ'.get .zero).2.1 (ρ'.get .zero).2.2
          (.cons (ρ'.get .zero).1 (.cons (ρ'.get (.succ .zero)) .nil)))) := by
  intro cDyn cStat
  have hUnf : cDyn = _ := liftPadC_elimDynHandle_eq L I f Emb tbl Rt c
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := valFitsW_idsT (by have := hWin.1; omega) idA idB
  obtain ⟨hG, hF, hQ, hC, hD, hN, hX⟩ := elimDynCore_facts emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB
    c (.cons s (.cons qv .nil))
    (.cons s (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons qv .nil)))))
    ren3 (ren3_get_env idA idB s qv)
  rw [hUnf]
  refine ⟨by simp only [wireEval, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get, pure_bind]; rw [gsupp_bind_map_pure, hG],
    fun hs hqv hStat => compFitsW_bind_ret trivial hids (compFitsW_bind_ret trivial hqv (compFitsW_bind_ret trivial hs
      ⟨hF hStat, fun p hp => by
        erw [hG] at hp
        exact ⟨Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt) A cStat (.cons s (.cons qv .nil)) ⟨hs, hqv, trivial⟩ hStat p hp,
          by simp [compFitsW, exprFitsW, Expr.v0, Expr.v3]⟩⟩)),
    fun hQs => compQFit_bind_ret (compQFit_bind_ret (compQFit_bind_ret ⟨hQ hQs, fun _ _ => trivial⟩)),
    by dsimp only [cStat]; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v3]; omega,
    fun hno => by have := hD hno; dsimp only [cStat]; simp only [cDepth, eDepth, Expr.v0, Expr.v2, Expr.v3]; omega,
    by dsimp only [cStat]; simp only [compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v3]; omega,
    (exactX_bind_ret_zero A E EC _ _ (fun _ => rfl) _).trans
      ((exactX_bind_ret_zero A E EC _ _ (fun _ => rfl) _).trans
        ((exactX_bind_ret_zero A E EC _ _ (fun _ => rfl) _).trans
          ((exactX_bind_zero_tail A E EC _ _ (fun _ _ => rfl) _).trans hX))),
    fun hno hnice X₀ hX₀ => CompXBSum.mono
      (compXBSum_bind_ret_zero _ _ (fun _ => rfl) (compXBSum_bind_ret_zero _ _ (fun _ => rfl)
        (compXBSum_bind_ret_zero _ _ (fun _ => rfl) (compXBSum_bind_zero_tail _ _
          ((compXBSum_liftPadC_elimDynComp_of_noLIds emb I f Emb tbl hTbl Rt A hfin E EC c hno hnice X₀ hX₀).renameM _)
          (compXBSum_ret_zero A E EC _ fun _ => rfl))))) (fun _ => le_rfl)⟩

/-- Full `finish` / `chDone`-phase transfer for `elimDynRed` / `elimDynRed2` under `liftPadC`. -/
theorem elimDynFinish1_transfer {σ aOut out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut] out) (s : σ.denote) (b : aOut.denote) :
    let cDyn := liftPadC I f Emb tbl Rt
      (.bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (Comp.renameM ren3 (elimDynComp L c)))) :
        Comp O I [.prod σ (IdsT ℓ Pt), aOut] out)
    let cStat := liftPadC I f Emb tbl Rt (instDynComp L idA idB c)
    gsupp _ A (wireEval cDyn (.cons (s, (idA, idB)) (.cons b .nil))) =
      gsupp _ A (wireEval cStat (.cons s (.cons b .nil))) ∧
    (ValFitsW w (aEnc ℓ Pt) σ s → ValFitsW w (aEnc ℓ Pt) aOut b →
      compFitsW w (aEnc ℓ Pt) A cStat (.cons s (.cons b .nil)) →
      compFitsW w (aEnc ℓ Pt) A cDyn (.cons (s, (idA, idB)) (.cons b .nil))) ∧
    (compQFit A Q cStat (.cons s (.cons b .nil)) →
      compQFit A Q cDyn (.cons (s, (idA, idB)) (.cons b .nil))) ∧
    cDyn.cost ≤ cStat.cost + 12 * maxLIdsC c + 32 ∧
    (noLIdsC c = true → cDepth cDyn ≤ cDepth cStat + 12) ∧
    compNodes cDyn ≤ 2 * compNodes cStat + 16 * countLIdsC c + 28 ∧
    exactX A E EC cDyn (.cons (s, (idA, idB)) (.cons b .nil)) ≤
      exactX A E EC cStat (.cons s (.cons b .nil)) + lIdsRhsExtra L E idA idB * maxLIdsC c ∧
    (noLIdsC c = true → niceIterC L tbl c = true →
      ∀ (X₀ : IdentityKey → IdentityKey → Env [σ, aOut] → ℕ),
        (∀ iA iB, CompXBSum A E EC (liftPadC I f Emb tbl Rt (instDynComp L iA iB c)) (X₀ iA iB)) →
        CompXBSum A E EC cDyn (fun ρ' => X₀ (ρ'.get .zero).2.1 (ρ'.get .zero).2.2
          (.cons (ρ'.get .zero).1 (.cons (ρ'.get (.succ .zero)) .nil)))) := by
  intro cDyn cStat
  have hUnf : cDyn = _ := liftPadC_elimDynFinish1_eq L I f Emb tbl Rt c
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := valFitsW_idsT (by have := hWin.1; omega) idA idB
  obtain ⟨hG, hF, hQ, hC, hD, hN, hX⟩ := elimDynCore_facts emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB
    c (.cons s (.cons b .nil))
    (.cons s (.cons b (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons b .nil)))))
    ren3 (ren3_get_env idA idB s b)
  rw [hUnf]
  refine ⟨by simp only [wireEval, Expr.eval, Expr.v0, Expr.v2, Env.get, pure_bind]; exact hG,
    fun hs hb hStat => compFitsW_bind_ret trivial hids (compFitsW_bind_ret trivial hb (compFitsW_bind_ret trivial hs (hF hStat))),
    fun hQs => compQFit_bind_ret (compQFit_bind_ret (compQFit_bind_ret (hQ hQs))),
    by dsimp only [cStat]; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2]; omega,
    fun hno => by have := hD hno; dsimp only [cStat]; simp only [cDepth, eDepth, Expr.v0, Expr.v2]; omega,
    by dsimp only [cStat]; simp only [compNodes, exprNodes, Expr.v0, Expr.v2]; omega,
    (exactX_bind_ret_zero A E EC _ _ (fun _ => rfl) _).trans
      ((exactX_bind_ret_zero A E EC _ _ (fun _ => rfl) _).trans
        ((exactX_bind_ret_zero A E EC _ _ (fun _ => rfl) _).trans hX)),
    fun hno hnice X₀ hX₀ => CompXBSum.mono
      (compXBSum_bind_ret_zero _ _ (fun _ => rfl) (compXBSum_bind_ret_zero _ _ (fun _ => rfl)
        (compXBSum_bind_ret_zero _ _ (fun _ => rfl)
          ((compXBSum_liftPadC_elimDynComp_of_noLIds emb I f Emb tbl hTbl Rt A hfin E EC c hno hnice X₀ hX₀).renameM _))))
      (fun _ => le_rfl)⟩

/-- Full `handlePre`-phase transfer for `elimDynRed2` under `liftPadC`. -/
theorem elimDynHandlePre_transfer {σ π tQ tR ch : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, tQ] (.sum (.prod tR σ) (.prod ch (.prod π σ))))
    (s : σ.denote) (qv : tQ.denote) :
    let cDyn := liftPadC I f Emb tbl Rt
      (.bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (Comp.renameM ren3 (elimDynComp L c))
          (.caseSum .v0 (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
            (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) :
        Comp O I [.prod σ (IdsT ℓ Pt), tQ]
          (.sum (.prod tR (.prod σ (IdsT ℓ Pt))) (.prod ch (.prod π (.prod σ (IdsT ℓ Pt))))))
    let cStat := liftPadC I f Emb tbl Rt (instDynComp L idA idB c)
    gsupp _ A (wireEval cDyn (.cons (s, (idA, idB)) (.cons qv .nil))) =
      Sum.map (fun p => (p.1, (p.2, (idA, idB))))
        (fun p => (p.1, (p.2.1, (p.2.2, (idA, idB))))) ''
        gsupp _ A (wireEval cStat (.cons s (.cons qv .nil))) ∧
    (ValFitsW w (aEnc ℓ Pt) σ s → ValFitsW w (aEnc ℓ Pt) tQ qv →
      compFitsW w (aEnc ℓ Pt) A cStat (.cons s (.cons qv .nil)) →
      compFitsW w (aEnc ℓ Pt) A cDyn (.cons (s, (idA, idB)) (.cons qv .nil))) ∧
    (compQFit A Q cStat (.cons s (.cons qv .nil)) →
      compQFit A Q cDyn (.cons (s, (idA, idB)) (.cons qv .nil))) ∧
    cDyn.cost ≤ cStat.cost + 12 * maxLIdsC c + 32 ∧
    (noLIdsC c = true → cDepth cDyn ≤ cDepth cStat + 16) ∧
    (noLIdsC c = true → niceIterC L tbl c = true →
      ∀ (X₀ : IdentityKey → IdentityKey → Env [σ, tQ] → ℕ),
        (∀ iA iB, CompXBSum A E EC (liftPadC I f Emb tbl Rt (instDynComp L iA iB c)) (X₀ iA iB)) →
        CompXBSum A E EC cDyn (fun ρ' => X₀ (ρ'.get .zero).2.1 (ρ'.get .zero).2.2
          (.cons (ρ'.get .zero).1 (.cons (ρ'.get (.succ .zero)) .nil)))) := by
  intro cDyn cStat
  have hUnf : cDyn = _ := liftPadC_elimDynHandlePre_eq L I f Emb tbl Rt c
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := valFitsW_idsT (by have := hWin.1; omega) idA idB
  obtain ⟨hG, hF, hQ, hC, hD, _, _⟩ := elimDynCore_facts emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB
    c (.cons s (.cons qv .nil))
    (.cons s (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons qv .nil)))))
    ren3 (ren3_get_env idA idB s qv)
  rw [hUnf]
  refine ⟨by
      have hBindEq : wireEval
          (.bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
            (.bind ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren3)
              (.caseSum .v0 (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
                (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))))
          (.cons (s, (idA, idB)) (.cons qv .nil)) =
          (wireEval ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren3)
            (.cons s (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB)
              (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons qv .nil)))))) >>=
            fun o => pure (Sum.map (fun p => (p.1, (p.2, (idA, idB))))
              (fun p => (p.1, (p.2.1, (p.2.2, (idA, idB))))) o) := by
        simp only [wireEval, Expr.eval, Expr.v0, Expr.v2, Expr.v4, Env.get, pure_bind]
        congr 1; funext o; cases o <;> rfl
      rw [hBindEq, gsupp_bind_map_pure, hG],
    fun hs hqv hStat => compFitsW_bind_ret trivial hids (compFitsW_bind_ret trivial hqv (compFitsW_bind_ret trivial hs
      ⟨hF hStat, fun o ho => by
        erw [hG] at ho
        refine ⟨Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt) A cStat (.cons s (.cons qv .nil)) ⟨hs, hqv, trivial⟩ hStat o ho, trivial, ?_⟩
        rcases o with x | y <;> simp [compFitsW, exprFitsW, Expr.eval, Expr.v0, Expr.v4]⟩)),
    fun hQs => compQFit_bind_ret (compQFit_bind_ret (compQFit_bind_ret
      ⟨hQ hQs, fun o _ => by rcases o with x | y <;> simp [compQFit, Expr.eval, Expr.v0]⟩)),
    by dsimp only [cStat]; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v4]; omega,
    fun hno => by have := hD hno; dsimp only [cStat]; simp only [cDepth, eDepth, Expr.v0, Expr.v2, Expr.v4]; omega,
    fun hno hnice X₀ hX₀ => CompXBSum.mono
      (compXBSum_bind_ret_zero _ _ (fun _ => rfl) (compXBSum_bind_ret_zero _ _ (fun _ => rfl)
        (compXBSum_bind_ret_zero _ _ (fun _ => rfl) (compXBSum_bind_zero_tail _ _
          ((compXBSum_liftPadC_elimDynComp_of_noLIds emb I f Emb tbl hTbl Rt A hfin E EC c hno hnice X₀ hX₀).renameM _)
          (compXBSum_caseSum_zero _ _ _ (fun _ => rfl)
            (compXBSum_ret_zero A E EC _ fun _ => rfl) (compXBSum_ret_zero A E EC _ fun _ => rfl)))))) (fun _ => le_rfl)⟩

/-- Full `resume`-phase transfer for `elimDynRed2` under `liftPadC`. -/
theorem elimDynResume_transfer {σ π rIn2 tR : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, π, rIn2] (.prod tR σ))
    (s : σ.denote) (pv : π.denote) (y : rIn2.denote) :
    let cDyn := liftPadC I f Emb tbl Rt
      (.bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (.bind (Comp.renameM ren4 (elimDynComp L c)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) :
        Comp O I [.prod σ (IdsT ℓ Pt), π, rIn2] (.prod tR (.prod σ (IdsT ℓ Pt))))
    let cStat := liftPadC I f Emb tbl Rt (instDynComp L idA idB c)
    gsupp _ A (wireEval cDyn (.cons (s, (idA, idB)) (.cons pv (.cons y .nil)))) =
      (fun p => (p.1, (p.2, (idA, idB)))) ''
        gsupp _ A (wireEval cStat (.cons s (.cons pv (.cons y .nil)))) ∧
    (ValFitsW w (aEnc ℓ Pt) σ s → ValFitsW w (aEnc ℓ Pt) π pv → ValFitsW w (aEnc ℓ Pt) rIn2 y →
      compFitsW w (aEnc ℓ Pt) A cStat (.cons s (.cons pv (.cons y .nil))) →
      compFitsW w (aEnc ℓ Pt) A cDyn (.cons (s, (idA, idB)) (.cons pv (.cons y .nil)))) ∧
    (compQFit A Q cStat (.cons s (.cons pv (.cons y .nil))) →
      compQFit A Q cDyn (.cons (s, (idA, idB)) (.cons pv (.cons y .nil)))) ∧
    cDyn.cost ≤ cStat.cost + 12 * maxLIdsC c + 32 ∧
    (noLIdsC c = true → cDepth cDyn ≤ cDepth cStat + 12) ∧
    (noLIdsC c = true → niceIterC L tbl c = true →
      ∀ (X₀ : IdentityKey → IdentityKey → Env [σ, π, rIn2] → ℕ),
        (∀ iA iB, CompXBSum A E EC (liftPadC I f Emb tbl Rt (instDynComp L iA iB c)) (X₀ iA iB)) →
        CompXBSum A E EC cDyn (fun ρ' => X₀ (ρ'.get .zero).2.1 (ρ'.get .zero).2.2
          (.cons (ρ'.get .zero).1
            (.cons (ρ'.get (.succ .zero)) (.cons (ρ'.get (.succ (.succ .zero))) .nil))))) := by
  intro cDyn cStat
  have hUnf : cDyn = _ := liftPadC_elimDynResume_eq L I f Emb tbl Rt c
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := valFitsW_idsT (by have := hWin.1; omega) idA idB
  obtain ⟨hG, hF, hQ, hC, hD, _, _⟩ := elimDynCore_facts emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB
    c (.cons s (.cons pv (.cons y .nil)))
    (.cons s (.cons pv (.cons y (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons pv (.cons y .nil)))))))
    ren4 (ren4_get_env idA idB s pv y)
  rw [hUnf]
  refine ⟨by simp only [wireEval, Expr.eval, Expr.v0, Expr.v3, Expr.v4, Env.get, pure_bind]; rw [gsupp_bind_map_pure, hG],
    fun hs hpv hy hStat => compFitsW_bind_ret trivial hids (compFitsW_bind_ret trivial hy (compFitsW_bind_ret trivial hpv (compFitsW_bind_ret trivial hs
      ⟨hF hStat, fun p hp => by
        erw [hG] at hp
        exact ⟨Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt) A cStat (.cons s (.cons pv (.cons y .nil))) ⟨hs, hpv, hy, trivial⟩ hStat p hp,
          by simp [compFitsW, exprFitsW, Expr.v0, Expr.v4]⟩⟩))),
    fun hQs => compQFit_bind_ret (compQFit_bind_ret (compQFit_bind_ret (compQFit_bind_ret ⟨hQ hQs, fun _ _ => trivial⟩))),
    by dsimp only [cStat]; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v3, Expr.v4]; omega,
    fun hno => by have := hD hno; dsimp only [cStat]; simp only [cDepth, eDepth, Expr.v0, Expr.v3, Expr.v4]; omega,
    fun hno hnice X₀ hX₀ => CompXBSum.mono
      (compXBSum_bind_ret_zero _ _ (fun _ => rfl) (compXBSum_bind_ret_zero _ _ (fun _ => rfl)
        (compXBSum_bind_ret_zero _ _ (fun _ => rfl) (compXBSum_bind_ret_zero _ _ (fun _ => rfl)
          (compXBSum_bind_zero_tail _ _
            ((compXBSum_liftPadC_elimDynComp_of_noLIds emb I f Emb tbl hTbl Rt A hfin E EC c hno hnice X₀ hX₀).renameM _)
            (compXBSum_ret_zero A E EC _ fun _ => rfl)))))) (fun _ => le_rfl)⟩

/-- Full 2-stage `finish`-phase transfer for `elimDynRed2` under `liftPadC`. -/
theorem elimDynFinish2_transfer {σ aOut rIn2 out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut, rIn2] out)
    (s : σ.denote) (b : aOut.denote) (y : rIn2.denote) :
    let cDyn := liftPadC I f Emb tbl Rt
      (.bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (Comp.renameM ren4 (elimDynComp L c))))) :
        Comp O I [.prod σ (IdsT ℓ Pt), aOut, rIn2] out)
    let cStat := liftPadC I f Emb tbl Rt (instDynComp L idA idB c)
    gsupp _ A (wireEval cDyn (.cons (s, (idA, idB)) (.cons b (.cons y .nil)))) =
      gsupp _ A (wireEval cStat (.cons s (.cons b (.cons y .nil)))) ∧
    (ValFitsW w (aEnc ℓ Pt) σ s → ValFitsW w (aEnc ℓ Pt) aOut b → ValFitsW w (aEnc ℓ Pt) rIn2 y →
      compFitsW w (aEnc ℓ Pt) A cStat (.cons s (.cons b (.cons y .nil))) →
      compFitsW w (aEnc ℓ Pt) A cDyn (.cons (s, (idA, idB)) (.cons b (.cons y .nil)))) ∧
    (compQFit A Q cStat (.cons s (.cons b (.cons y .nil))) →
      compQFit A Q cDyn (.cons (s, (idA, idB)) (.cons b (.cons y .nil)))) ∧
    cDyn.cost ≤ cStat.cost + 12 * maxLIdsC c + 32 ∧
    (noLIdsC c = true → cDepth cDyn ≤ cDepth cStat + 12) ∧
    (noLIdsC c = true → niceIterC L tbl c = true →
      ∀ (X₀ : IdentityKey → IdentityKey → Env [σ, aOut, rIn2] → ℕ),
        (∀ iA iB, CompXBSum A E EC (liftPadC I f Emb tbl Rt (instDynComp L iA iB c)) (X₀ iA iB)) →
        CompXBSum A E EC cDyn (fun ρ' => X₀ (ρ'.get .zero).2.1 (ρ'.get .zero).2.2
          (.cons (ρ'.get .zero).1
            (.cons (ρ'.get (.succ .zero)) (.cons (ρ'.get (.succ (.succ .zero))) .nil))))) := by
  intro cDyn cStat
  have hUnf : cDyn = _ := liftPadC_elimDynFinish2_eq L I f Emb tbl Rt c
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := valFitsW_idsT (by have := hWin.1; omega) idA idB
  obtain ⟨hG, hF, hQ, hC, hD, _, _⟩ := elimDynCore_facts emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB
    c (.cons s (.cons b (.cons y .nil)))
    (.cons s (.cons b (.cons y (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons b (.cons y .nil)))))))
    ren4 (ren4_get_env idA idB s b y)
  rw [hUnf]
  refine ⟨by simp only [wireEval, Expr.eval, Expr.v0, Expr.v3, Env.get, pure_bind]; exact hG,
    fun hs hb hy hStat => compFitsW_bind_ret trivial hids (compFitsW_bind_ret trivial hy (compFitsW_bind_ret trivial hb (compFitsW_bind_ret trivial hs (hF hStat)))),
    fun hQs => compQFit_bind_ret (compQFit_bind_ret (compQFit_bind_ret (compQFit_bind_ret (hQ hQs)))),
    by dsimp only [cStat]; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v3]; omega,
    fun hno => by have := hD hno; dsimp only [cStat]; simp only [cDepth, eDepth, Expr.v0, Expr.v3]; omega,
    fun hno hnice X₀ hX₀ => CompXBSum.mono
      (compXBSum_bind_ret_zero _ _ (fun _ => rfl) (compXBSum_bind_ret_zero _ _ (fun _ => rfl)
        (compXBSum_bind_ret_zero _ _ (fun _ => rfl) (compXBSum_bind_ret_zero _ _ (fun _ => rfl)
          ((compXBSum_liftPadC_elimDynComp_of_noLIds emb I f Emb tbl hTbl Rt A hfin E EC c hno hnice X₀ hX₀).renameM _)))))
      (fun _ => le_rfl)⟩

end ElimDynPhaseTransfer

end FsPhaseTransfer

/-! ### §2B.4 Dynamic 1-Stage/2-Stage Codecs, `RedGenOK*Sum`, & Simulation + Congruence Bridges -/

section DynamicFsCodecsAndBridges

private theorem comp_renameM_eval_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (h : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    (c.renameM ξ).eval ρ₂ = c.eval ρ₁ := by
  rw [← wireBridge_sound, ← wireBridge_sound, wireEval_renameM_eq ξ c h]

section ElimDynPhaseEval
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
  {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
  (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
  (Rt : RestQ (atomicSig ℓ Pt) T') (idA idB : IdentityKey)
include emb hTbl

theorem liftPadC_elimDynComp_eval {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ) :
    (liftPadC I f Emb tbl Rt (elimDynComp L c)).eval (appendEnv ρ (.cons (idA, idB) .nil)) =
      (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)).eval ρ := by
  dsimp only [liftPadC]
  rw [Comp.inlR_eval, Comp.inlR_eval, ← wireBridge_sound, ← wireBridge_sound,
    reSampC_elimDynComp, reSampC_instDynComp,
    wireEval_liftC_elimDynComp_eq emb (reSampI I f) Emb tbl (noStbl (reSampI I f)) hTbl idA idB (reSampC f c) ρ]

theorem liftPadC_elimDynInit_eval {rIn aIn σ : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [rIn] (.prod aIn σ)) (x : rIn.denote) :
    (liftPadC I f Emb tbl Rt
      (.bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
        (.bind (Comp.renameM ren2 (elimDynComp L c)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))))).eval
      (.cons ((idA, idB), x) .nil) =
    (fun p => (p.1, (p.2, (idA, idB)))) <$>
      (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)).eval (.cons x .nil) := by
  rw [liftPadC_elimDynInit_eq L I f Emb tbl Rt c]
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  rw [comp_renameM_eval_eq ren2 _ (ren2_get_env idA idB x), liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB c (.cons x .nil)]

theorem liftPadC_elimDynHandle_eval {σ Q R : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, Q] (.prod R σ)) (s : σ.denote) (qv : Q.denote) :
    (liftPadC I f Emb tbl Rt
      (.bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (Comp.renameM ren3 (elimDynComp L c)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))))).eval
      (.cons (s, (idA, idB)) (.cons qv .nil)) =
    (fun p => (p.1, (p.2, (idA, idB)))) <$>
      (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)).eval (.cons s (.cons qv .nil)) := by
  rw [liftPadC_elimDynHandle_eq L I f Emb tbl Rt c]
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  rw [comp_renameM_eval_eq ren3 _ (ren3_get_env idA idB s qv), liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB c (.cons s (.cons qv .nil))]

theorem liftPadC_elimDynFinish1_eval {σ aOut out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut] out) (s : σ.denote) (b : aOut.denote) :
    (liftPadC I f Emb tbl Rt
      (.bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (Comp.renameM ren3 (elimDynComp L c)))))).eval
      (.cons (s, (idA, idB)) (.cons b .nil)) =
    (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)).eval (.cons s (.cons b .nil)) := by
  rw [liftPadC_elimDynFinish1_eq L I f Emb tbl Rt c]
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get, pure_bind]
  rw [comp_renameM_eval_eq ren3 _ (ren3_get_env idA idB s b)]
  exact liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB c (.cons s (.cons b .nil))

theorem liftPadC_elimDynHandlePre_eval {σ π Q R ch : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, Q] (.sum (.prod R σ) (.prod ch (.prod π σ))))
    (s : σ.denote) (qv : Q.denote) :
    (liftPadC I f Emb tbl Rt
      (.bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (Comp.renameM ren3 (elimDynComp L c))
          (.caseSum .v0 (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
            (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))))).eval
      (.cons (s, (idA, idB)) (.cons qv .nil)) =
    Sum.map (fun p => (p.1, (p.2, (idA, idB))))
      (fun p => (p.1, (p.2.1, (p.2.2, (idA, idB))))) <$>
      (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)).eval (.cons s (.cons qv .nil)) := by
  rw [liftPadC_elimDynHandlePre_eq L I f Emb tbl Rt c]
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v2, Expr.v4, Env.get, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  rw [comp_renameM_eval_eq ren3 _ (ren3_get_env idA idB s qv), liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB c (.cons s (.cons qv .nil))]
  exact bind_congr fun o => by rcases o with ⟨r, s'⟩ | ⟨chv, pv, s'⟩ <;> rfl

theorem liftPadC_elimDynResume_eval {σ π rIn2 R : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, π, rIn2] (.prod R σ))
    (s : σ.denote) (pv : π.denote) (y : rIn2.denote) :
    (liftPadC I f Emb tbl Rt
      (.bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (.bind (Comp.renameM ren4 (elimDynComp L c)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))))).eval
      (.cons (s, (idA, idB)) (.cons pv (.cons y .nil))) =
    (fun p => (p.1, (p.2, (idA, idB)))) <$>
      (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)).eval (.cons s (.cons pv (.cons y .nil))) := by
  rw [liftPadC_elimDynResume_eq L I f Emb tbl Rt c]
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v3, Expr.v4, Env.get, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  rw [comp_renameM_eval_eq ren4 _ (ren4_get_env idA idB s pv y), liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB c (.cons s (.cons pv (.cons y .nil)))]

theorem liftPadC_elimDynFinish2_eval {σ aOut rIn2 out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut, rIn2] out)
    (s : σ.denote) (b : aOut.denote) (y : rIn2.denote) :
    (liftPadC I f Emb tbl Rt
      (.bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (Comp.renameM ren4 (elimDynComp L c))))))).eval
      (.cons (s, (idA, idB)) (.cons b (.cons y .nil))) =
    (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)).eval (.cons s (.cons b (.cons y .nil))) := by
  rw [liftPadC_elimDynFinish2_eq L I f Emb tbl Rt c]
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v3, Env.get, pure_bind]
  rw [comp_renameM_eval_eq ren4 _ (ren4_get_env idA idB s b y)]
  exact liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB c (.cons s (.cons b (.cons y .nil)))

end ElimDynPhaseEval

/-- Generic 1-stage `CostedReduction.eval` equality from a state-projection `g : σ_stat → σ_dyn`
relating phase `.eval`s. -/
theorem costedRed_eval_of_phase_map {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rInD rInS aIn aOut out : Ty S}
    (RD : CostedReduction O I G Cd rInD aIn aOut out)
    (RS : CostedReduction O I G Cd rInS aIn aOut out)
    (g : RS.σ.denote → RD.σ.denote)
    (xD : rInD.denote) (xS : rInS.denote)
    (hInit : RD.init.eval (.cons xD .nil) =
      (fun p => (p.1, g p.2)) <$> RS.init.eval (.cons xS .nil))
    (hStep : ∀ s qv, RD.handle.eval (.cons (g s) (.cons qv .nil)) =
      (fun p => (p.1, g p.2)) <$> RS.handle.eval (.cons s (.cons qv .nil)))
    (hFin : ∀ s b, RD.finish.eval (.cons (g s) (.cons b .nil)) =
      RS.finish.eval (.cons s (.cons b .nil)))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) :
    RD.eval Adv xD = RS.eval Adv xS := by
  have hLoop : ∀ {α : Type} (Z : OracleComp (unifSpec + G) α) (s : RS.σ.denote),
      (simulateQ RD.impl Z).run (g s) =
        (fun p => (p.1, g p.2)) <$> (simulateQ RS.impl Z).run s := by
    intro α Z
    induction Z using OracleComp.inductionOn with
    | pure a => intro s; simp
    | query_bind qy mx ih =>
      intro s
      dsimp only [CostedReduction.impl]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      rcases qy with u | t
      · simp only [handlerImpl, StateT.run_lift, bind_assoc, pure_bind,
          map_bind]
        exact bind_congr fun v => ih v s
      · simp only [handlerImpl, StateT.run_mk, hStep s (Cd.qenc t), map_bind,
          bind_map_left, bind_assoc, pure_bind]
        exact bind_congr fun q => ih (Cd.rdec t q.1) q.2
  unfold CostedReduction.eval
  rw [hInit, bind_map_left]
  refine bind_congr fun ⟨a, s⟩ => ?_
  dsimp only
  rw [hLoop (Adv a) s, bind_map_left]
  exact bind_congr fun ⟨b, s'⟩ => hFin s' b

/-- Generic 2-stage `(eval1 >>= eval2)` equality from a state-projection `g : σ_stat → σ_dyn`
(with `RD.π = RS.π`) relating all 6 phase `.eval`s. -/
theorem twoStageRed_run_of_phase_map {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rInD rInS aIn aOut ch rIn2 out : Ty S}
    (RD : TwoStageCostedReduction O I G Cd rInD aIn aOut ch rIn2 out)
    (RS : TwoStageCostedReduction O I G Cd rInS aIn aOut ch rIn2 out)
    (hπ : RD.π = RS.π)
    (g : RS.σ.denote → RD.σ.denote)
    (xD : rInD.denote) (xS : rInS.denote)
    (hInit : RD.init.eval (.cons xD .nil) =
      (fun p => (p.1, g p.2)) <$> RS.init.eval (.cons xS .nil))
    (hPre : ∀ s qv, RD.handlePre.eval (.cons (g s) (.cons qv .nil)) =
      (fun o : (Cd.R.denote × RS.σ.denote) ⊕ (ch.denote × RS.π.denote × RS.σ.denote) =>
        match o with
        | .inl (r, s') => .inl (r, g s')
        | .inr (c, pv, s') => .inr (c, hπ ▸ pv, g s')) <$>
        RS.handlePre.eval (.cons s (.cons qv .nil)))
    (hCD : ∀ s b, RD.chDone.eval (.cons (g s) (.cons b .nil)) =
      RS.chDone.eval (.cons s (.cons b .nil)))
    (hRes : ∀ s (pv : RS.π.denote) y,
      RD.resume.eval (.cons (g s) (.cons (hπ ▸ pv) (.cons y .nil))) =
        (fun p => (p.1, g p.2)) <$> RS.resume.eval (.cons s (.cons pv (.cons y .nil))))
    (hPost : ∀ s qv, RD.handlePost.eval (.cons (g s) (.cons qv .nil)) =
      (fun p => (p.1, g p.2)) <$> RS.handlePost.eval (.cons s (.cons qv .nil)))
    (hFin : ∀ s b y, RD.finish.eval (.cons (g s) (.cons b (.cons y .nil))) =
      RS.finish.eval (.cons s (.cons b (.cons y .nil))))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (y : rIn2.denote) (q₁ q₂ : ℕ) (dflt : aOut.denote) :
    (RD.eval1 Adv xD q₁ dflt >>= fun o => RD.eval2 o.2 y q₂ dflt) =
      (RS.eval1 Adv xS q₁ dflt >>= fun o => RS.eval2 o.2 y q₂ dflt) := by
  have hRunFuel : ∀ {α : Type} (oa : OracleComp (unifSpec + G) α) (d₀ : α) (fuel : ℕ)
      (s : RS.σ.denote),
      runFuel (C := Cd) RD.handlePost d₀ oa fuel (g s) =
        (fun p => (p.1, g p.2)) <$> runFuel (C := Cd) RS.handlePost d₀ oa fuel s := by
    intro α oa d₀
    induction oa using OracleComp.inductionOn with
    | pure a => intro fuel s; simp [runFuel]
    | query_bind qy k ih =>
      intro fuel s
      simp only [runFuel, OracleComp.construct_query_bind]
      rcases qy with n | t
      · simp only [map_bind]
        exact bind_congr fun u => ih u fuel s
      · cases fuel with
        | zero => simp
        | succ f =>
          simp only [hPost s (Cd.qenc t), bind_map_left, map_bind]
          exact bind_congr fun p => ih (Cd.rdec t p.1) f p.2
  let mapMidG : Mid G aOut.denote RS.π.denote RS.σ.denote ch.denote →
      Mid G aOut.denote RD.π.denote RD.σ.denote ch.denote
    | .done b s => .done b (g s)
    | .paused t c pv s k => .paused t c (hπ ▸ pv) (g s) k
  have hRun1 : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (s : RS.σ.denote),
      RD.run1 dflt oa fuel (g s) = mapMidG <$> RS.run1 dflt oa fuel s := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro fuel s; simp [TwoStageCostedReduction.run1, mapMidG]
    | query_bind qy k ih =>
      intro fuel s
      simp only [TwoStageCostedReduction.run1, OracleComp.construct_query_bind]
      rcases qy with n | t
      · simp only [map_bind]
        exact bind_congr fun u => ih u fuel s
      · cases fuel with
        | zero => simp [mapMidG]
        | succ f =>
          simp only [hPre s (Cd.qenc t), bind_map_left, map_bind]
          refine bind_congr fun u => ?_
          rcases u with ⟨v, s1⟩ | ⟨c, pv, s1⟩
          · exact ih (Cd.rdec t v) f s1
          · simp [mapMidG]
  have hEval1 : RD.eval1 Adv xD q₁ dflt =
      (fun p => (p.1, mapMidG p.2)) <$> RS.eval1 Adv xS q₁ dflt := by
    dsimp only [TwoStageCostedReduction.eval1]
    rw [hInit, bind_map_left, map_bind]
    refine bind_congr fun p => ?_
    rw [hRun1 (Adv p.1) q₁ p.2, bind_map_left, map_bind]
    refine bind_congr fun m => ?_
    rcases m with ⟨b, s'⟩ | ⟨t, c, pv, s', k⟩ <;> simp [mapMidG, hCD]
  have hEval2 : ∀ m, RD.eval2 (mapMidG m) y q₂ dflt = RS.eval2 m y q₂ dflt := by
    rintro (⟨b, s⟩ | ⟨t, c, pv, s, k⟩)
    · simp only [TwoStageCostedReduction.eval2, mapMidG, pure_bind]
      exact hFin s b y
    · dsimp only [TwoStageCostedReduction.eval2, mapMidG]
      rw [hRes s pv y, bind_map_left]
      refine bind_congr fun r => ?_
      rw [hRunFuel (k (Cd.rdec t r.1)) dflt q₂ r.2, bind_map_left]
      exact bind_congr fun q => hFin q.2 q.1 y
  rw [hEval1, bind_map_left]
  exact bind_congr fun cm => hEval2 cm.2

/-- Replace `rIn` with `.unit` while preserving `.σ`, `.handle`, and `.finish` definitionally, so
`(nativeRC E EC RL (dynOneStageGameCodecCode …) …).step` and `.fin` coincide by `rfl` with
`oneStageGameCodecCode`. -/
@[expose] def toUnitInRed {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (e₀ : Expr O [.unit] rIn)
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    CostedReduction O I G Cd .unit aIn aOut out where
  σ := R.σ
  init := .bind (.ret e₀) (Comp.renameM (fun ⦃_⦄ v => match v with | .zero => .zero) R.init)
  handle := R.handle
  finish := R.finish

theorem desInit_dynOneStage {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW κ : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I) G Cd
      (dynInTy .unit) .unit .bool .bool)
    (qDes : ℕ → List (MainSecurity.RAMInstr numRegs)) (qDesLen : ℕ)
    (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [])
    (tD tS xMax : ℕ) (htD : 2 ^ 17 ≤ tD)
    (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := dynOneStageGameCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 qDes qDesLen hqD rSer tD tS
    let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
    let xU : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
    let ws := (advWire ℓ Pt W g dU ()).withBridge (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    ∃ InD : List Bool → (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote → Prop,
      DesOK (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax).init RL.init) 1
        (cc.desLen (dynInTy .unit)) (fsHB ℓ n) cc.tD (dynInTy .unit) InD ∧
      InD (ws.cIn.encode xU) xU ∧ InOK w (fsHB ℓ n) (ws.cIn.encode xU) := by
  intro hw0 _ _ cc dU xU ws
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hLenX : (BitCodec.encode xU).length = 512 := by
    change (BitCodec.encode (idA, idB) ++ BitCodec.encode ()).length = 512
    rw [List.length_append, encode_idKeyPair_length, encode_unit_length]; rfl
  refine ⟨fun bs v => bs = BitCodec.encode xU ∧ v = xU, ?_, ⟨rfl, rfl⟩, ?_⟩
  · have hblk := blockAt_initN_des w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax
    dsimp only [cc, dynOneStageGameCodecCode] at hblk ⊢
    have hEqT : tD = 3 + (tD - 3) := by omega
    rw [hEqT]
    refine phaseDesCode_desOK_flat hw0 hPt (dynInTy .unit) rfl rfl RAMMacros.none _ 1 (fsHB ℓ n)
      (tD - 3) (fun bs v => bs = BitCodec.encode xU ∧ v = xU) (fun bs v ⟨hbs, hv⟩ => ?_) hblk
    subst hbs; subst hv
    refine ⟨(sLayPt_layEnc (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ xU).symm,
      ⟨valFitsW_idsT (by omega) idA idB, trivial⟩, ?_⟩
    rw [hLenX]
    dsimp only [dynInTy, IdsT, flatDesConst]
    omega
  · refine inOK_of_len_le_slot hWin hℓ hW _ ?_
    change (BitCodec.encode xU).length ≤ sessQueryMaxSlot ℓ n
    rw [hLenX]; unfold sessQueryMaxSlot; omega

theorem serInit_dynOneStage {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW κ : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (hWin : RAMWordWindow w)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I) G Cd
      (dynInTy .unit) .unit .bool .bool)
    (qDes : ℕ → List (MainSecurity.RAMInstr numRegs)) (qDesLen : ℕ)
    (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [])
    (tD tS xMax : ℕ) (htS : 2 ^ 10 ≤ tS)
    (hlI : ∀ offs dst o,
      ((compileComp w E EC RL.init) offs dst o).length = compLen E EC RL.init) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := dynOneStageGameCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 qDes qDesLen hqD rSer tD tS
    let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
    let ws := (advWire ℓ Pt W g dU ()).withBridge (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    ∃ Out : List Bool → Unit → Prop,
      SerNatOKP (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax).init RL.init)
        (1 + cc.desLen (dynInTy .unit) + 5 + compLen E EC RL.init + 7 + 2) (cc.serLen .unit)
        (fsHB ℓ n) (Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q)) cc.tS .unit (fun _ => True)
        (fun _ => True) Out ∧
      ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r := by
  intro hw0 _ _ cc dU ws
  let S0 := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  refine ⟨fun bs r => bs = S0.bits r, ?_, fun _ r _ => Subsingleton.elim _ r⟩
  have hblk := blockAt_initN_ser w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax
    (hlI [1] fsDst (1 + cc.desLen (dynInTy .unit) + 5))
  dsimp only [cc, dynOneStageGameCodecCode] at hblk ⊢
  refine serNatOKP_of_nwTSerCode hw0 S0 (fun v _ => ?_) hblk
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl [] v
  dsimp only [S0, ofNSerI, flatNSer]
  have h0 : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits v).length = 0 :=
    rfl
  have hc0 : flatTimeConst (S := atomicSig ℓ Pt) .unit [] = 0 := rfl
  rw [h0, hc0] at ht
  omega

/-- `RedGenOK1Sum 35` for `dynFsSlotWireRed` (`#33`). -/
theorem dynSlotWireRed_gen_sum {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOK1Sum 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotWireRed m).E
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotWireRed m).EC
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotWireRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro hw0 _ _
  exact sumInl_gen_of_asmOn_ops_sum _ _ _ _ (fun g : Sum _ _ => g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hWin.1) (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hWin.1 _ rfl)
    (slotOtccaQC_ok C encT hw0 hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by have := hWin.1; omega)) (dynFsSlotWireRedR_ops ℓ C encT hw0 (fsQ q) m)
    (redQueriesIn_liftRestRed_isLeft _ _ _ _ _) (by have := hWin.1; omega) (by have := hWin.2; omega)

/-- `RedGenOK1Sum 35` for `dynFsLSaltRed` (`#32`). -/
theorem dynLSaltRed_gen_sum {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) (saltPrfWireSurjR ℓ Pt w hw0)
    RedGenOK1Sum 35 w RAMMacros.none (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n)
      (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lSaltRed.E
      (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lSaltRed.EC
      (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))) := by
  intro hw0 _ _
  exact sumInl_gen_of_asmOn_ops_sum _ _ _ _ (fun g : Sum _ _ => g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hWin.1) (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT SaltPrfG hWin.1 _ rfl)
    (saltPrfQC_ok C encT hw0 hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by have := hWin.1; omega)) (dynFsLSaltRedR_ops ℓ C encT hw0)
    (redQueriesIn_liftRestRed_isLeft _ _ _ _ _) (by have := hWin.1; omega) (by have := hWin.2; omega)

/-- `RedGenOKSum 35` for `dynFsPrgRedZero` (`#35`). -/
theorem dynPrgRedZero_gen_sum {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedZero m).E
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedZero m).EC
      (fsLiftCoin2R ℓ Pt C encT w hw0
        (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsPrgRedZero (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro hw0 _ _
  exact sumInl_gen2_of_asmOn_ops_sum _ _ _ _ (fun g : Sum _ _ => g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hWin.1) (by rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hWin.1 _)
    (fsCoinQC_ok C encT hw0 hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by have := hWin.1; omega)) (dynFsPrgRedZeroR_ops ℓ C encT hw0 (fsQ q) m)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _) (by have := hWin.1; omega) (by have := hWin.2; omega)

/-- `RedGenOKSum 35` for `dynFsPrgRedAuth` (`#36`). -/
theorem dynPrgRedAuth_gen_sum {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedAuth m).E
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedAuth m).EC
      (fsLiftCoin2R ℓ Pt C encT w hw0
        (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsPrgRedAuth (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro hw0 _ _
  exact sumInl_gen2_of_asmOn_ops_sum _ _ _ _ (fun g : Sum _ _ => g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hWin.1) (by rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hWin.1 _)
    (fsCoinQC_ok C encT hw0 hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by have := hWin.1; omega)) (dynFsPrgRedAuthR_ops ℓ C encT hw0 (fsQ q) m)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _) (by have := hWin.1; omega) (by have := hWin.2; omega)

/-- `RedGenOKSum 35` for `dynFsMultiRed` (`#37`). -/
theorem dynMultiRed_gen_sum {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRed la).E
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRed la).EC
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsMultiRed (Pt := Pt) ℓ C encT (fsQ q) la))) := by
  intro hw0 _ _
  exact sumInl_gen2_of_asmOn_ops_sum _ _ _ _ (fun g : Sum _ _ => g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hWin.1) (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hWin.1 _ rfl)
    (slotOtccaQC_ok C encT hw0 hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by have := hWin.1; omega)) (dynFsMultiRedR_ops ℓ C encT hw0 (fsQ q) la)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _) (by have := hWin.1; omega) (by have := hWin.2; omega)

/-- `RedGenOKSum 35` for `dynFsMultiRedAuth` (`#38`). -/
theorem dynMultiRedAuth_gen_sum {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRedAuth la).E
      ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRedAuth la).EC
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsMultiRedAuth (Pt := Pt) ℓ C encT (fsQ q) la))) := by
  intro hw0 _ _
  exact sumInl_gen2_of_asmOn_ops_sum _ _ _ _ (fun g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag => g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hWin.1) (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hWin.1 _ rfl)
    (slotOtccaQC_ok C encT hw0 hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by have := hWin.1; omega)) (dynFsMultiRedAuthR_ops ℓ C encT hw0 (fsQ q) la)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _) (by have := hWin.1; omega) (by have := hWin.2; omega)


/-! ### §2B.5a. `1`-Lipschitz `compReq` Transfer, Source `noLIdsC`/`niceIterC` Certificates,
and `lWire` Sharp `cDepth` -/

private def tblStdReq {S : Sig} {O : Ops S} (t : Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl O) : Prop :=
  ∀ o io, t o = some io → ∀ r, io.req r = max 2 (r + 1)

private theorem tblStdReq_orElse {S : Sig} {O : Ops S}
    {t₁ t₂ : Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl O} (h₁ : tblStdReq t₁) (h₂ : tblStdReq t₂) :
    tblStdReq (t₁.orElse t₂) := fun o io h r => by
  unfold Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse at h
  cases ht : t₁ o with
  | some io₁ => rw [ht] at h; injection h with h; subst h; exact h₁ o io₁ ht r
  | none => rw [ht] at h; exact h₂ o io h r

private theorem tblStdReq_blobEqTbl {S : Sig} {O : Ops S} (w : ℕ) {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.BlobEqSpec enc o)) :
    tblStdReq (Computational.Proofs.WordRAM.Compile.InlineBlobEq.blobEqTbl w spec?) := fun o io h _ => by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

private theorem tblStdReq_signalMsgParse (ℓ : ℕ) (Pt : Type) (w : ℕ) : tblStdReq (atomicSignalMsgParseTbl ℓ Pt w) :=
  fun o io h _ => by cases o <;> simp only [atomicSignalMsgParseTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl)

private theorem tblStdReq_compPreKeyTbl (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    tblStdReq (Computational.Proofs.WordRAM.Compile.CompMFTable.compPreKeyTbl ℓ Pt w) :=
  tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineWireInner.atomicWireInnerTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
    (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineParsePreKey.atomicParsePreKeyTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
      (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlinePartneredInner.atomicPartneredInnerTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
        (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin.atomicSpqrStateJoinTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
          (tblStdReq_signalMsgParse ℓ Pt w))))

private theorem tblStdReq_atomicL1bTbl (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    tblStdReq (Computational.Proofs.WordRAM.Compile.InlineWordOps2.atomicL1bTbl ℓ Pt w) :=
  tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineWordOps.atomicWordTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
    (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineWordOps2.atomicScalarTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl)) (tblStdReq_blobEqTbl w _))

private theorem tblStdReq_compMFTbl (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    tblStdReq (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w) :=
  tblStdReq_orElse
    (tblStdReq_orElse
      (tblStdReq_orElse (tblStdReq_orElse (tblStdReq_blobEqTbl w _) (tblStdReq_atomicL1bTbl ℓ Pt w))
        (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineScalarOps.atomicScalarWordTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
          (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineCheckShortCt.atomicCheckShortCtTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
            (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineBvXor.atomicBvXorTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl)))))
      (tblStdReq_orElse
        (fun o io h _ => by obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := Computational.Proofs.WordRAM.Compile.InlineLitOps.atomicLitTbl_cases ℓ Pt w _ o io h; rfl)
        (tblStdReq_orElse
          (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineFixedLitOps.atomicFixedLitTbl, reduceCtorEq] at h; all_goals (split at h <;> simp only [reduceCtorEq, Option.some.injEq] at h; subst h; rfl))
          (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineBv512Lit.atomicBv512LitTbl, reduceCtorEq] at h; all_goals (split at h <;> simp only [reduceCtorEq, Option.some.injEq] at h; subst h; rfl)))))
    (tblStdReq_orElse
      (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineFinVal.atomicFinValTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
        (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineConvOps.atomicConvTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
          (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineBeConvOps.atomicBeConvTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
            (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineKeySerOps.atomicKeySerTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
              (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps.atomicKeyDeserTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
                (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps.atomicSplitWhisperTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
                  (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlinePlainOps.atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
                    (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineWrapWhisper.atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
                      (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble.atomicSpqrAssembleTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
                        (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble.atomicSpqrPreambleTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
                          (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineWrapPreKey.atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
                            (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit.atomicGhostStateFullTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
                              (tblStdReq_compPreKeyTbl ℓ Pt w)))))))))))))
      (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineBytesOps.atomicBytesTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
        (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineBytesLt.atomicBytesLtTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
          (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineDeconvOps.atomicDeconvTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
            (tblStdReq_orElse (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineVarintOps.atomicVarintTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))
              (tblStdReq_orElse
                (fun o io h _ => by
                  cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineWordConvExtra.atomicWordConvExtraTbl, reduceCtorEq] at h
                  · simp only [Option.some.injEq] at h; subst h; rfl
                  · simp only [Option.some.injEq] at h; subst h; rfl
                  · split at h <;> simp only [reduceCtorEq, Option.some.injEq] at h; subst h; rfl)
                (fun o io h _ => by cases o <;> simp only [Computational.Proofs.WordRAM.Compile.InlineBytesAppend.atomicBytesAppendTbl, reduceCtorEq, Option.some.injEq] at h; all_goals (subst h; rfl))))))))

structure OneLipE {S : Sig} {O : Ops S} (E : ExtCode O) : Prop where
  op : ∀ o a b, a ≤ b + 1 → E.opReq o a ≤ E.opReq o b + 1
  findB : ∀ k l₁ l₂ q₁ q₂, l₁ ≤ l₂ + 1 → q₁ ≤ q₂ + 1 → E.findBReq k l₁ q₁ ≤ E.findBReq k l₂ q₂ + 1
  anyB : ∀ k l₁ l₂ q₁ q₂, l₁ ≤ l₂ + 1 → q₁ ≤ q₂ + 1 → E.anyBReq k l₁ q₁ ≤ E.anyBReq k l₂ q₂ + 1
  mapB : ∀ k l₁ l₂ f₁ f₂, l₁ ≤ l₂ + 1 → f₁ ≤ f₂ + 1 → E.mapBReq k l₁ f₁ ≤ E.mapBReq k l₂ f₂ + 1
  foldrB : ∀ k l₁ l₂ z₁ z₂ f₁ f₂, l₁ ≤ l₂ + 1 → z₁ ≤ z₂ + 1 → f₁ ≤ f₂ + 1 → E.foldrBReq k l₁ z₁ f₁ ≤ E.foldrBReq k l₂ z₂ f₂ + 1

private theorem oneLipE_sumInl_inline {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {O_rest : Ops (atomicSig ℓ Pt)}
    {t : Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl (ReductionDsl.atomicPureOps ℓ Pt)} (ht : tblStdReq t) :
    OneLipE (Computational.Proofs.WordRAM.Session.FsExtCode.ExtCode.sumInl O_rest
      (Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE t)) where
  op o a b hab := by
    rcases o with o | _
    · dsimp only [Computational.Proofs.WordRAM.Session.FsExtCode.ExtCode.sumInl, Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE, Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      cases hto : t o with
      | some io => simp only [ht o io hto a, ht o io hto b]; omega
      | none => exact hab
    · dsimp only [Computational.Proofs.WordRAM.Session.FsExtCode.ExtCode.sumInl]; omega
  findB _ _ _ _ _ h1 h2 := by dsimp only [Computational.Proofs.WordRAM.Session.FsExtCode.ExtCode.sumInl, Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE, Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase, Computational.Proofs.WordRAM.Compile.Templates.ListSearch.findBReq]; omega
  anyB _ _ _ _ _ h1 h2 := by dsimp only [Computational.Proofs.WordRAM.Session.FsExtCode.ExtCode.sumInl, Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE, Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase, Computational.Proofs.WordRAM.Compile.Templates.ListSearch.anyBReq]; omega
  mapB _ _ _ _ _ h1 h2 := by dsimp only [Computational.Proofs.WordRAM.Session.FsExtCode.ExtCode.sumInl, Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE, Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase, Computational.Proofs.WordRAM.Compile.Templates.ListMap.mapBReq]; omega
  foldrB _ _ _ _ _ _ _ h1 h2 h3 := by dsimp only [Computational.Proofs.WordRAM.Session.FsExtCode.ExtCode.sumInl, Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE, Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase, Computational.Proofs.WordRAM.Compile.Templates.ListMap.foldrBReq]; omega

theorem oneLipE_fsEMF (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) :
    OneLipE (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) :=
  oneLipE_sumInl_inline (tblStdReq_orElse (tblStdReq_compMFTbl ℓ Pt w) (tblStdReq_signalMsgParse ℓ Pt w))

private theorem inlineE_opReq_of_covers {S : Sig} {O : Ops S} {t : Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl O}
    (ht : tblStdReq t) {o : O.Op} (hc : t.Covers o) (r : ℕ) :
    (Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE t).opReq o r = max 2 (r + 1) := by
  dsimp only [Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE, Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
  cases h : t o with | none => exact absurd h hc | some io => exact ht o io h r

private theorem fsEMF_idKeyOfPbytes_req (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey) (w r : ℕ) :
    (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)).opReq (.inl .idKeyOfPbytes) r = max 2 (r + 1) := by
  have hcov : ((Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w)).Covers .idKeyOfPbytes :=
    Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse_covers (.inl (Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse_covers (.inr (Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse_covers (.inr (Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse_covers (.inr (Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse_covers (.inr (Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse_covers (.inl (Computational.Proofs.WordRAM.Compile.InlineDeconvOps.atomicDeconvTbl_covers_idKeyOfPbytes ℓ Pt w))))))))))))
  exact inlineE_opReq_of_covers (tblStdReq_orElse (tblStdReq_compMFTbl ℓ Pt w) (tblStdReq_signalMsgParse ℓ Pt w)) hcov r

private theorem fsEMF_pbytesLit32_req (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    {w : ℕ} (hw : 64 ≤ w) (v : List UInt8) (hv : v.length = 32) (r : ℕ) :
    (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)).opReq (.inl (.pbytesLit 32 v)) r = max 2 (r + 1) := by
  have hcond : v.length ≤ Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK ∧ 9 * v.length + 1 < 2 ^ w := by
    rw [hv]; exact ⟨by decide, lt_of_lt_of_le (by decide : 9 * 32 + 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)⟩
  have hlit : (Computational.Proofs.WordRAM.Compile.InlineLitOps.atomicLitTbl ℓ Pt w Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK).Covers (.pbytesLit 32 v) := by
    simp only [Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.Covers, Computational.Proofs.WordRAM.Compile.InlineLitOps.atomicLitTbl, hcond, and_self, ↓reduceIte]; exact Option.some_ne_none _
  exact inlineE_opReq_of_covers (tblStdReq_orElse (tblStdReq_compMFTbl ℓ Pt w) (tblStdReq_signalMsgParse ℓ Pt w))
    (Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse_covers (.inl (Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse_covers (.inl (Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse_covers (.inr (Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse_covers (.inl hlit)))))))) r

structure OneLipEC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (EC : ExtCodeC O I) : Prop where
  ite : ∀ b₁ b₂ c₁ c₂ d₁ d₂, b₁ ≤ b₂ + 1 → c₁ ≤ c₂ + 1 → d₁ ≤ d₂ + 1 → EC.iteReq b₁ c₁ d₁ ≤ EC.iteReq b₂ c₂ d₂ + 1
  caseOpt : ∀ e₁ e₂ n₁ n₂ s₁ s₂, e₁ ≤ e₂ + 1 → n₁ ≤ n₂ + 1 → s₁ ≤ s₂ + 1 → EC.caseOptReq e₁ n₁ s₁ ≤ EC.caseOptReq e₂ n₂ s₂ + 1
  caseSum : ∀ e₁ e₂ l₁ l₂ r₁ r₂, e₁ ≤ e₂ + 1 → l₁ ≤ l₂ + 1 → r₁ ≤ r₂ + 1 → EC.caseSumReq e₁ l₁ r₁ ≤ EC.caseSumReq e₂ l₂ r₂ + 1
  sample : ∀ s a b, a ≤ b + 1 → EC.sampleReq s a ≤ EC.sampleReq s b + 1
  query : ∀ g a b, a ≤ b + 1 → EC.queryReq g a ≤ EC.queryReq g b + 1
  iter : ∀ n e₁ e₂ b₁ b₂, e₁ ≤ e₂ + 1 → b₁ ≤ b₂ + 1 → EC.iterReq n e₁ b₁ ≤ EC.iterReq n e₂ b₂ + 1
  findM : ∀ k e₁ e₂ b₁ b₂, e₁ ≤ e₂ + 1 → b₁ ≤ b₂ + 1 → EC.findMReq k e₁ b₁ ≤ EC.findMReq k e₂ b₂ + 1
  anyM : ∀ k e₁ e₂ b₁ b₂, e₁ ≤ e₂ + 1 → b₁ ≤ b₂ + 1 → EC.anyMReq k e₁ b₁ ≤ EC.anyMReq k e₂ b₂ + 1
  mapM : ∀ k e₁ e₂ b₁ b₂, e₁ ≤ e₂ + 1 → b₁ ≤ b₂ + 1 → EC.mapMReq k e₁ b₁ ≤ EC.mapMReq k e₂ b₂ + 1
  consumeM : ∀ k l₁ l₂ p₁ p₂ m₁ m₂, l₁ ≤ l₂ + 1 → p₁ ≤ p₂ + 1 → m₁ ≤ m₂ + 1 → EC.consumeFirstMReq k l₁ p₁ m₁ ≤ EC.consumeFirstMReq k l₂ p₂ m₂ + 1
  foldM : ∀ k l₁ l₂ z₁ z₂ f₁ f₂, l₁ ≤ l₂ + 1 → z₁ ≤ z₂ + 1 → f₁ ≤ f₂ + 1 → EC.foldMReq k l₁ z₁ f₁ ≤ EC.foldMReq k l₂ z₂ f₂ + 1

theorem oneLipEC_asm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode I)
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode I) :
    OneLipEC (asmExtCodeC (O := O) sc qc concreteCompMapCfmCode) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    dsimp [asmExtCodeC, concreteCompMapCfmCode, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC,
      Computational.Proofs.WordRAM.Compile.ExtAssembleC.mkCompListHoles, Computational.Proofs.WordRAM.Compile.ExtAssembleC.findMReq,
      Computational.Proofs.WordRAM.Compile.ExtAssembleC.anyMReq, Computational.Proofs.WordRAM.Compile.CompMapM.mapMReq,
      Computational.Proofs.WordRAM.Compile.CompConsumeFirst.consumeFirstMReq, Computational.Proofs.WordRAM.Compile.CompFoldM.foldMReq] <;> omega

theorem oneLipEC_unpad {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I' : Iface S T}
    (Rt : RestQ S T) {EC : ExtCodeC O (Iface.addRest I' Rt)} (hEC : OneLipEC EC) : OneLipEC (unpadEC I' Rt EC) :=
  ⟨hEC.ite, hEC.caseOpt, hEC.caseSum, hEC.sample, fun g => hEC.query (.inl g), hEC.iter, hEC.findM, hEC.anyM, hEC.mapM, hEC.consumeM, hEC.foldM⟩

private theorem exprReq_elimDynExpr_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {E : ExtCode O} (hE : OneLipE E)
    (hIdKey : ∀ r, E.opReq (emb.toOp .idKeyOfPbytes) r = max 2 (r + 1))
    (hPbytes : ∀ (v : List UInt8), v.length = 32 → ∀ r, E.opReq (emb.toOp (.pbytesLit 32 v)) r = max 2 (r + 1))
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true → exprReq E (elimDynExpr L e) ≤ exprReq E (instDynExpr L idA idB e) + 1 := by
  intro Γ t e hno; induction e with
  | findB k a b iha ihb => simp only [noLIdsE, Bool.and_eq_true] at hno; exact hE.findB k _ _ _ _ (iha hno.1) (ihb hno.2)
  | anyB k a b iha ihb => simp only [noLIdsE, Bool.and_eq_true] at hno; exact hE.anyB k _ _ _ _ (iha hno.1) (ihb hno.2)
  | mapB k a b iha ihb => simp only [noLIdsE, Bool.and_eq_true] at hno; exact hE.mapB k _ _ _ _ (iha hno.1) (ihb hno.2)
  | foldrB k c a b ihc iha ihb => simp only [noLIdsE, Bool.and_eq_true] at hno; exact hE.foldrB k _ _ _ _ _ _ (ihc hno.1.1) (iha hno.1.2) (ihb hno.2)
  | @op Γ₀ o a ih =>
    rcases o with o | (isB | odd)
    · exact hE.op o _ _ (ih hno)
    · have := ih hno; dsimp only [elimDynExpr, instDynExpr]
      rw [exprReq_mkPure emb E, exprReq_mkPure emb E, hIdKey, hPbytes _ (by simp [CryptoVerification.E2E.vecU8])]
      cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, exprReq] <;> omega
    · exact Bool.noConfusion hno
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb | tset c a b ihc iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno; have := ihc hno.1.1; have := iha hno.1.2; have := ihb hno.2; simp only [elimDynExpr, instDynExpr, exprReq]; omega
  | _ => simp_all [noLIdsE, elimDynExpr, instDynExpr, exprReq] <;> omega

private theorem compReq_liftE_op_some {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (E : ExtCode O) (EC : ExtCodeC O (withOpQ I Emb tbl stbl)) {Γ : List (Ty S)}
    (o : O.Op) (ho : (tbl o).isSome = true) (a : Expr O Γ (O.dom o)) :
    compReq E EC (liftE I Emb tbl stbl (.op o a)) =
      max 3 (max (compReq E EC (liftE I Emb tbl stbl a) + 1)
        (max 3 (max (EC.queryReq (.inl ⟨o, ho⟩) 1 + 1) (exprReq E ((tbl o).get ho).post + 2)) + 2)) := by
  let gq : (withOpQ I Emb tbl stbl).Tag := .inl ⟨o, ho⟩
  let q : Comp O (withOpQ I Emb tbl stbl) (O.dom o :: Γ) ((withOpQ I Emb tbl stbl).cod gq) := .query gq (.var .zero)
  have hLift : liftE I Emb tbl stbl (.op o a) = .bind (liftE I Emb tbl stbl a) (.bind q (.ret (((tbl o).get ho).postE Γ))) := by
    dsimp only [liftE]; simp only [ho, ↓reduceDIte]; rfl
  rw [hLift]
  change max 3 (max (compReq E EC (liftE I Emb tbl stbl a) + 1) (max 3 (max (compReq E EC q + 1) (exprReq E (((tbl o).get ho).postE Γ) + 2)) + 2)) = _
  rw [show compReq E EC q = EC.queryReq (.inl ⟨o, ho⟩) 1 from rfl, show exprReq E (((tbl o).get ho).postE Γ) = exprReq E ((tbl o).get ho).post from exprReq_renameM E _ _]

private theorem compReq_liftE_elimDynExpr_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) {E : ExtCode O} (hE : OneLipE E)
    (hIdKey : ∀ r, E.opReq (emb.toOp .idKeyOfPbytes) r = max 2 (r + 1))
    (hPbytes : ∀ (v : List UInt8), v.length = 32 → ∀ r, E.opReq (emb.toOp (.pbytesLit 32 v)) r = max 2 (r + 1))
    {EC : ExtCodeC O (withOpQ I Emb tbl stbl)} (hEC : OneLipEC EC) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true →
      compReq E EC (liftE I Emb tbl stbl (elimDynExpr L e)) ≤ compReq E EC (liftE I Emb tbl stbl (instDynExpr L idA idB e)) + 1 := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t e hno; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [elimDynExpr, instDynExpr, liftE, compReq, exprReq]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
    have := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB a hno; have := ih hno
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte, compReq, exprReq] <;> omega
  | letE a b iha ihb | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB a hno.1; have := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB b hno.2
    have := iha hno.1; have := ihb hno.2; simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte, compReq, exprReq, Comp.wk1, compReq_renameM] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB c hno.1.1; have := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB a hno.1.2; have := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB b hno.2
    have hc := ihc hno.1.1; have ha := iha hno.1.2; have hb := ihb hno.2
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
    · simp only [compReq, exprReq]; omega
    · simp only [compReq, exprReq, Comp.wk1, compReq_renameM]
      first | (have := hEC.ite 1 1 _ _ _ _ (by omega) ha hb; omega) | (have := hEC.caseOpt 1 1 _ _ _ _ (by omega) ha hb; omega) | (have := hEC.caseSum 1 1 _ _ _ _ (by omega) ha hb; omega)
  | findB k a b iha ihb | anyB k a b iha ihb | mapB k a b iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have haE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB a hno.1; have hbE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB b hno.2
    have ha := iha hno.1; have hb := ihb hno.2; simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
    · simp only [compReq]; first | exact hE.findB k _ _ _ _ haE hbE | exact hE.anyB k _ _ _ _ haE hbE | exact hE.mapB k _ _ _ _ haE hbE
    · simp only [compReq, compReq_renameM, exprReq]; first | (have := hEC.findM k 1 1 _ _ (by omega) hb; omega) | (have := hEC.anyM k 1 1 _ _ (by omega) hb; omega) | (have := hEC.mapM k 1 1 _ _ (by omega) hb; omega)
  | foldrB k a b c iha ihb ihc =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have haE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB a hno.1.1; have hbE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB b hno.1.2; have hcE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB c hno.2
    have ha := iha hno.1.1; have hb := ihb hno.1.2; have hc := ihc hno.2
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
    · simp only [compReq]; exact hE.foldrB k _ _ _ _ _ _ haE hbE hcE
    · simp only [compReq, Comp.wk2, compReq_renameM, exprReq]; have := hEC.foldM k 1 1 1 1 _ _ (by omega) (by omega) hc; omega
  | tset c a b ihc iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB c hno.1.1; have := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB a hno.1.2; have := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB b hno.2
    have := ihc hno.1.1; have := iha hno.1.2; have := ihb hno.2
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs <;> simp_all only [Bool.false_eq_true, ↓reduceIte, compReq, Comp.wk1, Comp.wk2, compReq_renameM, exprReq] <;> omega
  | @op Γ₀ o a ih =>
    rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a ih hno ⊢
      by_cases ho : (tbl o).isSome = true
      · have := ih hno; dsimp only [elimDynExpr, instDynExpr]; rw [compReq_liftE_op_some I Emb tbl stbl E EC o ho, compReq_liftE_op_some I Emb tbl stbl E EC o ho]; omega
      · have haE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB a hno; have := ih hno
        dsimp only [elimDynExpr, instDynExpr, liftE]; simp only [ho, Bool.false_eq_true, ↓reduceDIte, guardQ, qFree, Bool.not_false, Bool.true_and, qFree_elimDynExpr_eq L tbl hPure idA idB]
        split_ifs
        · simp only [compReq, exprReq]; exact hE.op o _ _ haE
        · simp only [compReq, exprReq]; omega
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq), liftE_of_qFree I Emb tbl stbl _ hq]
        exact exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB (.op (Sum.inr (.idKey isB)) a) hno
      · have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          have hqF := Bool.eq_false_iff.mpr hq; dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        have := ih hno; dsimp only [elimDynExpr, instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _ ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (by cases isB <;> rfl),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _ (by rwa [L.qFree_mkPure tbl hPure]),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        dsimp only [compReq]; rw [exprReq_mkPure emb E, exprReq_mkPure emb E, hIdKey, hPbytes _ (by simp [CryptoVerification.E2E.vecU8])]
        cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, exprReq] <;> omega
    · exact Bool.noConfusion hno

private theorem compReq_liftC_elimDynComp_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) {E : ExtCode O} (hE : OneLipE E)
    (hIdKey : ∀ r, E.opReq (emb.toOp .idKeyOfPbytes) r = max 2 (r + 1))
    (hPbytes : ∀ (v : List UInt8), v.length = 32 → ∀ r, E.opReq (emb.toOp (.pbytesLit 32 v)) r = max 2 (r + 1))
    {EC : ExtCodeC O (withOpQ I Emb tbl stbl)} (hEC : OneLipEC EC) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC c = true →
      compReq E EC (liftC I Emb tbl stbl (elimDynComp L c)) ≤ compReq E EC (liftC I Emb tbl stbl (instDynComp L idA idB c)) + 1 := by
  have hPure := emb_qFree_pure emb tbl hTbl
  intro Γ t c hno; induction c with
  | ret e => exact compReq_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl hE hIdKey hPbytes hEC idA idB e hno
  | bind _ _ ihc ihk => simp only [noLIdsC, Bool.and_eq_true] at hno; have := ihc hno.1; have := ihk hno.2; simp only [elimDynComp, instDynComp, liftC, compReq]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    simp only [noLIdsC, Bool.and_eq_true] at hno
    have hbE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB b hno.1.1
    have := compReq_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl hE hIdKey hPbytes hEC idA idB b hno.1.1
    have hc := ihc hno.1.2; have hd := ihd hno.2; simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs
    · simp only [compReq]; first | exact hEC.ite _ _ _ _ _ _ hbE hc hd | exact hEC.caseOpt _ _ _ _ _ _ hbE hc hd | exact hEC.caseSum _ _ _ _ _ _ hbE hc hd
    · simp only [compReq, exprReq, Comp.wk1, compReq_renameM]
      first | (have := hEC.ite 1 1 _ _ _ _ (by omega) hc hd; omega) | (have := hEC.caseOpt 1 1 _ _ _ _ (by omega) hc hd; omega) | (have := hEC.caseSum 1 1 _ _ _ _ (by omega) hc hd; omega)
  | sample s e =>
    have heE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB e hno
    have := compReq_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl hE hIdKey hPbytes hEC idA idB e hno
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    by_cases hs : (stbl s).isSome = true <;> simp only [hs, Bool.false_eq_true, ↓reduceDIte] <;>
      (by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
       · simp only [hq, ↓reduceIte, compReq]; first | exact hEC.query (.inr (.inl ⟨s, hs⟩)) _ _ heE | exact hEC.sample s _ _ heE
       · simp only [hq, Bool.false_eq_true, ↓reduceIte, compReq, exprReq]; omega)
  | query g e =>
    have heE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB e hno
    have := compReq_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl hE hIdKey hPbytes hEC idA idB e hno
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte, compReq]; exact hEC.query (.inr (.inr g)) _ _ heE
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compReq, exprReq]; omega
  | iter k e _ ih | findM k e _ ih | anyM k e _ ih | mapM k e _ ih =>
    simp only [noLIdsC, Bool.and_eq_true] at hno
    have heE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB e hno.1
    have := compReq_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl hE hIdKey hPbytes hEC idA idB e hno.1
    have hb := ih hno.2; simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs
    · simp only [compReq]; first | exact hEC.iter k _ _ _ _ heE hb | exact hEC.findM k _ _ _ _ heE hb | exact hEC.anyM k _ _ _ _ heE hb | exact hEC.mapM k _ _ _ _ heE hb
    · simp only [compReq, compReq_renameM, exprReq]
      first | (have := hEC.iter k 1 1 _ _ (by omega) hb; omega) | (have := hEC.findM k 1 1 _ _ (by omega) hb; omega) | (have := hEC.anyM k 1 1 _ _ (by omega) hb; omega) | (have := hEC.mapM k 1 1 _ _ (by omega) hb; omega)
  | consumeFirstM k l p mk ih =>
    simp only [noLIdsC, Bool.and_eq_true] at hno
    have hlE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB l hno.1.1; have hmkE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB mk hno.2
    have := compReq_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl hE hIdKey hPbytes hEC idA idB l hno.1.1
    have := compReq_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl hE hIdKey hPbytes hEC idA idB mk hno.2
    have hp := ih hno.1.2; simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs
    · simp only [compReq]; exact hEC.consumeM k _ _ _ _ _ _ hlE hp hmkE
    · simp only [compReq, compReq_renameM, exprReq]
      have := hEC.mapM k 1 1 (max 3 (max (compReq E EC (liftE I Emb tbl stbl (elimDynExpr L mk)) + 1) (max 3 (max (1 + 1) (1 + 2)) + 2)))
        (max 3 (max (compReq E EC (liftE I Emb tbl stbl (instDynExpr L idA idB mk)) + 1) (max 3 (max (1 + 1) (1 + 2)) + 2))) (by omega) (by omega)
      have := hEC.consumeM k 1 1 (max 3 (max (max 2 (1 + 1) + 1) (compReq E EC (liftC I Emb tbl stbl (elimDynComp L p)) + 2)))
        (max 3 (max (max 2 (1 + 1) + 1) (compReq E EC (liftC I Emb tbl stbl (instDynComp L idA idB p)) + 2)))
        (max 3 (max (max 2 (1 + 1) + 1) (max 2 (1 + 1) + 2))) (max 3 (max (max 2 (1 + 1) + 1) (max 2 (1 + 1) + 2))) (by omega) (by omega) (by omega)
      omega
  | foldM k l z _ ih =>
    simp only [noLIdsC, Bool.and_eq_true] at hno
    have hlE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB l hno.1.1; have hzE := exprReq_elimDynExpr_le_of_noLIds emb hE hIdKey hPbytes idA idB z hno.1.2
    have := compReq_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl hE hIdKey hPbytes hEC idA idB l hno.1.1
    have := compReq_liftE_elimDynExpr_le_of_noLIds emb I Emb tbl stbl hTbl hE hIdKey hPbytes hEC idA idB z hno.1.2
    have hf := ih hno.2; simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs
    · simp only [compReq]; exact hEC.foldM k _ _ _ _ _ _ hlE hzE hf
    · simp only [compReq, Comp.wk1, compReq_renameM, exprReq]; have := hEC.foldM k 1 1 1 1 _ _ (by omega) (by omega) hf; omega

theorem compReq_liftPadC_elimDynComp_le_of_noLIds {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T')
    {E : ExtCode O} (hE : OneLipE E)
    (hIdKey : ∀ r, E.opReq (emb.toOp .idKeyOfPbytes) r = max 2 (r + 1))
    (hPbytes : ∀ (v : List UInt8), v.length = 32 → ∀ r,
      E.opReq (emb.toOp (.pbytesLit 32 v)) r = max 2 (r + 1))
    {EC : ExtCodeC O (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt)}
    (hEC : OneLipEC EC) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (hc : noLIdsC c = true) :
    compReq E EC (liftPadC I f Emb tbl Rt (elimDynComp L c)) ≤
      compReq E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 1 := by
  dsimp only [liftPadC]
  rw [compReq_inlR, compReq_inlR, reSampC_elimDynComp, reSampC_instDynComp]
  exact compReq_liftC_elimDynComp_le_of_noLIds emb (reSampI I f) Emb tbl (noStbl (reSampI I f))
    hTbl hE hIdKey hPbytes (oneLipEC_unpad Rt hEC) idA idB (reSampC f c)
    ((noLIdsC_reSampC f c).trans hc)

@[expose] def elimDynRed_init {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn σ : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [rIn] (.prod aIn σ)) :
    Comp O I [dynInTy rIn] (.prod aIn (.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.fst .v0))
    (.bind (.ret (.snd .v1))
      (.bind (Comp.renameM ren2 (elimDynComp L c))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))

@[expose] def elimDynRed_handle {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ Q R : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, Q] (.prod R σ)) :
    Comp O I [.prod σ (IdsT ℓ Pt), Q] (.prod R (.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.snd .v0))
    (.bind (.ret .v2)
      (.bind (.ret (.fst .v2))
        (.bind (Comp.renameM ren3 (elimDynComp L c))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))

@[expose] def elimDynRed_finish {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ aOut out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut] out) :
    Comp O I [.prod σ (IdsT ℓ Pt), aOut] out :=
  .bind (.ret (.snd .v0))
    (.bind (.ret .v2)
      (.bind (.ret (.fst .v2))
        (Comp.renameM ren3 (elimDynComp L c))))

@[expose] def elimDynRed2_handlePre {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ π Q R ch : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, Q] (.sum (.prod R σ) (.prod ch (.prod π σ)))) :
    Comp O I [.prod σ (IdsT ℓ Pt), Q]
      (.sum (.prod R (.prod σ (IdsT ℓ Pt))) (.prod ch (.prod π (.prod σ (IdsT ℓ Pt))))) :=
  .bind (.ret (.snd .v0))
    (.bind (.ret .v2)
      (.bind (.ret (.fst .v2))
        (.bind (Comp.renameM ren3 (elimDynComp L c))
          (.caseSum .v0
            (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
            (.ret (.inr (.pair (.fst .v0)
              (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))))))

@[expose] def elimDynRed2_resume {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ π rIn2 R : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, π, rIn2] (.prod R σ)) :
    Comp O I [.prod σ (IdsT ℓ Pt), π, rIn2] (.prod R (.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.snd .v0))
    (.bind (.ret .v3)
      (.bind (.ret .v3)
        (.bind (.ret (.fst .v3))
          (.bind (Comp.renameM ren4 (elimDynComp L c))
            (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4)))))))

@[expose] def elimDynRed2_finish {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ aOut rIn2 out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut, rIn2] out) :
    Comp O I [.prod σ (IdsT ℓ Pt), aOut, rIn2] out :=
  .bind (.ret (.snd .v0))
    (.bind (.ret .v3)
      (.bind (.ret .v3)
        (.bind (.ret (.fst .v3))
          (Comp.renameM ren4 (elimDynComp L c)))))

theorem compReq_elimDynPhases_fs_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    (hw : 64 ≤ w) (C : Crypto) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I)
    {ι' : Type} {T' : OracleSpec ι'} (Emb : TEmbed T T')
    (tbl : OpQTbl (atomicFsOps ℓ Pt C encT) T')
    (hTbl : ∀ p : AtomicPureOp, (tbl (.inl p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T')
    (sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode
      (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
    (idA idB : IdentityKey) :
    let L := pureOpLiftFs ℓ Pt C encT
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    (∀ {rIn aIn σ : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [rIn] (.prod aIn σ)),
      noLIdsC c = true →
      compReq E EC (liftPadC I f Emb tbl Rt (elimDynRed_init L c)) ≤
        compReq E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 32) ∧
    (∀ {σ Q R : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, Q] (.prod R σ)),
      noLIdsC c = true →
      compReq E EC (liftPadC I f Emb tbl Rt (elimDynRed_handle L c)) ≤
        compReq E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 32) ∧
    (∀ {σ aOut out : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, aOut] out),
      noLIdsC c = true →
      compReq E EC (liftPadC I f Emb tbl Rt (elimDynRed_finish L c)) ≤
        compReq E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 32) ∧
    (∀ {σ π Q R ch : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, Q] (.sum (.prod R σ) (.prod ch (.prod π σ)))),
      noLIdsC c = true →
      compReq E EC (liftPadC I f Emb tbl Rt (elimDynRed2_handlePre L c)) ≤
        compReq E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 32) ∧
    (∀ {σ π rIn2 R : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, π, rIn2] (.prod R σ)),
      noLIdsC c = true →
      compReq E EC (liftPadC I f Emb tbl Rt (elimDynRed2_resume L c)) ≤
        compReq E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 32) ∧
    (∀ {σ aOut rIn2 out : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, aOut, rIn2] out),
      noLIdsC c = true →
      compReq E EC (liftPadC I f Emb tbl Rt (elimDynRed2_finish L c)) ≤
        compReq E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 32) := by
  let emb := pureOpEmbFs ℓ Pt C encT
  have hE := oneLipE_fsEMF ℓ Pt C encT w
  have hIdKey := fsEMF_idKeyOfPbytes_req ℓ Pt C encT w
  have hPbytes := fun v hv r => fsEMF_pbytesLit32_req ℓ Pt C encT hw v hv r
  have hEC := oneLipEC_asm (O := atomicFsOps ℓ Pt C encT) sc qc
  have hTbl' : ∀ p, (tbl (emb.toOp p)).isSome = false := hTbl
  intro L E EC
  have hBase : ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t), noLIdsC c = true →
      compReq E EC (liftPadC I f Emb tbl Rt (elimDynComp L c)) ≤ compReq E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 1 :=
    fun c hc => compReq_liftPadC_elimDynComp_le_of_noLIds emb I f Emb tbl hTbl' Rt hE hIdKey hPbytes hEC idA idB c hc
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have := hBase c hc; dsimp only [elimDynRed_init]; rw [liftPadC_elimDynInit_eq L I f Emb tbl Rt c]; dsimp only [compReq, exprReq, Expr.v0, Expr.v1, Expr.v2]; rw [compReq_renameM]; omega
  · have := hBase c hc; dsimp only [elimDynRed_handle]; rw [liftPadC_elimDynHandle_eq L I f Emb tbl Rt c]; dsimp only [compReq, exprReq, Expr.v0, Expr.v2, Expr.v3]; rw [compReq_renameM]; omega
  · have := hBase c hc; dsimp only [elimDynRed_finish]; rw [liftPadC_elimDynFinish1_eq L I f Emb tbl Rt c]; dsimp only [compReq, exprReq, Expr.v0, Expr.v2]; rw [compReq_renameM]; omega
  · have := hBase c hc; dsimp only [elimDynRed2_handlePre]; rw [liftPadC_elimDynHandlePre_eq L I f Emb tbl Rt c]; dsimp only [compReq, exprReq, Expr.v0, Expr.v2, Expr.v4]; rw [compReq_renameM, show ∀ a b, EC.caseSumReq 1 a b = max 4 (max 2 (max (a + 3) (b + 3))) from fun _ _ => rfl]; omega
  · have := hBase c hc; dsimp only [elimDynRed2_resume]; rw [liftPadC_elimDynResume_eq L I f Emb tbl Rt c]; dsimp only [compReq, exprReq, Expr.v0, Expr.v3, Expr.v4]; rw [compReq_renameM]; omega
  · have := hBase c hc; dsimp only [elimDynRed2_finish]; rw [liftPadC_elimDynFinish2_eq L I f Emb tbl Rt c]; dsimp only [compReq, exprReq, Expr.v0, Expr.v3]; rw [compReq_renameM]; omega

theorem noLIdsC_hybBundleExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) :
    (∀ {Γ t} (c : Comp _ _ Γ t), noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true) ∧
    (∀ {Γ t} (c : Comp _ _ Γ t), noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true) := by
  have hE : ∀ {Γ' t'} (e : Expr (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) Γ' t'), srcOpCheckE (fun _ => true) e = true := by
    intro _ _ e; induction e <;> simp [srcOpCheckE, *]
  have hC : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface _ T} {Γ' t'} (c : Comp (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) I Γ' t'), srcOpCheckC (fun _ => true) c = true := by
    intro _ _ _ _ _ c; induction c <;> simp only [srcOpCheckC, Bool.and_self, *]
  refine ⟨fun c => noLIdsC_compilePureComp_of_check (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) (fun _ => true) (fun o _ => noLIdsE_hybOpMacroExt C encT o)
      (by rintro ((e | ⟨⟩) | (_ | _ | ⟨_ | _⟩)) <;> first | exact nomatch e | exact noLIdsC_liftStaticC _)
      (fun g => nomatch g) c (hC c),
    fun c => noLIdsC_compilePureComp_of_check (multiMacroBundleExt (Pt := Pt) ℓ C encT) (fun _ => true) (fun o _ => noLIdsE_hybOpMacroExt C encT o)
      (by rintro (⟨⟩ | (_ | _ | ⟨_ | _⟩)); all_goals exact noLIdsC_liftStaticC _)
      (by rintro (_ | _) <;> rfl) c (hC c)⟩

theorem srcNiceIterC_hybProgs {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) (qR j : ℕ) (la : Bool) :
    let ae := CryptoGames.Ratchet.LibsignalInst.lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
    let G := CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F
    let idl := CryptoGames.Ratchet.LibsignalInst.lIdeal C clampedProtoSignalCodec ℓ encT
    let Pz := CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg ae G 1 1 idl 1 qR maxForwardJumps j
    let Pa := CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg ae G 1 1 idl 1 qR maxForwardJumps j
    let Pm := CryptoGames.FSAEAD.Thm5.Costed.multiRedProg ae G 1 1 idl 1 qR maxForwardJumps
      (if la then qR + (maxForwardJumps + 1) else qR) la
    let Pma := CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg ae G 1 1 idl 1 qR maxForwardJumps
      (if la then qR + (maxForwardJumps + 1) else qR) la
    (srcNiceIterC Pz.init = true ∧ srcNiceIterC Pz.handlePre = true ∧
      srcNiceIterC Pz.chDone = true ∧ srcNiceIterC Pz.resume = true ∧
      srcNiceIterC Pz.handlePost = true ∧ srcNiceIterC Pz.finish = true) ∧
    (srcNiceIterC Pa.init = true ∧ srcNiceIterC Pa.handlePre = true ∧
      srcNiceIterC Pa.chDone = true ∧ srcNiceIterC Pa.resume = true ∧
      srcNiceIterC Pa.handlePost = true ∧ srcNiceIterC Pa.finish = true) ∧
    (srcNiceIterC Pm.init = true ∧ srcNiceIterC Pm.handlePre = true ∧
      srcNiceIterC Pm.chDone = true ∧ srcNiceIterC Pm.resume = true ∧
      srcNiceIterC Pm.handlePost = true ∧ srcNiceIterC Pm.finish = true) ∧
    (srcNiceIterC Pma.init = true ∧ srcNiceIterC Pma.handlePre = true ∧
      srcNiceIterC Pma.chDone = true ∧ srcNiceIterC Pma.resume = true ∧
      srcNiceIterC Pma.handlePost = true ∧ srcNiceIterC Pma.finish = true) := by
  intro ae G idl Pz Pa Pm Pma
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem slotAndLSalt_noLIds_and_niceIter {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) (qR j : ℕ) :
    let Pss := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
      (if CryptoGames.FSAEAD.Thm5.isLookaheadHop j then qR + (maxForwardJumps + 1) else qR)
      (j / 2) qR
    let Psw := CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (j / 2) qR
    let Pls := CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
    let Msw := slotSwMacroBundleExt (Pt := Pt) ℓ C encT
    let Mls := lSaltMacroBundleExt (Pt := Pt) ℓ C encT
    let L := pureOpLiftFs ℓ Pt C encT
    (noLIdsC (compilePureComp Msw Pss.init) = true ∧
      noLIdsC (compilePureComp Msw Pss.handle) = true ∧
      noLIdsC (compilePureComp Msw Pss.finish) = true ∧
      niceIterC L (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (compilePureComp Msw Pss.init) = true ∧
      niceIterC L (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (compilePureComp Msw Pss.handle) = true ∧
      niceIterC L (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (compilePureComp Msw Pss.finish) = true) ∧
    (noLIdsC (compilePureComp Msw Psw.init) = true ∧
      noLIdsC (compilePureComp Msw Psw.handle) = true ∧
      noLIdsC (compilePureComp Msw Psw.finish) = true ∧
      niceIterC L (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (compilePureComp Msw Psw.init) = true ∧
      niceIterC L (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (compilePureComp Msw Psw.handle) = true ∧
      niceIterC L (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (compilePureComp Msw Psw.finish) = true) ∧
    (noLIdsC (compilePureComp Mls Pls.init) = true ∧
      noLIdsC (compilePureComp Mls Pls.handle) = true ∧
      noLIdsC (compilePureComp Mls Pls.finish) = true ∧
      niceIterC L (fsTblAdv ℓ Pt C encT SaltPrfG) (compilePureComp Mls Pls.init) = true ∧
      niceIterC L (fsTblAdv ℓ Pt C encT SaltPrfG) (compilePureComp Mls Pls.handle) = true ∧
      niceIterC L (fsTblAdv ℓ Pt C encT SaltPrfG) (compilePureComp Mls Pls.finish) = true) := by
  intro Pss Psw Pls Msw Mls L
  have hNoSw : ∀ {Γ t} (c : Comp _ _ Γ t),
      srcOpCheckC swNoIdsOf c = true → noLIdsC (compilePureComp Msw c) = true :=
    fun c hc => noLIdsC_compilePureComp_of_check Msw swNoIdsOf
      (noLIdsE_swOpMacroExt_of_noIdsOf C encT)
      (by rintro (⟨⟩ | (_ | _ | ⟨_ | _⟩))
          · exact noLIdsC_liftStaticC _
          · rfl
          · rfl
          · rfl
          · exact noLIdsC_liftStaticC _)
      (by rintro (_ | _) <;> rfl) c hc
  have hNoLs : ∀ {Γ t} (c : Comp _ _ Γ t),
      srcOpCheckC swNoIdsOf c = true → noLIdsC (compilePureComp Mls c) = true :=
    fun c hc => noLIdsC_compilePureComp_of_check Mls swNoIdsOf
      (noLIdsE_swOpMacroExt_of_noIdsOf C encT)
      (by rintro ((e | ⟨⟩) | (_ | _ | e))
          · exact nomatch e
          · exact noLIdsC_liftStaticC _
          · rfl
          · rfl
          · exact nomatch e)
      (by rintro ⟨⟩; rfl) c hc
  obtain ⟨hSwS, hSwQ, hLsS, hLsQ⟩ := swMacroBundlesExt_niceIter (Pt := Pt) C encT
  have hNiceSw : ∀ {Γ t} (c : Comp _ _ Γ t),
      srcNiceIterC c = true →
      niceIterC L (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (compilePureComp Msw c) = true :=
    fun c hc => niceIterC_compilePureComp_of_srcNiceIter L Msw _
      (emb_qFree_pure (pureOpEmbFs ℓ Pt C encT) _ (fun _ => rfl)) hSwS hSwQ c hc
  have hNiceLs : ∀ {Γ t} (c : Comp _ _ Γ t),
      srcNiceIterC c = true →
      niceIterC L (fsTblAdv ℓ Pt C encT SaltPrfG) (compilePureComp Mls c) = true :=
    fun c hc => niceIterC_compilePureComp_of_srcNiceIter L Mls _
      (emb_qFree_pure (pureOpEmbFs ℓ Pt C encT) _ (fun _ => rfl)) hLsS hLsQ c hc
  exact ⟨⟨hNoSw _ rfl, hNoSw _ rfl, hNoSw _ rfl, hNiceSw _ rfl, hNiceSw _ rfl, hNiceSw _ rfl⟩,
    ⟨hNoSw _ rfl, hNoSw _ rfl, hNoSw _ rfl, hNiceSw _ rfl, hNiceSw _ rfl, hNiceSw _ rfl⟩,
    ⟨hNoLs _ rfl, hNoLs _ rfl, hNoLs _ rfl, hNiceLs _ rfl, hNiceLs _ rfl, hNiceLs _ rfl⟩⟩

theorem slotSalt_encDecArm_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR k : ℕ) :
    compNodes (Computational.Proofs.WordRAM.Session.FsSimSlotStep.slotLiftCOpq hw0 C encT
      (Computational.Proofs.WordRAM.Session.FsSimSlotStep.slotCompileC C ℓ encT idOf
        (CryptoGames.Ratchet.LibsignalInst.Costed.slotRedEncC
          (slTy := CryptoGames.Ratchet.LibsignalInst.Costed.ostTy (Pt := Pt) ℓ)
          (srTy := CryptoGames.Ratchet.LibsignalInst.Costed.saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT idOf 1 1 k
          (fun {Γ} => CryptoGames.Ratchet.LibsignalInst.Costed.otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
          (fun {Γ} => CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) ≤ 3500 ∧
    compNodes (Computational.Proofs.WordRAM.Session.FsSimSlotStep.slotLiftCOpq hw0 C encT
      (Computational.Proofs.WordRAM.Session.FsSimSlotStep.slotCompileC C ℓ encT idOf
        (CryptoGames.Ratchet.LibsignalInst.Costed.slotRedDecC
          (slTy := CryptoGames.Ratchet.LibsignalInst.Costed.ostTy (Pt := Pt) ℓ)
          (srTy := CryptoGames.Ratchet.LibsignalInst.Costed.saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT idOf 1 1 k
          (fun {Γ} => CryptoGames.Ratchet.LibsignalInst.Costed.otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
          (fun {Γ} => CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR (Γ := Γ))
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) ≤ 3500 := by
  have hArm : ∀ {Γ t} (c : Comp _ _ Γ t),
      compNodes (Computational.Proofs.WordRAM.Session.FsSimSlotStep.slotLiftCOpq hw0 C encT (Computational.Proofs.WordRAM.Session.FsSimSlotStep.slotCompileC C ℓ encT idOf c)) ≤
      FsSimSlotSaltInst.srcTightCN FsSimSlotSaltInst.swOpB FsSimSlotSaltInst.swOpN FsSimSlotSaltInst.slotSwSB FsSimSlotSaltInst.slotSwQB c := fun c => by
    dsimp only [Computational.Proofs.WordRAM.Session.FsSimSlotStep.slotLiftCOpq, FsSimSlotBase.slotLiftC]; rw [compNodes_inlR]
    refine (FsSimSlotSaltInst.compNodes_liftC_le_tightCN _ _ (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (FsSimSlotBase.fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
    rw [FsSimSlotSaltInst.tightCN_reSampC]; dsimp only [Computational.Proofs.WordRAM.Session.FsSimSlotStep.slotCompileC]
    exact FsSimSlotSaltInst.tightCN_compilePureComp_le (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) _ _ _ _ _
      (FsSimSlotSaltInst.swOpMacro_tightEN_le C encT idOf (SlotG Pt ℓ)) (FsSimSlotSaltInst.swOpMacro_exprNodes_le C encT idOf)
      (FsSimSlotSaltInst.slotSwSampMacro_tightCN_le C encT idOf) (FsSimSlotSaltInst.slotSwQueryMacro_tightCN_le C encT idOf) _
  refine ⟨(hArm _).trans ?_, (hArm _).trans ?_⟩
  · dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.slotRedEncC, CryptoGames.Ratchet.LibsignalInst.Costed.querySlotEncC,
      CryptoGames.Ratchet.LibsignalInst.Costed.leE, CryptoGames.Ratchet.LibsignalInst.Costed.otImplEncC, CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC,
      CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC, CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotIdealC, CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE, CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
      CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE, CryptoGames.Ratchet.LibsignalInst.Costed.encKE, CryptoGames.Ratchet.LibsignalInst.Costed.encRE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    simp only [Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, ↓reduceIte, FsSimSlotSaltInst.srcTightCN, FsSimSlotSaltInst.srcTightEN,
      FsSimSlotSaltInst.exprNoOp, FsSimSlotSaltInst.srcExprN, FsSimSlotSaltInst.swOpB, FsSimSlotSaltInst.swOpN, FsSimSlotSaltInst.slotSwSB, FsSimSlotSaltInst.slotSwQB]; omega
  · dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.slotRedDecC, CryptoGames.Ratchet.LibsignalInst.Costed.querySlotDecC,
      CryptoGames.Ratchet.LibsignalInst.Costed.leE, CryptoGames.Ratchet.LibsignalInst.Costed.isSlotChalSaltE, CryptoGames.Ratchet.LibsignalInst.Costed.otImplDecC,
      CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC, CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC, CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
      CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE, CryptoGames.Ratchet.LibsignalInst.Costed.orE, CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqADE, CryptoGames.Ratchet.LibsignalInst.Costed.eqCE, CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
      CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE, CryptoGames.Ratchet.LibsignalInst.Costed.decKE, CryptoGames.Ratchet.LibsignalInst.Costed.decRE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    simp only [Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, ↓reduceIte, FsSimSlotSaltInst.srcTightCN, FsSimSlotSaltInst.srcTightEN,
      FsSimSlotSaltInst.exprNoOp, FsSimSlotSaltInst.srcExprN, FsSimSlotSaltInst.swOpB, FsSimSlotSaltInst.swOpN, FsSimSlotSaltInst.slotSwSB, FsSimSlotSaltInst.slotSwQB]; omega

@[expose] def ubCD {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => 8 * eDepth e
  | _, _, .bind c k => max (ubCD c) (ubCD k) + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => max (8 * eDepth b) (max (ubCD c) (ubCD d) + 2) + 2
  | _, _, .sample _ e | _, _, .query _ e => 8 * eDepth e + 3
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => max (8 * eDepth e) (ubCD b + 2) + 2
  | _, _, .consumeFirstM _ l p mk => 16 + 8 * eDepth l + 8 * eDepth mk + ubCD p
  | _, _, .foldM _ l z f => 16 + 8 * eDepth l + 8 * eDepth z + ubCD f

private theorem cDepth_liftE_le_eight {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), eDepth (((tbl o).get h).post) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), cDepth (liftE I Emb tbl stbl e) ≤ 8 * eDepth e := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [liftE, cDepth, eDepth]
  | @op Γ₀ o a iha =>
    have := eDepth_pos a; dsimp only [liftE]
    by_cases ho : (tbl o).isSome = true
    · have := hpost o ho; simp only [ho, ↓reduceDIte, cDepth, eDepth_withOpQ_postE I Emb tbl stbl o ho, eDepth]; omega
    · simp only [ho, Bool.false_eq_true, ↓reduceDIte]; unfold guardQ; split_ifs <;> dsimp only [cDepth, eDepth] <;> omega
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
    have := eDepth_pos a; dsimp only [liftE, guardQ]; split_ifs <;> dsimp only [cDepth, eDepth] <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    have := eDepth_pos a; have := eDepth_pos b; dsimp only [liftE, guardQ]; split_ifs <;> simp only [cDepth, Comp.wk1, cDepth_renameM, eDepth] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb | foldrB _ c a b ihc iha ihb | tset c a b ihc iha ihb =>
    have := eDepth_pos c; have := eDepth_pos a; have := eDepth_pos b; dsimp only [liftE, guardQ]; split_ifs <;> simp only [cDepth, Comp.wk1, Comp.wk2, cDepth_renameM, eDepth] <;> omega

theorem cDepth_liftC_le_ubCD {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), eDepth (((tbl o).get h).post) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), cDepth (liftC I Emb tbl stbl c) ≤ ubCD c := by
  intro Γ t c; induction c with
  | ret e => exact cDepth_liftE_le_eight I Emb tbl stbl hpost e
  | bind _ _ ihc ihk => dsimp only [liftC, ubCD, cDepth]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := cDepth_liftE_le_eight I Emb tbl stbl hpost b; dsimp only [liftC, ubCD]; split_ifs <;> simp only [cDepth, Comp.wk1, cDepth_renameM, eDepth] <;> omega
  | sample s e =>
    have := cDepth_liftE_le_eight I Emb tbl stbl hpost e; dsimp only [liftC, ubCD]
    by_cases hs : (stbl s).isSome = true <;> simp only [hs, Bool.false_eq_true, ↓reduceDIte] <;>
      (by_cases hq : qFree tbl e = true
       · simp only [hq, ↓reduceIte]; (first | erw [cDepth_withOpQ_query_s] | erw [cDepth_withOpQ_sample]); omega
       · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth]; omega)
  | query g e =>
    have := cDepth_liftE_le_eight I Emb tbl stbl hpost e; dsimp only [liftC, ubCD]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte]; erw [cDepth_withOpQ_query_g]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have := cDepth_liftE_le_eight I Emb tbl stbl hpost e; dsimp only [liftC, ubCD]; split_ifs <;> simp only [cDepth, cDepth_renameM, eDepth] <;> omega
  | consumeFirstM _ l _ mk ih =>
    have := cDepth_liftE_le_eight I Emb tbl stbl hpost l; have := cDepth_liftE_le_eight I Emb tbl stbl hpost mk
    dsimp only [liftC, ubCD]; split_ifs <;> simp only [cDepth, cDepth_renameM, eDepth] <;> omega
  | foldM _ l z _ ih =>
    have := cDepth_liftE_le_eight I Emb tbl stbl hpost l; have := cDepth_liftE_le_eight I Emb tbl stbl hpost z
    dsimp only [liftC, ubCD]; split_ifs <;> simp only [cDepth, Comp.wk1, cDepth_renameM, eDepth] <;> omega

theorem ubCD_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), ubCD (reSampC f c) = ubCD c := by
  intro Γ t c; induction c <;> simp only [reSampC, ubCD, *] <;> rfl

private theorem ubCD_castHandle {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface S T}
    {σ Q₁ R₁ Q₂ R₂ : Ty S} (hQ : Q₁ = Q₂) (hR : R₁ = R₂) (c : Comp O I [σ, Q₁] (.prod R₁ σ)) :
    ubCD (castHandle hQ hR c) = ubCD c := by subst hQ hR; rfl

theorem lWire_handle_cDepth {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) :
    cDepth (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR))).handle ≤ 400 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]
  rw [cDepth_inlR]
  refine (cDepth_liftC_le_ubCD _ _ _ _
    (fun o h => (eDepth_le_exprNodes _).trans
      (Computational.Proofs.WordRAM.Session.FsSimLWireBase.fsTbl_post_le4 C encT _ o h))
    _).trans ?_
  rw [ubCD_reSampC]
  dsimp only [fsLWireRedAtomic, compilePureRed]
  rw [ubCD_castHandle]
  dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
    CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC,
    CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE,
    CryptoGames.Ratchet.LibsignalInst.Costed.queryWireEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.queryWireDecC,
    CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE,
    CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE,
    CryptoGames.Ratchet.LibsignalInst.Costed.orE,
    lWireMacroBundle, compilePureComp, compilePureExpr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
  simp only [ubCD, Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
    Expr.wkTop1, Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
    Comp.renameM, Expr.renameM,
    lIdsExpr, lHeaderExpr, saltOfSlotAdExpr, eqSaltExpr, eqWireSignalHdrExpr,
    optBytesEqExpr, fitPlainExpr, opPure, opPtEncPk, pkLitExpr,
    eDepth, Nat.reduceAdd, Nat.reduceMul]
  decide


end DynamicFsCodecsAndBridges

end DynamicFsSimAndCongr

end Computational.Proofs.WordRAM.Session.DynFsTransfer
