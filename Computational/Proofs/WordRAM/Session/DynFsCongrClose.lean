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
import Computational.Proofs.WordRAM.Session.DynFsCongr1Stage
import Computational.Proofs.WordRAM.Session.DynFsCongrCoin2
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsSimPubXQ
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs

/-!
# Dynamic FS Simulation & Congruence Closure (`#30–#39`, Zero Residual) (`Session/DynFsCongrClose`)

**Not trusted.** Unconditionally closes dynamic Word-RAM simulation (`FsAgreeW`) and Word-RAM
congruence (`FsCongrW`) across all 9 FS reductions (`pubRed`, `prgRedZero`, `multiRed`,
`slotSaltRed`, `lSaltRed`, `slotWireRed`, `lWireRed`, `prgRedAuth`, `multiRedAuth`) for the
`(idA, idB)`-independent compiled bundle `dynFsCompiledReds` wrapped at `(idA, idB)` via
`wrapFsRAMReds` and `dynFsMapsAt`, for arbitrary `lam : Pt` (including `lam = 0`) and with zero

* **§1**: Local DSL/RAM simulation and congruence bridge helpers (`DynFsAdv1SimW`,
  `dynFsAdv2_advEqW`, `dynFsCoin2_prgEq`, `DynRam*CongrOK`, `dynRam*CongrOK_of_*`).
* **§2**: Concrete 1-stage dynamic FS simulation proofs (`#30–#34`: `pubRed`, `slotSaltRed`,
  `lSaltRed`, `slotWireRed`, `lWireRed`).
* **§3**: Concrete 2-stage dynamic FS phase-hole simulation proofs (`#35–#38`: `prgRedZero`,
  `prgRedAuth`, `multiRed`, `multiRedAuth`) and combined `#39` core assembly.
* **§4**: Real-hook Regime B (`Pt = BitVec 256, w = 192, n = 2 ^ 130, q = 2 ^ 30,
  qep = 2 ^ 30 + 5, ℓ = 999999`, no `ramWireMax`) and Regime A (`Pt = BitVec 256, w = 64,
  n = 2 ^ 20, q = 100, qep = 105`, universal `ℓ < 10 ^ 6` and `ℓ = 64`) satisfiability witnesses
  FIRST (`0` new exported caps), followed by `wrapDynFs_congr_and_agree` and
  `dynFs_congr_and_agree`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.DynFsCongrClose

open Classical OracleComp OracleSpec
open scoped ENNReal
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsCostedRedsInst_bounds)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsMultiRedAtomic fsMultiRedAuthAtomic hybBaseTy multiMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureTwoStageRed mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec)
open Computational.Proofs.ReductionDsl.MacroLift (guardTwoStageRed_pos)
open Computational.Proofs.ReductionDsl.OpQuery (Iface.addRest TEmbed liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries compQFit phaseOKG_coup phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt_layEnc)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsCongr (answersInSInvQ_fsCapChalS_adv2 multiRedR_chDone_zero multiRedAuthR_chDone_zero DynFsAdv1SimW.advEqW dynFsAdv2_advEqW DynRamAdv2CongrOK ramAdv2CongrOK_of_dyn fsTblAdv_pure_false tyDflt evalRAMPhase_transport_chal liftC_advCls_reSampC_queryBound liftC_advCls_zero_queryBound phase_step_adv_support dynFs2_simRC_gen)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.DynFsCongr1Stage (wrapDynFs_oneStage_congr_and_agree)
open Computational.Proofs.WordRAM.Session.DynFsCongrCoin2 (wrapDynFs_coin2_congr_and_agree)
open Computational.Proofs.WordRAM.Session.DynFsTransfer (dynMultiRedAuth_gen_sum dynMultiRed_gen_sum hybMacroBundlesExt_niceIter liftPadC_elimDynFinish1_eval liftPadC_elimDynFinish2_eval liftPadC_elimDynHandlePre_eval liftPadC_elimDynHandle_eval liftPadC_elimDynInit_eval liftPadC_elimDynResume_eval niceIterC niceIterC_compilePureComp_of_srcNiceIter noLIdsC_hybBundleExt srcNiceIterC srcNiceIterC_hybProgs)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynExtOps dynInTy elimDynRed2 instDynComp instDynRed2 noLIdsC pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsMultiRed dynFsMultiRedAuth dynFsMultiRedAuthExt dynFsMultiRedAuthExt_inst_fs dynFsMultiRedExt dynFsMultiRedExt_inst_fs fsMultiRedAtomicExt fsMultiRedAuthAtomicExt multiMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds wrapFsRAMReds wrap_dynFsCompiledReds_toMaps_eq)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynFsMapsAt wrapFsRAMReds_toMaps_eq_record)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (pureOpEmbFs)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv2Code fsCovAdv fsLiftRest2 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsOtherXMax fsRatchet2StageRC fsWF_pub fsWF_slot slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsCongrDsl (multiRedAuth_dsl2StepWF multiRed_dsl2StepWF)
open Computational.Proofs.WordRAM.Session.FsCongrInst (Dsl2StepWF RamAdv2CongrAt fsWF_pub_default ramAdv2CongrOK_advEqW)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsEMF fsOpB multiRedAuthR_ops multiRedR_ops)
open Computational.Proofs.WordRAM.Session.FsIterSum (RedGenOKSum)
open Computational.Proofs.WordRAM.Session.FsQueryCaps (fsTblAdv_advCls0_false fsTblAdv_one_le_cost)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn allGameQueries_pubQIn compQFit_inlR_isLeft fsSlotPadA_advDflt fsSlotPadA_chal fsSlotPadA_simAdv gsuppFiniteAll_fsSlotPadA multiRedAuth_phase_costs multiRedAuth_phase_req multiRed_phase_costs multiRed_phase_req)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 HybReach1 HybReach2 HybReachP HybStT adv2_phases_ok hybCompOK hybFinishAuthC_ok hybFinishC_ok hybGsupp slotQueryM slotSampL)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (slotLiftKit)
open Computational.Proofs.WordRAM.Session.FsSimBase (flatDesConst fsSlotPadA padDomCodec padPairCodec)
open Computational.Proofs.WordRAM.Session.FsSimW (multiRedAuthR_handlePost_zero multiRedR_handlePost_zero RedHoles2NYBT)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotOtccaTargetIface_fwdU)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (padWireSurj pad_bridgeCompat)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW FsAgreeW FsCongrW WFits advCoin wireGameFit)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKeyPair_length)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (allGameQueries_true)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj WireSurj)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.FSAEAD.Costed (fsStateSampleSort)
open _root_.CryptoGames.FSAEAD.Thm5.Costed (multiRedAuthProg multiRedProg stTy)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.OTCCA.Costed (otccaIface)
open _root_.CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal lWire)
open _root_.CryptoVerification.E2E (Bytes fsRatchetCostBudgetN idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_fs)
open _root_.CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsPubG SessPrimArgs SlotG advCls advDflt advWire2 fsQ gameOf runAdv2 sessionRAMTimeMax sessionWireMin)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (evalTwoStage1)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec GameWireCodec LawfulBitCodec RAMMacros RAMSnapshot RAMWidthOK RAMWordWindow evalRAMPhase unifBridge)
open _root_.ReductionDsl (B Comp Env GameCodec Iface Ops Sig TwoStageCostedReduction Ty atomicFsOps atomicSig fsaeadRatchetCodec slotOtccaTargetIface unifSamplers)
open _root_.SessionPrim (sessPrimSpec)


/-! ## §1. Local DSL & Word-RAM Simulation and Congruence Bridges -/

private theorem dynRamAdv2CongrOK_of_phaseHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W)
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in Q_dsl : G.Domain → Prop}
    {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {idA idB : IdentityKey} {w qF qOut cc : ℕ}
    {cd : FsAdv2Code ℓ Pt P.C P.encT W (reSampI I f)}
    {RD : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd (dynInTy .unit) .unit .bool
      .unit .unit .bool}
    {RS : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool
      .unit .unit .bool}
    (hπ : RD.π = RS.π)
    (proj : RS.σ.denote → RD.σ.denote)
    (hInitEv : (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).init.eval
        (.cons ((idA, idB), ()) .nil) =
      (fun p => (p.1, proj p.2)) <$>
        (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)).init.eval (.cons () .nil))
    (hPreEv : ∀ s qv,
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).handlePre.eval
        (.cons (proj s) (.cons qv .nil)) =
      (fun o : (Cd.R.denote × RS.σ.denote) ⊕ (Unit × RS.π.denote × RS.σ.denote) =>
        match o with
        | .inl (r, s') => .inl (r, proj s')
        | .inr (c, pv, s') => .inr (c, hπ ▸ pv, proj s')) <$>
        (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)).handlePre.eval
          (.cons s (.cons qv .nil)))
    (hResEv : ∀ s (pv : RS.π.denote) y,
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).resume.eval
        (.cons (proj s) (.cons (hπ ▸ pv) (.cons y .nil))) =
      (fun p => (p.1, proj p.2)) <$>
        (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)).resume.eval
          (.cons s (.cons pv (.cons y .nil))))
    (hPostEv : ∀ s qv,
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).handlePost.eval
        (.cons (proj s) (.cons qv .nil)) =
      (fun p => (p.1, proj p.2)) <$>
        (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)).handlePost.eval
          (.cons s (.cons qv .nil)))
    (hB : 28 ≤ cd.B) (hwB : 23 * w + 30 ≤ 128 * cd.B)
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (fsPadIface ℓ Pt P.C P.encT W (reSampI I f))}
    {Q : ∀ g' : (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).Tag,
      ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).dom g').denote → Prop}
    {Inv1 Inv2 : ℕ → RAMSnapshot numRegs →
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).σ.denote → Prop}
    {InvP : G.Domain → RAMSnapshot numRegs →
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).π.denote →
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).σ.denote → Prop}
    {Reach1 Reach2 : ℕ →
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).σ.denote → Prop}
    {ReachP : G.Domain →
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).π.denote →
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).σ.denote → Prop}
    (hh : @FsSimW.RedHoles2NYBT _ _ _ _ (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)) _ G Cd
      (dynInTy .unit) .unit .bool .unit .unit .bool
      (fsPadSurj ℓ Pt P.C P.encT W (reSampI I f) hI).domCodec
      (fsPadSurj ℓ Pt P.C P.encT W (reSampI I f) hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in (fun _ => True) cd.E cd.EC
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)) cd.rc
      ((advWire2 ℓ Pt W g ((defaultIdKey, defaultIdKey), ()) ()).withBridges
        (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)))
        (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W (reSampI I f))))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF ((idA, idB), ()))
    (hQi : compQFit A Q (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).init
      (.cons ((idA, idB), ()) .nil))
    (hQpre : ∀ n t s, Q_in t → n < qF → Reach1 (n + 1) s →
      compQFit A Q (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).handlePre
        (.cons s (.cons (Cd.qenc t) .nil)))
    (hQres : ∀ t pv s y, Q_in t → ReachP t pv s →
      compQFit A Q (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).resume
        (.cons s (.cons pv (.cons y .nil))))
    (hQpost : ∀ n t s, Q_in t → n < qF → Reach2 (n + 1) s →
      compQFit A Q (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).handlePost
        (.cons s (.cons (Cd.qenc t) .nil)))
    (hdflt : ∀ g' x', Q g' x' →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).dec g' x'
        (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).enc g' x'))))
    (hPrimInl : ∀ o x', Q (.inl (.inl o)) x' →
      ∀ u ∈ support
          (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).enc (.inl (.inl o)) x')),
        A (.inl (.inl o)) x'
          ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).dec (.inl (.inl o)) x' u))
    (hPrimRest : ∀ r x', Q (.inr r) x' →
      ∀ u ∈ support
          (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).enc (.inr r) x')),
        A (.inr r) x' ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).dec (.inr r) x' u))
    (hChal : ∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    (hKIn : ∀ X, K_in X → AllGameQueries Q_in X)
    (hKDsl : ∀ X, K_in X → AllGameQueries Q_dsl X)
    (hStepR : FsCongrInst.Dsl2StepWF WFit WF_in Q_dsl qF () RS)
    (hPost0 : ∀ wt',
      (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W)
        (noStbl (reSampI I f)) (reSampC f RS.handlePost)).queries wt' (fun _ => 0) = 0)
    (hqOut : RS.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hcc : RS.totalCost qF ≤ cc) :
    ∃ Q_ram : G.Domain → Prop,
      (∀ X, K_in X → AllGameQueries Q_ram X) ∧
      DynRamAdv2CongrOK P W WFit WF_in Q_ram g idA idB w qF qOut cc
        (cd.compile ℓ Pt P.C P.encT w (reSampR2 f RD)) := by
  let J := fsPadIface ℓ Pt P.C P.encT W (reSampI I f)
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  refine ⟨fun t => Q_in t ∧ Q_dsl t, fun X hX => FsSim1Inst.allGameQueries_and (hKIn X hX) (hKDsl X hX), ?_⟩
  intro σ impl Inv hcW hFit
  obtain ⟨SInv1, SInv2, hSInit, _, _, hSPre, hSPost⟩ := hStepR.step_fit hFit
  let RD_lift : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) J G Cd (dynInTy .unit) .unit .bool .unit .unit .bool :=
    fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)
  let xU : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
  let e := WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI)
  let chal₀ := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  have hPhaseEq := fun {r : ℕ} prog fuel snap bs_in =>
    evalRAMPhase_transport_chal (J := J) e chal₀
      (pad_bridgeCompat (c := fsCovAdv ℓ Pt P.C P.encT W) hI (show ∀ u, (reSampI I f).fwdU u = _ from hIU))
      (w := w) (r := r) prog fuel snap bs_in
  have hAnsChal := answersInSInvQ_fsCapChalS_adv2 P hI hIU hdflt hPrimInl hPrimRest hChal hFit
  let pre0 := RS.handlePre.queries (fun _ => 1) (fun _ => 0); let pre1 := RS.handlePre.cost
  let res0 := RS.resume.queries (fun _ => 1) (fun _ => 0); let res1 := RS.resume.cost
  let i0 := RS.init.queries (fun _ => 1) (fun _ => 0); let i1 := RS.init.cost
  have hiqOut : i0 + (qF * pre0 + res0) ≤ qOut := by
    have hm1 : pre0 ≤ max pre0 (RS.handlePost.queries (fun _ => 1) (fun _ => 0)) := le_max_left _ _
    have hm2 : res0 ≤ max (RS.chDone.queries (fun _ => 1) (fun _ => 0)) res0 := le_max_right _ _
    have hmul := Nat.mul_le_mul_left qF hm1
    dsimp only [TwoStageCostedReduction.totalQueries, i0, pre0, res0] at hqOut hmul hm2 ⊢; omega
  have hicc : i1 + (qF * pre1 + res1) ≤ cc := by
    have hm1 : pre1 ≤ max I.uCost (max pre1 RS.handlePost.cost + Cd.codecCost) :=
      ((le_max_left _ _).trans (Nat.le_add_right _ _)).trans (le_max_right _ _)
    have hm2 : res1 ≤ max RS.chDone.cost res1 := le_max_right _ _
    have hmul := Nat.mul_le_mul_left qF hm1
    dsimp only [TwoStageCostedReduction.totalCost, i1, pre1, res1] at hcc hmul hm2 ⊢; omega
  obtain ⟨XI, gI, bXI⟩ := hh.gInit hB hwB
  obtain ⟨XP, gP, bXP⟩ := hh.gPre hB hwB
  obtain ⟨XR, gR, bXR⟩ := hh.gRes hB hwB
  obtain ⟨XO, gO, bXO⟩ := hh.gPost hB hwB
  let LInv1 : ℕ → RAMSnapshot numRegs → (Fin 2 → ℕ) × σ → Prop := fun fuel snap bs =>
    Inv bs.2 ∧ fuel * pre0 + res0 ≤ bs.1 0 ∧ fuel * pre1 + res1 ≤ bs.1 1 ∧
    ∃ sR : RS.σ.denote, Inv1 fuel snap (proj sR) ∧ Reach1 fuel (proj sR) ∧ SInv1 fuel sR
  let LInv2 : ℕ → RAMSnapshot numRegs → (Fin 2 → ℕ) × σ → Prop := fun fuel snap bs =>
    Inv bs.2 ∧ ∃ sR : RS.σ.denote, Inv2 fuel snap (proj sR) ∧ Reach2 fuel (proj sR) ∧ SInv2 fuel sR
  refine ⟨LInv1, LInv2, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ s u q ⟨hInvS, hb0, hb1, sR, hI1, hR1, hS1⟩ hq
    change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run s) at hq
    rw [simulateQ_spec_query] at hq; exact ⟨hFit.coin_inv u s hInvS q hq, hb0, hb1, sR, hI1, hR1, hS1⟩
  · intro _ _ _ s u q ⟨hInvS, sR, hI2, hR2, hS2⟩ hq
    change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run s) at hq
    rw [simulateQ_spec_query] at hq; exact ⟨hFit.coin_inv u s hInvS q hq, sR, hI2, hR2, hS2⟩
  · intro s₀ hs₀ p hp
    change p ∈ support ((simulateQ (chal₀ ∘ₛ (MainSecurity.unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl)
      (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).initP
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).tInit
        (RAMSnapshot.empty _) ((advWire2 ℓ Pt W g ((defaultIdKey, defaultIdKey), ()) ()).cIn₁.encode xU))).run (![qOut, cc], s₀)) at hp
    rw [hPhaseEq] at hp
    have hCI := phaseOK_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
      (phaseOK_of_genOKC gI cd.rc.init hh.reqInit _ _ _ bXI _ _ hh.dsInit hh.fitsInit) (implA J A) (answersIn_implA A)
    have hQBI := liftC_advCls_reSampC_queryBound f (fsTblAdv ℓ Pt P.C P.encT W)
      (fsTblAdv_one_le_cost P.C P.encT W) (fsTblAdv_advCls0_false P.C P.encT W) hIU RS.init (.cons () .nil)
    obtain ⟨q₀, hgsupp, hSimInit, hRemInit, _, hInv1_0⟩ := phase_step_adv_support (P := P) hf hCoin hcW
      A Q hAnsChal RD_lift.init (.cons xU .nil) RS.init (.cons () .nil) (fun q => (q.1, proj q.2))
      hInitEv id hCI hQi ![i0, i1] hQBI (fun j => by fin_cases j <;> simp <;> omega) hs₀ hp
    rw [id_map] at hgsupp
    obtain ⟨hS1_0, hInvS1⟩ := hSInit s₀ hs₀ (q₀, p.2.2) hSimInit
    have hb0' := hRemInit 0; have hb1' := hRemInit 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0' hb1'
    exact ⟨hInvS1, by omega, by omega, q₀.2, hInv1_0, hh.reach.rInit _ hgsupp, hS1_0⟩
  · intro fuel' hlt t ⟨ht_in, ht_dsl⟩ snap bs ⟨hInvS, hb0, hb1, sR, hI1, hR1, hS1⟩ p hp
    dsimp only [FsAdv2Code.compile] at snap p hp ⊢
    change p ∈ support ((simulateQ (chal₀ ∘ₛ (MainSecurity.unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl)
      (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).handlePreP
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).tPre snap (g.encQ t))).run bs) at hp
    rw [hPhaseEq] at hp
    let ρPD : Env [RD.σ, Cd.Q] := .cons (proj sR) (.cons (Cd.qenc t) .nil)
    let ρPS : Env [RS.σ, Cd.Q] := .cons sR (.cons (Cd.qenc t) .nil)
    have hCP := phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
      (phaseOKG_of_genOKC gP cd.rc.pre hh.reqPre _ _ _ (bXP fuel' t snap (proj sR) ht_in hlt hI1 hR1) _ _
        (hh.dsPre fuel' t snap (proj sR) ht_in hlt hI1 hR1) (hh.fitsPre fuel' t snap (proj sR) ht_in hlt hI1 hR1))
      (implA J A) (answersIn_implA A)
    have hQBP := liftC_advCls_reSampC_queryBound f (fsTblAdv ℓ Pt P.C P.encT W)
      (fsTblAdv_one_le_cost P.C P.encT W) (fsTblAdv_advCls0_false P.C P.encT W) hIU RS.handlePre ρPS
    have hp0m : (fuel' + 1) * pre0 = fuel' * pre0 + pre0 := Nat.succ_mul fuel' pre0
    have hp1m : (fuel' + 1) * pre1 = fuel' * pre1 + pre1 := Nat.succ_mul fuel' pre1
    obtain ⟨oPreS, hgsuppP, hSimPre, hRemPre, hPreRel⟩ := phase_step_adv_support (P := P) hf hCoin hcW
      A Q hAnsChal RD_lift.handlePre ρPD RS.handlePre ρPS
      (fun o : (Cd.R.denote × RS.σ.denote) ⊕ (Unit × RS.π.denote × RS.σ.denote) =>
        match o with | .inl (r, s') => .inl (r, proj s') | .inr (c, pv, s') => .inr (c, hπ ▸ pv, proj s'))
      (hPreEv sR (Cd.qenc t)) id hCP (hQpre fuel' t (proj sR) ht_in hlt hR1) ![pre0, pre1] hQBP
      (fun j => by fin_cases j <;> simp <;> omega) hInvS hp
    rw [id_map] at hgsuppP
    have hRchPre := hh.reach.rPre fuel' (proj sR) hlt hR1 t ht_in _ hgsuppP
    obtain ⟨hInvP2, hStepOut⟩ := hSPre fuel' hlt t ht_dsl sR bs.2 hS1 hInvS (oPreS, p.2.2) hSimPre
    have hb0P := hRemPre 0; have hb1P := hRemPre 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0P hb1P
    rcases oPreS with ⟨ans, sR'⟩ | ⟨chVal, pv, sR₁⟩
    · obtain ⟨resp, hp_eq, hDecEq, hI1'⟩ := hPreRel
      rw [hp_eq]; dsimp only; rw [show g.decR t resp = Cd.rdec t ans from hDecEq]
      exact ⟨hStepOut.1, hInvP2, by omega, by omega, sR', hI1', hRchPre, hStepOut.2⟩
    · obtain ⟨_, hp_eq, _, hIP⟩ := hPreRel; rw [hp_eq]; dsimp only
      intro r hr
      change r ∈ support ((simulateQ (chal₀ ∘ₛ (MainSecurity.unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl)
        (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
          (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).resumeP
          (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).tRes p.1.2
          ((advWire2 ℓ Pt W g ((defaultIdKey, defaultIdKey), ()) ()).cIn₂.encode ()))).run p.2) at hr
      rw [hPhaseEq] at hr
      let ρRD : Env [RD_lift.σ, RD_lift.π, .unit] := .cons (proj sR₁) (.cons (hπ ▸ pv) (.cons () .nil))
      let ρRS : Env [RS.σ, RS.π, .unit] := .cons sR₁ (.cons pv (.cons () .nil))
      let mR : (Cd.R.prod RD_lift.σ).denote → G.Range t × RD.σ.denote := fun q => (Cd.rdec t q.1, q.2)
      have hCR := coup_restrict_map (implA J A) A (answersIn_implA A) _ (wireEval RD_lift.resume ρRD) mR
        (fun q => Reach2 qF q.2) (fun v hv => hh.reach.rRes t (hπ ▸ pv) (proj sR₁) ht_in hRchPre () trivial v hv)
        (phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
          (phaseOKG_of_genOKC gR cd.rc.res hh.reqRes _ _ _
            (bXR t p.1.2 (hπ ▸ pv) (proj sR₁) () ht_in trivial hIP hRchPre) _ _
            (hh.dsRes p.1.2 (hπ ▸ pv) (proj sR₁) t () ht_in trivial hIP hRchPre)
            (hh.fitsRes t p.1.2 (hπ ▸ pv) (proj sR₁) () ht_in trivial hIP hRchPre))
          (implA J A) (answersIn_implA A))
      have hQBR := liftC_advCls_reSampC_queryBound f (fsTblAdv ℓ Pt P.C P.encT W)
        (fsTblAdv_one_le_cost P.C P.encT W) (fsTblAdv_advCls0_false P.C P.encT W) hIU RS.resume ρRS
      obtain ⟨⟨ansR, sR₂⟩, -, hSimRes, _, ⟨hDecEqR, hI2_0⟩, hR2_0⟩ := phase_step_adv_support (P := P) hf hCoin hcW
        A Q hAnsChal RD_lift.resume ρRD RS.resume ρRS (fun q => (q.1, proj q.2)) (hResEv sR₁ pv ()) mR hCR
        (hQres t (hπ ▸ pv) (proj sR₁) () ht_in hRchPre) ![res0, res1] hQBR
        (fun j => by fin_cases j <;> simp <;> omega) hInvP2 hr
      obtain ⟨hWF_res, hS2_0, hInvR2⟩ := hStepOut ((ansR, sR₂), r.2.2) hSimRes
      rw [show g.decR t r.1.1 = Cd.rdec t ansR from hDecEqR]
      exact ⟨hWF_res, hInvR2, sR₂, hI2_0, hR2_0, hS2_0⟩
  · intro fuel' hlt t ⟨ht_in, ht_dsl⟩ snap bs ⟨hInvS, sR, hI2, hR2, hS2⟩ p hp
    dsimp only [FsAdv2Code.compile] at snap p hp ⊢
    change p ∈ support ((simulateQ (chal₀ ∘ₛ (MainSecurity.unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl)
      (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).handlePostP
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).tPost snap (g.encQ t))).run bs) at hp
    rw [hPhaseEq] at hp
    let ρOD : Env [RD_lift.σ, Cd.Q] := .cons (proj sR) (.cons (Cd.qenc t) .nil)
    let ρOS : Env [RS.σ, Cd.Q] := .cons sR (.cons (Cd.qenc t) .nil)
    let mO : (Cd.R.prod RD_lift.σ).denote → G.Range t × RD.σ.denote := fun q => (Cd.rdec t q.1, q.2)
    have hCO := coup_restrict_map (implA J A) A (answersIn_implA A) _ (wireEval RD_lift.handlePost ρOD) mO
      (fun q => Reach2 fuel' q.2) (fun v hv => hh.reach.rPost fuel' (proj sR) hlt hR2 t ht_in v hv)
      (phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
        (phaseOKG_of_genOKC gO cd.rc.post hh.reqPost _ _ _ (bXO fuel' t snap (proj sR) ht_in hlt hI2 hR2) _ _
          (hh.dsPost fuel' t snap (proj sR) ht_in hlt hI2 hR2) (hh.fitsPost fuel' t snap (proj sR) ht_in hlt hI2 hR2))
        (implA J A) (answersIn_implA A))
    have hQBO := liftC_advCls_zero_queryBound (I := reSampI I f) (fsTblAdv ℓ Pt P.C P.encT W)
      hIU (reSampC f RS.handlePost) ρOS (hPost0 (fun _ => 1))
    obtain ⟨⟨ansO, sR'⟩, -, hSimPost, _, ⟨hDecEqO, hI2'⟩, hR2'⟩ := phase_step_adv_support (P := P) hf hCoin hcW
      A Q hAnsChal RD_lift.handlePost ρOD RS.handlePost ρOS (fun q => (q.1, proj q.2)) (hPostEv sR (Cd.qenc t)) mO hCO
      (hQpost fuel' t (proj sR) ht_in hlt hR2) ![0, 0] hQBO (fun j => by fin_cases j <;> simp) hInvS hp
    obtain ⟨hWF_post, hS2', hInvO2⟩ := hSPost fuel' hlt t ht_dsl sR bs.2 hS2 hInvS ((ansO, sR'), p.2.2) hSimPost
    rw [show g.decR t p.1.1 = Cd.rdec t ansO from hDecEqO]
    exact ⟨hWF_post, hInvO2, sR', hI2', hR2', hS2'⟩

/-! ## §3. Concrete 2-Stage Adv Dynamic FS Simulations (`#37–#38`) & `#39` Core Assembly -/

section ConcreteDynFs2StageAndCore

attribute [local irreducible] hybGsupp

private structure DynAdv2SimAndCongr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (w : ℕ) (hw0 : 0 < w)
    (n q qep : ℕ)
    (cd : FsAdv2Code ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
    (RD : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (dynInTy .unit) .unit .bool .unit .unit .bool)
    (RS : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool) : Prop where
  advEqW : ∀ X, (sessionClassesAbs Pt ℓ w n q).pub X →
    AdvEqW (fsWF_slot Pt ℓ w)
      (runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
        w (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
        (cd.compile ℓ Pt P.C P.encT w (reSampR2 (fsSampFn ℓ Pt w hw0) RD))
        (fun _ => X) ((idA, idB), ()))
      (CryptoVerification.LibsignalSession.evalTwoStage1 RS (fsQ q) false (fun _ => X) ())
  congrOK : RamAdv2CongrAt P (SlotG Pt ℓ) (fsWF_slot Pt ℓ w) (fsWF_pub Pt ℓ w q)
    (sessionClassesAbs Pt ℓ w n q).pub (gameOf (FsPubG Pt ℓ))
    w (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
    (PrependConstIds.prependConstIds2 w (BitCodec.encode (idA, idB))
      (cd.compile ℓ Pt P.C P.encT w (reSampR2 (fsSampFn ℓ Pt w hw0) RD)))

private theorem twoStage_phases_eq_of_eq {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out σ π : Ty S}
    {i₁ i₂ : Comp O I [rIn] (.prod aIn σ)}
    {pre₁ pre₂ : Comp O I [σ, Cd.Q] (.sum (.prod Cd.R σ) (.prod ch (.prod π σ)))}
    {cd₁ cd₂ : Comp O I [σ, aOut] ch}
    {res₁ res₂ : Comp O I [σ, π, rIn2] (.prod Cd.R σ)}
    {post₁ post₂ : Comp O I [σ, Cd.Q] (.prod Cd.R σ)}
    {fin₁ fin₂ : Comp O I [σ, aOut, rIn2] out}
    (h : (⟨σ, π, i₁, pre₁, cd₁, res₁, post₁, fin₁⟩ :
        TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) =
      ⟨σ, π, i₂, pre₂, cd₂, res₂, post₂, fin₂⟩) :
    i₁ = i₂ ∧ pre₁ = pre₂ ∧ cd₁ = cd₂ ∧ res₁ = res₂ ∧ post₁ = post₂ ∧ fin₁ = fin₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Shared dynamic 2-stage `adv2` proof builder (`#37 multiRed` & `#38 multiRedAuth`). -/
private theorem dynAdv2_of_prog {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (la : Bool)
    (R_guard_ext R_atom_ext : TwoStageCostedReduction (DynIdBase.dynExtOps (atomicFsOps ℓ Pt P.C P.encT))
      (slotOtccaTargetIface ℓ Pt) (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      .unit .unit .bool .unit .unit .bool)
    (R_inst : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
    (hGuardExt : R_guard_ext = R_atom_ext)
    (hσ : R_atom_ext.σ = HybStT ℓ Pt) (hπ : R_atom_ext.π = .unit)
    (hInstEq : R_inst = instDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_atom_ext)
    (hNoNice :
      noLIdsC R_atom_ext.init = true ∧ noLIdsC R_atom_ext.handlePre = true ∧ noLIdsC R_atom_ext.chDone = true ∧
      noLIdsC R_atom_ext.resume = true ∧ noLIdsC R_atom_ext.handlePost = true ∧ noLIdsC R_atom_ext.finish = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) R_atom_ext.init = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) R_atom_ext.handlePre = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) R_atom_ext.chDone = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) R_atom_ext.resume = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) R_atom_ext.handlePost = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) R_atom_ext.finish = true)
    (pFin : ∀ iA iB, Comp (HOps0 P.C ℓ P.encT (idsOf iA iB))
      (Iface.withSamp
        (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal P.C clampedProtoSignalCodec ℓ P.encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .bool, .unit] .bool)
    (hFinOK : ∀ iA iB s b y,
      hybCompOK (idsOf iA iB) (slotLiftKit ℓ Pt P.C P.encT w (pos_of_ramWordWindow hWin) n)
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT) (n := n) (pos_of_ramWordWindow hWin))
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT) (n := n) (pos_of_ramWordWindow hWin))
        (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [stTy, .bool, .unit]) =>
          ρ = .cons s (.cons b (.cons y .nil)))
        (pFin iA iB) (fun _ _ => True) (fsOtherXMax ℓ n q))
    (hInstSrc : ∀ iA iB,
      let N := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
      let P0 := multiRedProg (lAeadR P.C clampedProtoSignalCodec ℓ P.encT (idsOf iA iB))
        (lChainPRG P.C.F) 1 1 (lIdeal P.C clampedProtoSignalCodec ℓ P.encT) 1 (fsQ q) maxForwardJumps N la
      instDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) iA iB R_atom_ext =
        compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          (multiMacroBundle (Pt := Pt) P.C ℓ P.encT (idsOf iA iB)) { P0 with finish := pFin iA iB })
    (cd : FsAdv2Code ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
    (hcd :
      let hw0 := pos_of_ramWordWindow hWin
      let E := fsEMF ℓ Pt P.C P.encT w (atomicSignalMsgParseTbl ℓ Pt w)
      let EC := asmExtCodeC (fsAdvSampCode ℓ Pt P.C P.encT (SlotG Pt ℓ) w hw0)
        (slotOtccaQC ℓ Pt P.C P.encT w hw0 n) concreteCompMapCfmCode
      let RL_dyn := fsLiftRest2 ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) R_guard_ext))
      cd = { B := 35, E := E, EC := EC, rc := (fsRatchet2StageRC (dynInTy .unit)
        ⟨⟨trivial, trivial⟩, trivial⟩ w hw0 n q E EC RL_dyn) })
    (hGen :
      let hw0 := pos_of_ramWordWindow hWin
      let _ := padDomCodec ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
      let _ := padPairCodec ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
      RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt P.C P.encT w hw0 n)
        (fsEMF ℓ Pt P.C P.encT w (atomicSignalMsgParseTbl ℓ Pt w))
        (asmExtCodeC (fsAdvSampCode ℓ Pt P.C P.encT (SlotG Pt ℓ) w hw0)
          (slotOtccaQC ℓ Pt P.C P.encT w hw0 n) concreteCompMapCfmCode)
        (fsLiftRest2 ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) R_guard_ext))))
    (hOps0 : ∀ iA iB, Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT))
      (fsLiftRest2 ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
        (reSampR2 (fsSampFn ℓ Pt w (pos_of_ramWordWindow hWin))
          (instDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) iA iB R_atom_ext))))
    (hReq0 :
      let hw0 := pos_of_ramWordWindow hWin
      let RL0 := fsLiftRest2 ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (reSampR2 (fsSampFn ℓ Pt w hw0) R_inst)
      let E := fsEMF ℓ Pt P.C P.encT w (atomicSignalMsgParseTbl ℓ Pt w)
      let EC := asmExtCodeC (fsAdvSampCode ℓ Pt P.C P.encT (SlotG Pt ℓ) w hw0)
        (slotOtccaQC ℓ Pt P.C P.encT w hw0 n) concreteCompMapCfmCode
      compReq E EC RL0.init ≤ 2 ^ 14 ∧ compReq E EC RL0.handlePre ≤ 2 ^ 14 ∧
      compReq E EC RL0.chDone ≤ 2 ^ 14 ∧ compReq E EC RL0.resume ≤ 2 ^ 14 ∧
      compReq E EC RL0.handlePost ≤ 2 ^ 14 ∧ compReq E EC RL0.finish ≤ 2 ^ 14)
    (hCost0 :
      let hw0 := pos_of_ramWordWindow hWin
      let RL0 := fsLiftRest2 ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (reSampR2 (fsSampFn ℓ Pt w hw0) R_inst)
      RL0.init.cost ≤ 5 * (500 + fsQ q) ∧ RL0.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
      RL0.chDone.cost ≤ 50 ∧ RL0.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
      RL0.handlePost.cost ≤ 100 ∧ RL0.finish.cost ≤ 500)
    (hStepWF : Dsl2StepWF (fsWF_slot Pt ℓ w) (fsWF_pub Pt ℓ w q) (fun _ => True) (fsQ q) () R_inst)
    (hChDone0 : ∀ wt',
      (liftC (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
        (reSampC (fsSampFn ℓ Pt w (pos_of_ramWordWindow hWin)) R_inst.chDone)).queries wt' (fun _ => 0) = 0)
    (hPost0 : ∀ wt',
      (liftC (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
        (reSampC (fsSampFn ℓ Pt w (pos_of_ramWordWindow hWin)) R_inst.handlePost)).queries wt' (fun _ => 0) = 0)
    (hqOut : R_inst.totalQueries (fun _ => 1) (fun _ => 0) (fsQ q) ≤ fsQ q)
    (hTotalCost : R_inst.totalCost (fsQ q) ≤ fsRatchetCostBudgetN (fsQ q) (qep + 1)) :
    DynAdv2SimAndCongr P idA idB w (pos_of_ramWordWindow hWin) n q qep cd
      (elimDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) R_guard_ext) R_inst := by
  subst R_guard_ext; subst R_inst; subst cd
  rcases R_atom_ext with ⟨σ', π', rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  dsimp only at hσ hπ; subst hσ; subst hπ
  let C := P.C; let encT := P.encT; let hw0 := pos_of_ramWordWindow hWin
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hB : 28 ≤ 35 := by decide
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  let hI := slotOtccaWireSurjR ℓ Pt w hw0
  let I_src := slotOtccaTargetIface ℓ Pt; let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let J := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let A := fsSlotPadA ℓ Pt C encT w hw0 n
  let emb := pureOpEmbFs ℓ Pt C encT; let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ); let Rt := padRestL ℓ Pt (SlotG Pt ℓ) fsCov
  let R_ext : TwoStageCostedReduction (DynIdBase.dynExtOps (atomicFsOps ℓ Pt C encT))
      I_src (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
    ⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  let RD := elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext
  let RS := instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext
  have hPhAll := fun iA iB => adv2_phases_ok (qep := qep) hWin hPtF C iA iB encT hℓ hq32 hW la
    (pFin iA iB) (hFinOK iA iB)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rInit_ext)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rPre_ext)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rCD_ext)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rRes_ext)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rPost_ext)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rFin_ext)
    (twoStage_phases_eq_of_eq (hInstSrc iA iB))
  obtain ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK', _, hReach0⟩ := hPhAll idA idB
  obtain ⟨Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh⟩ :=
    let _ : DecidableEq Pt := fun a b => Classical.propDecidable (a = b)
    let _ : BitCodec (Σ g : (Iface.addRest (withOpQ (reSampI I_src (fsSampFn ℓ Pt w hw0)) Emb tbl
        (noStbl (reSampI I_src (fsSampFn ℓ Pt w hw0)))) Rt).Tag,
        ((Iface.addRest (withOpQ (reSampI I_src (fsSampFn ℓ Pt w hw0)) Emb tbl
          (noStbl (reSampI I_src (fsSampFn ℓ Pt w hw0)))) Rt).dom g).denote) :=
      padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
    let _ : BitCodec (Σ qy : (Σ g : (Iface.addRest (withOpQ (reSampI I_src (fsSampFn ℓ Pt w hw0)) Emb tbl
        (noStbl (reSampI I_src (fsSampFn ℓ Pt w hw0)))) Rt).Tag,
        ((Iface.addRest (withOpQ (reSampI I_src (fsSampFn ℓ Pt w hw0)) Emb tbl
          (noStbl (reSampI I_src (fsSampFn ℓ Pt w hw0)))) Rt).dom g).denote),
        (wireSpec (Iface.addRest (withOpQ (reSampI I_src (fsSampFn ℓ Pt w hw0)) Emb tbl
          (noStbl (reSampI I_src (fsSampFn ℓ Pt w hw0)))) Rt)).Range qy) :=
      padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
    dynFs2_simRC_gen hWin hPtF C encT idA idB qep q hℓ hW
      I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0) (slotOtccaQC ℓ Pt C encT w hw0 n)
      A (@gsuppFiniteAll_fsSlotPadA ℓ w n Pt _ ⟨0⟩ _ C encT hw0) .unit ⟨⟨trivial, trivial⟩, trivial⟩
      rfl rfl (by dsimp only [flatDesConst, dynInTy]; omega) () trivial
      (by rw [encode_prod_len, encode_idKeyPair_length, encode_unit_length]; decide)
      ((sLayPt_layEnc (dynInTy .unit) (adm_noTbl (dynInTy .unit) rfl) ((idA, idB), ())).symm)
      (HybStT ℓ Pt) (tyDflt encT (HybStT ℓ Pt) rfl) R_ext rfl rfl hNoNice
      ((advWire2 ℓ Pt (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridges
        (wireBridgeT J) (wireBridgeT J))
      rfl (fun _ _ => rfl) (fun b => by cases b <;> rfl) (fun _ _ => rfl)
      (fun _ => rfl) (fun b => by cases b <;> rfl) (fun _ => rfl) (fun _ _ => rfl)
      (HybReach1 ℓ w maxForwardJumps (fsQ q) Pt) (HybReach2 ℓ w Pt) (HybReachP ℓ w maxForwardJumps (fsQ q) Pt)
      (fun _ _ h => h.1) (fun _ _ h => h) (fun _ _ _ h => h.2.1) hGen hOps0 hReq0 hCost0
      ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK'⟩ (fun _ _ _ _ _ h => h.1)
      (fun iA iB => let h := (hPhAll iA iB).2.2.2.2.2.2.1; ⟨h.choose, h.choose_spec.1, fun h1 h2 => by subst h1; subst h2; exact h.choose_spec.2⟩)
      hReach0
  have hInitEv := liftPadC_elimDynInit_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt idA idB rInit_ext ()
  have hPreEv0 := fun s qv => liftPadC_elimDynHandlePre_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt idA idB rPre_ext s qv
  have hResEv := fun s (pv : Unit) (y : Unit) => liftPadC_elimDynResume_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt idA idB rRes_ext s pv y
  have hPostEv := fun s qv => liftPadC_elimDynHandle_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt idA idB rPost_ext s qv
  let E0 := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let EC0 := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
  let cd0 : FsAdv2Code ℓ Pt P.C P.encT (SlotG Pt ℓ) I_R :=
    { B := 35
      E := E0
      EC := EC0
      rc := fsRatchet2StageRC (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ w hw0 n q E0 EC0
        (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) I_R (reSampR2 (fsSampFn ℓ Pt w hw0) RD)) }
  refine
    { advEqW := fun X hX => dynFsAdv2_advEqW (P := P) (WFit := fsWF_slot Pt ℓ w)
        (atomicSampR_deq w hw0) hI (slotOtccaTargetIface_fwdU ℓ Pt) rfl
        (g := gameOf (FsPubG Pt ℓ)) (idA := idA) (idB := idB) (qF := fsQ q) (qOut := fsQ q)
        (cc := fsRatchetCostBudgetN (fsQ q) (qep + 1)) (RD := RD) (RS := RS)
        rfl rfl (fun s => (s, (idA, idB))) hInitEv
        (fun s qv => (hPreEv0 s qv).trans (congrArg (fun fn => fn <$> _) (by funext o; rcases o with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl)))
        (fun s b => liftPadC_elimDynFinish1_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt idA idB rCD_ext s b)
        hResEv hPostEv
        (fun s b y => liftPadC_elimDynFinish2_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt idA idB rFin_ext s b y)
        hB hwB hh (fun g' x' hq => fsSlotPadA_advDflt C encT hw0 g' x' hq)
        (fun o x' u hu => fsSlotPadA_simAdv P hw0 o x' u hu)
        (fun g₀ x' y hwf => fsSlotPadA_chal C encT hw0 g₀ x' y hwf)
        (allGameQueries_pubQIn hX) hChDone0 hPost0 hqOut hTotalCost
      congrOK := by
        obtain ⟨Q_ram, hQRam, hDynOK⟩ := dynRamAdv2CongrOK_of_phaseHoles
          (P := P) (WFit := fsWF_slot Pt ℓ w) (atomicSampR_deq w hw0) hI (slotOtccaTargetIface_fwdU ℓ Pt) rfl
          (WF_in := fsWF_pub Pt ℓ w q) (Q_in := PubQIn Pt ℓ w n) (Q_dsl := fun _ => True)
          (g := gameOf (FsPubG Pt ℓ)) (K_in := (sessionClassesAbs Pt ℓ w n q).pub)
          (idA := idA) (idB := idB) (w := w) (qF := fsQ q) (qOut := fsQ q)
          (cc := fsRatchetCostBudgetN (fsQ q) (qep + 1)) (cd := cd0)
          (RD := RD) (RS := RS)
          rfl (fun s => (s, (idA, idB))) hInitEv
          (fun s qv => (hPreEv0 s qv).trans (congrArg (fun fn => fn <$> _) (by funext o; rcases o with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl)))
          hResEv hPostEv hB hwB hh
          (compQFit_inlR_isLeft _ A _ _) (fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _)
          (fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _) (fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _)
          (fun g' x' hq => fsSlotPadA_advDflt C encT hw0 g' x' hq)
          (fun o x' _ u hu => fsSlotPadA_simAdv P hw0 o x' u hu)
          (fun _ _ hq => Bool.noConfusion hq)
          (fun g₀ x' _ y hwf => fsSlotPadA_chal C encT hw0 g₀ x' y hwf)
          (fun _ hX => allGameQueries_pubQIn hX) (fun X _ => allGameQueries_true X)
          hStepWF hPost0 hqOut hTotalCost
        exact ⟨Q_ram, hQRam, ramAdv2CongrOK_of_dyn hw64 (by change 6 ≤ numRegs; decide) hDynOK⟩ }

private theorem niceIter_multiExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) {Γ t} (c : Comp _ _ Γ t) (hc : srcNiceIterC c = true) :
    niceIterC (pureOpLiftFs ℓ Pt C encT) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true := by
  obtain ⟨_, _, hS, hQ⟩ := hybMacroBundlesExt_niceIter (Pt := Pt) (ℓ := ℓ) C encT
  exact niceIterC_compilePureComp_of_srcNiceIter (pureOpLiftFs ℓ Pt C encT)
    (multiMacroBundleExt (Pt := Pt) ℓ C encT) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (fun p => by cases p <;> rfl) hS hQ c hc

private theorem red2Ops_of_eq {S : Sig} {O : Ops S} {ι₁ ι₂ κ : Type} {T₁ : OracleSpec ι₁}
    {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    {G : OracleSpec κ} {Cd : GameCodec S G} {In₁ AIn AOut Ch In₂ Out : Ty S}
    (P : O.Op → Prop)
    (F : TwoStageCostedReduction O I₁ G Cd In₁ AIn AOut Ch In₂ Out →
      TwoStageCostedReduction O I₂ G Cd In₁ AIn AOut Ch In₂ Out)
    {R₁ R₂ : TwoStageCostedReduction O I₁ G Cd In₁ AIn AOut Ch In₂ Out}
    (h : R₁ = R₂) (h2 : Red2Ops P (F R₂)) : Red2Ops P (F R₁) := h ▸ h2

private theorem twoStage_compReq_of_eq {S : Sig} {O : Ops S} {ι₁ ι₂ κ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    {G : OracleSpec κ} {Cd : GameCodec S G} {In₁ AIn AOut Ch In₂ Out : Ty S}
    (F : TwoStageCostedReduction O I₁ G Cd In₁ AIn AOut Ch In₂ Out →
      TwoStageCostedReduction O I₂ G Cd In₁ AIn AOut Ch In₂ Out)
    {R₁ R₂ : TwoStageCostedReduction O I₁ G Cd In₁ AIn AOut Ch In₂ Out}
    (h : R₁ = R₂) (E : ExtCode O) (EC : ExtCodeC O I₂) {b1 b2 b3 b4 b5 b6 : ℕ}
    (h2 : compReq E EC (F R₂).init ≤ b1 ∧ compReq E EC (F R₂).handlePre ≤ b2 ∧
      compReq E EC (F R₂).chDone ≤ b3 ∧ compReq E EC (F R₂).resume ≤ b4 ∧
      compReq E EC (F R₂).handlePost ≤ b5 ∧ compReq E EC (F R₂).finish ≤ b6) :
    compReq E EC (F R₁).init ≤ b1 ∧ compReq E EC (F R₁).handlePre ≤ b2 ∧
    compReq E EC (F R₁).chDone ≤ b3 ∧ compReq E EC (F R₁).resume ≤ b4 ∧
    compReq E EC (F R₁).handlePost ≤ b5 ∧ compReq E EC (F R₁).finish ≤ b6 := h ▸ h2

private theorem twoStage_cost_of_eq {S : Sig} {O : Ops S} {ι₁ ι₂ κ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    {G : OracleSpec κ} {Cd : GameCodec S G} {In₁ AIn AOut Ch In₂ Out : Ty S}
    (F : TwoStageCostedReduction O I₁ G Cd In₁ AIn AOut Ch In₂ Out →
      TwoStageCostedReduction O I₂ G Cd In₁ AIn AOut Ch In₂ Out)
    {R₁ R₂ : TwoStageCostedReduction O I₁ G Cd In₁ AIn AOut Ch In₂ Out}
    (h : R₁ = R₂) {b1 b2 b3 b4 b5 b6 : ℕ}
    (h2 : (F R₂).init.cost ≤ b1 ∧ (F R₂).handlePre.cost ≤ b2 ∧
      (F R₂).chDone.cost ≤ b3 ∧ (F R₂).resume.cost ≤ b4 ∧
      (F R₂).handlePost.cost ≤ b5 ∧ (F R₂).finish.cost ≤ b6) :
    (F R₁).init.cost ≤ b1 ∧ (F R₁).handlePre.cost ≤ b2 ∧
    (F R₁).chDone.cost ≤ b3 ∧ (F R₁).resume.cost ≤ b4 ∧
    (F R₁).handlePost.cost ≤ b5 ∧ (F R₁).finish.cost ≤ b6 := h ▸ h2

/-- `#37`: Dynamic 2-stage simulation + congruence for `dynFsMultiRed`. -/
private theorem dynMultiRed_simAndCongr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynAdv2SimAndCongr P idA idB w hw0 n q qep (cd.multiRed la)
      (dynFsMultiRed (Pt := Pt) ℓ P.C P.encT (fsQ q) la) (R0.multiRed la) := by
  intro hw0 cd R0
  let C := P.C; let encT := P.encT
  let R_atom := fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
  have hGuard : dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la = R_atom := guardTwoStageRed_pos hℓ _ _ _ _ _
  have hR0_all : ∀ iA iB, (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf iA iB) (fsQ q)).multiRed la =
      fsMultiRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) la := fun _ _ => guardTwoStageRed_pos hℓ _ _ _ _ _
  have hInstAtom : ∀ iA iB, instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB R_atom =
      fsMultiRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) la := fun iA iB =>
    (congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB) hGuard.symm).trans
      ((dynFsMultiRedExt_inst_fs ℓ C encT iA iB (fsQ q) la).trans (hR0_all iA iB))
  have hNoS : ∀ {Γ t} {c : Comp _ _ Γ t}, srcNiceIterC c = true →
      noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    fun _ => (noLIdsC_hybBundleExt (Pt := Pt) (ℓ := ℓ) C encT).2 _
  have hSrc := (srcNiceIterC_hybProgs (Pt := Pt) (ℓ := ℓ) C encT (fsQ q) 0 la).2.2.1
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) (qep + 1)).2.2.1 la
  exact dynAdv2_of_prog hWin hPtF P idA idB qep q hℓ hq32 hW la
    (dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) R_atom (R0.multiRed la)
    hGuard rfl rfl ((hR0_all idA idB).trans (hInstAtom idA idB).symm)
    ⟨hNoS hSrc.1, hNoS hSrc.2.1, hNoS hSrc.2.2.1, hNoS hSrc.2.2.2.1, hNoS hSrc.2.2.2.2.1, hNoS hSrc.2.2.2.2.2,
     niceIter_multiExt C encT _ hSrc.1, niceIter_multiExt C encT _ hSrc.2.1,
     niceIter_multiExt C encT _ hSrc.2.2.1, niceIter_multiExt C encT _ hSrc.2.2.2.1,
     niceIter_multiExt C encT _ hSrc.2.2.2.2.1, niceIter_multiExt C encT _ hSrc.2.2.2.2.2⟩
    (fun iA iB => (multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf iA iB))
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps
      (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).finish)
    (fun iA iB s b y => hybFinishC_ok (idsOf iA iB) _ _ _ la s b y)
    hInstAtom (cd.multiRed la) rfl
    (dynMultiRed_gen_sum (qep := qep) hWin hPtL hPtF C encT hℓ hW la)
    (fun iA iB => red2Ops_of_eq (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (fun R => fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      ((hInstAtom iA iB).trans (hR0_all iA iB).symm) (multiRedR_ops (ℓ := ℓ) (Pt := Pt) C encT (idsOf iA iB) hw0 (fsQ q) la))
    (twoStage_compReq_of_eq
      (fun R => fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      (hR0_all idA idB) _ _ (multiRed_phase_req C encT (idsOf idA idB) hw0 hWin.1 la))
    (twoStage_cost_of_eq
      (fun R => fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      (hR0_all idA idB) (multiRed_phase_costs C encT (idsOf idA idB) hw0 hℓ la))
    (multiRed_dsl2StepWF hWin.1 hℓ hq32 C idA idB encT la)
    (multiRedR_chDone_zero (P := P) (idOf := idsOf idA idB) (fsQ q) la)
    (multiRedR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) la) hb.2.2.1 hb.1

/-- `#38`: Dynamic 2-stage simulation + congruence for `dynFsMultiRedAuth`. -/
private theorem dynMultiRedAuth_simAndCongr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynAdv2SimAndCongr P idA idB w hw0 n q qep (cd.multiRedAuth la)
      (dynFsMultiRedAuth (Pt := Pt) ℓ P.C P.encT (fsQ q) la) (R0.multiRedAuth la) := by
  intro hw0 cd R0
  let C := P.C; let encT := P.encT
  let R_atom := fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
  have hGuard : dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la = R_atom := guardTwoStageRed_pos hℓ _ _ _ _ _
  have hR0_all : ∀ iA iB, (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf iA iB) (fsQ q)).multiRedAuth la =
      fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) la := fun _ _ => guardTwoStageRed_pos hℓ _ _ _ _ _
  have hInstAtom : ∀ iA iB, instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB R_atom =
      fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) la := fun iA iB =>
    (congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB) hGuard.symm).trans
      ((dynFsMultiRedAuthExt_inst_fs ℓ C encT iA iB (fsQ q) la).trans (hR0_all iA iB))
  have hNoS : ∀ {Γ t} {c : Comp _ _ Γ t}, srcNiceIterC c = true →
      noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    fun _ => (noLIdsC_hybBundleExt (Pt := Pt) (ℓ := ℓ) C encT).2 _
  have hSrc := (srcNiceIterC_hybProgs (Pt := Pt) (ℓ := ℓ) C encT (fsQ q) 0 la).2.2.2
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) (qep + 1)).2.2.2.2.2.2.2.2 la
  exact dynAdv2_of_prog hWin hPtF P idA idB qep q hℓ hq32 hW la
    (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la) R_atom (R0.multiRedAuth la)
    hGuard rfl rfl ((hR0_all idA idB).trans (hInstAtom idA idB).symm)
    ⟨hNoS hSrc.1, hNoS hSrc.2.1, hNoS hSrc.2.2.1, hNoS hSrc.2.2.2.1, hNoS hSrc.2.2.2.2.1, hNoS hSrc.2.2.2.2.2,
     niceIter_multiExt C encT _ hSrc.1, niceIter_multiExt C encT _ hSrc.2.1,
     niceIter_multiExt C encT _ hSrc.2.2.1, niceIter_multiExt C encT _ hSrc.2.2.2.1,
     niceIter_multiExt C encT _ hSrc.2.2.2.2.1, niceIter_multiExt C encT _ hSrc.2.2.2.2.2⟩
    (fun iA iB => (multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf iA iB))
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps
      (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).finish)
    (fun iA iB s b y => hybFinishAuthC_ok (idsOf iA iB) _ _ _ s b y)
    hInstAtom (cd.multiRedAuth la) rfl
    (dynMultiRedAuth_gen_sum (qep := qep) hWin hPtL hPtF C encT hℓ hW la)
    (fun iA iB => red2Ops_of_eq (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (fun R => fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      ((hInstAtom iA iB).trans (hR0_all iA iB).symm) (multiRedAuthR_ops (ℓ := ℓ) (Pt := Pt) C encT (idsOf iA iB) hw0 (fsQ q) la))
    (twoStage_compReq_of_eq
      (fun R => fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      (hR0_all idA idB) _ _ (multiRedAuth_phase_req C encT (idsOf idA idB) hw0 hWin.1 la))
    (twoStage_cost_of_eq
      (fun R => fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      (hR0_all idA idB) (multiRedAuth_phase_costs C encT (idsOf idA idB) hw0 hℓ la))
    (multiRedAuth_dsl2StepWF hWin.1 hℓ hq32 C idA idB encT la)
    (multiRedAuthR_chDone_zero (P := P) (idOf := idsOf idA idB) (fsQ q) la)
    (multiRedAuthR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) la) hb.2.2.1 hb.1

end ConcreteDynFs2StageAndCore

section PublicExports

/-- **Unconditional Dynamic FS Congruence & Agreement (`#30–#39`, Zero Residual)** on
`dynFsMapsAt P w (fsQ q) (qep + 1) idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)` for
arbitrary `lam : Pt` (including `lam = 0`). -/
theorem dynFs_congr_and_agree {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hn : sessionWireMin ≤ n)
    (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
    (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let wf : WFits Pt ℓ :=
      { f8 := WF_f8
        df := WF_df
        fs := sharedWF_fs Pt ℓ w n q
        pub := fsWF_pub Pt ℓ w q
        slot := fsWF_slot Pt ℓ w
        wire := wireGameFit (lWire C protoSignalCodec ℓ) }
    let Kc := sessionClassesAbs Pt ℓ w n q
    let M_fs := dynFsMapsAt P w (fsQ q) (qep + 1) idA idB
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q)
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)
    FsCongrW wf Kc (min (2 * q) (q + 2)) M_fs ∧
      FsAgreeW wf Kc (min (2 * q) (q + 2)) M_fs M_cl.fs := by
  let _ := hn
  intro hw0 P wf Kc M_fs M_cl
  have heq : (wrapFsRAMReds w idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)).toMaps
      P w (fsQ q) (qep + 1) = M_fs :=
    wrapFsRAMReds_toMaps_eq_record P hWin.1 (fsQ q) (qep + 1) idA idB _
      (by change 6 ≤ numRegs; decide) (fun _ => by change 6 ≤ numRegs; decide)
      (fun _ => by change 6 ≤ numRegs; decide) (fun _ => by change 6 ≤ numRegs; decide)
      (by change 6 ≤ numRegs; decide) (fun _ => by change 6 ≤ numRegs; decide)
      (by change 6 ≤ numRegs; decide) (fun _ => by change 6 ≤ numRegs; decide)
      (fun _ => by change 6 ≤ numRegs; decide)
  rw [← heq]
  let R0 := fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)
  have hMcl_eq : M_cl.fs = fsDslMaps (min (2 * q) (q + 2)) R0 := by
    change fsDslMaps (min (2 * q) (q + 2))
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fs = _
    rw [v1SessionRedsHaltedClamped_fs]; rfl
  have hToMaps := wrap_dynFsCompiledReds_toMaps_eq (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hWin.1
    n q (fsQ q) (qep + 1) idA idB
  obtain ⟨cPub, cSS, cLS, cSW, cLW, aPub, aSS, aLS, aSW, aLW⟩ :=
    wrapDynFs_oneStage_congr_and_agree hWin hPtL hPtF C K idA idB Dh encPt encT decT lam qep q hℓ hq32 hW
  obtain ⟨cPZ, cPA, aPZ, aPA⟩ :=
    wrapDynFs_coin2_congr_and_agree hWin hPtL hPtF C K idA idB Dh encPt encT decT lam qep q hℓ hq32 hW
  have hMR := fun la => dynMultiRed_simAndCongr hWin hPtL hPtF P idA idB qep q hℓ hq32 hW la
  have hMA := fun la => dynMultiRedAuth_simAndCongr hWin hPtL hPtF P idA idB qep q hℓ hq32 hW la
  exact
    ⟨{ pubRed := cPub, prgRedZero := cPZ,
       multiRed := fun la {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := (hMR la).congrOK; ramAdv2CongrOK_advEqW hOK (fsWF_pub_default ℓ w q) (hQ _ hX') hXX',
       slotSaltRed := cSS, lSaltRed := cLS, slotWireRed := cSW, lWireRed := cLW, prgRedAuth := cPA,
       multiRedAuth := fun la {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := (hMA la).congrOK; ramAdv2CongrOK_advEqW hOK (fsWF_pub_default ℓ w q) (hQ _ hX') hXX' },
     { pubRed := aPub, prgRedZero := aPZ,
       multiRed := fun la X hX => by rw [hMcl_eq, hToMaps.2.2.1 la X]; exact (hMR la).advEqW X hX,
       slotSaltRed := aSS, lSaltRed := aLS, slotWireRed := aSW, lWireRed := aLW, prgRedAuth := aPA,
       multiRedAuth := fun la X hX => by rw [hMcl_eq, hToMaps.2.2.2.2.2.2.2.2 la X]; exact (hMA la).advEqW X hX }⟩

end PublicExports

end Computational.Proofs.WordRAM.Session.DynFsCongrClose
