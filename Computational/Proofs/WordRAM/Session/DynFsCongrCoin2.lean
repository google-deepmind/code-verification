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
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsSimPubXQ
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs

/-!
# Dynamic 2-Stage Coin FS Simulation & Congruence (`#35–#36`, Zero Residual) (`Session/DynFsCongrCoin2`)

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

namespace Computational.Proofs.WordRAM.Session.DynFsCongrCoin2

open Classical OracleComp OracleSpec
open scoped ENNReal
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsCostedRedsInst_bounds)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsPrgRedAuthAtomic fsPrgRedZeroAtomic hybBaseTy prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureTwoStageRed mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec)
open Computational.Proofs.ReductionDsl.MacroLift (guardTwoStageRed_pos)
open Computational.Proofs.ReductionDsl.OpQuery (Iface.addRest liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC)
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
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (phaseOK_coup)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt_layEnc)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsCongr (answersInSInvQ_fsCapChal_coin2 reSampR2_totalCost_le prgRedZeroR_chDone_zero prgRedAuthR_chDone_zero dynFsCoin2_prgEq DynRamCoin2CongrOK ramCoin2CongrOK_of_dyn fsTblCoin_pure_false tyDflt evalRAMPhase_transport_chal liftC_coinCls_reSampC_queryBound liftC_coinCls_zero_queryBound phase_step_coin_support dynFs2_simRC_gen)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.DynFsTransfer (dynPrgRedAuth_gen_sum dynPrgRedZero_gen_sum hybMacroBundlesExt_niceIter liftPadC_elimDynFinish1_eval liftPadC_elimDynFinish2_eval liftPadC_elimDynHandlePre_eval liftPadC_elimDynHandle_eval liftPadC_elimDynInit_eval liftPadC_elimDynResume_eval niceIterC niceIterC_compilePureComp_of_srcNiceIter noLIdsC_hybBundleExt srcNiceIterC srcNiceIterC_hybProgs twoStageRed_run_of_phase_map)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynExtOps dynInTy elimDynRed2 instDynComp instDynRed2 noLIdsC pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsPrgRedAuth dynFsPrgRedAuthExt dynFsPrgRedAuthExt_inst_fs dynFsPrgRedZero dynFsPrgRedZeroExt dynFsPrgRedZeroExt_inst_fs fsPrgRedAuthAtomicExt fsPrgRedZeroAtomicExt prgZeroMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds wrapFsRAMReds wrap_dynFsCompiledReds_toMaps_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (pureOpEmbFs)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovCoin fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsOtherXMax fsRatchet2StageRC fsWF_pub)
open Computational.Proofs.WordRAM.Session.FsCongrDsl (prgRedAuth_dsl2CoinStepWF prgRedZero_dsl2CoinStepWF)
open Computational.Proofs.WordRAM.Session.FsCongrInst (Dsl2CoinStepWF RamCoin2CongrAt fsWF_pub_default ramCoin2CongrOK_prgEq)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsCoinSampCode fsEMF fsOpB prgRedAuthR_ops prgRedZeroR_ops)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum RedGenOKSum)
open Computational.Proofs.WordRAM.Session.FsQueryCaps (fsTblCoin_one_le_cost liftRed2_coinCls_queryBound)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR coinOnlyBaseIfaceR fsCoinBijR fsCoinPadIfaceR fsLiftCoin2R fsSampFn)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch allGameQueries_pubQIn allTargetQueries_fsLiftCoin2R_isLeft compQFit_inlR_isLeft fsCoinPadA_coinDflt fsCoinPadA_simCoin fsQ_lt_pow31 prgRedAuth_phase_costs prgRedAuth_phase_req prgRedZero_phase_costs prgRedZero_phase_req)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 coin2_lift_phases HSig0 HybHsOK HybPrePost HybReach1 HybReach2 HybReachP HybSlotOK HybStT coinSampleIdeal_ok coinSampleIdeal_sum hybChDoneC_ok hybCompOK hybFinishAuthC_ok hybFinishC_ok hybGsupp hybHandlePostC_ok hybHandlePreC_compXBSum hybHandlePreC_ok hybResumeC_ok hyb_reachOK2QYT mkHybMacroBundle prgInit_ok prgQueryM prgQueryOps prgSampL prgSampOps)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (coinLiftKit valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.FsSimBase (coinDomCodecR coinPairCodecR flatDesConst fsCoinPadA)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (slotToHybridHopIndex_le)
open Computational.Proofs.WordRAM.Session.FsSimW (prgRedAuthR_handlePost_zero prgRedZeroR_handlePost_zero ReachOK2QYT RedHoles2NYBT)
open Computational.Proofs.WordRAM.Session.FsWireSurj (coinOnlyBaseIface_fwdU)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (coin_bridgeCompat)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxPub sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW PrgEq)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKeyPair_length)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (allGameQueries_true)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.FSAEAD.Costed (fsStateSampleSort)
open _root_.CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open _root_.CryptoGames.FSAEAD.Thm5.Costed (prgRedAuthProg prgRedZeroProg stTy)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.OTCCA.Costed (idealSamplers)
open _root_.CryptoGames.PRG.Costed (prgIface)
open _root_.CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal)
open _root_.CryptoVerification.E2E (Bytes fsRatchetCostBudgetN idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_fs)
open _root_.CryptoVerification.E2E.RAM (FsPubG SessPrimArgs coinCls coinDflt coinWire2 fsQ gameOf runCoin2 sessionRAMTimeMax)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (evalTwoStage1 fsSlotCount)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec GameWireCodec LawfulBitCodec RAMMacros RAMSnapshot RAMWidthOK RAMWordWindow evalRAMPhase unifBridge)
open _root_.ReductionDsl (B BV256 Comp Env GameCodec Iface Ops Sig TwoStageCostedReduction Ty UniformSamplerTag atomicFsOps atomicSig coinOnlyBaseIface fsaeadRatchetCodec unifSamplers)
open _root_.SessionPrim (sessPrimSpec)


/-! ## §1. Local DSL & Word-RAM Simulation and Congruence Bridges -/

private theorem dynRamCoin2CongrOK_of_phaseHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {P : SessPrimArgs ℓ Pt} {κ : Type}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in Q_dsl : G.Domain → Prop}
    {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {idA idB : IdentityKey} {w : ℕ} {hw : 0 < w} {qF cc : ℕ}
    {cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw}
    {RD : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool}
    {RS : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (hπ : RD.π = RS.π)
    (proj : RS.σ.denote → RD.σ.denote)
    (hInitEv : ∀ rc,
      (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).init.eval
        (.cons ((idA, idB), rc) .nil) =
      (fun p => (p.1, proj p.2)) <$>
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RS)).init.eval
          (.cons rc .nil))
    (hPreEv : ∀ s qv,
      (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).handlePre.eval
        (.cons (proj s) (.cons qv .nil)) =
      (fun o : (Cd.R.denote × RS.σ.denote) ⊕ (Unit × RS.π.denote × RS.σ.denote) =>
        match o with
        | .inl (r, s') => .inl (r, proj s')
        | .inr (c, pv, s') => .inr (c, hπ ▸ pv, proj s')) <$>
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RS)).handlePre.eval
          (.cons s (.cons qv .nil)))
    (hResEv : ∀ s (pv : RS.π.denote) y,
      (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).resume.eval
        (.cons (proj s) (.cons (hπ ▸ pv) (.cons y .nil))) =
      (fun p => (p.1, proj p.2)) <$>
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RS)).resume.eval
          (.cons s (.cons pv (.cons y .nil))))
    (hPostEv : ∀ s qv,
      (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).handlePost.eval
        (.cons (proj s) (.cons qv .nil)) =
      (fun p => (p.1, proj p.2)) <$>
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RS)).handlePost.eval
          (.cons s (.cons qv .nil)))
    (hB : 28 ≤ cd.B) (hwB : 23 * w + 30 ≤ 128 * cd.B)
    (hSim : ∀ rc : BitVec 256 × BitVec 256,
      ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
        (A : AnsPred (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw))
        (Q : ∀ g' : (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).Tag,
          ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dom g').denote → Prop)
        (Inv1 Inv2 : ℕ → RAMSnapshot numRegs →
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).σ.denote → Prop)
        (InvP : G.Domain → RAMSnapshot numRegs →
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).π.denote →
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).σ.denote → Prop)
        (Reach1 Reach2 : ℕ →
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).σ.denote → Prop)
        (ReachP : G.Domain →
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).π.denote →
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).σ.denote → Prop),
        @FsSimW.RedHoles2NYBT _ _ _ _ (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) _ G Cd
          (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool
          (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec
          (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec
          cd.B w RAMMacros.none enc A Q_in (fun _ => True) cd.E cd.EC
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)) cd.rc
          ((coinWire2 ℓ Pt g ((defaultIdKey, defaultIdKey), rc) ()).withBridges
            (wireBridgeT (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw))
            (wireBridgeT (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)))
          Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF ((idA, idB), rc) ∧
        compQFit A Q (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).init
          (.cons ((idA, idB), rc) .nil) ∧
        (∀ n t s, Q_in t → n < qF → Reach1 (n + 1) s →
          compQFit A Q (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).handlePre
            (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ t pv s y, Q_in t → ReachP t pv s →
          compQFit A Q (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).resume
            (.cons s (.cons pv (.cons y .nil)))) ∧
        (∀ n t s, Q_in t → n < qF → Reach2 (n + 1) s →
          compQFit A Q (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).handlePost
            (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ g' x', Q g' x' →
          A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x'
            (coinDflt ℓ Pt ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')))) ∧
        (∀ g' x', Q g' x' →
          ∀ u ∈ support (P.simCoin ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')),
            A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' u)))
    (hKIn : ∀ X, K_in X → AllGameQueries Q_in X)
    (hKDsl : ∀ X, K_in X → AllGameQueries Q_dsl X)
    (hStepR : ∀ rc : BitVec 256 × BitVec 256, FsCongrInst.Dsl2CoinStepWF WF_in Q_dsl qF rc RS)
    (hPost0 : ∀ wt',
      (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
        (reSampC (fsSampFn ℓ Pt w hw) RS.handlePost)).queries wt' (fun _ => 0) = 0)
    (hcc : RS.totalCost qF ≤ cc) :
    ∃ Q_ram : G.Domain → Prop,
      (∀ X, K_in X → AllGameQueries Q_ram X) ∧
      ∀ rc : BitVec 256 × BitVec 256,
        DynRamCoin2CongrOK P WF_in Q_ram g idA idB rc w qF cc
          (cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw) RD)) := by
  let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
  let _ := (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec
  let _ := (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec
  refine ⟨fun t => Q_in t ∧ Q_dsl t, fun X hX => FsSim1Inst.allGameQueries_and (hKIn X hX) (hKDsl X hX), fun rc => ?_⟩
  obtain ⟨enc, A, Q, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hh, hQi, hQpre, hQres, hQpost, hdflt, himpl⟩ := hSim rc
  obtain ⟨SInv1, SInv2, hSInit, hSPre, hSPost⟩ := (hStepR rc).step_fit
  let f := fsSampFn ℓ Pt w hw
  have hIU := FsWireSurj.coinOnlyBaseIface_fwdU ℓ Pt
  let RD_lift : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) Jc G Cd
      (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool := fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 f RD)
  let xRC : (dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)).denote := ((idA, idB), rc)
  let e := WireIso.ofBij (fsCoinBijR ℓ Pt P.C P.encT w hw)
  let chal₀ := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin
  have hPhaseEq := fun {r : ℕ} prog fuel snap bs_in =>
    evalRAMPhase_transport_chal (J := Jc) e chal₀
      (coin_bridgeCompat (c := fsCovCoin ℓ Pt P.C P.encT) (I := coinOnlyBaseIfaceR ℓ Pt w hw) hIU)
      (w := w) (r := r) prog fuel snap bs_in
  have hAnsChal := answersInSInvQ_fsCapChal_coin2 P hdflt himpl
  let pre1 := RS.handlePre.cost; let res1 := RS.resume.cost; let i1 := RS.init.cost
  have hicc : i1 + (qF * pre1 + res1) ≤ cc := by
    have hm1 : pre1 ≤ max (coinOnlyBaseIface ℓ Pt).uCost (max pre1 RS.handlePost.cost + Cd.codecCost) :=
      ((le_max_left _ _).trans (Nat.le_add_right _ _)).trans (le_max_right _ _)
    have hm2 : res1 ≤ max RS.chDone.cost res1 := le_max_right _ _
    have hmul := Nat.mul_le_mul_left qF hm1
    dsimp only [TwoStageCostedReduction.totalCost, i1, pre1, res1] at hcc hmul hm2 ⊢; omega
  obtain ⟨XI, gI, bXI⟩ := hh.gInit hB hwB
  obtain ⟨XP, gP, bXP⟩ := hh.gPre hB hwB
  obtain ⟨XR, gR, bXR⟩ := hh.gRes hB hwB
  obtain ⟨XO, gO, bXO⟩ := hh.gPost hB hwB
  let LInv1 : ℕ → RAMSnapshot numRegs → (Fin 1 → ℕ) → Prop := fun fuel snap b =>
    fuel * pre1 + res1 ≤ b 0 ∧ ∃ sR : RS.σ.denote, Inv1 fuel snap (proj sR) ∧ Reach1 fuel (proj sR) ∧ SInv1 fuel sR
  let LInv2 : ℕ → RAMSnapshot numRegs → (Fin 1 → ℕ) → Prop := fun fuel snap _ =>
    ∃ sR : RS.σ.denote, Inv2 fuel snap (proj sR) ∧ Reach2 fuel (proj sR) ∧ SInv2 fuel sR
  refine ⟨LInv1, LInv2, ?_, ?_, ?_⟩
  · intro p hp
    change p ∈ support ((simulateQ (chal₀ ∘ₛ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl)
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).initP
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).tInit
        (RAMSnapshot.empty _) ((coinWire2 ℓ Pt g ((defaultIdKey, defaultIdKey), rc) ()).cIn₁.encode xRC))).run ![cc]) at hp
    rw [hPhaseEq] at hp
    have hCI := phaseOK_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
      (phaseOK_of_genOKC gI cd.rc.init hh.reqInit _ _ _ bXI _ _ hh.dsInit hh.fitsInit) (implA Jc A) (answersIn_implA A)
    have hQBI := liftC_coinCls_reSampC_queryBound f Empty.elim
      (fsTblCoin ℓ Pt P.C P.encT) (fsTblCoin_one_le_cost P.C P.encT) hIU RS.init (.cons rc .nil)
    obtain ⟨q₀, hgsupp, hSimInit, hRemInit, _, hInv1_0⟩ := phase_step_coin_support (P := P) A Q hAnsChal
      RD_lift.init (.cons xRC .nil) RS.init (.cons rc .nil) (fun q => (q.1, proj q.2)) (hInitEv rc) id hCI hQi
      ![i1] hQBI (fun j => by fin_cases j; simp; omega) hp
    rw [id_map] at hgsupp
    have hb0' := hRemInit 0; simp only [Matrix.cons_val_zero] at hb0'
    exact ⟨by omega, q₀.2, hInv1_0, hh.reach.rInit _ hgsupp, hSInit q₀ hSimInit⟩
  · intro fuel' hlt t ⟨ht_in, ht_dsl⟩ snap b ⟨hb0, sR, hI1, hR1, hS1⟩ p hp
    dsimp only [FsCoin2CodeR.compile] at snap p hp ⊢
    change p ∈ support ((simulateQ (chal₀ ∘ₛ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl)
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).handlePreP
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).tPre snap (g.encQ t))).run b) at hp
    rw [hPhaseEq] at hp
    let ρPD : Env [RD.σ, Cd.Q] := .cons (proj sR) (.cons (Cd.qenc t) .nil)
    let ρPS : Env [RS.σ, Cd.Q] := .cons sR (.cons (Cd.qenc t) .nil)
    have hCP := phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
      (phaseOKG_of_genOKC gP cd.rc.pre hh.reqPre _ _ _ (bXP fuel' t snap (proj sR) ht_in hlt hI1 hR1) _ _
        (hh.dsPre fuel' t snap (proj sR) ht_in hlt hI1 hR1) (hh.fitsPre fuel' t snap (proj sR) ht_in hlt hI1 hR1))
      (implA Jc A) (answersIn_implA A)
    have hQBP := liftC_coinCls_reSampC_queryBound f Empty.elim
      (fsTblCoin ℓ Pt P.C P.encT) (fsTblCoin_one_le_cost P.C P.encT) hIU RS.handlePre ρPS
    have hpm : (fuel' + 1) * pre1 = fuel' * pre1 + pre1 := Nat.succ_mul fuel' pre1
    obtain ⟨oPreS, hgsuppP, hSimPre, hRemPre, hPreRel⟩ := phase_step_coin_support (P := P) A Q hAnsChal
      RD_lift.handlePre ρPD RS.handlePre ρPS
      (fun o : (Cd.R.denote × RS.σ.denote) ⊕ (Unit × RS.π.denote × RS.σ.denote) =>
        match o with | .inl (r, s') => .inl (r, proj s') | .inr (c, pv, s') => .inr (c, hπ ▸ pv, proj s'))
      (hPreEv sR (Cd.qenc t)) id hCP (hQpre fuel' t (proj sR) ht_in hlt hR1)
      ![pre1] hQBP (fun j => by fin_cases j; change pre1 ≤ b 0; omega) hp
    rw [id_map] at hgsuppP
    have hRchPre := hh.reach.rPre fuel' (proj sR) hlt hR1 t ht_in _ hgsuppP
    have hStepOut := hSPre fuel' hlt t ht_dsl sR hS1 oPreS hSimPre
    have hb0P := hRemPre 0; simp only [Matrix.cons_val_zero] at hb0P
    rcases oPreS with ⟨ans, sR'⟩ | ⟨chVal, pv, sR₁⟩
    · obtain ⟨resp, hp_eq, hDecEq, hI1'⟩ := hPreRel
      rw [hp_eq]; dsimp only; rw [show g.decR t resp = Cd.rdec t ans from hDecEq]
      exact ⟨hStepOut.1, by omega, sR', hI1', hRchPre, hStepOut.2⟩
    · obtain ⟨_, hp_eq, _, hIP⟩ := hPreRel; rw [hp_eq]; dsimp only
      intro r hr
      change r ∈ support ((simulateQ (chal₀ ∘ₛ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl)
        (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
          (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).resumeP
          (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).tRes p.1.2
          ((coinWire2 ℓ Pt g ((defaultIdKey, defaultIdKey), rc) ()).cIn₂.encode ()))).run p.2) at hr
      rw [hPhaseEq] at hr
      let ρRD : Env [RD_lift.σ, RD_lift.π, .unit] := .cons (proj sR₁) (.cons (hπ ▸ pv) (.cons () .nil))
      let ρRS : Env [RS.σ, RS.π, .unit] := .cons sR₁ (.cons pv (.cons () .nil))
      let mR : (Cd.R.prod RD_lift.σ).denote → G.Range t × RD.σ.denote := fun q => (Cd.rdec t q.1, q.2)
      have hCR := coup_restrict_map (implA Jc A) A (answersIn_implA A) _ (wireEval RD_lift.resume ρRD) mR
        (fun q => Reach2 qF q.2) (fun v hv => hh.reach.rRes t (hπ ▸ pv) (proj sR₁) ht_in hRchPre () trivial v hv)
        (phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
          (phaseOKG_of_genOKC gR cd.rc.res hh.reqRes _ _ _
            (bXR t p.1.2 (hπ ▸ pv) (proj sR₁) () ht_in trivial hIP hRchPre) _ _
            (hh.dsRes p.1.2 (hπ ▸ pv) (proj sR₁) t () ht_in trivial hIP hRchPre)
            (hh.fitsRes t p.1.2 (hπ ▸ pv) (proj sR₁) () ht_in trivial hIP hRchPre))
          (implA Jc A) (answersIn_implA A))
      have hQBR := liftC_coinCls_reSampC_queryBound f Empty.elim
        (fsTblCoin ℓ Pt P.C P.encT) (fsTblCoin_one_le_cost P.C P.encT) hIU RS.resume ρRS
      obtain ⟨⟨ansR, sR₂⟩, -, hSimRes, _, ⟨hDecEqR, hI2_0⟩, hR2_0⟩ := phase_step_coin_support (P := P) A Q hAnsChal
        RD_lift.resume ρRD RS.resume ρRS (fun q => (q.1, proj q.2)) (hResEv sR₁ pv ()) mR hCR
        (hQres t (hπ ▸ pv) (proj sR₁) () ht_in hRchPre) ![res1] hQBR
        (fun j => by fin_cases j; change res1 ≤ p.2 0; omega) hr
      obtain ⟨hWF_res, hS2_0⟩ := hStepOut (ansR, sR₂) hSimRes
      rw [show g.decR t r.1.1 = Cd.rdec t ansR from hDecEqR]
      exact ⟨hWF_res, sR₂, hI2_0, hR2_0, hS2_0⟩
  · intro fuel' hlt t ⟨ht_in, ht_dsl⟩ snap b ⟨sR, hI2, hR2, hS2⟩ p hp
    dsimp only [FsCoin2CodeR.compile] at snap p hp ⊢
    change p ∈ support ((simulateQ (chal₀ ∘ₛ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl)
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).handlePostP
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc).tPost snap (g.encQ t))).run b) at hp
    rw [hPhaseEq] at hp
    let ρOD : Env [RD_lift.σ, Cd.Q] := .cons (proj sR) (.cons (Cd.qenc t) .nil)
    let ρOS : Env [RS.σ, Cd.Q] := .cons sR (.cons (Cd.qenc t) .nil)
    let mO : (Cd.R.prod RD_lift.σ).denote → G.Range t × RD.σ.denote := fun q => (Cd.rdec t q.1, q.2)
    have hCO := coup_restrict_map (implA Jc A) A (answersIn_implA A) _ (wireEval RD_lift.handlePost ρOD) mO
      (fun q => Reach2 fuel' q.2) (fun v hv => hh.reach.rPost fuel' (proj sR) hlt hR2 t ht_in v hv)
      (phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
        (phaseOKG_of_genOKC gO cd.rc.post hh.reqPost _ _ _ (bXO fuel' t snap (proj sR) ht_in hlt hI2 hR2) _ _
          (hh.dsPost fuel' t snap (proj sR) ht_in hlt hI2 hR2) (hh.fitsPost fuel' t snap (proj sR) ht_in hlt hI2 hR2))
        (implA Jc A) (answersIn_implA A))
    have hQBO := liftC_coinCls_zero_queryBound (I := coinOnlyBaseIfaceR ℓ Pt w hw)
      (fsTblCoin ℓ Pt P.C P.encT) hIU (reSampC f RS.handlePost) ρOS (hPost0 (fun _ => 1))
    obtain ⟨⟨ansO, sR'⟩, -, hSimPost, _, ⟨hDecEqO, hI2'⟩, hR2'⟩ := phase_step_coin_support (P := P) A Q hAnsChal
      RD_lift.handlePost ρOD RS.handlePost ρOS (fun q => (q.1, proj q.2)) (hPostEv sR (Cd.qenc t)) mO hCO
      (hQpost fuel' t (proj sR) ht_in hlt hR2) ![0] hQBO (fun j => by fin_cases j; simp) hp
    obtain ⟨hWF_post, hS2'⟩ := hSPost fuel' hlt t ht_dsl sR hS2 (ansO, sR') hSimPost
    rw [show g.decR t p.1.1 = Cd.rdec t ansO from hDecEqO]
    exact ⟨hWF_post, sR', hI2', hR2', hS2'⟩

/-! ## §2. Concrete 2-Stage Coin Dynamic FS Simulations (`#35–#36`) -/

section ConcreteDynFsCoin2

attribute [local irreducible] hybGsupp

private structure DynCoin2SimAndCongr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (w : ℕ) (hw0 : 0 < w)
    (n q qep : ℕ)
    (cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw0)
    (RD : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool)
    (RS : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  prgEq : ∀ X, (sessionClassesAbs Pt ℓ w n q).pub X →
    PrgEq
      (fun rc => runCoin2 P (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) ()
        w (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
        (cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw0) RD))
        (fun _ => X) ((idA, idB), rc))
      (fun rc => CryptoVerification.LibsignalSession.evalTwoStage1 RS (fsQ q) false (fun _ => X) rc)
  congrOK : RamCoin2CongrAt (In := BitVec 256 × BitVec 256)
    P (fsWF_pub Pt ℓ w q) (sessionClassesAbs Pt ℓ w n q).pub (gameOf (FsPubG Pt ℓ))
    w (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
    (PrependConstIds.prependConstIds2 w (BitCodec.encode (idA, idB))
      (cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw0) RD)))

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

private theorem coin2_phases_ok {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (m : ℕ) (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (pFin : Comp (HOps0 C ℓ encT (idsOf idA idB))
      (Iface.withSamp
        (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .bool, .unit] .bool)
    (hFinOK : ∀ s b y,
      hybCompOK (idsOf idA idB) (coinLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n)
        (prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) (pos_of_ramWordWindow hWin))
        (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) (pos_of_ramWordWindow hWin))
        (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [stTy, .bool, .unit]) =>
          ρ = .cons s (.cons b (.cons y .nil)))
        pFin (fun _ _ => True) (fsOtherXMax ℓ n q))
    (rInit : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) [.prod BV256 BV256] (.prod .unit (HybStT ℓ Pt)))
    (rPre : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (rCD : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) [HybStT ℓ Pt, .bool] .unit)
    (rRes : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (rPost : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (rFin : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) [HybStT ℓ Pt, .bool, .unit] .bool)
    (hr_eq :
      let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB))
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
      let R_src := compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
        (prgZeroMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)) { P0 with finish := pFin }
      rInit = R_src.init ∧ rPre = R_src.handlePre ∧ rCD = R_src.chDone ∧
      rRes = R_src.resume ∧ rPost = R_src.handlePost ∧ rFin = R_src.finish) :
    let hw0 := pos_of_ramWordWindow hWin
    let K := coinLiftKit ℓ Pt C encT w hw0 n
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
      fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) ⟨HybStT ℓ Pt, .unit, rInit, rPre, rCD, rRes, rPost, rFin⟩)
    (∀ rc : BitVec 256 × BitVec 256,
      K.ok (fun ρ => ρ = .cons rc .nil) RL.init
        (fun _ (y : Unit × (HybStT ℓ Pt).denote) => HybHsOK ℓ maxForwardJumps (fsQ q) 0 y.2.1 ∧ HybSlotOK y.2.2)
        (fsOtherXMax ℓ n q)) ∧
    (∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL.handlePre
        (fun _ y => HybPrePost maxForwardJumps (fsQ q) k t y)
        (fsQ q * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n + 5000 * ℓ + 2 ^ 47))) ∧
    (∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) RL.chDone (fun _ _ => True) (fsOtherXMax ℓ n q)) ∧
    (∀ t pv s y, PubQIn Pt ℓ w n t → HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s →
      K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) RL.resume
        (fun _ (v : (fsaeadRatchetCodec ℓ Pt).R.denote × (HybStT ℓ Pt).denote) =>
          RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1) (fsOtherXMax ℓ n q)) ∧
    (∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → HybReach2 ℓ w Pt (k + 1) s →
      K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL.handlePost
        (fun _ (v : (fsaeadRatchetCodec ℓ Pt).R.denote × (HybStT ℓ Pt).denote) => v.1 = .inl none)
        (fsOtherXMax ℓ n q)) ∧
    (∀ s b y, K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) RL.finish (fun _ _ => True) (fsOtherXMax ℓ n q)) ∧
    (∃ XP, CompXBSum K.A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) K.EC RL.handlePre XP ∧
      ∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
        XP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
    (∀ rc : BitVec 256 × BitVec 256, ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc →
      ReachOK2QYT RL K.A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
        (HybReach1 ℓ w maxForwardJumps (fsQ q) Pt) (HybReach2 ℓ w Pt)
        (HybReachP ℓ w maxForwardJumps (fsQ q) Pt) (fsQ q) (fsQ q) rc) := by
  intro hw0 K RL
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by have : maxForwardJumps = 25000 := rfl; omega
  let idOf := idsOf idA idB
  let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw0
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let I_prg := (Iface.withSamp (prgIface (HSig0 Pt ℓ))
      (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
    (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
  have ok_eq : ∀ {Γ t P Q B} {c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0) Γ t},
      c₁ = c₂ → K.ok P c₂ Q B → K.ok P c₁ Q B := fun hc h => hc ▸ h
  have sum_eq : ∀ {Γ t XP} {c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0) Γ t},
      c₁ = c₂ → CompXBSum K.A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) K.EC c₂ XP →
        CompXBSum K.A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) K.EC c₁ XP := fun hc h => hc ▸ h
  have hPh0 := coin2_lift_phases (w := w) (n := n) C encT idOf hw0 P0.init P0.handlePre P0.chDone P0.resume P0.handlePost pFin
  have hPh :
      RL.init = K.liftC (compilePureComp MB P0.init) ∧
      RL.handlePre = K.liftC (compilePureComp MB P0.handlePre) ∧
      RL.chDone = K.liftC (compilePureComp MB P0.chDone) ∧
      RL.resume = K.liftC (compilePureComp MB P0.resume) ∧
      RL.handlePost = K.liftC (compilePureComp MB P0.handlePost) ∧
      RL.finish = K.liftC (compilePureComp MB pFin) :=
    ⟨(congrArg K.liftC hr_eq.1).trans hPh0.1,
     (congrArg K.liftC hr_eq.2.1).trans hPh0.2.1,
     (congrArg K.liftC hr_eq.2.2.1).trans hPh0.2.2.1,
     (congrArg K.liftC hr_eq.2.2.2.1).trans hPh0.2.2.2.1,
     (congrArg K.liftC hr_eq.2.2.2.2.1).trans hPh0.2.2.2.2.1,
     (congrArg K.liftC hr_eq.2.2.2.2.2).trans hPh0.2.2.2.2.2⟩
  have hInitOK := fun rc => ok_eq hPh.1 (prgInit_ok (n := n) (q := q) idOf K sampL queryM hWin maxForwardJumps (fsQ q) m hm60 rc)
  have hPreOK := fun k t s ht hk (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) =>
    ok_eq hPh.2.1 (hybHandlePreC_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW maxForwardJumps (fsQ q)
      k (m / 2) 0 (isLookaheadHop m) le_rfl hk hqR32 hm60 (by decide)
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_prg) (.inl (.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
      none none (fun ia hno _ hia => coinSampleIdeal_ok idOf hw0 hWin hPtF hℓ hW ia hno hia)
      (fun _ h => by cases h) (fun _ h => by cases h) t ht s ⟨hs.2.1, hs.2.2⟩)
  have hCDOK := fun s b => ok_eq hPh.2.2.1 (hybChDoneC_ok (n := n) (q := q) idOf K sampL queryM s b)
  have hResOK := fun t pv s y (_ : PubQIn Pt ℓ w n t) (hp : HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s) =>
    ok_eq hPh.2.2.2.1 (hybResumeC_ok idOf K sampL queryM hWin hℓ hq32 hW (isLookaheadHop m) t pv y s hp)
  have hPostOK := fun (k : ℕ) t s (_ : PubQIn Pt ℓ w n t) (_ : k < fsQ q) (_ : HybReach2 ℓ w Pt (k + 1) s) =>
    ok_eq hPh.2.2.2.2.1 (hybHandlePostC_ok (n := n) (q := q) idOf K sampL queryM t s)
  have hFinOK' := fun s b y => ok_eq hPh.2.2.2.2.2 (hFinOK s b y)
  obtain ⟨XP, hSum, hLe⟩ := hybHandlePreC_compXBSum idOf K sampL queryM hWin hPtF hℓ hq32 hW
    (prgSampOps hw0) (prgQueryOps hw0) (m / 2) 0 (isLookaheadHop m) hm60 (by decide)
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_prg) (.inl (.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none none (fun ia hno P' hia => coinSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P' hia)
    (fun _ h => by cases h) (fun _ h => by cases h)
  exact ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK', ⟨XP, sum_eq hPh.2.1 hSum, hLe⟩,
    fun rc hrc_fit => hyb_reachOK2QYT K hWin hℓ hW hrc_fit RL.init RL.handlePre RL.chDone RL.resume RL.handlePost RL.finish
      _ (hInitOK rc) hPreOK hResOK hPostOK⟩

/-- Shared dynamic 2-stage `coin2` proof builder (`#35 prgRedZero` & `#36 prgRedAuth`). -/
private theorem dynCoin2_of_prog {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (m : ℕ) (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (R_guard_ext R_atom_ext : TwoStageCostedReduction (DynIdBase.dynExtOps (atomicFsOps ℓ Pt P.C P.encT))
      (coinOnlyBaseIface ℓ Pt) (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (R_inst : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (hGuardExt : R_guard_ext = R_atom_ext)
    (hσ : R_atom_ext.σ = HybStT ℓ Pt) (hπ : R_atom_ext.π = .unit)
    (hInstEq : R_inst = instDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) idA idB R_atom_ext)
    (hNoNice :
      noLIdsC R_atom_ext.init = true ∧ noLIdsC R_atom_ext.handlePre = true ∧ noLIdsC R_atom_ext.chDone = true ∧
      noLIdsC R_atom_ext.resume = true ∧ noLIdsC R_atom_ext.handlePost = true ∧ noLIdsC R_atom_ext.finish = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblCoin ℓ Pt P.C P.encT) R_atom_ext.init = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblCoin ℓ Pt P.C P.encT) R_atom_ext.handlePre = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblCoin ℓ Pt P.C P.encT) R_atom_ext.chDone = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblCoin ℓ Pt P.C P.encT) R_atom_ext.resume = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblCoin ℓ Pt P.C P.encT) R_atom_ext.handlePost = true ∧
      niceIterC (pureOpLiftFs ℓ Pt P.C P.encT) (fsTblCoin ℓ Pt P.C P.encT) R_atom_ext.finish = true)
    (pFin : ∀ iA iB, Comp (HOps0 P.C ℓ P.encT (idsOf iA iB))
      (Iface.withSamp
        (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal P.C clampedProtoSignalCodec ℓ P.encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .bool, .unit] .bool)
    (hFinOK : ∀ iA iB s b y,
      hybCompOK (idsOf iA iB) (coinLiftKit ℓ Pt P.C P.encT w (pos_of_ramWordWindow hWin) n)
        (prgSampL (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT) (n := n) (pos_of_ramWordWindow hWin))
        (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT) (n := n) (pos_of_ramWordWindow hWin))
        (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [stTy, .bool, .unit]) =>
          ρ = .cons s (.cons b (.cons y .nil)))
        (pFin iA iB) (fun _ _ => True) (fsOtherXMax ℓ n q))
    (hInstSrc : ∀ iA iB,
      let P0 := prgRedZeroProg (lAeadR P.C clampedProtoSignalCodec ℓ P.encT (idsOf iA iB))
        (lChainPRG P.C.F) 1 1 (lIdeal P.C clampedProtoSignalCodec ℓ P.encT) 1 (fsQ q) maxForwardJumps m
      instDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) iA iB R_atom_ext =
        compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          (prgZeroMacroBundle (Pt := Pt) P.C ℓ P.encT (idsOf iA iB)) { P0 with finish := pFin iA iB })
    (cd : FsCoin2CodeR ℓ Pt P.C P.encT w (pos_of_ramWordWindow hWin))
    (hcd :
      let hw0 := pos_of_ramWordWindow hWin
      let E := fsEMF ℓ Pt P.C P.encT w (atomicSignalMsgParseTbl ℓ Pt w)
      let EC := asmExtCodeC (fsCoinSampCode ℓ Pt P.C P.encT w hw0) (fsCoinQC ℓ Pt P.C P.encT w hw0 n) concreteCompMapCfmCode
      let RL_dyn := fsLiftCoin2R ℓ Pt P.C P.encT w hw0
        (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) R_guard_ext))
      cd = { B := 35, E := E, EC := EC, rc := (fsRatchet2StageRC (dynInTy (.prod BV256 BV256))
        ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ w hw0 n q E EC RL_dyn) })
    (hGen :
      let hw0 := pos_of_ramWordWindow hWin
      let _ := coinDomCodecR ℓ Pt P.C P.encT w hw0
      let _ := coinPairCodecR ℓ Pt P.C P.encT w hw0
      RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt P.C P.encT w hw0 n)
        (fsEMF ℓ Pt P.C P.encT w (atomicSignalMsgParseTbl ℓ Pt w))
        (asmExtCodeC (fsCoinSampCode ℓ Pt P.C P.encT w hw0) (fsCoinQC ℓ Pt P.C P.encT w hw0 n) concreteCompMapCfmCode)
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) R_guard_ext))))
    (hOps0 : ∀ iA iB, Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT))
      (fsLiftCoin2R ℓ Pt P.C P.encT w (pos_of_ramWordWindow hWin)
        (reSampR2 (fsSampFn ℓ Pt w (pos_of_ramWordWindow hWin))
          (instDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) iA iB R_atom_ext))))
    (hReq0 :
      let hw0 := pos_of_ramWordWindow hWin
      let RL0 := fsLiftCoin2R ℓ Pt P.C P.encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R_inst)
      let E := fsEMF ℓ Pt P.C P.encT w (atomicSignalMsgParseTbl ℓ Pt w)
      let EC := asmExtCodeC (fsCoinSampCode ℓ Pt P.C P.encT w hw0) (fsCoinQC ℓ Pt P.C P.encT w hw0 n) concreteCompMapCfmCode
      compReq E EC RL0.init ≤ 2 ^ 14 ∧ compReq E EC RL0.handlePre ≤ 2 ^ 14 ∧
      compReq E EC RL0.chDone ≤ 2 ^ 14 ∧ compReq E EC RL0.resume ≤ 2 ^ 14 ∧
      compReq E EC RL0.handlePost ≤ 2 ^ 14 ∧ compReq E EC RL0.finish ≤ 2 ^ 14)
    (hCost0 :
      let hw0 := pos_of_ramWordWindow hWin
      let RL0 := fsLiftCoin2R ℓ Pt P.C P.encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R_inst)
      RL0.init.cost ≤ 5 * (500 + fsQ q) ∧ RL0.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
      RL0.chDone.cost ≤ 50 ∧ RL0.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
      RL0.handlePost.cost ≤ 100 ∧ RL0.finish.cost ≤ 500)
    (hStepWF : ∀ rc, Dsl2CoinStepWF (fsWF_pub Pt ℓ w q) (fun _ => True) (fsQ q) rc R_inst)
    (hChDone0 : ∀ wt',
      (liftC (coinOnlyBaseIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
        (reSampC (fsSampFn ℓ Pt w (pos_of_ramWordWindow hWin)) R_inst.chDone)).queries wt' (fun _ => 0) = 0)
    (hPost0 : ∀ wt',
      (liftC (coinOnlyBaseIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
        (reSampC (fsSampFn ℓ Pt w (pos_of_ramWordWindow hWin)) R_inst.handlePost)).queries wt' (fun _ => 0) = 0)
    (hTotalCost : R_inst.totalCost (fsQ q) ≤ fsRatchetCostBudgetN (fsQ q) (qep + 1)) :
    DynCoin2SimAndCongr P idA idB w (pos_of_ramWordWindow hWin) n q qep cd
      (elimDynRed2 (pureOpLiftFs ℓ Pt P.C P.encT) R_guard_ext) R_inst := by
  subst R_guard_ext; subst R_inst; subst cd
  rcases R_atom_ext with ⟨σ', π', rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  dsimp only at hσ hπ; subst hσ; subst hπ
  let C := P.C; let encT := P.encT; let hw0 := pos_of_ramWordWindow hWin
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hB : 28 ≤ 35 := by decide
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  let Jc := fsCoinPadIfaceR ℓ Pt C encT w hw0
  let _ := coinDomCodecR ℓ Pt C encT w hw0
  let _ := coinPairCodecR ℓ Pt C encT w hw0
  let A := fsCoinPadA ℓ Pt C encT w hw0 n
  let Q : ∀ g' : Jc.Tag, (Jc.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let emb := pureOpEmbFs ℓ Pt C encT; let I_src := coinOnlyBaseIface ℓ Pt
  let Emb := coinEmb (sessPrimSpec ℓ Pt); let tbl := fsTblCoin ℓ Pt C encT; let Rt := padRestC ℓ Pt fsCov
  let R_ext : TwoStageCostedReduction (DynIdBase.dynExtOps (atomicFsOps ℓ Pt C encT))
      I_src (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
    ⟨HybStT ℓ Pt, .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  let RD := elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext
  let RS := instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext
  let RL_dyn := fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) RD)
  let RL0 := fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) RS)
  have hPhAll := fun iA iB => coin2_phases_ok (qep := qep) hWin hPtF C iA iB encT hℓ hq32 hW m hm
    (pFin iA iB) (hFinOK iA iB)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rInit_ext)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rPre_ext)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rCD_ext)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rRes_ext)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rPost_ext)
    (instDynComp (pureOpLiftFs ℓ Pt C encT) iA iB rFin_ext)
    (twoStage_phases_eq_of_eq (hInstSrc iA iB))
  have hSimRC : ∀ rc : BitVec 256 × BitVec 256,
      ∃ Inv1 Inv2 InvP Reach1D Reach2D ReachPD,
        @RedHoles2NYBT _ _ _ _ Jc _ (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
          (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool
          (coinDomCodecR ℓ Pt C encT w hw0) (coinPairCodecR ℓ Pt C encT w hw0)
          35 w RAMMacros.none (aEnc ℓ Pt) A (PubQIn Pt ℓ w n) (fun _ => True)
          (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
          (asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw0) (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode)
          RL_dyn (fsRatchet2StageRC (dynInTy (.prod BV256 BV256)) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ w hw0 n q _ _ RL_dyn)
          ((coinWire2 ℓ Pt (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) ()).withBridges
            (wireBridgeT Jc) (wireBridgeT Jc))
          Inv1 Inv2 InvP Reach1D Reach2D ReachPD (fsQ q) (fsQ q) ((idA, idB), rc) := fun rc => by
    obtain ⟨hInitOKAll, hPreOK, hCDOK, hResOK, hPostOK, hFinOK', _, hReach0All⟩ := hPhAll idA idB
    have hrc_fit : ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc := ⟨valFitsW_bv256 hWin rc.1, valFitsW_bv256 hWin rc.2⟩
    let _ : DecidableEq Pt := fun a b => Classical.propDecidable (a = b)
    let _ : BitCodec (Σ g : (Iface.addRest (withOpQ (reSampI I_src (fsSampFn ℓ Pt w hw0)) Emb tbl
        (noStbl (reSampI I_src (fsSampFn ℓ Pt w hw0)))) Rt).Tag,
        ((Iface.addRest (withOpQ (reSampI I_src (fsSampFn ℓ Pt w hw0)) Emb tbl
          (noStbl (reSampI I_src (fsSampFn ℓ Pt w hw0)))) Rt).dom g).denote) := coinDomCodecR ℓ Pt C encT w hw0
    let _ : BitCodec (Σ qy : (Σ g : (Iface.addRest (withOpQ (reSampI I_src (fsSampFn ℓ Pt w hw0)) Emb tbl
        (noStbl (reSampI I_src (fsSampFn ℓ Pt w hw0)))) Rt).Tag,
        ((Iface.addRest (withOpQ (reSampI I_src (fsSampFn ℓ Pt w hw0)) Emb tbl
          (noStbl (reSampI I_src (fsSampFn ℓ Pt w hw0)))) Rt).dom g).denote),
        (wireSpec (Iface.addRest (withOpQ (reSampI I_src (fsSampFn ℓ Pt w hw0)) Emb tbl
          (noStbl (reSampI I_src (fsSampFn ℓ Pt w hw0)))) Rt)).Range qy) := coinPairCodecR ℓ Pt C encT w hw0
    exact dynFs2_simRC_gen hWin hPtF C encT idA idB qep q hℓ hW I_src (fsSampFn ℓ Pt w hw0) Emb tbl
      fsTblCoin_pure_false Rt (fsCoinSampCode ℓ Pt C encT w hw0) (fsCoinQC ℓ Pt C encT w hw0 n)
      A (coinLiftKit ℓ Pt C encT w hw0 n).hfin (.prod BV256 BV256) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      rfl rfl (by dsimp only [flatDesConst, dynInTy, BV256, B]; omega) rc hrc_fit
      (by rw [encode_prod_len, encode_idKeyPair_length, encode_prod_len, encode_bitVec_length, encode_bitVec_length]; decide)
      ((sLayPt_layEnc (dynInTy (.prod BV256 BV256)) (adm_noTbl _ rfl) ((idA, idB), rc)).symm)
      (HybStT ℓ Pt) (tyDflt encT (HybStT ℓ Pt) rfl) R_ext rfl rfl hNoNice
      ((coinWire2 ℓ Pt (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) ()).withBridges
        (wireBridgeT Jc) (wireBridgeT Jc))
      rfl (fun _ _ => rfl) (fun b => by cases b <;> rfl) (fun _ _ => rfl)
      (fun _ => rfl) (fun b => by cases b <;> rfl) (fun _ => rfl) (fun _ _ => rfl)
      (HybReach1 ℓ w maxForwardJumps (fsQ q) Pt) (HybReach2 ℓ w Pt) (HybReachP ℓ w maxForwardJumps (fsQ q) Pt)
      (fun _ _ h => h.1) (fun _ _ h => h) (fun _ _ _ h => h.2.1) hGen hOps0 hReq0 hCost0
      ⟨hInitOKAll rc, hPreOK, hCDOK, hResOK, hPostOK, hFinOK'⟩ (fun _ _ _ _ _ h => h.1)
      (fun iA iB => let h := (hPhAll iA iB).2.2.2.2.2.2.1; ⟨h.choose, h.choose_spec.1, fun h1 h2 => by subst h1; subst h2; exact h.choose_spec.2⟩)
      (hReach0All rc hrc_fit)
  have hInitEv := fun rc => liftPadC_elimDynInit_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl fsTblCoin_pure_false Rt idA idB rInit_ext rc
  have hPreEv0 := fun s qv => liftPadC_elimDynHandlePre_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl fsTblCoin_pure_false Rt idA idB rPre_ext s qv
  have hCDEv := fun s b => liftPadC_elimDynFinish1_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl fsTblCoin_pure_false Rt idA idB rCD_ext s b
  have hResEv := fun s (pv : Unit) (y : Unit) => liftPadC_elimDynResume_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl fsTblCoin_pure_false Rt idA idB rRes_ext s pv y
  have hPostEv := fun s qv => liftPadC_elimDynHandle_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl fsTblCoin_pure_false Rt idA idB rPost_ext s qv
  have hFinEv := fun s b y => liftPadC_elimDynFinish2_eval emb I_src (fsSampFn ℓ Pt w hw0) Emb tbl fsTblCoin_pure_false Rt idA idB rFin_ext s b y
  have hRunEq : ∀ Adv rc,
      (RL_dyn.eval1 Adv ((idA, idB), rc) (fsQ q) false >>= fun o => RL_dyn.eval2 o.2 () (fsQ q) false) =
      (RL0.eval1 Adv rc (fsQ q) false >>= fun o => RL0.eval2 o.2 () (fsQ q) false) := fun Adv rc =>
    twoStageRed_run_of_phase_map RL_dyn RL0 rfl (fun s => (s, (idA, idB))) ((idA, idB), rc) rc
      (hInitEv rc)
      (fun s qv => (hPreEv0 s qv).trans (congrArg (fun fn => fn <$> _) (by funext o; rcases o with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl)))
      hCDEv hResEv hPostEv hFinEv Adv () (fsQ q) (fsQ q) false
  let E0 := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let EC0 := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0) (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
  let cd0 : FsCoin2CodeR ℓ Pt P.C P.encT w hw0 :=
    { B := 35
      E := E0
      EC := EC0
      rc := fsRatchet2StageRC (dynInTy (.prod BV256 BV256)) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ w hw0 n q E0 EC0 RL_dyn }
  refine
    { prgEq := fun X hX => dynFsCoin2_prgEq (P := P) (g := gameOf (FsPubG Pt ℓ))
        (idA := idA) (idB := idB) (qF := fsQ q) (cc := fsRatchetCostBudgetN (fsQ q) (qep + 1))
        (RD := RD) (RS := RS) hB hwB hRunEq (allGameQueries_pubQIn hX) fun rc => by
          obtain ⟨Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh⟩ := hSimRC rc
          exact ⟨aEnc ℓ Pt, A, fun i => ∀ g' x', Jc.enc g' x' = i → Q g' x',
            Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh,
            fun g' x' hq => fsCoinPadA_coinDflt C encT hw0 g' x' (hq g' x' rfl),
            fun g' x' hq u hu => fsCoinPadA_simCoin P hw0 g' x' (hq g' x' rfl) u hu,
            allTargetQueries_fsLiftCoin2R_isLeft _ rc X (fsQ q),
            liftRed2_coinCls_queryBound (I := coinOnlyBaseIfaceR ℓ Pt w hw0) Empty.elim _
              (fsTblCoin_one_le_cost C encT) (coinOnlyBaseIface_fwdU ℓ Pt)
              (reSampR2 (fsSampFn ℓ Pt w hw0) RS) hChDone0 hPost0
              (reSampR2_totalCost_le (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0) RS hTotalCost)
              (fun _ => X) rc⟩
      congrOK := by
        obtain ⟨Q_ram, hQRam, hDynOK⟩ := dynRamCoin2CongrOK_of_phaseHoles
          (P := P) (WF_in := fsWF_pub Pt ℓ w q) (Q_in := PubQIn Pt ℓ w n) (Q_dsl := fun _ => True)
          (g := gameOf (FsPubG Pt ℓ)) (K_in := (sessionClassesAbs Pt ℓ w n q).pub)
          (idA := idA) (idB := idB) (w := w) (hw := hw0) (qF := fsQ q)
          (cc := fsRatchetCostBudgetN (fsQ q) (qep + 1)) (cd := cd0)
          (RD := RD) (RS := RS) rfl (fun s => (s, (idA, idB))) hInitEv
          (fun s qv => (hPreEv0 s qv).trans (congrArg (fun fn => fn <$> _) (by funext o; rcases o with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl)))
          hResEv hPostEv hB hwB
          (fun rc => by
            obtain ⟨Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh⟩ := hSimRC rc
            exact ⟨aEnc ℓ Pt, A, Q, Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh,
              compQFit_inlR_isLeft _ A _ _, fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _,
              fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _, fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _,
              fun g' x' hq => fsCoinPadA_coinDflt C encT hw0 g' x' hq,
              fun g' x' hq u hu => fsCoinPadA_simCoin P hw0 g' x' hq u hu⟩)
          (fun _ hX => allGameQueries_pubQIn hX) (fun X _ => allGameQueries_true X) hStepWF hPost0 hTotalCost
        exact ⟨Q_ram, hQRam, fun rc => ramCoin2CongrOK_of_dyn hw64 (by change 6 ≤ numRegs; decide) (hDynOK rc)⟩ }

private theorem niceIter_prgZeroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) {Γ t} (c : Comp _ _ Γ t) (hc : srcNiceIterC c = true) :
    niceIterC (pureOpLiftFs ℓ Pt C encT) (fsTblCoin ℓ Pt C encT)
      (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true := by
  obtain ⟨hS, hQ, _, _⟩ := hybMacroBundlesExt_niceIter (Pt := Pt) (ℓ := ℓ) C encT
  exact niceIterC_compilePureComp_of_srcNiceIter (pureOpLiftFs ℓ Pt C encT)
    (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) (fsTblCoin ℓ Pt C encT) (fun p => by cases p <;> rfl) hS hQ c hc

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

/-- `#35`: Dynamic 2-stage simulation + congruence for `dynFsPrgRedZero`. -/
private theorem dynPrgRedZero_simAndCongr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (j : ℕ) (hj : j < fsSlotCount (fsQ q)) :
    let hw0 := pos_of_ramWordWindow hWin
    let m := slotToHybridHopIndex (fsQ q) j
    let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynCoin2SimAndCongr P idA idB w hw0 n q qep (cd.prgRedZero m)
      (dynFsPrgRedZero (Pt := Pt) ℓ P.C P.encT (fsQ q) m) (R0.prgRedZero m) := by
  intro hw0 m cd R0
  let C := P.C; let encT := P.encT
  have hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1) := slotToHybridHopIndex_le (fsQ q) j hj
  let R_atom := fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m
  have hGuard : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m = R_atom := guardTwoStageRed_pos ⟨hℓ, hm⟩ _ _ _ _ _
  have hR0_all : ∀ iA iB, (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf iA iB) (fsQ q)).prgRedZero m =
      fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) m := fun _ _ => guardTwoStageRed_pos ⟨hℓ, hm⟩ _ _ _ _ _
  have hInstAtom : ∀ iA iB, instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB R_atom =
      fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) m := fun iA iB =>
    (congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB) hGuard.symm).trans
      ((dynFsPrgRedZeroExt_inst_fs ℓ C encT iA iB (fsQ q) m).trans (hR0_all iA iB))
  have hNoS : ∀ {Γ t} {c : Comp _ _ Γ t}, srcNiceIterC c = true →
      noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    fun _ => (noLIdsC_hybBundleExt (Pt := Pt) (ℓ := ℓ) C encT).1 _
  have hSrc := (srcNiceIterC_hybProgs (Pt := Pt) (ℓ := ℓ) C encT (fsQ q) m false).1
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) (qep + 1)).2.1 j hj
  exact dynCoin2_of_prog hWin hPtF P idA idB qep q hℓ hq32 hW m hm
    (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) R_atom (R0.prgRedZero m)
    hGuard rfl rfl ((hR0_all idA idB).trans (hInstAtom idA idB).symm)
    ⟨hNoS hSrc.1, hNoS hSrc.2.1, hNoS hSrc.2.2.1, hNoS hSrc.2.2.2.1, hNoS hSrc.2.2.2.2.1, hNoS hSrc.2.2.2.2.2,
     niceIter_prgZeroExt C encT _ hSrc.1, niceIter_prgZeroExt C encT _ hSrc.2.1,
     niceIter_prgZeroExt C encT _ hSrc.2.2.1, niceIter_prgZeroExt C encT _ hSrc.2.2.2.1,
     niceIter_prgZeroExt C encT _ hSrc.2.2.2.2.1, niceIter_prgZeroExt C encT _ hSrc.2.2.2.2.2⟩
    (fun iA iB => (prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf iA iB))
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m).finish)
    (fun iA iB s b y => hybFinishC_ok (idsOf iA iB) _ _ _ (isLookaheadHop m) s b y)
    hInstAtom (cd.prgRedZero m) rfl
    (dynPrgRedZero_gen_sum (qep := qep) hWin hPtL hPtF C encT hℓ hW m)
    (fun iA iB => red2Ops_of_eq (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (fun R => fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      ((hInstAtom iA iB).trans (hR0_all iA iB).symm) (prgRedZeroR_ops (ℓ := ℓ) (Pt := Pt) C encT (idsOf iA iB) hw0 (fsQ q) m))
    (twoStage_compReq_of_eq (fun R => fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      (hR0_all idA idB) _ _ (prgRedZero_phase_req C encT (idsOf idA idB) hw0 hWin.1))
    (twoStage_cost_of_eq (fun R => fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      (hR0_all idA idB) (prgRedZero_phase_costs C encT (idsOf idA idB) hw0 hℓ hm))
    (fun rc => prgRedZero_dsl2CoinStepWF hWin.1 hℓ hq32 C idA idB encT m rc)
    (prgRedZeroR_chDone_zero (P := P) (idOf := idsOf idA idB) (fsQ q) m)
    (prgRedZeroR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) m) hb.1

/-- `#36`: Dynamic 2-stage simulation + congruence for `dynFsPrgRedAuth`. -/
private theorem dynPrgRedAuth_simAndCongr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (j : ℕ) (hj : j < fsSlotCount (fsQ q)) :
    let hw0 := pos_of_ramWordWindow hWin
    let m := slotToHybridHopIndex (fsQ q) j
    let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynCoin2SimAndCongr P idA idB w hw0 n q qep (cd.prgRedAuth m)
      (dynFsPrgRedAuth (Pt := Pt) ℓ P.C P.encT (fsQ q) m) (R0.prgRedAuth m) := by
  intro hw0 m cd R0
  let C := P.C; let encT := P.encT
  have hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1) := slotToHybridHopIndex_le (fsQ q) j hj
  let R_atom := fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m
  have hGuard : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m = R_atom := guardTwoStageRed_pos ⟨hℓ, hm⟩ _ _ _ _ _
  have hR0_all : ∀ iA iB, (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf iA iB) (fsQ q)).prgRedAuth m =
      fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) m := fun _ _ => guardTwoStageRed_pos ⟨hℓ, hm⟩ _ _ _ _ _
  have hInstAtom : ∀ iA iB, instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB R_atom =
      fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) m := fun iA iB =>
    (congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB) hGuard.symm).trans
      ((dynFsPrgRedAuthExt_inst_fs ℓ C encT iA iB (fsQ q) m).trans (hR0_all iA iB))
  have hNoS : ∀ {Γ t} {c : Comp _ _ Γ t}, srcNiceIterC c = true →
      noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    fun _ => (noLIdsC_hybBundleExt (Pt := Pt) (ℓ := ℓ) C encT).1 _
  have hSrc := (srcNiceIterC_hybProgs (Pt := Pt) (ℓ := ℓ) C encT (fsQ q) m false).2.1
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) (qep + 1)).2.2.2.2.2.2.2.1 j hj
  exact dynCoin2_of_prog hWin hPtF P idA idB qep q hℓ hq32 hW m hm
    (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m) R_atom (R0.prgRedAuth m)
    hGuard rfl rfl ((hR0_all idA idB).trans (hInstAtom idA idB).symm)
    ⟨hNoS hSrc.1, hNoS hSrc.2.1, hNoS hSrc.2.2.1, hNoS hSrc.2.2.2.1, hNoS hSrc.2.2.2.2.1, hNoS hSrc.2.2.2.2.2,
     niceIter_prgZeroExt C encT _ hSrc.1, niceIter_prgZeroExt C encT _ hSrc.2.1,
     niceIter_prgZeroExt C encT _ hSrc.2.2.1, niceIter_prgZeroExt C encT _ hSrc.2.2.2.1,
     niceIter_prgZeroExt C encT _ hSrc.2.2.2.2.1, niceIter_prgZeroExt C encT _ hSrc.2.2.2.2.2⟩
    (fun iA iB => (prgRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf iA iB))
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m).finish)
    (fun iA iB s b y => hybFinishAuthC_ok (idsOf iA iB) _ _ _ s b y)
    hInstAtom (cd.prgRedAuth m) rfl
    (dynPrgRedAuth_gen_sum (qep := qep) hWin hPtL hPtF C encT hℓ hW m)
    (fun iA iB => red2Ops_of_eq (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (fun R => fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      ((hInstAtom iA iB).trans (hR0_all iA iB).symm) (prgRedAuthR_ops (ℓ := ℓ) (Pt := Pt) C encT (idsOf iA iB) hw0 (fsQ q) m))
    (twoStage_compReq_of_eq (fun R => fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      (hR0_all idA idB) _ _ (prgRedAuth_phase_req C encT (idsOf idA idB) hw0 hWin.1))
    (twoStage_cost_of_eq (fun R => fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R))
      (hR0_all idA idB) (prgRedAuth_phase_costs C encT (idsOf idA idB) hw0 hℓ hm))
    (fun rc => prgRedAuth_dsl2CoinStepWF hWin.1 hℓ hq32 C idA idB encT m rc)
    (prgRedAuthR_chDone_zero (P := P) (idOf := idsOf idA idB) (fsQ q) m)
    (prgRedAuthR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) m) hb.1

/-- **Dynamic 2-stage coin FS congruence & agreement (`#35–#36`: `prgRedZero`, `prgRedAuth`)** on
`(wrapFsRAMReds … (dynFsCompiledReds …)).toMaps` (`0` residual). -/
theorem wrapDynFs_coin2_congr_and_agree {Pt : Type} [BitCodec Pt] [Inhabited Pt]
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
    let wf_pub := fsWF_pub Pt ℓ w q
    let M_fs := (wrapFsRAMReds w idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)).toMaps
      P w (fsQ q) (qep + 1)
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)
    (∀ j < fsSlotCount qR, ∀ {X X'}, Kc.pub X' → AdvEqW wf_pub X X' →
      PrgEq (M_fs.prgRedZero (slotToHybridHopIndex qR j) X)
        (M_fs.prgRedZero (slotToHybridHopIndex qR j) X')) ∧
    (∀ j < fsSlotCount qR, ∀ {X X'}, Kc.pub X' → AdvEqW wf_pub X X' →
      PrgEq (M_fs.prgRedAuth (slotToHybridHopIndex qR j) X)
        (M_fs.prgRedAuth (slotToHybridHopIndex qR j) X')) ∧
    (∀ j < fsSlotCount qR, ∀ X, Kc.pub X →
      PrgEq (M_fs.prgRedZero (slotToHybridHopIndex qR j) X)
        (M_cl.fs.prgRedZero (slotToHybridHopIndex qR j) X)) ∧
    (∀ j < fsSlotCount qR, ∀ X, Kc.pub X →
      PrgEq (M_fs.prgRedAuth (slotToHybridHopIndex qR j) X)
        (M_cl.fs.prgRedAuth (slotToHybridHopIndex qR j) X)) := by
  intro hw0 P Kc qR wf_pub M_fs M_cl
  let R0 := fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)
  have hMcl_eq : M_cl.fs = fsDslMaps qR R0 := by
    change fsDslMaps qR (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fs = _
    rw [v1SessionRedsHaltedClamped_fs]; rfl
  have hToMaps := wrap_dynFsCompiledReds_toMaps_eq (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hWin.1 n q (fsQ q) (qep + 1) idA idB
  have hPZ := fun j hj => dynPrgRedZero_simAndCongr hWin hPtL hPtF P idA idB qep q hℓ hq32 hW j hj
  have hPA := fun j hj => dynPrgRedAuth_simAndCongr hWin hPtL hPtF P idA idB qep q hℓ hq32 hW j hj
  refine ⟨fun j hj {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := (hPZ j hj).congrOK; ramCoin2CongrOK_prgEq hOK (fsWF_pub_default ℓ w q) (hQ _ hX') hXX',
    fun j hj {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := (hPA j hj).congrOK; ramCoin2CongrOK_prgEq hOK (fsWF_pub_default ℓ w q) (hQ _ hX') hXX',
    fun j hj X hX rc => by rw [hMcl_eq, hToMaps.2.1 _ X rc]; exact (hPZ j hj).prgEq X hX rc,
    fun j hj X hX rc => by rw [hMcl_eq, hToMaps.2.2.2.2.2.2.2.1 _ X rc]; exact (hPA j hj).prgEq X hX rc⟩

end ConcreteDynFsCoin2

end Computational.Proofs.WordRAM.Session.DynFsCongrCoin2
