/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic  -- proof-setup: allow-public-import SessStaticOK and SessStaticOK2 appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem types
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem types
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsSaltWire
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SimDynCodeSums

/-!
# Static code-size caps for `dynFsCompiledReds` (#22, `fs` 9 / 9 fields)

**Not trusted.** Proves `SessStaticOK` / `SessStaticOK2` across all 9 fields of
`DynIdsTransducers.dynFsCompiledReds` under `RAMWordWindow w`, `ℓ < 10 ^ 6`,
`RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, and `ptBitsOf Pt ≤ 512`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (idsOf ratchetCostBudgetN toU8 vecU8)
open CryptoVerification.E2E.RAM (FsPubG SaltPrfG SlotG WireG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (fsRatchetCostBudget ratchetCostBudget ratchetFsAdapterBudget)
open MainSecurity (BitCodec RAMCond RAMInstr RAMWidthOK RAMWordWindow natToBits ramProgramBits ramTime ramTimeK)
open ReductionDsl (AtomicBaseUnif AtomicPureOp B BV256 Comp CostedReduction Expr GameCodec IdKey Iface OTCCATag Ops PlainT PtT Sig TwoStageCostedReduction Ty U32 U64 atomicFsOps atomicPureOps atomicSig bits coinOnlyBaseIface derivedMsgKeysT fig8HdrT fig8PubAdT fsRecvStT fsRrT fsSendStT fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec lctT lpubT reductionSizeBudget saltPrfTargetIface slotAdT slotOtccaCodec slotOtccaTargetIface wireOtccaTargetIface wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)

namespace Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic

open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsLSaltRedAtomic_bounds fsLWireRedAtomic_bounds fsMultiRedAtomic_bounds fsMultiRedAuthAtomic_bounds fsPrgRedAuthAtomic_bounds fsPrgRedZeroAtomic_bounds fsPubRedAtomic_bounds fsSlotSaltRedAtomic_bounds fsSlotWireRedAtomic_bounds)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsCostedRedsInst fsPubRedAtomic hybOpMacro multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr aeadREncExpr chainGenExpr eqFig8PubAdExpr eqLpubExpr eqWireSaltCtExpr eqWireSignalHdrExpr idKeyLitExpr lHeaderExpr optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ TEmbed guardQ inlRed inlRed2 liftC liftE liftRed liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC padRestL primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl ptEncTbl symTbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes fmax wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL SmallF SmallP smallP_append wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW compileComp_genW_op exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_finLoad sp_pairLoad sp_serPre sp_stStore)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC bits_le_of_lt_two_pow compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFOpB compMFTbl_bnd_K compSz loopBase_extR')
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdLoadCode finGlue preLoadCode resGlue splitCode store3Code)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase compilePhase_length phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW SampCode SampL SampR SampW asmExtCodeC asmExtLC asmExtRC asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_R concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extR)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_inlR compOps_liftC exprOps_renameM queriesIn_inlR queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navStep navSteps rC rI rN rSB rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (finLoadCode pairLoadCode regC regSt regT regX serPreCode stStoreCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSamplersR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Native.Code (blobLen loopC putBit rdBit wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode nwSerCode_length nwSerPost nwSerPre wrConstSeq wrConstSeq_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fsaeadChalPrefix fsaeadPubChalSer otccaChalPrefix regQ_ge13 saltPrfChalSer sessDomSer sessOpTagBits sessOpTagBits_eq slotOtccaChalSer tyFlat)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (ratchetCostBudgetN_mono)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (dynFsLSaltRed_fsPreSmall dynFsLWireRed_fsPreSmall dynFsPubRed_fsPreSmall dynFsSlotSaltRed_fsPreSmall dynFsSlotWireRed_fsPreSmall fsEMF0_extL fsEMF0_extR7 fsEMF0_extWOp_K fsEMF_extL fsEMF_extWOp_K fsLiftRest1_reSampR_small_and_ops fsOpW_K fsPadSmallTag fsPreSmall)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed elimDynRed2 instDynComp instDynExpr instDynRed instDynRed2 prependIdsRed pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedExt dynFsLSaltRedExt_inst_fs dynFsLWireRed dynFsLWireRedExt dynFsLWireRedExt_inst_fs dynFsMultiRed dynFsMultiRedAuth dynFsMultiRedAuthExt dynFsMultiRedAuthExt_inst_fs dynFsMultiRedExt dynFsMultiRedExt_inst_fs dynFsPrgRedAuth dynFsPrgRedAuthExt dynFsPrgRedAuthExt_inst_fs dynFsPrgRedZero dynFsPrgRedZeroExt dynFsPrgRedZeroExt_inst_fs dynFsSlotSaltRed dynFsSlotSaltRedExt dynFsSlotSaltRedExt_inst_fs dynFsSlotWireRed dynFsSlotWireRedExt dynFsSlotWireRedExt_inst_fs red2Ops_elimDynRed2_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds dynFsPubCC dynFsSlotCC dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic (SessStaticOK SessStaticOK2)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compNodes_inlR compNodes_renameM)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (exprNodes_elimDynExpr_le pureOpEmbFs)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (sLayPtDesCodeCap_length)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen flatSer_len_eq handlePCN_caps initPCN_caps nativeRC_pcCaps navCode_length navLen navStepsLen prefixedFlatSer_len_eq primW_codeQueryN sLayPtCapLen sLayPtDesLenCap_eq sLayPtDesLen_eq sLayPtPlainLen sp_flatSer sp_phaseDesCode sp_prefixedFlatSer sp_sLayPtDesCode sp_sLayPtDesCodeCap)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code fsLiftRest1 fsLiftRest2 fsPadIface fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN copyBitsFromBlob copyBitsFromBlob_length fin2PCN fsCoinQC fsCovPrimCode fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubXMax fsRatchet2StageRC fsRatchetPreBitTSer fsSlotAnsCap fsWireAnsCap fsaeadPubQC nativeRC2 prePCN resPCN saltPrfQC slotOtccaQC wireByte66Step wireByte66Step_length wireBytesVec66SerCode wireOtccaChalSerCode wireOtccaChalSerCode_length wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_L fsAdvSampCode_R fsAdvSampCode_W fsCoinSampCode fsCoinSampCode_L fsCoinSampCode_R fsCoinSampCode_W fsEMF fsEMF0 red2Ops_compilePureTwoStageRed sumInl_extR)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI assoc6Code assocSumCode assocSumInlArm assocSumInlInrArm assocSumInrArm flatNSer fsCrOptTSer fsPubRTSer fsRatchetQL_adm fsRatchetRTSer fsRecvStTSer noWriteReg nwTSerCode nwTSerCode_length ofNSerI phaseDesAssoc6Code phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode phaseDesCode_length phaseDesLen singlePhaseCodecCode slotRTSer sumL6 tserList tserListPre tserListStep tserOpt tserPrefixed tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR fsCoinPadIfaceR fsLiftCoin2R fsSampFn fsaeadPubTargetIfaceR saltPrfTargetIfaceR slotOtccaTargetIfaceR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps (fsCodeCapOpB pureCodeCapB)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_le_four_size compLitW_liftC_le compLitW_reSampC compLitW_renameM opQTbl_sum_post_litW_zero)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.SimDynCodeSums (compNodes_guardQ_le_local compNodes_liftC_renameM compNodes_liftE_op_le opQTbl_sum_post_nodes_le4)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size compNodes_liftC_le)

/-! ## §1. `ExtR`, `SmallP N` helpers, & clamped FS `QueryCode` caps -/

private theorem fsEMF_sigParse_extR {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) :
    ExtR 7 (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) :=
  sumInl_extR (withInlineE_extR _ _ (loopBase_extR' ℓ Pt)
    (TblBnd.orElse
      ((compMFTbl_bnd_K ℓ Pt w hw64 (N := w) (by omega) le_rfl).mono (fun _ _ => le_rfl) le_rfl (by decide : 4221 ≤ 4225) (fun _ => le_rfl))
      ((atomicSignalMsgParseTbl_bnd ℓ Pt w hw64 le_rfl (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl)).mono
        (fun _ _ => le_rfl) le_rfl (by decide : 922 ≤ 4225) (fun _ => Nat.zero_le _))) le_rfl)

private theorem sp_iteC {N o lE lT : Nat} {cnd : RAMCond numRegs} {E T : Nat → List (RAMInstr numRegs)}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT)
    (ho : o + (lE + 2 + lT) ≤ N) (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) :
    SmallP N (iteC cnd o E T) := by
  change SmallP N (.branch cnd (o + (E (o + 1)).length + 2) :: (E (o + 1) ++
    .jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length)) :: T (o + (E (o + 1)).length + 2)))
  rw [hEl, hTl]; exact ⟨by simp [SmallF]; omega, smallP_append.mpr ⟨hE, by simp [SmallF]; omega, hT⟩⟩

private theorem sp_loopC {N o lB : Nat} {cnd : RAMCond numRegs} {B : Nat → List (RAMInstr numRegs)}
    (hBl : (B (o + 1)).length = lB) (ho : o + (lB + 2) ≤ N) (hB : SmallP N (B (o + 1))) : SmallP N (loopC cnd o B) := by
  unfold loopC; rw [hBl]; simp only [SmallP, SmallF, smallP_append, and_true]; exact ⟨by omega, hB, by omega⟩

private theorem sp_navSteps (N : Nat) : ∀ π : List Bool, SmallP N (navSteps π)
  | [] => trivial
  | b :: π => smallP_append.mpr ⟨by cases b <;> simp [navStep, SmallP, SmallF], sp_navSteps N π⟩

private theorem sp_putBit {N o : Nat} (rb rk : Fin numRegs) (e : Bool)
    (ho : o + ((if e then 1 else 0) + 11) ≤ N) : SmallP N (putBit rb rk e o) := by
  cases e <;> (simp [putBit, iteC, SmallP, SmallF] at ho ⊢; omega)

private theorem sp_wrConst {N o : Nat} (lenR : Fin numRegs) (b : Bool) (ho : o + 12 ≤ N) :
    SmallP N (wrConst lenR b o) := ⟨trivial, sp_putBit rC lenR false (by simpa using ho)⟩

private theorem sp_wrConstSeq {N : Nat} (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), o + 12 * bs.length ≤ N → SmallP N (wrConstSeq lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [List.length_cons] at ho; simp only [wrConstSeq, smallP_append]
      exact ⟨sp_wrConst lenR b (by omega), sp_wrConstSeq lenR bs (o + 12) (by omega)⟩

private theorem sp_nwPre {w N : Nat} (src lenR : Fin numRegs) (h1 : 1 ≤ N) (hw : w ≤ N) :
    SmallP N (nwSerPre w src lenR) := by simp only [nwSerPre, SmallP, SmallF, true_and, and_true]; omega

private theorem sp_nwSerCode {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) (h1 : 1 ≤ N) (hw : w ≤ N)
    (_ho : o + (5 + S0.len + 5) ≤ N) (hS : SmallP N (S0.code (o + 5))) : SmallP N (nwSerCode S0 src o) := by
  unfold nwSerCode; simp only [smallP_append]; exact ⟨sp_nwPre src lenR h1 hw, hS, by simp [nwSerPost, SmallP, SmallF]⟩

private theorem sp_nwTSerCode {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {t : Ty S} (S0 : TSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) (h1 : 1 ≤ N) (hw : w ≤ N)
    (_ho : o + (5 + S0.len + 5) ≤ N) (hS : SmallP N (S0.code (o + 5))) : SmallP N (nwTSerCode S0 src o) := by
  unfold nwTSerCode; simp only [smallP_append]; exact ⟨sp_nwPre src lenR h1 hw, hS, by simp [nwSerPost, SmallP, SmallF]⟩

private theorem sp_copyBitsFromBlob {N : Nat} (lenR : Fin numRegs) :
    ∀ (k o : Nat), o + 19 * k ≤ N → SmallP N (copyBitsFromBlob lenR k o)
  | 0, _, _ => trivial
  | k + 1, o, ho => by
      simp only [copyBitsFromBlob, smallP_append]
      exact ⟨by simp [rdBit, SmallP, SmallF], sp_putBit rC lenR false (by simpa using by omega), sp_copyBitsFromBlob lenR k (o + 19) (by omega)⟩

private theorem sp_wireOtccaChalSerCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (h66 : 66 ≤ N) (hwN : w ≤ N) (g₀ : OTCCATag) (o : Nat)
    (ho : o + wireOtccaChalSerLen ℓ Pt w g₀ ≤ N) : SmallP N (wireOtccaChalSerCode ℓ Pt w g₀ o) := by
  have hStep : ∀ o', o' + 255 ≤ N → SmallP N (wireByte66Step regQ o') := fun o' ho' => by
    unfold wireByte66Step; simp only [smallP_append]
    exact ⟨⟨by simp [blobLen, SmallP, SmallF], by simp [SmallP, SmallF]⟩,
      sp_iteC (lE := 96) (lT := 153) (by simp [wrConstSeq_length]) (by simp [copyBitsFromBlob_length]) (by omega)
        (sp_wrConstSeq regQ (List.replicate 8 false) _ (by simp; omega)) ⟨by simp [SmallF], sp_copyBitsFromBlob regQ 8 _ (by omega)⟩,
      by simp [SmallP, SmallF]⟩
  have hVec : ∀ o', o' + ((navCode ([false] : List Bool)).length + 261) ≤ N → SmallP N (wireBytesVec66SerCode [false] regQ o') := fun o' ho' => by
    unfold wireBytesVec66SerCode; simp only [smallP_append]
    exact ⟨⟨trivial, sp_navSteps N _⟩, ⟨trivial, trivial, Nat.zero_le N, h66, trivial⟩,
      sp_loopC (cnd := .eq rI rZ) (lB := 255) (wireByte66Step_length regQ _) (by linarith) (hStep _ (by linarith))⟩
  have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
  cases g₀ <;>
    (unfold wireOtccaChalSerCode; unfold wireOtccaChalSerLen at ho
     dsimp only [List.length_cons, List.length_nil] at ho ⊢; erw [flatSer_len_eq] at ho; simp only [smallP_append]
     exact ⟨sp_nwPre regX regQ (by omega) hwN,
       sp_wrConstSeq regQ _ (o + 5) (by dsimp only [List.length_cons, List.length_nil]; omega),
       hVec _ (by rw [hnav]; omega),
       sp_flatSer regQ_ge13 _ rfl [true] _ (by erw [flatSer_len_eq]; omega),
       by simp only [nwSerPost, SmallP, SmallF, and_self]⟩)

private theorem encode_nat_len_le {n k : ℕ} (h : n < 2 ^ k) : (BitCodec.encode n).length ≤ 2 * k + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length := fun bs => by
    induction bs with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]; omega
  have hnb : ∀ k n : ℕ, n < 2 ^ k → (natToBits n).length ≤ k := by
    intro k; induction k with
    | zero => intro n hn; cases n with | zero => simp [natToBits] | succ _ => omega
    | succ k ih => intro n hn; cases n with
      | zero => simp [natToBits]
      | succ n => rw [natToBits, List.length_cons]; exact Nat.succ_le_succ (ih _ (by rw [Nat.pow_succ] at hn; omega))
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * k + 2
  rw [List.length_append, hfm]; have := hnb k n h; simp only [List.length_cons, List.length_nil]; omega

private theorem idxOf_le_length {α : Type} [BEq α] (a : α) (l : List α) : l.idxOf a ≤ l.length := by
  have hgo : ∀ (p : α → Bool) (l : List α) (acc : ℕ), List.findIdx.go p l acc ≤ acc + l.length := fun p l => by
    induction l with
    | nil => intro _; simp [List.findIdx.go]
    | cons _ _ ih => intro acc; simp only [List.findIdx.go, List.length_cons]; split; omega; have := ih (acc + 1); omega
  simpa [List.idxOf, List.findIdx] using hgo (· == a) l 0

private def fsSmallOp : SessOp → Bool | .sym (.hmacSha256Op w_tag) => decide (w_tag.1 < 2 ^ 32) | _ => true

private theorem fsSessOpTagBits_len_le (o : SessOp) (hs : fsSmallOp o = true) : (sessOpTagBits o).length ≤ 76 := by
  have hPair : ∀ {a b : ℕ}, a < 2 ^ 3 → b < 2 ^ 4 → (BitCodec.encode a ++ BitCodec.encode b).length ≤ 76 := fun ha hb => by
    rw [List.length_append]; have := encode_nat_len_le ha; have := encode_nat_len_le hb; omega
  rw [sessOpTagBits_eq]
  rcases o with o | o | o | _ | _ | o | _
  · have hidx : symOpList.idxOf o + 1 < 2 ^ 4 := by have := idxOf_le_length o symOpList; have : symOpList.length = 10 := rfl; omega
    cases o with
    | hmacSha256Op w_tag =>
        have h0 := encode_nat_len_le (n := 0) (k := 0) (by decide)
        have hw := encode_nat_len_le (n := w_tag) (k := 32) (of_decide_eq_true hs)
        change (BitCodec.encode (0 : Nat) ++ (BitCodec.encode (0 : Nat) ++ BitCodec.encode (w_tag : Nat))).length ≤ 76
        rw [List.length_append, List.length_append]; omega
    | _ => exact hPair (by decide) hidx
  · exact hPair (by decide) (by have := idxOf_le_length o grpOpList; have : grpOpList.length = 8 := rfl; omega)
  · exact hPair (by decide) (by have := idxOf_le_length o spqrOpList; have : spqrOpList.length = 12 := rfl; omega)
  · exact (encode_nat_len_le (n := 3) (k := 3) (by decide)).trans (by omega)
  · exact (encode_nat_len_le (n := 4) (k := 3) (by decide)).trans (by omega)
  · exact hPair (by decide) (by have := idxOf_le_length o curveOpList; have : curveOpList.length = 2 := rfl; omega)
  · exact (encode_nat_len_le (n := 6) (k := 3) (by decide)).trans (by omega)

private def fsSmallCoinTag {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag → Bool
  | .inl (.inl ⟨.inr (.inr (.hmacSha256Op w_tag)), _⟩) => decide (w_tag.1 < 2 ^ 32)
  | _ => true

private theorem primW_fsCovPrimCode {ℓ w n N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcap : ∀ sOp, fsPrimAnsCap ℓ n sOp ≤ N) (pre : List Bool)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) :
    PrimW N (fsCovPrimCode ℓ Pt w hw0 n pre o).1 (fsCovPrimCode ℓ Pt w hw0 n pre o).2.1 1 := by
  rcases o with ⟨p | o, h⟩; exact nomatch h
  cases o <;> {
    dsimp only [fsCovPrimCode]
    exact primW_codeQueryN
      (fun o' ho' => ⟨nwSerCode_length _ regX o', sp_nwSerCode _ regX o' (by omega) hwN ho' (by dsimp only [sessDomSer] at ho' ⊢; exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega))⟩)
      (fun _ ho' => sp_pqLenGuardBlk (hcap _) ho')
      (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o', sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩) }

private theorem len_fsCovPrimCode_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (hw0 : 0 < w) (pre : List Bool) (hpre : pre.length ≤ 1)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true })
    (hs : match o.1 with | .inr (.inr (.hmacSha256Op w_tag)) => decide (w_tag.1 < 2 ^ 32) = true | _ => True) :
    (fsCovPrimCode ℓ Pt w hw0 n pre o).2.1 + 6 ≤ 4225 := by
  rcases o with ⟨p | (⟨⟩ | symOp), h⟩
  · exact nomatch h
  · have htag := fsSessOpTagBits_len_le .ptEnc rfl
    unfold fsCovPrimCode sessDomSer; dsimp only; erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
    rw [List.length_append]; simp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen]; omega
  · have htag := fsSessOpTagBits_len_le (.sym symOp) (by cases symOp with | hmacSha256Op _ => exact hs | _ => rfl)
    cases symOp <;> {
      unfold fsCovPrimCode sessDomSer; dsimp only; erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]; rw [List.length_append]
      simp only [List.nil_append, List.cons_append, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen]; omega }

private structure FsQCCaps {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (U : I.Tag → Bool) (qc : QueryCode I) : Prop where
  qW : QueryW (2 ^ 192) (clampQueryCode U qc)
  qL : QueryL 4225 (clampQueryCode U qc)
  qR_c : QueryR 32 (clampQueryCode U qc)

private theorem fs_hWidth_caps {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    fsFB ℓ n ≤ 2 ^ 192 ∧ fsHB ℓ n ≤ 2 ^ 192 ∧ (∀ sOp, fsPrimAnsCap ℓ n sOp ≤ 2 ^ 192) ∧
    (∀ g₀, fsSlotAnsCap ℓ g₀ ≤ 2 ^ 192) ∧ (∀ g₀, fsPubAnsCap ℓ q g₀ ≤ 2 ^ 192) ∧ (∀ g₀, fsWireAnsCap ℓ n g₀ ≤ 2 ^ 192) ∧
    bits (fsRatchetCostBudget (fsQ q) 0) ≤ 192 ∧ bits (ratchetFsAdapterBudget (fsQ q) 0) ≤ 192 := by
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hSlot192 : sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤ 2 ^ 192 :=
    (lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by have := hWin.1; omega : 1 ≤ 1024 * w)) h48) hw2).le
  have hTlt : 2 * sessionRAMTimeMax ℓ qep q n < 2 ^ w := lt_two_pow_of_ramWidthOK hW
  have hrcb_mono : ratchetCostBudgetN (fsQ q) 0 ≤ ratchetCostBudgetN (q + 2) (qep + 1) :=
    ratchetCostBudgetN_mono (Nat.min_le_right _ _) (Nat.zero_le _)
  have hrcb_time : ratchetCostBudget (fsQ q) 0 ≤ sessionRAMTimeMax ℓ qep q n := by
    have h1 : ratchetCostBudget (fsQ q) 0 = ratchetCostBudgetN (fsQ q) 0 := rfl
    have hK : ramTimeK = 65536 := rfl; rw [h1]; simp only [sessionRAMTimeMax, ramTime, hK]; omega
  have hpubCr_le : 2 ^ 25 * (fsQ q + 1) ≤ ratchetCostBudget (fsQ q) 0 := by
    have hbits0 : bits 0 = 1 := rfl; have hmfj : maxForwardJumps = 25000 := rfl
    unfold ratchetCostBudget; rw [hbits0, hmfj]; have : fsQ q + 1 ≤ (fsQ q + 1) ^ 2 := by nlinarith
    nlinarith
  have hrcb_lt : ratchetCostBudget (fsQ q) 0 < 2 ^ 192 := lt_of_lt_of_le (by omega) hw2
  have hrcb_192 : ratchetCostBudget (fsQ q) 0 ≤ 2 ^ 192 := hrcb_lt.le
  have hAdaptLe : ratchetFsAdapterBudget (fsQ q) 0 ≤ ratchetCostBudget (fsQ q) 0 := by
    unfold ratchetFsAdapterBudget ratchetCostBudget
    have hbits0 : bits 0 = 1 := rfl; have hmfj : maxForwardJumps = 25000 := rfl; rw [hbits0, hmfj]; nlinarith
  refine ⟨by dsimp only [fsFB]; omega, by dsimp only [fsHB, fsFB]; omega, fun sOp => ?_, fun g₀ => ?_, fun g₀ => ?_, fun g₀ => ?_,
    bits_le_of_lt_two_pow (by decide) (lt_of_le_of_lt (Nat.min_le_left _ _) hrcb_lt), bits_le_of_lt_two_pow (by decide) (lt_of_le_of_lt hAdaptLe hrcb_lt)⟩
  · rcases sOp with symOp | _ | _ | _ | _ | _ | _; (cases symOp <;> (dsimp only [fsPrimAnsCap]; omega)); all_goals (dsimp only [fsPrimAnsCap]; omega)
  · cases g₀ <;> (dsimp only [fsSlotAnsCap]; omega)
  · cases g₀ <;> (dsimp only [fsPubAnsCap]; omega)
  · cases g₀ <;> (dsimp only [fsWireAnsCap]; omega)

private theorem fsAdvQC_caps_gen {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (qc : QueryCode (fsPadIface ℓ Pt C encT W I))
    (hPrimCode : ∀ o, qc.gQ (.inl (.inl o)) = (fsCovPrimCode ℓ Pt w hw0 n [false] o).1 ∧
      qc.lQ (.inl (.inl o)) = (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 ∧ qc.rQ (.inl (.inl o)) = 1)
    (hGameW : w ≤ 2 ^ 192 → 512 ≤ 2 ^ 192 → ptBitsOf Pt ≤ 2 ^ 192 → 8 * ℓ ≤ 2 ^ 192 →
      (∀ g₀, fsSlotAnsCap ℓ g₀ ≤ 2 ^ 192) → (∀ g₀, fsPubAnsCap ℓ q g₀ ≤ 2 ^ 192) → (∀ g₀, fsWireAnsCap ℓ n g₀ ≤ 2 ^ 192) →
      ∀ g₀ : I.Tag, PrimW (2 ^ 192) (qc.gQ (.inl (.inr (.inr g₀)))) (qc.lQ (.inl (.inr (.inr g₀)))) (qc.rQ (.inl (.inr (.inr g₀)))))
    (hGameL : ∀ g₀ : I.Tag, qc.lQ (.inl (.inr (.inr g₀))) + 6 ≤ 4225)
    (hGameR : ∀ g₀ : I.Tag, qc.rQ (.inl (.inr (.inr g₀))) + 2 ≤ 32) (hRestR : ∀ r, qc.rQ (.inr r) + 2 ≤ 32) :
    FsQCCaps fsPadSmallTag qc := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, hPrim, hSlot, hPub, hWire, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · dsimp only [clampQueryCode]; split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · obtain ⟨hc, hl, hr⟩ := hPrimCode o; rw [hc, hl, hr]; exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [false] o
      · exact nomatch s.2
      · exact hGameW hwN h512 hPtN hℓN hSlot hPub hWire g₀
      · exact Bool.noConfusion hs
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · dsimp only [clampQueryCode]; split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · obtain ⟨_, hl, _⟩ := hPrimCode o; rw [hl]
        refine len_fsCovPrimCode_le hw0 [false] (by decide) o ?_
        rcases o with ⟨_ | (⟨⟩ | symOp), ho⟩; exact nomatch ho; trivial; cases symOp with | hmacSha256Op _ => exact hs | _ => trivial
      · exact nomatch s.2
      · exact hGameL g₀
      · exact Bool.noConfusion hs
    · show 0 + 6 ≤ 4225; omega
  · dsimp only [clampQueryCode]; rcases g with (o | (s | g₀)) | r
    · obtain ⟨_, _, hr⟩ := hPrimCode o; rw [hr]; show 1 + 2 ≤ 32; omega
    · exact nomatch s.2
    · exact hGameR g₀
    · exact hRestR r

private theorem fsaeadPubQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCCaps fsPadSmallTag (fsaeadPubQC ℓ Pt C encT w hw0 n q) :=
  fsAdvQC_caps_gen C encT hw0 hWin hℓ hW hPt _ (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun hwN h512 hPtN hℓN _ hPub _ g₀ => by
      dsimp only [fsaeadPubQC]
      exact primW_codeQueryN
        (fun o' ho' => ⟨nwSerCode_length _ regX o', sp_nwSerCode _ regX o' (by norm_num) hwN ho' (by cases g₀ <;> (dsimp only [fsaeadPubChalSer] at ho' ⊢; exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega)))⟩)
        (fun _ ho' => sp_pqLenGuardBlk (hPub g₀) ho')
        (fun o' ho' => ⟨sLayPtDesCodeCap_length w hw0 (2 ^ 58 - 1) _ _ o', sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN (by norm_num) _ _ o' ho'⟩))
    (fun g₀ => by cases g₀ <;> {
      unfold fsaeadPubQC fsaeadPubChalSer; dsimp only; erw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
      dsimp only [fsaeadChalPrefix, fsaeadPubTargetIface, fig8PubAdT, fig8HdrT, PtT, lctT, fsSendStT, fsRecvStT, fsRrT, lpubT, wireSaltCtT, wireSignalHdrT, PlainT, BV256, B, U64, U32]
      simp only [List.nil_append, List.cons_append, List.length_cons, List.length_nil, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen]; omega })
    (fun _ => by show 1 + 2 ≤ 32; omega) (fun _ => by show 1 + 2 ≤ 32; omega)

private theorem slotOtccaQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCCaps fsPadSmallTag (slotOtccaQC ℓ Pt C encT w hw0 n) :=
  fsAdvQC_caps_gen C encT hw0 hWin hℓ hW hPt _ (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun hwN h512 hPtN hℓN hSlot _ _ g₀ => by
      dsimp only [slotOtccaQC]
      exact primW_codeQueryN
        (fun o' ho' => ⟨nwSerCode_length _ regX o', sp_nwSerCode _ regX o' (by norm_num) hwN ho' (by cases g₀ <;> (dsimp only [slotOtccaChalSer] at ho' ⊢; exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega)))⟩)
        (fun _ ho' => sp_pqLenGuardBlk (hSlot g₀) ho')
        (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o', sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩))
    (fun g₀ => by cases g₀ <;> {
      unfold slotOtccaQC slotOtccaChalSer; dsimp only; erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
      dsimp only [otccaChalPrefix, slotOtccaTargetIface, slotAdT, fig8PubAdT, fig8HdrT, PtT, lpubT, wireSaltCtT, wireSignalHdrT, PlainT, BV256, B, U64, U32]
      simp only [List.nil_append, List.cons_append, List.length_cons, List.length_nil, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen]; omega })
    (fun _ => by show 1 + 2 ≤ 32; omega) (fun _ => by show 1 + 2 ≤ 32; omega)

private theorem saltPrfQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCCaps fsPadSmallTag (saltPrfQC ℓ Pt C encT w hw0 n) :=
  fsAdvQC_caps_gen C encT hw0 hWin hℓ hW hPt _ (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun hwN h512 hPtN hℓN _ _ _ _ => by
      dsimp only [saltPrfQC]
      exact primW_codeQueryN
        (fun o' ho' => ⟨nwSerCode_length _ regX o', sp_nwSerCode _ regX o' (by norm_num) hwN ho' (by dsimp only [saltPrfChalSer] at ho' ⊢; exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega))⟩)
        (fun _ ho' => sp_pqLenGuardBlk (by norm_num) ho')
        (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o', sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩))
    (fun g₀ => by
      cases g₀; unfold saltPrfQC saltPrfChalSer; dsimp only; erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
      dsimp only [saltPrfTargetIface, derivedMsgKeysT, BV256, B]
      simp only [List.length_cons, List.length_nil, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen]; omega)
    (fun _ => by show 1 + 2 ≤ 32; omega) (fun _ => by show 1 + 2 ≤ 32; omega)

private theorem wireOtccaQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCCaps fsPadSmallTag (wireOtccaQC ℓ Pt C encT w hw0 n) :=
  fsAdvQC_caps_gen C encT hw0 hWin hℓ hW hPt _ (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun hwN h512 hPtN hℓN _ _ hWire g₀ => by
      dsimp only [wireOtccaQC]
      exact primW_codeQueryN
        (fun o' ho' => ⟨wireOtccaChalSerCode_length ℓ Pt w g₀ o', sp_wireOtccaChalSerCode (by norm_num) hwN g₀ o' ho'⟩)
        (fun _ ho' => sp_pqLenGuardBlk (hWire g₀) ho')
        (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o', sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩))
    (fun g₀ => by cases g₀ <;> {
      unfold wireOtccaQC wireOtccaChalSerLen; dsimp only; erw [flatSer_len_eq, sLayPtDesLen_eq]
      dsimp only [wireOtccaTargetIface, wireSignalHdrT, PlainT, BV256, B, U64, U32]
      simp only [List.nil_append, List.cons_append, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen]; omega })
    (fun _ => by show 1 + 2 ≤ 32; omega) (fun _ => by show 1 + 2 ≤ 32; omega)

private theorem fsCoinQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCCaps fsSmallCoinTag (fsCoinQC ℓ Pt C encT w hw0 n) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, hPrim, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · dsimp only [clampQueryCode]; split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [] o
      · exact nomatch s.2
      · exact nomatch g₀
      · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · dsimp only [clampQueryCode]; split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · refine len_fsCovPrimCode_le hw0 [] (by decide) o ?_
        rcases o with ⟨_ | (⟨⟩ | symOp), ho⟩; exact nomatch ho; trivial; cases symOp with | hmacSha256Op _ => exact hs | _ => trivial
      · exact nomatch s.2
      · exact nomatch g₀
      · show 0 + 6 ≤ 4225; omega
    · omega
  · rcases g with (_ | (s | g₀)) | _
    · show 1 + 2 ≤ 32; omega
    · exact nomatch s.2
    · exact nomatch g₀
    · show 1 + 2 ≤ 32; omega

/-! ## §2. 1-stage (`dynFsPubCC`, `dynFsSlotCC`) & 2-stage (`fsRatchet2StageRC`) phase codec caps -/

private theorem sp_tserPrefixed {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool) (A : TSerI w enc lenR t π)
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o)) (o : Nat) (ho : o + (tserPrefixed h13 pre A).len ≤ N) :
    SmallP N ((tserPrefixed h13 pre A).code o) := by
  simp only [tserPrefixed] at ho ⊢; exact smallP_append.mpr ⟨sp_wrConstSeq lenR pre o (by omega), hA _ (by omega)⟩

private theorem sp_tserProd {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [false])) (B : TSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o)) (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tserProd h13 A B).len ≤ N) : SmallP N ((tserProd h13 A B).code o) := by
  simp only [tserProd] at ho ⊢; exact smallP_append.mpr ⟨hA o (by omega), hB (o + A.len) (by omega)⟩

private theorem sp_tserOpt {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (A : TSerI w enc lenR t (π ++ [false]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o)) (o : Nat) (ho : o + (tserOpt h13 A).len ≤ N) :
    SmallP N ((tserOpt h13 A).code o) := by
  simp only [tserOpt] at ho ⊢; rw [smallP_append]
  exact ⟨⟨trivial, sp_navSteps N π⟩, sp_iteC (lE := 12 + A.len) (lT := 12) (by simp [wrConst_length, A.code_length]) (wrConst_length _ _ _) (by omega)
    (smallP_append.mpr ⟨sp_wrConst lenR true (by omega), hA _ (by omega)⟩) (sp_wrConst lenR false (by omega))⟩

private theorem sp_tserList {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (A : NSerI w enc regQ t [false]) (hA_noRI : ∀ o, (A.code o).all (noWriteReg rI) = true) (π : List Bool)
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o)) (o : Nat) (ho : o + (tserList A hA_noRI π).len ≤ N) :
    SmallP N ((tserList A hA_noRI π).code o) := by
  simp only [tserList] at ho ⊢; simp only [smallP_append]
  exact ⟨⟨trivial, sp_navSteps N π⟩, by simp [tserListPre, SmallP, SmallF],
    sp_loopC (lB := 12 + A.len + 3) (by simp [tserListStep, wrConst_length, A.code_length]; omega) (by omega)
      (by unfold tserListStep; simp only [smallP_append]; exact ⟨sp_wrConst regQ true (by omega), hA _ (by omega), by simp [SmallP, SmallF]⟩),
    sp_wrConst regQ false (by omega)⟩

private theorem sp_tserUntaggedSum {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (A : TSerI w enc lenR t (π ++ [true])) (B : TSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o)) (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tserUntaggedSum h13 A B).len ≤ N) : SmallP N ((tserUntaggedSum h13 A B).code o) := by
  simp only [tserUntaggedSum] at ho ⊢; rw [smallP_append]
  exact ⟨⟨trivial, sp_navSteps N π⟩, trivial, sp_iteC (lE := B.len) (lT := A.len) (B.code_length _) (A.code_length _) (by omega) (hB _ (by omega)) (hA _ (by omega))⟩

private theorem sp_flatNSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true)
    (π : List Bool) (o : Nat) (ho : o + (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).len ≤ N) :
    SmallP N ((flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).code o) := sp_flatSer regQ_ge13 t ht π o ho

private theorem sp_fsCrOptTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (o : Nat)
    (ho : o + (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) : SmallP N ((fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserOpt regQ_ge13 _ (sp_tserProd regQ_ge13 _ _ (sp_flatNSer fsSendStT rfl _)
    (sp_tserProd regQ_ge13 _ _ (sp_flatNSer BV256 rfl _)
      (sp_tserProd regQ_ge13 _ _ (sp_flatNSer .nat rfl _) (sp_tserList _ _ _ (sp_flatNSer (.prod .nat BV256) rfl [false]))))) o ho

private theorem sp_fsRatchetRTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (o : Nat)
    (ho : o + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) : SmallP N ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _ (sp_flatNSer (.opt lctT) rfl _)
    (sp_tserUntaggedSum regQ_ge13 _ _ (sp_flatNSer (.opt fsSendStT) rfl _)
      (sp_tserUntaggedSum regQ_ge13 _ _ (sp_fsCrOptTSer _) (sp_flatNSer (.opt (fsRrT PlainT)) rfl _))) o ho

private theorem sp_phaseDesAssoc6Code {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (t0 t1 t2 t3 t4 t5 : Ty (atomicSig ℓ Pt)) (hnt : (sumL6 t0 t1 t2 t3 t4 t5).NoTbl)
    (o : Nat) (ho : o + phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 t0 t1 t2 t3 t4 t5 hnt ≤ N) :
    SmallP N (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 t0 t1 t2 t3 t4 t5 hnt o) := by
  have h1 : 1 ≤ N := by omega
  have hSum : ∀ o', o' + 26 ≤ N → SmallP N (assocSumCode o') := fun o' ho' => by
    unfold assocSumCode; rw [smallP_append]
    exact ⟨⟨h1, Nat.zero_le N, trivial, trivial⟩,
      sp_iteC (lE := 5) (lT := 16) rfl (by simp only [assocSumInlArm, assocSumInlInrArm, iteC, List.length_append, List.length_cons, List.length_nil])
        (by omega) (by simp only [assocSumInrArm, SmallP, SmallF, and_self])
        (by unfold assocSumInlArm; rw [smallP_append]; exact ⟨by simp only [SmallP, SmallF, and_self],
          sp_iteC (E := fun _ => assocSumInlInrArm) (T := fun _ => ([] : List (RAMInstr numRegs))) (lE := 11) (lT := 0) rfl rfl (by omega)
            (by simp only [assocSumInlInrArm, SmallP, SmallF, and_self]) trivial⟩)⟩
  unfold phaseDesAssoc6Code assoc6Code; simp only [phaseDesAssoc6Len] at ho; simp only [smallP_append]
  exact ⟨by simp [desPrologue, SmallP, SmallF]; omega, by simp [SmallP, SmallF],
    sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ hnt (o + 4) (by omega),
    hSum _ (by omega), hSum _ (by omega), hSum _ (by omega), hSum _ (by omega)⟩

@[simp] private theorem flatNSer_len {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) :
    (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).len = flatSerLen t π := flatSer_len_eq regQ_ge13 t ht π

private theorem dynOneStage_des_cases {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (qDes : Nat → List (RAMInstr numRegs)) (qDesLen : Nat) (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕ TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [])
    (t : Ty (atomicSig ℓ Pt)) :
    let cc := dynOneStageGameCodecCode w hw0 qDes qDesLen hqD rSer tD tS
    (t = .unit ∧ cc.des t = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ∧ cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial) ∨
    (t = .bool ∧ cc.des t = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧ cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial) ∨
    (t = dynInTy .unit ∧ cc.des t = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ∧ cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) ∨
    (cc.des t = qDes ∧ cc.desLen t = qDesLen) := by
  intro cc
  cases t with
  | unit => exact Or.inl ⟨rfl, rfl, rfl⟩
  | bool => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | prod a b =>
      cases a with
      | prod a1 a2 =>
          cases a1 with
          | base s1 =>
              cases s1 with
              | idKey =>
                  cases a2 with
                  | base s2 =>
                      cases s2 with
                      | idKey =>
                          cases b with
                          | unit => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                          | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                      | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                  | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem dynOneStage_caps {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (qDes : Nat → List (RAMInstr numRegs)) (qDesLen : Nat) (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕ TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [])
    (hqS : ∀ o, o + qDesLen ≤ N → SmallP N (qDes o)) (hqL : qDesLen ≤ 3600)
    (hrS : match rSer with | .inl r => ∀ o, o + r.len ≤ N → SmallP N (r.code o) | .inr r => ∀ o, o + r.len ≤ N → SmallP N (r.code o))
    (hrL : match rSer with | .inl r => r.len ≤ 1900 | .inr r => r.len ≤ 1900) :
    let cc := dynOneStageGameCodecCode w hw0 qDes qDesLen hqD rSer tD tS
    CodecSmall cc N ∧ (∀ t, cc.desLen t ≤ 3600) ∧ (∀ t, cc.serLen t ≤ 2000) := by
  refine ⟨⟨fun t o ho => ?_, fun t o ho => ?_⟩, fun t => ?_, fun t => ?_⟩
  · rcases dynOneStage_des_cases hw0 qDes qDesLen hqD rSer t with ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨hd, hl⟩
    · rw [hd]; rw [hl] at ho; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
    · rw [hd]; rw [hl] at ho; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
    · rw [hd]; rw [hl] at ho; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
    · rw [hd]; rw [hl] at ho; exact hqS o ho
  · cases t with
    | unit => dsimp only [dynOneStageGameCodecCode] at ho ⊢; exact sp_nwTSerCode _ regX o (by omega) hwN ho (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [] (o + 5) (by change o + (5 + (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl []).len + 5) ≤ N at ho; omega))
    | bool => dsimp only [dynOneStageGameCodecCode] at ho ⊢; exact sp_nwTSerCode _ regX o (by omega) hwN ho (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .bool rfl [] (o + 5) (by change o + (5 + (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl []).len + 5) ≤ N at ho; omega))
    | _ => cases rSer with | inl r | inr r => dsimp only [dynOneStageGameCodecCode] at ho ⊢; exact sp_nwTSerCode r regX o (by omega) hwN ho (hrS (o + 5) (by omega))
  · rcases dynOneStage_des_cases hw0 qDes qDesLen hqD rSer t with ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩
    · rw [hl]; unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
    · rw [hl]; unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
    · rw [hl]; unfold phaseDesLen; erw [sLayPtDesLen_eq]; try unfold dynInTy IdsT IdKey; dsimp only [sLayPtPlainLen, aSortDesLen]; omega
    · rw [hl]; exact hqL
  · cases t with
    | unit => dsimp only [dynOneStageGameCodecCode, ofNSerI, flatNSer]; erw [flatSer_len_eq]; dsimp only [flatSerLen]; omega
    | bool => dsimp only [dynOneStageGameCodecCode, ofNSerI, flatNSer]; erw [flatSer_len_eq]; dsimp only [flatSerLen, navLen, navStepsLen]; omega
    | _ => cases rSer <;> (dsimp only [dynOneStageGameCodecCode] at hrL ⊢; omega)

private theorem dynFsPubCC_caps {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFsPubCC ℓ Pt w hw0 n q) N ∧ (∀ t, (dynFsPubCC ℓ Pt w hw0 n q).desLen t ≤ 3600) ∧ (∀ t, (dynFsPubCC ℓ Pt w hw0 n q).serLen t ≤ 2000) := by
  dsimp only [dynFsPubCC]
  refine dynOneStage_caps hw0 hwN h512 hPtN hℓN _ _ _ _
    (sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN _ _ _ _ _ _ _)
    (by unfold phaseDesAssoc6Len; erw [sLayPtDesLen_eq]; dsimp only [sumL6, fig8HdrT, PtT, lpubT, lctT, wireSaltCtT, wireSignalHdrT, PlainT, BV256, B, U64, U32, sLayPtPlainLen, aSortDesLen]; omega)
    (fun o ho => sp_tserUntaggedSum regQ_ge13 _ _ (sp_flatNSer (.opt lctT) rfl _)
      (sp_tserUntaggedSum regQ_ge13 _ _ (sp_flatNSer (.opt fsSendStT) rfl _)
        (sp_tserUntaggedSum regQ_ge13 _ _ (sp_fsCrOptTSer _) (sp_flatNSer (.opt (fsRrT (.prod lpubT PlainT))) rfl _))) o ho)
    (by
      have hCr : (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w ((([] ++ [true]) ++ [true]) ++ [true])).len ≤ 400 := by
        dsimp only [fsCrOptTSer, fsRecvStTSer, tserOpt, tserProd, tserList]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]
        dsimp only [fsSendStT, BV256, B, U64, U32]; simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]; omega
      simp only [List.cons_append, List.nil_append] at hCr
      have h1 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt lctT) rfl ([] ++ [true])
      have h2 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt fsSendStT) rfl (([] ++ [true]) ++ [true])
      have h3 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt (fsRrT (.prod lpubT PlainT))) rfl ((([] ++ [true]) ++ [true]) ++ [true])
      dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI]; rw [h1, h2, h3]
      dsimp only [fsRrT, lpubT, PtT, PlainT, fsSendStT, BV256, B, lctT, wireSaltCtT, wireSignalHdrT, U64, U32]
      simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
      generalize (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w [true, true, true]).len = cL at hCr ⊢; clear * - hCr; omega)

private theorem dynFsSlotCC_caps {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFsSlotCC ℓ Pt w hw0 n q) N ∧ (∀ t, (dynFsSlotCC ℓ Pt w hw0 n q).desLen t ≤ 3600) ∧ (∀ t, (dynFsSlotCC ℓ Pt w hw0 n q).serLen t ≤ 2000) := by
  dsimp only [dynFsSlotCC]
  refine dynOneStage_caps hw0 hwN h512 hPtN hℓN _ _ _ _
    (sp_phaseDesCode hw0 hwN h512 hPtN hℓN (slotOtccaCodec ℓ Pt).Q _)
    (by unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [slotOtccaCodec, slotAdT, fig8PubAdT, fig8HdrT, PtT, lpubT, wireSaltCtT, wireSignalHdrT, PlainT, BV256, B, U64, U32, sLayPtPlainLen, aSortDesLen]; omega)
    (fun o ho => sp_tserUntaggedSum regQ_ge13 _ _ (sp_flatNSer (.opt wireSaltCtT) rfl [true]) (sp_flatNSer (.opt PlainT) rfl [true]) o ho)
    (by dsimp only [slotRTSer, tserUntaggedSum, ofNSerI]; erw [flatNSer_len]; erw [flatNSer_len]; dsimp only [wireSaltCtT, wireSignalHdrT, PlainT, BV256, B, U64, U32]; simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]; omega)

private theorem fsRatchetRTSer_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (hπ : π.length ≤ 1) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ 1900 := by
  have h1 : ∀ π0, π0 = [] ∨ π0 = [false] ∨ π0 = [true] → (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π0).len ≤ 1900 := fun π0 h0 => by
    have hA := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt lctT) rfl (π0 ++ [true])
    have hB := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt fsSendStT) rfl ((π0 ++ [true]) ++ [true])
    have hC := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) fsSendStT rfl (((((π0 ++ [true]) ++ [true]) ++ [true]) ++ [false]) ++ [false])
    have hD := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) BV256 rfl ((((((π0 ++ [true]) ++ [true]) ++ [true]) ++ [false]) ++ [true]) ++ [false])
    have hE := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) .nat rfl (((((((π0 ++ [true]) ++ [true]) ++ [true]) ++ [false]) ++ [true]) ++ [true]) ++ [false])
    have hF := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.prod .nat BV256) rfl [false]
    have hG := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt (fsRrT PlainT)) rfl (((π0 ++ [true]) ++ [true]) ++ [true])
    dsimp only [fsRatchetRTSer, fsCrOptTSer, fsRecvStTSer, tserUntaggedSum, ofNSerI, tserOpt, tserProd, tserList]; rw [hA, hB, hC, hD, hE, hF, hG]
    rcases h0 with rfl | rfl | rfl <;> {
      dsimp only [fsRrT, PlainT, fsSendStT, BV256, B, lctT, wireSaltCtT, wireSignalHdrT, U64, U32]
      simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]; omega }
  rcases π with _ | ⟨b, _ | _⟩
  · exact h1 [] (Or.inl rfl)
  · cases b <;> exact h1 _ (by simp)
  · simp only [List.length_cons] at hπ; omega

private theorem sp_singlePhaseCodec {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (h1 : 1 ≤ N) (hwN : w ≤ N) (des : Nat → List (RAMInstr numRegs)) (desL : Nat) (hDes : ∀ o, (des o).length = desL)
    (hDesS : ∀ o, o + desL ≤ N → SmallP N (des o)) (S0 : TSerI w enc regQ t [])
    (hSerS : ∀ o, o + S0.len ≤ N → SmallP N (S0.code o)) (tD tS : Nat) :
    CodecSmall (singlePhaseCodecCode (S := S) des desL hDes (nwTSerCode S0 regX) (5 + S0.len + 5) (nwTSerCode_length S0 regX) tD tS) N :=
  ⟨fun _ o ho => hDesS o ho, fun _ o ho => sp_nwTSerCode S0 regX o h1 hwN ho (hSerS (o + 5) (by dsimp only [singlePhaseCodecCode] at ho; omega))⟩

private theorem fsRatchet2StageRC_pcCaps {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (hrInLen : sLayPtPlainLen rIn ≤ 3500)
    (hw0 : 0 < w) (hN15 : 15 ≤ N) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hFB : fsFB ℓ n ≤ N) (hHB : fsHB ℓ n ≤ N) (hdst : fsDst ≤ N)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hLI : 5700 + compLen E EC R.init ≤ N) (hLP : 5700 + compLen E EC R.handlePre ≤ N)
    (hLC : 5700 + compLen E EC R.chDone ≤ N) (hLR : 5700 + compLen E EC R.resume ≤ N)
    (hLO : 5700 + compLen E EC R.handlePost ≤ N) (hLF : 5700 + compLen E EC R.finish ≤ N) :
    let rc := fsRatchet2StageRC rIn hrIn w hw0 n q E EC R
    PCCaps N 5700 rc.init ∧ PCCaps N 5700 rc.pre ∧ PCCaps N 5700 rc.cd ∧
      PCCaps N 5700 rc.res ∧ PCCaps N 5700 rc.post ∧ PCCaps N 5700 rc.fin := by
  intro rc
  have h1 : 1 ≤ N := by omega
  have hsUnitLen : (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])).len = 0 := by dsimp only [ofNSerI, flatNSer]; erw [flatSer_len_eq]; rfl
  have hsBoolLen : (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])).len = 13 := by dsimp only [ofNSerI, flatNSer]; erw [flatSer_len_eq]; rfl
  have hsRLen0 := fsRatchetRTSer_len_le (ℓ := ℓ) (Pt := Pt) (w := w) [] (by decide)
  have hsRLen1 := fsRatchetRTSer_len_le (ℓ := ℓ) (Pt := Pt) (w := w) [true] (by decide)
  have hsPreLen : (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ 1950 := by
    dsimp only [fsRatchetPreBitTSer, tserUntaggedSum, tserPrefixed, ofNSerI]; erw [flatNSer_len]
    simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.length_cons, List.length_nil]; omega
  have hDesIn : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn ≤ 3600 := by unfold phaseDesLen; erw [sLayPtDesLen_eq]; omega
  let hntQ := adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))
  have hDesQ : phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ ≤ 3600 := by
    unfold phaseDesAssoc6Len; erw [sLayPtDesLen_eq]; try unfold sumL6 fig8PubAdT fig8HdrT PtT lpubT lctT wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega
  have hDesB : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ≤ 50 := by unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hDesU : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ≤ 50 := by unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hDesBU : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩ ≤ 100 := by unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hqDL := phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw0 (.prod fig8PubAdT PlainT) (.prod fig8PubAdT (.prod PlainT PlainT)) .unit .unit (.prod fig8PubAdT lctT) (.prod fig8PubAdT lctT) hntQ
  have hqDS := sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN (.prod fig8PubAdT PlainT) (.prod fig8PubAdT (.prod PlainT PlainT)) .unit .unit (.prod fig8PubAdT lctT) (.prod fig8PubAdT lctT) hntQ
  have hspPre : ∀ o, o + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ N → SmallP N ((fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).code o) := fun o ho =>
    sp_tserUntaggedSum regQ_ge13 _ _ (sp_tserPrefixed regQ_ge13 [false] _ (sp_fsRatchetRTSer [true])) (sp_tserPrefixed regQ_ge13 [true] _ (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [true])) o ho
  have hcI := sp_singlePhaseCodec h1 hwN _ _ (phaseDesCode_length w hw0 rIn hrIn) (sp_phaseDesCode hw0 hwN h512 hPtN hℓN rIn hrIn) (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])) (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl []) (2 ^ 20) (2 ^ 16)
  have hcP := sp_singlePhaseCodec h1 hwN _ _ hqDL hqDS (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w) hspPre (fsOtherTD ℓ n) (fsOtherTS ℓ q)
  have hcC := sp_singlePhaseCodec h1 hwN _ _ (phaseDesCode_length w hw0 .bool trivial) (sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial) (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])) (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl []) (2 ^ 20) (2 ^ 16)
  have hcR := sp_singlePhaseCodec h1 hwN _ _ (phaseDesCode_length w hw0 .unit trivial) (sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial) (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []) (sp_fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) []) (2 ^ 20) (fsOtherTS ℓ q)
  have hcO := sp_singlePhaseCodec h1 hwN _ _ hqDL hqDS (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []) (sp_fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) []) (fsOtherTD ℓ n) (fsOtherTS ℓ q)
  have hcF := sp_singlePhaseCodec h1 hwN _ _ (phaseDesCode_length w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩) (sp_phaseDesCode hw0 hwN h512 hPtN hℓN (.prod .bool .unit) ⟨trivial, trivial⟩) (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])) (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .bool rfl []) (2 ^ 20) (2 ^ 16)
  have mkPC : ∀ (pc : PhaseCode), pc.pre.length + pc.suf.length ≤ 5700 → SmallP N pc.pre → SmallP N pc.suf → (∀ k ∈ pc.offs, k ≤ N) → PCCaps N 5700 pc :=
    fun pc hlen hpre hsuf hoff => ⟨hlen, by rw [wideSum_of_smallP hN15 hpre, wideSum_of_smallP hN15 hsuf], hoff⟩
  have spS3 : ∀ rA rB rC', SmallP N (store3Code (fsFB ℓ n) rA rB rC') := fun _ _ _ => by simp only [store3Code, SmallP, SmallF, true_and, and_true]; exact ⟨hFB, h1⟩
  dsimp only [rc, fsRatchet2StageRC, nativeRC2]
  refine ⟨(initPCN_caps hN15 hcI hFB hHB hdst (by dsimp only [singlePhaseCodecCode]; omega)).mono (by dsimp only [singlePhaseCodecCode]; omega),
    mkPC _ (by simp only [prePCN, List.length_append, singlePhaseCodecCode, stStoreCode, preLoadCode, serPreCode, List.length_cons, List.length_nil, hqDL, nwTSerCode_length]; omega)
      (smallP_append.mpr ⟨hcP.1 _ 0 (by dsimp only [singlePhaseCodecCode]; omega), sp_stStore hFB h1⟩)
      (smallP_append.mpr ⟨by simp only [preLoadCode, SmallP, SmallF, true_and, and_true]; exact ⟨hdst, h1⟩, smallP_append.mpr ⟨sp_serPre, hcP.2 _ _ (by dsimp only [singlePhaseCodecCode]; omega)⟩⟩)
      (by simp only [prePCN, List.mem_cons, List.not_mem_nil, or_false]; omega),
    mkPC _ (by simp only [cdPCN, List.length_append, singlePhaseCodecCode, stStoreCode, cdLoadCode, finLoadCode, serPreCode, List.length_cons, List.length_nil, phaseDesCode_length w hw0 .bool trivial, nwTSerCode_length]; omega)
      (smallP_append.mpr ⟨hcC.1 _ 0 (by dsimp only [singlePhaseCodecCode]; omega), sp_stStore hFB h1⟩)
      (smallP_append.mpr ⟨smallP_append.mpr ⟨by simp [SmallP, SmallF], sp_finLoad hdst⟩, smallP_append.mpr ⟨sp_serPre, hcC.2 _ _ (by dsimp only [singlePhaseCodecCode]; omega)⟩⟩)
      (by simp only [cdPCN, List.mem_cons, List.not_mem_nil, or_false]; omega),
    mkPC _ (by simp only [resPCN, List.length_append, singlePhaseCodecCode, resGlue, splitCode, store3Code, pairLoadCode, serPreCode, List.length_cons, List.length_nil, phaseDesCode_length w hw0 .unit trivial, nwTSerCode_length]; omega)
      (smallP_append.mpr ⟨hcR.1 _ 0 (by dsimp only [singlePhaseCodecCode]; omega), smallP_append.mpr ⟨⟨h1, trivial, trivial, trivial, trivial⟩, spS3 regC regT regX⟩⟩)
      (smallP_append.mpr ⟨sp_pairLoad hdst h1, smallP_append.mpr ⟨sp_serPre, hcR.2 _ _ (by dsimp only [singlePhaseCodecCode]; omega)⟩⟩)
      (by simp only [resPCN, List.mem_cons, List.not_mem_nil, or_false]; omega),
    (handlePCN_caps hN15 hcO hFB hdst (by dsimp only [singlePhaseCodecCode]; omega)).mono (by dsimp only [singlePhaseCodecCode]; omega),
    mkPC _ (by simp only [fin2PCN, List.length_append, singlePhaseCodecCode, finGlue, splitCode, store3Code, finLoadCode, serPreCode, List.length_cons, List.length_nil, phaseDesCode_length w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩, nwTSerCode_length]; omega)
      (smallP_append.mpr ⟨hcF.1 _ 0 (by dsimp only [singlePhaseCodecCode]; omega), smallP_append.mpr ⟨⟨h1, trivial, trivial, trivial, trivial⟩, spS3 regSt regT regC⟩⟩)
      (smallP_append.mpr ⟨sp_finLoad hdst, smallP_append.mpr ⟨sp_serPre, hcF.2 _ _ (by dsimp only [singlePhaseCodecCode]; omega)⟩⟩)
      (by simp only [fin2PCN, List.mem_cons, List.not_mem_nil, or_false]; omega)⟩

/-! ## §3. `RedOps`/`Red2Ops`, `QueriesIn`, `compNodes`, & `compLitW` across all 9 FS reductions -/

private theorem pureCodeCapB_cost_le_local {ℓ : ℕ} {Pt : Type} (hℓ : ℓ < 10 ^ 6) {p : AtomicPureOp} (hp : pureCodeCapB p = true) :
    (atomicPureOps ℓ Pt).cost p ≤ 74500 := by
  have hℓ' : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  cases p with
  | pbytesLen w | bytesLen w => simp only [pureCodeCapB, decide_eq_true_eq] at hp; have hb : bits (w : ℕ) ≤ 8 := bits_le_of_lt_two_pow (by decide) (by omega); dsimp only [atomicPureOps, AtomicPureOp.cost]; omega
  | spqrStateSplit | encodeSessionRecord => simp [pureCodeCapB, compMFOpB] at hp
  | _ => simp only [pureCodeCapB, compMFOpB, decide_eq_true_eq, compLitK, AtomicPureOp.cost] at hp ⊢; omega

section CapMacroOps
variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
private abbrev fsCapPred : (atomicFsOps ℓ Pt C encT).Op → Prop := fun o => fsCodeCapOpB o = true

private theorem fs_pkLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) :=
  ⟨rfl, by show pureCodeCapB (.pbytesLit 32 _) = true; simp [pureCodeCapB, compLitK, vecU8, toU8, pk.bytes.toList_length], trivial⟩

private theorem fs_idKeyLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) :=
  ⟨rfl, by show pureCodeCapB (.pbytesLit 32 _) = true; simp [pureCodeCapB, compLitK, vecU8, toU8, ik.publicKey.bytes.toList_length], trivial⟩

private theorem fs_optBytesEq_cap {Γ : List (Ty (atomicSig ℓ Pt))} (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) : ExprOps fsCapPred (optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fs_lHeader_cap {Γ : List (Ty (atomicSig ℓ Pt))} (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT)
    (ha : ExprOps fsCapPred aE) : ExprOps fsCapPred (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩; repeat' first | exact fs_pkLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_sampleIdeal_cap {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), CompOps fsCapPred (sampU (Γ := Γ) b)) :
    CompOps fsCapPred (sampleIdealComp ℓ Pt C encT sampU) := by
  have hSig : ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
    dsimp only [signalEncodeSerOnlyExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
    repeat' first | exact fs_idKeyLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial
  dsimp only [sampleIdealComp, Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp, saltOfSlotAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, CompOps, ExprOps]
  repeat' first | exact hU _ | exact fs_lHeader_cap _ trivial | exact (exprOps_renameM (signalEncodeSerOnlyExpr ℓ Pt C encT) _).2 hSig | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_hybOpMacro_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  have hK : ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (aeadKEncExpr ℓ Pt C encT idOf) := by
    dsimp only [aeadKEncExpr, saltOfSlotAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
    repeat' first | exact fs_pkLit_cap _ | exact fs_idKeyLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial
  have hD : ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (aeadKDecExpr ℓ Pt C encT idOf) := by
    have hEqH : ∀ {Γ} (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT), ExprOps fsCapPred x → ExprOps fsCapPred y → ExprOps fsCapPred (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
      fun _ _ hx hy => ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, fs_optBytesEq_cap _ _ trivial trivial⟩
    have hlit8 : pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true := by simp [pureCodeCapB, compLitK]
    dsimp only [aeadKDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
    repeat' first | exact fs_idKeyLit_cap _ | exact hEqH _ _ trivial (fs_lHeader_cap _ trivial) | exact hlit8 | refine ⟨?_, ?_⟩ | rfl | trivial
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · dsimp only [hybOpMacro, chainGenExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
    exact ⟨trivial, ⟨rfl, trivial, by show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK], trivial⟩,
      ⟨rfl, trivial, by show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK], trivial⟩⟩
  · dsimp only [hybOpMacro, aeadREncExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
    repeat' first | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 hK | refine ⟨?_, ?_⟩ | rfl | trivial
  · dsimp only [hybOpMacro, aeadRDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
    repeat' first | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 hD | refine ⟨?_, ?_⟩ | rfl | trivial
  · trivial
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨(exprOps_renameM _ _).2 trivial, trivial, ⟨rfl, ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩⟩⟩⟩,
      ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, fs_optBytesEq_cap _ _ trivial trivial⟩⟩
  · exact ⟨rfl, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  · trivial

private theorem dynFs2_guard_capOps [DecidableEq Pt] {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    {cond : Prop} [Decidable cond] {R₀ : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool}
    (hInst : instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext =
      guardTwoStageRed cond R₀ .unit (.inl .none) .unit (.bool false))
    (hR₀ : Red2Ops (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R₀) :
    Red2Ops (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext) :=
  red2Ops_elimDynRed2_of_inst (pureOpLiftFs ℓ Pt C encT) (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) (fun _ _ h => h.2) defaultIdKey defaultIdKey
    (by rw [hInst]; unfold guardTwoStageRed; split_ifs; exact hR₀; exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩)

private theorem prgZero_red2Ops_cap [DecidableEq Pt] {κ : Type} {G : OracleSpec κ} {Cd : GameCodec _ G} {Cd_s : GameCodec _ G} {rIn_s}
    {Rsrc : TwoStageCostedReduction _ _ G Cd_s rIn_s .unit .bool .unit .unit .bool}
    (hQ : Computational.Proofs.ReductionDsl.MacroLift.mapTy (prgZeroMacroBundle C ℓ encT (idsOf defaultIdKey defaultIdKey)).baseTy Cd_s.Q = Cd.Q := by rfl)
    (hR : Computational.Proofs.ReductionDsl.MacroLift.mapTy (prgZeroMacroBundle C ℓ encT (idsOf defaultIdKey defaultIdKey)).baseTy Cd_s.R = Cd.R := by rfl) :
    Red2Ops (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (Computational.Proofs.ReductionDsl.FsAtomicMacros.compilePureTwoStageRed Cd (prgZeroMacroBundle C ℓ encT (idsOf defaultIdKey defaultIdKey)) Rsrc hQ hR) :=
  red2Ops_compilePureTwoStageRed _ _ _ hQ hR (fs_hybOpMacro_cap _)
    (fun s => by rcases s with (_ | ⟨⟩) | (_ | _ | (_ | _)); exact nomatch ‹_›; dsimp only [prgZeroMacroBundle]; exact fs_sampleIdeal_cap _ (fun _ => trivial); all_goals trivial)
    (fun g => nomatch g)

private theorem multi_red2Ops_cap [DecidableEq Pt] {κ : Type} {G : OracleSpec κ} {Cd : GameCodec _ G} {Cd_s : GameCodec _ G} {rIn_s}
    {Rsrc : TwoStageCostedReduction _ _ G Cd_s rIn_s .unit .bool .unit .unit .bool}
    (hQ : Computational.Proofs.ReductionDsl.MacroLift.mapTy (multiMacroBundle C ℓ encT (idsOf defaultIdKey defaultIdKey)).baseTy Cd_s.Q = Cd.Q := by rfl)
    (hR : Computational.Proofs.ReductionDsl.MacroLift.mapTy (multiMacroBundle C ℓ encT (idsOf defaultIdKey defaultIdKey)).baseTy Cd_s.R = Cd.R := by rfl) :
    Red2Ops (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (Computational.Proofs.ReductionDsl.FsAtomicMacros.compilePureTwoStageRed Cd (multiMacroBundle C ℓ encT (idsOf defaultIdKey defaultIdKey)) Rsrc hQ hR) :=
  red2Ops_compilePureTwoStageRed _ _ _ hQ hR (fs_hybOpMacro_cap _)
    (fun s => by rcases s with ⟨⟩ | (_ | _ | (_ | _)); dsimp only [multiMacroBundle]; exact fs_sampleIdeal_cap _ (fun _ => trivial); all_goals trivial)
    (fun g => by cases g <;> trivial)

end CapMacroOps

private theorem liftFs2_opWK_and_queries {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {J : Iface (atomicSig ℓ Pt) T} (f : SampFn J) (Emb : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T') (rest : RestQ (atomicSig ℓ Pt) T')
    (U : (Iface.addRest (withOpQ (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))) rest).Tag → Bool)
    (hU_orig : ∀ g, U (.inl (.inr (.inr g))) = true)
    (hU_op : ∀ o, fsCodeCapOpB o = true → ∀ (h : (fsTbl ℓ Pt pe C encT o).isSome = true), U (.inl (.inl ⟨o, h⟩)) = true)
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) J G Cd rIn .unit .bool .unit .unit .bool)
    (hOps : Red2Ops (fun o => fsCodeCapOpB o = true) R) :
    let RL := liftRestRed2 (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) rest (reSampR2 f R)
    Red2Ops (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) RL ∧
    RedQueriesIn2 (I := Iface.addRest (withOpQ (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))) rest) (fun g => U g = true) RL := by
  have hQTop : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t), QueriesIn (I := reSampI J f) (fun g => U (.inl (.inr (.inr g))) = true) (reSampC f c) := by
    intro _ _ c; induction c <;> simp_all [reSampC, QueriesIn]
  have hPost : TblPostOps (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) (fsTbl ℓ Pt pe C encT) := by
    rintro (_ | o | o) h; exact nomatch h; cases o; trivial; cases o <;> trivial
  have h1 : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t), CompOps (fun o => fsCodeCapOpB o = true) c →
      let cL := Comp.inlR _ rest (liftC (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) (reSampC f c))
      CompOps (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) cL ∧
      QueriesIn (I := Iface.addRest (withOpQ (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))) rest) (fun g => U g = true) cL := fun c hc => by
    have hRe := (compOps_reSampC f _ c).2 hc
    refine ⟨(compOps_inlR _ _ _).2 (compOps_liftC hPost _ (CompOps.mono (fun o ho => ?_) _ hRe)),
      (queriesIn_inlR _ _ _).2 (queriesIn_liftC (fun _ h => nomatch h) _ (CompOps.mono (fun o ho h => hU_op o ho h) _ hRe) (hQTop c))⟩
    rcases o with p | (⟨⟩ | symOp)
    · exact Or.inr (by have := pureCodeCapB_cost_le_local (Pt := Pt) hℓ ho; change 6922 + 2 * (atomicPureOps ℓ Pt).cost p ≤ 160000; omega)
    · exact Or.inl rfl
    · cases symOp <;> exact Or.inl rfl
  rcases R with ⟨_, _, cI, cP, cC, cR, cO, cF⟩
  exact ⟨⟨(h1 cI hOps.1).1, (h1 cP hOps.2.1).1, (h1 cC hOps.2.2.1).1, (h1 cR hOps.2.2.2.1).1, (h1 cO hOps.2.2.2.2.1).1, (h1 cF hOps.2.2.2.2.2).1⟩,
    ⟨(h1 cI hOps.1).2, (h1 cP hOps.2.1).2, (h1 cC hOps.2.2.1).2, (h1 cR hOps.2.2.2.1).2, (h1 cO hOps.2.2.2.2.1).2, (h1 cF hOps.2.2.2.2.2).2⟩⟩

private theorem compLitW_inlR_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (rest : RestQ S T)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) : compLitW (Comp.inlR I rest c) = compLitW c := by
  induction c <;> first | rfl | simp [Comp.inlR, compLitW, *]

private theorem fsTbl_post_litW_zero {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') : ∀ (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTbl ℓ Pt pe C encT o).isSome = true),
    exprLitW (((fsTbl ℓ Pt pe C encT o).get h).post) = 0 :=
  opQTbl_sum_post_litW_zero _ _ (fun _ h => nomatch h) (opQTbl_sum_post_litW_zero _ _ (fun o _ => by cases o; rfl) (fun o _ => by cases o <;> rfl))

private theorem fsTbl_post_nodes_le4 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') : ∀ (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTbl ℓ Pt pe C encT o).isSome = true),
    exprNodes (((fsTbl ℓ Pt pe C encT o).get h).post) ≤ 4 :=
  opQTbl_sum_post_nodes_le4 _ _ (fun _ h => nomatch h)
    (opQTbl_sum_post_nodes_le4 _ _ (fun o _ => by cases o; dsimp only [ptEncTbl, Option.get, exprNodes]; omega) (fun _ _ => by dsimp only [symTbl, Option.get, exprNodes]; omega))

private theorem exprLitW_elimDynExpr_fs_eq {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    exprLitW (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e) = exprLitW (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB e) := by
  have hMk : ∀ {Γ'} (p : AtomicPureOp) (a : Expr (atomicFsOps ℓ Pt C encT) Γ' (p.dom ℓ Pt)), exprLitW ((pureOpLiftFs ℓ Pt C encT).mkPure p a) = exprLitW a := fun _ _ => rfl
  induction e
  case op o a iha =>
    rcases o with o | (⟨isB⟩ | ⟨odd⟩)
    · simp only [elimDynExpr, instDynExpr, exprLitW, iha]
    · dsimp only [dynExtOps] at a; cases isB <;> {
        dsimp only [elimDynExpr, instDynExpr]
        generalize elimDynExpr (pureOpLiftFs ℓ Pt C encT) a = ea, instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a = ia at iha ⊢
        rw [hMk, hMk (.pbytesLit 32 _)]; simp only [eq_self, Bool.false_eq_true, ↓reduceIte, exprLitW]; omega }
    · dsimp only [dynExtOps] at a; cases odd <;> {
        dsimp only [elimDynExpr, instDynExpr]
        generalize elimDynExpr (pureOpLiftFs ℓ Pt C encT) a = ea, instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a = ia at iha ⊢
        rw [hMk (.bytesLit 66 _)]; simp only [eq_self, Bool.false_eq_true, ↓reduceIte, pureOpLiftFs, exprLitW]; omega }
  all_goals simp only [elimDynExpr, instDynExpr, exprLitW, *]

private theorem compLitW_elimDynComp_fs_eq {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t) :
    compLitW (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) = compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) := by
  induction c <;> simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_fs_eq idA idB, *]

private theorem compNodes_liftE_elimDynExpr_fs_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (idA idB : IdentityKey) : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
    compNodes (liftE I Emb (fsTbl ℓ Pt pe C encT) (noStbl I) (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e)) ≤
      16 * exprNodes (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
      simp [elimDynExpr, instDynExpr, liftE, compNodes, exprNodes]
  | _, _, .op o a => by
      have iha := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB a
      have hexa := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB a
      have hMk : ∀ {Γ'} (p : AtomicPureOp) (x : Expr (atomicFsOps ℓ Pt C encT) Γ' (p.dom ℓ Pt)), exprNodes ((pureOpLiftFs ℓ Pt C encT).mkPure p x) = 1 + exprNodes x := fun _ _ => rfl
      have h1E : ∀ {Γ' t'} (x : Expr (atomicFsOps ℓ Pt C encT) Γ' t'), 1 ≤ exprNodes x := fun x => by cases x <;> simp only [exprNodes] <;> omega
      rcases o with o | (⟨isB⟩ | ⟨odd⟩)
      · change _ ≤ 16 * (1 + exprNodes (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a)); dsimp only [elimDynExpr]
        refine (compNodes_liftE_op_le I Emb (fsTbl ℓ Pt pe C encT) (noStbl I) (fsTbl_post_nodes_le4 pe) o _).trans ?_
        exact Nat.max_le.mpr ⟨(Nat.add_le_add_left hexa 2).trans (by omega), (Nat.add_le_add_right iha 9).trans (by omega)⟩
      · dsimp only [dynExtOps] at a; cases isB <;> {
          dsimp only [elimDynExpr, instDynExpr]
          generalize elimDynExpr (pureOpLiftFs ℓ Pt C encT) a = ea, instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a = ia at iha hexa ⊢
          rw [hMk, hMk (.pbytesLit 32 _)]; simp only [eq_self, Bool.false_eq_true, ↓reduceIte, liftE]
          refine (compNodes_guardQ_le_local _ _ _).trans (Nat.max_le.mpr ⟨by dsimp only [exprNodes]; omega, ?_⟩)
          simp only [compNodes, guardQ, qFree, ↓reduceIte, exprNodes]; omega }
      · dsimp only [dynExtOps] at a; have h1ia := h1E (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a)
        cases odd <;> {
          dsimp only [elimDynExpr, instDynExpr]
          generalize elimDynExpr (pureOpLiftFs ℓ Pt C encT) a = ea, instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a = ia at iha hexa h1ia ⊢
          rw [hMk (.bytesLit 66 _)]; simp only [eq_self, Bool.false_eq_true, ↓reduceIte, pureOpLiftFs, liftE]
          refine (compNodes_guardQ_le_local _ _ _).trans (Nat.max_le.mpr ⟨by dsimp only [exprNodes]; omega, ?_⟩); dsimp only [compNodes]
          generalize compNodes (liftE I Emb (fsTbl ℓ Pt pe C encT) (noStbl I) ea) = clea at iha ⊢
          simp only [guardQ, qFree, fsTbl, OpQTbl.none', OpQTbl.sum, Option.map, Option.isSome, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Bool.not_false, Bool.and_self, compNodes, exprNodes]; omega }
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      have iha := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB a; have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB a
      dsimp only [elimDynExpr, instDynExpr, liftE]; exact (compNodes_guardQ_le_local _ _ _).trans (by simp only [compNodes, exprNodes]; omega)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b | _, _, .cons a b
  | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      have iha := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB a; have ihb := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB b
      have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB a; have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB b
      dsimp only [elimDynExpr, instDynExpr, liftE]; exact (compNodes_guardQ_le_local _ _ _).trans (by simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      have iha := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB a; have ihb := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB b; have ihc := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB c
      have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB a; have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB b; have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB c
      dsimp only [elimDynExpr, instDynExpr, liftE]; exact (compNodes_guardQ_le_local _ _ _).trans (by simp only [Comp.wk1, Comp.wk2, compNodes_renameM, compNodes, exprNodes]; omega)

private theorem compNodes_liftC_elimDynComp_fs_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (idA idB : IdentityKey) : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t),
    compNodes (liftC I Emb (fsTbl ℓ Pt pe C encT) (noStbl I) (elimDynComp (pureOpLiftFs ℓ Pt C encT) c)) ≤
      32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)
  | _, _, .ret e => by have := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB e; simp only [elimDynComp, instDynComp, liftC, compNodes]; omega
  | _, _, .bind c k => by have ihc := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB c; have ihk := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB k; simp only [elimDynComp, instDynComp, liftC, compNodes]; omega
  | _, _, .sample s e => by
      have he := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB e; have hexe := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB e
      let e' := elimDynExpr (pureOpLiftFs ℓ Pt C encT) e; let tbl := fsTbl ℓ Pt pe C encT
      change compNodes (liftC I Emb tbl (noStbl I) (.sample s e')) ≤ 32 * (1 + exprNodes (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB e))
      simp only [liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte]
      by_cases hq : qFree tbl e' = true
      · simp only [hq, ↓reduceIte, compNodes]; dsimp only [withOpQ, Sum.elim, e']; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]; change 1 + compNodes (liftE I Emb tbl (noStbl I) e') + (1 + 1) ≤ _; dsimp only [tbl, e']; omega
  | _, _, .query g e => by
      have he := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB e; have hexe := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB e
      let e' := elimDynExpr (pureOpLiftFs ℓ Pt C encT) e; let tbl := fsTbl ℓ Pt pe C encT
      change compNodes (liftC I Emb tbl (noStbl I) (.query g e')) ≤ 32 * (1 + exprNodes (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB e))
      simp only [liftC]; by_cases hq : qFree tbl e' = true
      · simp only [hq, ↓reduceIte, compNodes]; dsimp only [withOpQ, Sum.elim, e']; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]; change 1 + compNodes (liftE I Emb tbl (noStbl I) e') + (1 + 1) ≤ _; dsimp only [tbl, e']; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB b; have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB b
      have ihc := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB c; have ihd := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB d
      dsimp only [elimDynComp, instDynComp]; unfold liftC; split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB e; have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB e
      have ihb := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB b
      dsimp only [elimDynComp, instDynComp]; unfold liftC; split_ifs <;> simp [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB l; have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB l
      have := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB mk; have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB mk
      have ihp := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB p
      dsimp only [elimDynComp, instDynComp]; unfold liftC; split_ifs <;> simp [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .foldM _ l z f => by
      have := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB l; have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB l
      have := compNodes_liftE_elimDynExpr_fs_le I Emb pe idA idB z; have := exprNodes_elimDynExpr_le (pureOpEmbFs ℓ Pt C encT) idA idB z
      have ihf := compNodes_liftC_elimDynComp_fs_le I Emb pe idA idB f
      dsimp only [elimDynComp, instDynComp]; unfold liftC; split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega

private theorem compNodes_liftC_reSampI_eq {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {J : Iface S T} (f : SampFn J) (Emb : TEmbed T T') (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t) :
    compNodes (liftC (reSampI J f) Emb tbl (noStbl (reSampI J f)) (reSampC f c)) = compNodes (liftC J Emb tbl (noStbl J) c) := by
  have hE : ∀ {Γ' t'} (e : Expr O Γ' t'), compNodes (liftE (reSampI J f) Emb tbl (noStbl (reSampI J f)) e) = compNodes (liftE J Emb tbl (noStbl J) e) := by
    intro _ _ e; induction e <;> (simp only [liftE, guardQ]; (try split_ifs) <;> simp only [compNodes, Comp.wk1, Comp.wk2, compNodes_renameM, *] <;> rfl)
  induction c
  case ret e => exact hE e
  case bind _ _ ih1 ih2 => dsimp only [reSampC, liftC, compNodes]; rw [ih1, ih2]
  case sample s e =>
      have he : compNodes (liftE (reSampI J f) Emb tbl (noStbl (reSampI J f)) (e : Expr O _ ((reSampI J f).smp.sDom s))) = compNodes (liftE J Emb tbl (noStbl J) e) := hE e
      have hq : @qFree S O _ _ tbl _ ((reSampI J f).smp.sDom s) e = qFree tbl e := rfl
      simp only [reSampC, liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq]
      by_cases h : qFree tbl e = true; simp only [h, ↓reduceIte, compNodes]; rfl
      simp only [h, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; exact congrArg (fun k => 1 + k + (1 + 1)) he
  case query g e =>
      have he : compNodes (liftE (reSampI J f) Emb tbl (noStbl (reSampI J f)) (e : Expr O _ ((reSampI J f).dom g))) = compNodes (liftE J Emb tbl (noStbl J) e) := hE e
      have hq : @qFree S O _ _ tbl _ ((reSampI J f).dom g) e = qFree tbl e := rfl
      dsimp only [reSampC, liftC]; rw [hq]
      by_cases h : qFree tbl e = true; simp only [h, ↓reduceIte, compNodes]; rfl
      simp only [h, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; exact congrArg (fun k => 1 + k + (1 + 1)) he
  all_goals dsimp only [reSampC, liftC]; split_ifs <;> simp only [Comp.wk1, compNodes_renameM, compNodes, *]

private theorem elimDynRed2_fs_lifted_sums {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {J : Iface (atomicSig ℓ Pt) T} (f : SampFn J)
    (Emb : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T') (rest : RestQ (atomicSig ℓ Pt) T')
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)}
    {R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd rIn .unit .bool .unit .unit .bool}
    (hs : (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext).size ≤ fig8SrcNodes) :
    let RL := liftRestRed2 (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) rest (reSampR2 f (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    compNodes RL.init + compNodes RL.handlePre + compNodes RL.chDone + compNodes RL.resume + compNodes RL.handlePost + compNodes RL.finish ≤ 562037024 ∧
    compLitW RL.init + compLitW RL.handlePre + compLitW RL.chDone + compLitW RL.resume + compLitW RL.handlePost + compLitW RL.finish ≤ 210763776 := by
  intro RL
  simp only [TwoStageCostedReduction.size, instDynRed2] at hs
  have hSrc : fig8SrcNodes = 17563648 := by dsimp only [fig8SrcNodes]; norm_num
  have hnI := compNodes_le_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init)
  have hnP := compNodes_le_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePre)
  have hnC := compNodes_le_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.chDone)
  have hnR := compNodes_le_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.resume)
  have hnO := compNodes_le_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePost)
  have hnF := compNodes_le_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish)
  have hlI := compLitW_le_four_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init)
  have hlP := compLitW_le_four_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePre)
  have hlC := compLitW_le_four_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.chDone)
  have hlR := compLitW_le_four_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.resume)
  have hlO := compLitW_le_four_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePost)
  have hlF := compLitW_le_four_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish)
  have hReN := fun {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t) => compNodes_liftC_reSampI_eq f Emb (fsTbl ℓ Pt pe C encT) c
  have cI := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.init
  have cP := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.handlePre
  have cC := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.chDone
  have cR := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.resume
  have cO := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.handlePost
  have cF := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.finish
  have hLit : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t),
      compLitW (Comp.inlR _ rest (liftC (reSampI J f) Emb (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) (reSampC f c))) ≤ 3 * compLitW c := fun c => by
    rw [compLitW_inlR_eq]; exact (compLitW_liftC_le _ _ _ _ (fsTbl_post_litW_zero pe) _).trans (by rw [compLitW_reSampC])
  have hNI : compNodes RL.init ≤ 19 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]; rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]; rw [compNodes_liftC_renameM]; omega
  have hNP : compNodes RL.handlePre ≤ 42 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePre) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]; rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v4]; rw [compNodes_liftC_renameM]; omega
  have hNC : compNodes RL.chDone ≤ 12 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.chDone) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]; rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2]; rw [compNodes_liftC_renameM]; omega
  have hNR : compNodes RL.resume ≤ 25 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.resume) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]; rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v3, Expr.v4]; rw [compNodes_liftC_renameM]; omega
  have hNO : compNodes RL.handlePost ≤ 22 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePost) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]; rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v3]; rw [compNodes_liftC_renameM]; omega
  have hNF : compNodes RL.finish ≤ 15 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish) := by
    dsimp only [RL, liftRestRed2, inlRed2, liftRed2, reSampR2, elimDynRed2]; rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v3]; rw [compNodes_liftC_renameM]; omega
  have hLI : compLitW RL.init ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).init).trans (by dsimp only [elimDynRed2]; simp only [compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, compLitW_renameM, compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLP : compLitW RL.handlePre ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePre) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePre).trans (by dsimp only [elimDynRed2]; simp only [compLitW, exprLitW, Expr.v0, Expr.v2, Expr.v4, compLitW_renameM, compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLC : compLitW RL.chDone ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.chDone) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).chDone).trans (by dsimp only [elimDynRed2]; simp only [compLitW, exprLitW, Expr.v0, Expr.v2, compLitW_renameM, compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLR : compLitW RL.resume ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.resume) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).resume).trans (by dsimp only [elimDynRed2]; simp only [compLitW, exprLitW, Expr.v0, Expr.v3, Expr.v4, compLitW_renameM, compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLO : compLitW RL.handlePost ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handlePost) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePost).trans (by dsimp only [elimDynRed2]; simp only [compLitW, exprLitW, Expr.v0, Expr.v2, Expr.v3, compLitW_renameM, compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLF : compLitW RL.finish ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish) :=
    (hLit (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).finish).trans (by dsimp only [elimDynRed2]; simp only [compLitW, exprLitW, Expr.v0, Expr.v3, compLitW_renameM, compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  exact ⟨by omega, by omega⟩

private theorem elimDynRed_fs_lifted_sums {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {R_ext : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd .unit .unit .bool .bool}
    (hs : (instDynRed (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext).size ≤ fig8SrcNodes) :
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
    compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776 := by
  intro RL
  simp only [CostedReduction.size, instDynRed] at hs
  have hSrc : fig8SrcNodes = 17563648 := by dsimp only [fig8SrcNodes]; norm_num
  have hnI := compNodes_le_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init)
  have hnH := compNodes_le_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handle)
  have hnF := compNodes_le_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish)
  have hlI := compLitW_le_four_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init)
  have hlH := compLitW_le_four_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handle)
  have hlF := compLitW_le_four_size (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish)
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W; let pe := TEmbed.primL (sessPrimSpec ℓ Pt) W
  have hReN := fun {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t) => compNodes_liftC_reSampI_eq f Emb (fsTbl ℓ Pt pe C encT) c
  have cI := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.init
  have cH := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.handle
  have cF := compNodes_liftC_elimDynComp_fs_le J Emb pe defaultIdKey defaultIdKey R_ext.finish
  have hLit : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t),
      compLitW (Comp.inlR _ (padRestL ℓ Pt W fsCov) (liftC (reSampI J f) Emb (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f)) (reSampC f c))) ≤ 3 * compLitW c := fun c => by
    rw [compLitW_inlR_eq]; exact (compLitW_liftC_le _ _ _ _ (fsTbl_post_litW_zero pe) _).trans (by rw [compLitW_reSampC])
  have hNI : compNodes RL.init ≤ 19 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init) := by
    dsimp only [RL, fsLiftRest1, liftRestRed, inlRed, liftRed, reSampR, elimDynRed]; rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]; rw [compNodes_liftC_renameM]; omega
  have hNH : compNodes RL.handle ≤ 22 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handle) := by
    dsimp only [RL, fsLiftRest1, liftRestRed, inlRed, liftRed, reSampR, elimDynRed]; rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v3]; rw [compNodes_liftC_renameM]; omega
  have hNF : compNodes RL.finish ≤ 12 + 32 * compNodes (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish) := by
    dsimp only [RL, fsLiftRest1, liftRestRed, inlRed, liftRed, reSampR, elimDynRed]; rw [compNodes_inlR, hReN]
    simp only [liftC, liftE, guardQ, qFree, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2]; rw [compNodes_liftC_renameM]; omega
  have hLI : compLitW RL.init ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.init) :=
    (hLit (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext).init).trans (by dsimp only [elimDynRed]; simp only [compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, compLitW_renameM, compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLH : compLitW RL.handle ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.handle) :=
    (hLit (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext).handle).trans (by dsimp only [elimDynRed]; simp only [compLitW, exprLitW, Expr.v0, Expr.v2, Expr.v3, compLitW_renameM, compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  have hLF : compLitW RL.finish ≤ 3 * compLitW (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext.finish) :=
    (hLit (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext).finish).trans (by dsimp only [elimDynRed]; simp only [compLitW, exprLitW, Expr.v0, Expr.v2, compLitW_renameM, compLitW_elimDynComp_fs_eq defaultIdKey defaultIdKey]; omega)
  exact ⟨by omega, by omega⟩

private theorem dynFsPubRed_lifted_sums {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) :
    let f := fsSampFn ℓ Pt w hw0
    let RL := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) (reSampR f (dynFsPubRed (Pt := Pt) ℓ C encT))
    compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776 := by
  intro f RL
  have hB := fsPubRedAtomic_bounds (Pt := Pt) C ℓ encT hℓ 0 0
  let Rbase := if ℓ < 10 ^ 6 then fsPubRedAtomic (Pt := Pt) C ℓ encT else ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩
  have hs0 : Rbase.size ≤ fig8SrcNodes := by
    dsimp only [Rbase]; simp only [hℓ, ↓reduceIte]; have hs1 := hB.2.1; have : bits (ratchetFsAdapterBudget 0 0) ≤ 192 := by decide
    dsimp only [reductionSizeBudget, fig8SrcNodes] at hs1 ⊢; omega
  simp only [CostedReduction.size] at hs0
  have := compNodes_le_size Rbase.init; have := compNodes_le_size Rbase.handle; have := compNodes_le_size Rbase.finish
  have := compLitW_le_four_size Rbase.init; have := compLitW_le_four_size Rbase.handle; have := compLitW_le_four_size Rbase.finish
  have hSrc : fig8SrcNodes = 17563648 := by dsimp only [fig8SrcNodes]; norm_num
  have hReN : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt) Γ t), compNodes (reSampC f c) = compNodes c := by
    intro _ _ c; induction c <;> simp only [reSampC, compNodes, *] <;> rfl
  have hN : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt) Γ t),
      compNodes (Comp.inlR _ (padRestL ℓ Pt (FsPubG Pt ℓ) fsCov)
        (liftC (fsaeadPubTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIfaceR ℓ Pt w hw0)) (reSampC f c))) ≤ 32 * compNodes c := fun c => by
    rw [compNodes_inlR]; exact (compNodes_liftC_le _ _ _ _ (fsTbl_post_nodes_le4 _) _).trans (by rw [hReN])
  have hL : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt) Γ t),
      compLitW (Comp.inlR _ (padRestL ℓ Pt (FsPubG Pt ℓ) fsCov)
        (liftC (fsaeadPubTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIfaceR ℓ Pt w hw0)) (reSampC f c))) ≤ 3 * compLitW c := fun c => by
    rw [compLitW_inlR_eq]; exact (compLitW_liftC_le _ _ _ _ (fsTbl_post_litW_zero _) _).trans (by rw [compLitW_reSampC])
  have hNI : compNodes RL.init ≤ 32 * (5 + compNodes Rbase.init) :=
    (hN (dynFsPubRed (Pt := Pt) ℓ C encT).init).trans (by dsimp only [dynFsPubRed, prependIdsRed, Rbase]; simp only [compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega)
  have hNH : compNodes RL.handle ≤ 32 * compNodes Rbase.handle := hN (dynFsPubRed (Pt := Pt) ℓ C encT).handle
  have hNF : compNodes RL.finish ≤ 32 * compNodes Rbase.finish := hN (dynFsPubRed (Pt := Pt) ℓ C encT).finish
  have hLI : compLitW RL.init ≤ 3 * compLitW Rbase.init :=
    (hL (dynFsPubRed (Pt := Pt) ℓ C encT).init).trans (by dsimp only [dynFsPubRed, prependIdsRed, Rbase]; simp only [compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega)
  have hLH : compLitW RL.handle ≤ 3 * compLitW Rbase.handle := hL (dynFsPubRed (Pt := Pt) ℓ C encT).handle
  have hLF : compLitW RL.finish ≤ 3 * compLitW Rbase.finish := hL (dynFsPubRed (Pt := Pt) ℓ C encT).finish
  exact ⟨by omega, by omega⟩

/-! ## §4. Master 1-stage / 2-stage static-cap closers & `dynFsCompiledReds_static` -/

private theorem exprOpW_le_nodes_of_ops {S : Sig} {O : Ops S} {opW : O.Op → ℕ} {Wop : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps (fun o => opW o ≤ Wop) e → exprOpW opW e ≤ Wop * exprNodes e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => by simp only [exprOpW, exprNodes]; omega
  | _, _, .op _ a, h => by have := exprOpW_le_nodes_of_ops a h.2; have : opW _ ≤ Wop := h.1; simp only [exprOpW, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h
  | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => by
      have := exprOpW_le_nodes_of_ops a h; simp only [exprOpW, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h
  | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h => by
      have := exprOpW_le_nodes_of_ops a h.1; have := exprOpW_le_nodes_of_ops b h.2; simp only [exprOpW, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      have := exprOpW_le_nodes_of_ops a h.1; have := exprOpW_le_nodes_of_ops b h.2.1; have := exprOpW_le_nodes_of_ops c h.2.2; simp only [exprOpW, exprNodes, Nat.mul_add, Nat.mul_one]; omega

private theorem compOpW_le_nodes_of_ops {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {opW : O.Op → ℕ} {Wop : ℕ} : ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), CompOps (fun o => opW o ≤ Wop) cm →
    compOpW opW cm ≤ Wop * compNodes cm
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => by have := exprOpW_le_nodes_of_ops e h; simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .bind c k, h => by have := compOpW_le_nodes_of_ops c h.1; have := compOpW_le_nodes_of_ops k h.2; simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => by
      have := exprOpW_le_nodes_of_ops b h.1; have := compOpW_le_nodes_of_ops c h.2.1; have := compOpW_le_nodes_of_ops d h.2.2; simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h => by
      have := exprOpW_le_nodes_of_ops e h.1; have := compOpW_le_nodes_of_ops b h.2; simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .consumeFirstM _ l p mk, h => by
      have := exprOpW_le_nodes_of_ops l h.1; have := compOpW_le_nodes_of_ops p h.2.1; have := exprOpW_le_nodes_of_ops mk h.2.2; simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .foldM _ l z f, h => by
      have := exprOpW_le_nodes_of_ops l h.1; have := exprOpW_le_nodes_of_ops z h.2.1; have := compOpW_le_nodes_of_ops f h.2.2; simp only [compOpW, compNodes, Nat.mul_add, Nat.mul_one]; omega

private theorem compileComp_asm_clamp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : ℕ) (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (U : I.Tag → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), QueriesIn (fun g => U g = true) cm →
    compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm = compLen E (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode) cm ∧
    compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm = compileComp w E (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode) cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ => ⟨rfl, rfl⟩
  | _, _, .query g _, h => by have hU : U g = true := h; dsimp only [compLen, compileComp.compLen, compileComp, asmExtCodeC, mkExtCodeC, clampQueryCode]; simp only [hU, ↓reduceIte, and_self]
  | _, _, .bind c k, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U c h.1; obtain ⟨hl2, hc2⟩ := compileComp_asm_clamp_eq w E sc qc U k h.2
      dsimp only [compLen] at hl1 hl2; exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1, hl2], by dsimp only [compileComp]; rw [hl1, hl2, hc1, hc2]⟩
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U c h.1; obtain ⟨hl2, hc2⟩ := compileComp_asm_clamp_eq w E sc qc U d h.2
      dsimp only [compLen] at hl1 hl2; exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1, hl2]; rfl, by dsimp only [compileComp]; rw [hl1, hl2, hc1, hc2]; rfl⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U b h; dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1]; rfl, by dsimp only [compileComp]; rw [hl1, hc1]; rfl⟩

private theorem fs_phase_caps {ℓ w Wop N : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (hN15 : 15 ≤ N) (hwN : w ≤ N) (hNbig2 : 5700 + 4225 * 562037024 ≤ N) (h42_193 : 2 ^ 42 + 16 + N < 2 ^ 193)
    (hER : ExtR 7 E) (hEL : ExtL 4225 E) (hEW : ExtWOp N (fsOpW_K ℓ Pt) E)
    (hECW : ExtWC N EC) (hECL : ExtLC 4225 EC) (hECR : ExtRC 32 EC)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (pc : PhaseCode) (cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t)
    (hpc : PCCaps N 5700 pc) (hdst : pc.dst = 4) (hnc : compNodes cm ≤ 562037024)
    (hOp : CompOps (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ Wop) cm) :
    (compilePhase w E EC pc cm).length ≤ 5700 + 4225 * compNodes cm + 1 ∧
    ramProgramBits (compilePhase w E EC pc cm) ≤ 28 * (5700 + 4225 * compNodes cm + 3) * 193 + 5 * (compLitW cm + Wop * compNodes cm) := by
  have hER32 : ExtR 32 E := ⟨fun K a b => (hER.findB K a b).trans (by omega), fun K a b => (hER.anyB K a b).trans (by omega), fun K a b => (hER.mapB K a b).trans (by omega), fun K a b c => (hER.foldrB K a b c).trans (by omega), fun o a => (hER.op o a).trans (by omega)⟩
  have hLen := compLen_le_nodes E EC (by decide) hEL hECL cm
  have hReq := compReq_le_nodes E EC (by decide) hER32 hECR cm
  obtain ⟨_, hws⟩ := compileComp_genW_op E EC hN15 hwN hEW hECW cm pc.offs pc.dst pc.pre.length hpc.2.2 (by rw [hdst]; omega) (by have := hpc.1; omega)
  have hplen : (compilePhase w E EC pc cm).length ≤ 5700 + 4225 * compNodes cm + 1 := by rw [compilePhase_length]; have := hpc.1; omega
  have hh : wideBits N (RAMInstr.halt pc.ptr pc.len) = 0 := by have := pc.ptr.isLt; have := pc.len.isLt; unfold wideBits; exact ite_eq_left (by simp only [fmax]; dsimp only [numRegs] at *; omega)
  have h0 : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl
  have hWop := compOpW_le_nodes_of_ops cm hOp
  have hbits : bits ((5700 + 4225 * compNodes cm + 1) + numRegs + N) ≤ 193 :=
    bits_le_of_lt_two_pow (by decide) (by have h42 : 5701 + 4225 * 562037024 ≤ 2 ^ 42 := (by norm_num); dsimp only [numRegs]; clear * - hnc h42 h42_193; omega)
  have hb := ramProgramBits_le_caps hplen (show wideSum N (compilePhase w E EC pc cm) ≤ compLitW cm + compOpW (fsOpW_K ℓ Pt) cm by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]; have := hpc.2.1; omega)
  exact ⟨hplen, hb.trans (Nat.add_le_add (Nat.mul_le_mul_left (28 * ((5700 + 4225 * compNodes cm + 1) + 2)) hbits) (Nat.mul_le_mul_left 5 (Nat.add_le_add_left hWop _)))⟩

private theorem compileFs2Stage_static_gen {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (hrInLen : sLayPtPlainLen rIn ≤ 3500)
    (sc : SampCode I) (hscW : SampW (2 ^ 192) sc) (hscL : SampL 4225 sc) (hscR : SampR 32 sc)
    (qc : QueryCode I) (U : I.Tag → Bool) (hQC : FsQCCaps U qc)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hOpWK : Red2Ops (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) RL) (hQueries : RedQueriesIn2 (fun g => U g = true) RL)
    (hSums : compNodes RL.init + compNodes RL.handlePre + compNodes RL.chDone + compNodes RL.resume + compNodes RL.handlePost + compNodes RL.finish ≤ 562037024 ∧
      compLitW RL.init + compLitW RL.handlePre + compLitW RL.chDone + compLitW RL.resume + compLitW RL.handlePost + compLitW RL.finish ≤ 210763776) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w); let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := fsRatchet2StageRC rIn hrIn w hw0 n q E EC RL; SessStaticOK2 (compileRed2B 35 w E EC RL rc) := by
  intro E EC rc; let N : ℕ := 2 ^ 192; have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := (by dsimp only [N]; norm_num)
  have hN512 : 512 ≤ N := (by dsimp only [N]; norm_num); have hPtN : ptBitsOf Pt ≤ N := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ N := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by dsimp only [N]; norm_num)
  obtain ⟨hFB, hHB, _, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  let qcC := clampQueryCode U qc; let EC_c : ExtCodeC (atomicFsOps ℓ Pt C encT) _ := asmExtCodeC sc qcC concreteCompMapCfmCode
  obtain ⟨hLI_eq, hCI_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.init hQueries.init
  obtain ⟨hLP_eq, hCP_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.handlePre hQueries.handlePre
  obtain ⟨hLC_eq, hCC_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.chDone hQueries.chDone
  obtain ⟨hLR_eq, hCR_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.resume hQueries.resume
  obtain ⟨hLO_eq, hCO_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.handlePost hQueries.handlePost
  obtain ⟨hLF_eq, hCF_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.finish hQueries.finish
  rw [show compileRed2B 35 w E EC RL rc = compileRed2B 35 w E EC_c RL rc by dsimp only [compileRed2B, compilePhase]; rw [hCI_eq, hCP_eq, hCC_eq, hCR_eq, hCO_eq, hCF_eq]]
  have hER := fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt)
  have hEL := fsEMF_extL hw64 (C_L := 4225) le_rfl C encT (ℓ := ℓ) (Pt := Pt)
  have hEW := fsEMF_extWOp_K hw64 hN15 hwN C encT (ℓ := ℓ) (Pt := Pt)
  have hECW : ExtWC N EC_c := asmExtWC sc qcC concreteCompMapCfmCode hN15 hscW hQC.qW (concreteCompMapCfmCode_W hN15)
  have hECL : ExtLC 4225 EC_c := asmExtLC sc qcC concreteCompMapCfmCode (by decide) hscL hQC.qL (concreteCompMapCfmCode_L (by decide))
  have hECR : ExtRC 32 EC_c := asmExtRC sc qcC concreteCompMapCfmCode (by decide) hscR hQC.qR_c (concreteCompMapCfmCode_R (by decide))
  obtain ⟨hnSum, hlSum⟩ := hSums
  have hNbig2 : 5700 + 4225 * 562037024 ≤ N := by dsimp only [N]; norm_num
  have h42_193 : 2 ^ 42 + 16 + N < 2 ^ 193 := by dsimp only [N]; norm_num
  have hLenBnd : ∀ {Γ t} (cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t), compLen E EC_c cm ≤ 4225 * compNodes cm :=
    fun cm => compLen_le_nodes E EC_c (by decide) hEL hECL cm
  obtain ⟨pI, pP, pC, pR, pO, pF⟩ := fsRatchet2StageRC_pcCaps (N := N) (q := q) rIn hrIn hrInLen hw0 hN15 hwN hN512 hPtN hℓN hFB hHB (by change 4 ≤ 2 ^ 192; norm_num) E EC RL
    (by rw [hLI_eq]; have := hLenBnd RL.init; dsimp only [EC_c, qcC] at this; clear * - this hnSum hNbig2; omega)
    (by rw [hLP_eq]; have := hLenBnd RL.handlePre; dsimp only [EC_c, qcC] at this; clear * - this hnSum hNbig2; omega)
    (by rw [hLC_eq]; have := hLenBnd RL.chDone; dsimp only [EC_c, qcC] at this; clear * - this hnSum hNbig2; omega)
    (by rw [hLR_eq]; have := hLenBnd RL.resume; dsimp only [EC_c, qcC] at this; clear * - this hnSum hNbig2; omega)
    (by rw [hLO_eq]; have := hLenBnd RL.handlePost; dsimp only [EC_c, qcC] at this; clear * - this hnSum hNbig2; omega)
    (by rw [hLF_eq]; have := hLenBnd RL.finish; dsimp only [EC_c, qcC] at this; clear * - this hnSum hNbig2; omega)
  have hPh := fun {Γ t} (pc : PhaseCode) (cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t) hpc hdst hnc hOp =>
    fs_phase_caps (Wop := 160000) E EC_c hN15 hwN hNbig2 h42_193 hER hEL hEW hECW hECL hECR pc cm hpc hdst hnc hOp
  obtain ⟨lI, bI⟩ := hPh rc.init RL.init pI rfl (by clear * - hnSum; omega) hOpWK.1
  obtain ⟨lP, bP⟩ := hPh rc.pre RL.handlePre pP rfl (by clear * - hnSum; omega) hOpWK.2.1
  obtain ⟨lC, bC⟩ := hPh rc.cd RL.chDone pC rfl (by clear * - hnSum; omega) hOpWK.2.2.1
  obtain ⟨lR, bR⟩ := hPh rc.res RL.resume pR rfl (by clear * - hnSum; omega) hOpWK.2.2.2.1
  obtain ⟨lO, bO⟩ := hPh rc.post RL.handlePost pO rfl (by clear * - hnSum; omega) hOpWK.2.2.2.2.1
  obtain ⟨lF, bF⟩ := hPh rc.fin RL.finish pF rfl (by clear * - hnSum; omega) hOpWK.2.2.2.2.2
  have hDescCap : 28 * (6 * 5703 + 4225 * 562037024) * 193 + 5 * (210763776 + 160000 * 562037024) ≤ 2 ^ 55 := by norm_num
  have hProgCap : 6 * 5701 + 4225 * 562037024 ≤ 2 ^ 42 := by norm_num
  exact ⟨by dsimp only [compileRed2B, mkTwoStage]; linarith only [bI, bP, bC, bR, bO, bF, hnSum, hlSum, hDescCap],
    by dsimp only [compileRed2B, mkTwoStage]; linarith only [lI, lP, lC, lR, lO, lF, hnSum, hProgCap]⟩

private theorem liftCoin2_opWK_and_queries {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) (hw0 : 0 < w) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) G Cd rIn .unit .bool .unit .unit .bool)
    (hOps : Red2Ops (fun o => fsCodeCapOpB o = true) R) :
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0) G Cd rIn .unit .bool .unit .unit .bool :=
      fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R)
    Red2Ops (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) RL ∧
    RedQueriesIn2 (I := fsCoinPadIfaceR ℓ Pt C encT w hw0) (fun g => fsSmallCoinTag g = true) RL :=
  liftFs2_opWK_and_queries hℓ (fsSampFn ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt)) (primEmbR (sessPrimSpec ℓ Pt))
    (padRestC ℓ Pt fsCov) (fsSmallCoinTag (hw0 := hw0)) (fun g => nomatch g)
    (fun o ho h => by rcases o with _ | (⟨⟩ | symOp); exact nomatch h; rfl; cases symOp with | hmacSha256Op _ => exact ho | _ => rfl) R hOps

private theorem compileFsCoin2_static {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (hscW : SampW (2 ^ 192) (fsCoinSampCode ℓ Pt C encT w hw0)) (hscL : SampL 4225 (fsCoinSampCode ℓ Pt C encT w hw0))
    (hscR : SampR 32 (fsCoinSampCode ℓ Pt C encT w hw0)) (hQC : FsQCCaps fsSmallCoinTag (fsCoinQC ℓ Pt C encT w hw0 n))
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (hOps : Red2Ops (fun o => fsCodeCapOpB o = true) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    (hs : (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext).size ≤ fig8SrcNodes) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw0) (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0) (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool :=
      fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    let rc := fsRatchet2StageRC (dynInTy (.prod BV256 BV256)) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ w hw0 n q E EC RL
    SessStaticOK2 (compileRed2B 35 w E EC RL rc) := by
  intro E EC RL rc
  have hInBV : sLayPtPlainLen (dynInTy (BV256 (ℓ := ℓ) (Pt := Pt) |>.prod BV256)) ≤ 3500 := by
    dsimp only [dynInTy, IdsT, IdKey, BV256, sLayPtPlainLen, aSortDesLen]; omega
  obtain ⟨hOpWK, hQIn⟩ := liftCoin2_opWK_and_queries hℓ hw0 (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext) hOps
  have hSums := elimDynRed2_fs_lifted_sums (fsSampFn ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt)) (primEmbR (sessPrimSpec ℓ Pt)) (padRestC ℓ Pt fsCov) hs
  exact compileFs2Stage_static_gen C encT hw0 hWin hℓ hW hPt (dynInTy (.prod BV256 BV256)) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ hInBV
    (fsCoinSampCode ℓ Pt C encT w hw0) hscW hscL hscR (fsCoinQC ℓ Pt C encT w hw0 n) fsSmallCoinTag hQC RL hOpWK hQIn hSums

private theorem compileFsAdv2_static {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ιW : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    (hJ : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0))
    (qc : QueryCode (fsPadIface ℓ Pt C encT W (reSampI J f))) (hQC : FsQCCaps fsPadSmallTag qc)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
    (hOps : Red2Ops (fun o => fsCodeCapOpB o = true) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    (hs : (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext).size ≤ fig8SrcNodes) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w); let sc := fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W (reSampI J f)) (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (dynInTy .unit) .unit .bool .unit .unit .bool :=
      fsLiftRest2 ℓ Pt C encT W (reSampI J f) (reSampR2 f (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    let rc := fsRatchet2StageRC (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ w hw0 n q E EC RL
    SessStaticOK2 (compileRed2B 35 w E EC RL rc) := by
  intro E sc EC RL rc
  have hcap : wordCap w ≤ 2 ^ 192 := by dsimp only [wordCap]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  obtain ⟨hOpWK, hQIn⟩ : Red2Ops (fun o => fsOpW_K ℓ Pt (C := C) (encT := encT) o ≤ 160000) RL ∧ RedQueriesIn2 (I := fsPadIface ℓ Pt C encT W (reSampI J f)) (fun g => fsPadSmallTag g = true) RL :=
    liftFs2_opWK_and_queries hℓ f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (TEmbed.primL (sessPrimSpec ℓ Pt) W) (padRestL ℓ Pt W fsCov) fsPadSmallTag (fun _ => rfl)
      (fun o ho h => by rcases o with _ | (⟨⟩ | symOp); exact nomatch h; rfl; cases symOp with | hmacSha256Op _ => exact ho | _ => rfl) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext) hOps
  have hSums : compNodes RL.init + compNodes RL.handlePre + compNodes RL.chDone + compNodes RL.resume + compNodes RL.handlePost + compNodes RL.finish ≤ 562037024 ∧
      compLitW RL.init + compLitW RL.handlePre + compLitW RL.chDone + compLitW RL.resume + compLitW RL.handlePost + compLitW RL.finish ≤ 210763776 :=
    elimDynRed2_fs_lifted_sums f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (TEmbed.primL (sessPrimSpec ℓ Pt) W) (padRestL ℓ Pt W fsCov) hs
  exact compileFs2Stage_static_gen C encT hw0 hWin hℓ hW hPt (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
    (by dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega)
    sc (fsAdvSampCode_W ℓ Pt C encT W (J := reSampI J f) hw0 (by norm_num) hcap (by norm_num) hJ)
    (fsAdvSampCode_L ℓ Pt C encT W (J := reSampI J f) (by have := hWin.1; omega) (by decide) hJ)
    (fsAdvSampCode_R ℓ Pt C encT W (J := reSampI J f) hw0 (C_R := 32) (by decide) hJ) qc fsPadSmallTag hQC RL hOpWK hQIn hSums

private theorem compileFsAdv1_static {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (_hPt : ptBitsOf Pt ≤ 512)
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    (hJ : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0))
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (hER : ExtR 7 E) (hEL : ExtL 4225 E) (hEW : ExtWOp (2 ^ 192) (fsOpW_K ℓ Pt) E)
    (qc : QueryCode (fsPadIface ℓ Pt C encT W (reSampI J f))) (hQC : FsQCCaps fsPadSmallTag qc)
    (cc : CodecCode (atomicSig ℓ Pt)) (hccS : CodecSmall cc (2 ^ 192)) (hDesLe : ∀ t, cc.desLen t ≤ 3600) (hSerLe : ∀ t, cc.serLen t ≤ 2000) (xM : ℕ)
    (R₀ : CostedReduction (atomicFsOps ℓ Pt C encT) J G Cd (dynInTy .unit) .unit .bool .bool) (hPre : RedOps fsPreSmall R₀)
    (hSums : let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀); compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧ compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776) :
    let RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W (reSampI J f)) G Cd (dynInTy .unit) .unit .bool .bool := fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀)
    let sc := fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ; let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xM xM xM; SessStaticOK (compileRedB 35 w E EC RL rc) := by
  intro RL sc EC rc; let N : ℕ := 2 ^ 192; have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num); have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hcap : wordCap w ≤ N := by dsimp only [wordCap, N]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  obtain ⟨hFB, hHB, _, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  obtain ⟨hSmall, hOps⟩ := fsLiftRest1_reSampR_small_and_ops f R₀ hPre
  let qcC := clampQueryCode fsPadSmallTag qc; let EC_c : ExtCodeC (atomicFsOps ℓ Pt C encT) _ := asmExtCodeC sc qcC concreteCompMapCfmCode
  obtain ⟨hLI_eq, hCI_eq⟩ := compileComp_asm_clamp_eq w E sc qc fsPadSmallTag RL.init hSmall.init
  obtain ⟨hLH_eq, hCH_eq⟩ := compileComp_asm_clamp_eq w E sc qc fsPadSmallTag RL.handle hSmall.handle
  obtain ⟨hLF_eq, hCF_eq⟩ := compileComp_asm_clamp_eq w E sc qc fsPadSmallTag RL.finish hSmall.finish
  rw [show compileRedB 35 w E EC RL rc = compileRedB 35 w E EC_c RL rc by dsimp only [compileRedB, compilePhase]; rw [hCI_eq, hCH_eq, hCF_eq]]
  have hECW : ExtWC N EC_c := asmExtWC sc qcC concreteCompMapCfmCode hN15 (fsAdvSampCode_W ℓ Pt C encT W hw0 (by omega) hcap hN512 hJ) hQC.qW (concreteCompMapCfmCode_W hN15)
  have hECL : ExtLC 4225 EC_c := asmExtLC sc qcC concreteCompMapCfmCode (by decide) (fsAdvSampCode_L ℓ Pt C encT W (by omega) (by decide) hJ) hQC.qL (concreteCompMapCfmCode_L (by decide))
  have hECR : ExtRC 32 EC_c := asmExtRC sc qcC concreteCompMapCfmCode (by decide) (fsAdvSampCode_R ℓ Pt C encT W hw0 (by decide) hJ) hQC.qR_c (concreteCompMapCfmCode_R (by decide))
  have hLenBnd : ∀ {Γ t} (cm : Comp (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W (reSampI J f)) Γ t), compLen E EC_c cm ≤ 4225 * compNodes cm :=
    fun cm => compLen_le_nodes E EC_c (by decide) hEL hECL cm
  obtain ⟨hnSum, hlSum⟩ : compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧ compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776 := hSums
  have hNbig2 : 5700 + 4225 * 562037024 ≤ N := by dsimp only [N]; norm_num
  have h42_193 : 2 ^ 42 + 16 + N < 2 ^ 193 := by dsimp only [N]; norm_num
  have hpcCaps := nativeRC_pcCaps (N := N) (cP := 5700) (dst := fsDst) (xI := xM) (xS := xM) (xF := xM) hN15 E EC RL cc hccS hFB hHB (by change 4 ≤ 2 ^ 192; norm_num)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; omega) (by have := hDesLe Cd.Q; have := hSerLe Cd.R; omega) (by have := hDesLe .bool; have := hSerLe .bool; omega)
    (by have h1 := hDesLe (dynInTy .unit); have h2 := hSerLe .unit; rw [hLI_eq]; have h3 := hLenBnd RL.init; dsimp only [EC_c, qcC] at h3; clear * - h1 h2 h3 hnSum hNbig2; omega)
    (by have h1 := hDesLe Cd.Q; have h2 := hSerLe Cd.R; rw [hLH_eq]; have h3 := hLenBnd RL.handle; dsimp only [EC_c, qcC] at h3; clear * - h1 h2 h3 hnSum hNbig2; omega)
    (by have h1 := hDesLe .bool; have h2 := hSerLe .bool; rw [hLF_eq]; have h3 := hLenBnd RL.finish; dsimp only [EC_c, qcC] at h3; clear * - h1 h2 h3 hnSum hNbig2; omega)
  have hPh := fun {Γ t} (pc : PhaseCode) (cm : Comp (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W (reSampI J f)) Γ t) hpc hdst hnc hOp =>
    fs_phase_caps (Wop := 140000) E EC_c hN15 hwN hNbig2 h42_193 hER hEL hEW hECW hECL hECR pc cm hpc hdst hnc hOp
  obtain ⟨lI, bI⟩ := hPh rc.init RL.init (hpcCaps rc.init (by simp [rc, fsDst])) rfl (by clear * - hnSum; omega) hOps.1
  obtain ⟨lS, bS⟩ := hPh rc.step RL.handle (hpcCaps rc.step (by simp [rc, fsDst])) rfl (by clear * - hnSum; omega) hOps.2.1
  obtain ⟨lF, bF⟩ := hPh rc.fin RL.finish (hpcCaps rc.fin (by simp [rc, fsDst])) rfl (by clear * - hnSum; omega) hOps.2.2
  have hDescCap : 28 * (3 * 5703 + 4225 * 562037024) * 193 + 5 * (210763776 + 140000 * 562037024) ≤ 2 ^ 55 := by norm_num
  have hProgCap : 3 * 5701 + 4225 * 562037024 ≤ 2 ^ 42 := by norm_num
  exact ⟨by dsimp only [compileRedB, mkTransducer]; linarith only [bI, bS, bF, hnSum, hlSum, hDescCap],
    by dsimp only [compileRedB, mkTransducer]; linarith only [lI, lS, lF, hnSum, hProgCap]⟩

private theorem compileFsAdv1Dyn_static {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    (hJ : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0))
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (hER : ExtR 7 E) (hEL : ExtL 4225 E) (hEW : ExtWOp (2 ^ 192) (fsOpW_K ℓ Pt) E)
    (qc : QueryCode (fsPadIface ℓ Pt C encT W (reSampI J f))) (hQC : FsQCCaps fsPadSmallTag qc)
    (cc : CodecCode (atomicSig ℓ Pt)) (hccS : CodecSmall cc (2 ^ 192)) (hDesLe : ∀ t, cc.desLen t ≤ 3600) (hSerLe : ∀ t, cc.serLen t ≤ 2000) (xM : ℕ)
    (R_ext : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd .unit .unit .bool .bool)
    (hPre : RedOps fsPreSmall (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
    (hs : (instDynRed (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext).size ≤ fig8SrcNodes) :
    let RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W (reSampI J f)) G Cd (dynInTy .unit) .unit .bool .bool :=
      fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
    let sc := fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ; let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xM xM xM; SessStaticOK (compileRedB 35 w E EC RL rc) :=
  compileFsAdv1_static C encT hw0 hWin hℓ hW hPt W f hJ E hER hEL hEW qc hQC cc hccS hDesLe hSerLe xM
    (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext) hPre (elimDynRed_fs_lifted_sums W f hs)

private theorem guard2_size_le {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn : Ty S} {P : Prop} [Decidable P] {B : ℕ}
    {R : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool}
    {dR : Expr O [] Cd.R} (hB : bits B ≤ 192) (hdR : dR.size ≤ 20) (hR : P → R.size ≤ reductionSizeBudget + 4096 * bits B) :
    (guardTwoStageRed P R .unit dR .unit (.bool false)).size ≤ fig8SrcNodes := by
  unfold guardTwoStageRed; split_ifs with h
  · exact (hR h).trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega)
  · dsimp only [dummyTwoStageRed, TwoStageCostedReduction.size, Comp.size, Expr.wkClosed, Expr.size, fig8SrcNodes]
    have hwk : ∀ {Γ Δ} (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u) {t} (e : Expr O Γ t), (e.renameM ξ).size = e.size := by
      intro Γ Δ ξ t e; induction e <;> simp [Expr.renameM, Expr.size, *]
    repeat rw [hwk]
    dsimp only [Expr.size]; omega

private theorem if1_size_le {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ}
    {Cd : GameCodec S G} {P : Prop} [Decidable P] {B : ℕ}
    {R R_dflt : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hB : bits B ≤ 192) (hD : R_dflt.size ≤ 50) (hR : P → R.size ≤ reductionSizeBudget + 4096 * bits B) :
    (if P then R else R_dflt).size ≤ fig8SrcNodes := by
  split_ifs with h
  · exact (hR h).trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega)
  · dsimp only [fig8SrcNodes]; omega

/-- **All 9 / 9 `fs` static code-size caps (`SessStaticOK` / `SessStaticOK2`)** of
`dynFsCompiledReds`, under the headline-dischargeable session premises `RAMWordWindow w`,
`ℓ < 10 ^ 6`, `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, and `ptBitsOf Pt ≤ 512`. -/
theorem dynFsCompiledReds_static {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    let F := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    SessStaticOK F.pubRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK2 (F.prgRedZero m)) ∧
    (∀ la : Bool, SessStaticOK2 (F.multiRed la)) ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK (F.slotSaltRed m)) ∧
    SessStaticOK F.lSaltRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK (F.slotWireRed m)) ∧
    SessStaticOK F.lWireRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK2 (F.prgRedAuth m)) ∧
    (∀ la : Bool, SessStaticOK2 (F.multiRedAuth la)) := by
  intro F
  have hw64 : 64 ≤ w := hWin.1; have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have hN15 : 15 ≤ 2 ^ 192 := (by norm_num); have hN512 : 512 ≤ 2 ^ 192 := (by norm_num)
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, _, _, _, _, hBitsRCB, hAdaptBits⟩ := fs_hWidth_caps hWin hℓ hW
  have hER_full := fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt)
  have hEL_full := fsEMF_extL hw64 (C_L := 4225) le_rfl C encT (ℓ := ℓ) (Pt := Pt)
  have hEW_full := fsEMF_extWOp_K hw64 hN15 hwN C encT (ℓ := ℓ) (Pt := Pt)
  have hER_wire := fsEMF0_extR7 hw64 C encT (ℓ := ℓ) (Pt := Pt)
  have hEL_wire := fsEMF0_extL hw64 (C_L := 4225) le_rfl C encT (ℓ := ℓ) (Pt := Pt)
  have hEW_wire := fsEMF0_extWOp_K hw64 hN15 hwN C encT (ℓ := ℓ) (Pt := Pt)
  have hcap : wordCap w ≤ 2 ^ 192 := by dsimp only [wordCap]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  have hQCPub := fsaeadPubQC_caps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hQCSlot := slotOtccaQC_caps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hQCSalt := saltPrfQC_caps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hQCWire := wireOtccaQC_caps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hQCCoin := fsCoinQC_caps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  obtain ⟨hccPubS, hccPubD, hccPubR⟩ := dynFsPubCC_caps hw0 hwN hN512 hPtN hℓN (Pt := Pt) (n := n) (q := q)
  obtain ⟨hccSlotS, hccSlotD, hccSlotR⟩ := dynFsSlotCC_caps hw0 hwN hN512 hPtN hℓN (Pt := Pt) (n := n) (q := q)
  have hscCoinW := fsCoinSampCode_W ℓ Pt C encT hw0 (by norm_num) hcap (by norm_num)
  have hscCoinL : SampL 4225 (fsCoinSampCode ℓ Pt C encT w hw0) := fsCoinSampCode_L ℓ Pt C encT (hw0 := hw0) (by omega) (by decide)
  have hscCoinR := fsCoinSampCode_R ℓ Pt C encT hw0 (C_R := 32) (by decide)
  refine ⟨?_, fun m _ => ?_, fun la => ?_, fun m _ => ?_, ?_, fun m _ => ?_, ?_, fun m _ => ?_, fun la => ?_⟩
  · dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile, fsaeadPubTargetIfaceR]
    exact compileFsAdv1_static C encT hw0 hWin hℓ hW hPt (FsPubG Pt ℓ) (J := fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) hER_full hEL_full hEW_full (fsaeadPubQC ℓ Pt C encT w hw0 n q) hQCPub
      (dynFsPubCC ℓ Pt w hw0 n q) hccPubS hccPubD hccPubR (fsPubXMax ℓ n q) (dynFsPubRed (Pt := Pt) ℓ C encT)
      (dynFsPubRed_fsPreSmall (Pt := Pt) C encT) (dynFsPubRed_lifted_sums C encT hw0 hℓ)
  · dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsCoin2CodeR.compile, dynFsPrgRedZero]
    exact compileFsCoin2_static C encT hw0 hWin hℓ hW hPt hscCoinW hscCoinL hscCoinR hQCCoin (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m)
      (dynFs2_guard_capOps _ (R₀ := Computational.Proofs.ReductionDsl.FsAtomicBundles.fsPrgRedZeroAtomic C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q) m)
        (dynFsPrgRedZeroExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) m) prgZero_red2Ops_cap)
      (by rw [dynFsPrgRedZeroExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) m]; dsimp only [fsCostedRedsInst]; exact guard2_size_le hBitsRCB (by dsimp only [Expr.size]; omega) fun hc => (fsPrgRedZeroAtomic_bounds (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) hc.1 (fsQ q) 0 m hc.2).2.1)
  · dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv2Code.compile, slotOtccaTargetIfaceR, dynFsMultiRed]
    exact compileFsAdv2_static C encT hw0 hWin hℓ hW hPt (SlotG Pt ℓ) (J := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (slotOtccaQC ℓ Pt C encT w hw0 n) hQCSlot (dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la)
      (dynFs2_guard_capOps _ (R₀ := Computational.Proofs.ReductionDsl.FsAtomicBundles.fsMultiRedAtomic C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q) la)
        (dynFsMultiRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) la) multi_red2Ops_cap)
      (by rw [dynFsMultiRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) la]; dsimp only [fsCostedRedsInst]; exact guard2_size_le hBitsRCB (by dsimp only [Expr.size]; omega) fun h => (fsMultiRedAtomic_bounds (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) h (fsQ q) 0 la).2.1)
  · dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile, slotOtccaTargetIfaceR, dynFsSlotSaltRed]
    exact compileFsAdv1Dyn_static C encT hw0 hWin hℓ hW hPt (SlotG Pt ℓ) (J := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) hER_full hEL_full hEW_full (slotOtccaQC ℓ Pt C encT w hw0 n) hQCSlot
      (dynFsSlotCC ℓ Pt w hw0 n q) hccSlotS hccSlotD hccSlotR (fsOtherXMax ℓ n q) (dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m) (dynFsSlotSaltRed_fsPreSmall (Pt := Pt) C encT)
      (by rw [dynFsSlotSaltRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) m]; dsimp only [fsCostedRedsInst]; exact if1_size_le hAdaptBits (by dsimp only [fsCostedRedsBoundedWitness, CostedReduction.size, Comp.size, Expr.size]; omega) fun hc => (fsSlotSaltRedAtomic_bounds (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) hc.1 (fsQ q) 0 m hc.2).2.1)
  · dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile, saltPrfTargetIfaceR, dynFsLSaltRed]
    exact compileFsAdv1Dyn_static C encT hw0 hWin hℓ hW hPt SaltPrfG (J := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) hER_full hEL_full hEW_full (saltPrfQC ℓ Pt C encT w hw0 n) hQCSalt
      (dynFsSlotCC ℓ Pt w hw0 n q) hccSlotS hccSlotD hccSlotR (fsOtherXMax ℓ n q) (dynFsLSaltRedExt (Pt := Pt) ℓ C encT) (dynFsLSaltRed_fsPreSmall (Pt := Pt) C encT)
      (by rw [dynFsLSaltRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q)]; dsimp only [fsCostedRedsInst]; simp only [hℓ, ↓reduceIte]; exact (fsLSaltRedAtomic_bounds (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) hℓ (fsQ q) 0).2.1.trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega))
  · dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile, slotOtccaTargetIfaceR, dynFsSlotWireRed]
    exact compileFsAdv1Dyn_static C encT hw0 hWin hℓ hW hPt (SlotG Pt ℓ) (J := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) hER_full hEL_full hEW_full (slotOtccaQC ℓ Pt C encT w hw0 n) hQCSlot
      (dynFsSlotCC ℓ Pt w hw0 n q) hccSlotS hccSlotD hccSlotR (fsOtherXMax ℓ n q) (dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m) (dynFsSlotWireRed_fsPreSmall (Pt := Pt) C encT)
      (by rw [dynFsSlotWireRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) m]; dsimp only [fsCostedRedsInst]; exact if1_size_le hAdaptBits (by dsimp only [fsCostedRedsBoundedWitness, CostedReduction.size, Comp.size, Expr.size]; omega) fun hc => (fsSlotWireRedAtomic_bounds (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) hc.1 (fsQ q) 0 m hc.2).2.1)
  · dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile, wireOtccaTargetIfaceR, dynFsLWireRed]
    exact compileFsAdv1Dyn_static C encT hw0 hWin hℓ hW hPt (WireG ℓ) (J := wireOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (fsEMF0 ℓ Pt C encT w) hER_wire hEL_wire hEW_wire (wireOtccaQC ℓ Pt C encT w hw0 n) hQCWire
      (dynFsSlotCC ℓ Pt w hw0 n q) hccSlotS hccSlotD hccSlotR (fsOtherXMax ℓ n q) (dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q)) (dynFsLWireRed_fsPreSmall (Pt := Pt) C encT)
      (by rw [dynFsLWireRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q)]; dsimp only [fsCostedRedsInst]; simp only [hℓ, ↓reduceIte]; exact (fsLWireRedAtomic_bounds (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) hℓ (fsQ q) 0).2.1.trans (by dsimp only [reductionSizeBudget, fig8SrcNodes]; omega))
  · dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsCoin2CodeR.compile, dynFsPrgRedAuth]
    exact compileFsCoin2_static C encT hw0 hWin hℓ hW hPt hscCoinW hscCoinL hscCoinR hQCCoin (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m)
      (dynFs2_guard_capOps _ (R₀ := Computational.Proofs.ReductionDsl.FsAtomicBundles.fsPrgRedAuthAtomic C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q) m)
        (dynFsPrgRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) m) prgZero_red2Ops_cap)
      (by rw [dynFsPrgRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) m]; dsimp only [fsCostedRedsInst]; exact guard2_size_le hBitsRCB (by dsimp only [Expr.size]; omega) fun hc => (fsPrgRedAuthAtomic_bounds (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) hc.1 (fsQ q) 0 m hc.2).2.1)
  · dsimp only [F, dynFsCompiledReds, dynFsCompileCodeInst, FsAdv2Code.compile, slotOtccaTargetIfaceR, dynFsMultiRedAuth]
    exact compileFsAdv2_static C encT hw0 hWin hℓ hW hPt (SlotG Pt ℓ) (J := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      (slotOtccaQC ℓ Pt C encT w hw0 n) hQCSlot (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la)
      (dynFs2_guard_capOps _ (R₀ := Computational.Proofs.ReductionDsl.FsAtomicBundles.fsMultiRedAuthAtomic C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q) la)
        (dynFsMultiRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) la) multi_red2Ops_cap)
      (by rw [dynFsMultiRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey (fsQ q) la]; dsimp only [fsCostedRedsInst]; exact guard2_size_le hBitsRCB (by dsimp only [Expr.size]; omega) fun h => (fsMultiRedAuthAtomic_bounds (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) h (fsQ q) 0 la).2.1)

end Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
