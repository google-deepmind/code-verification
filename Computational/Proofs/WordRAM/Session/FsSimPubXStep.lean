/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstAdv1SimRW appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsCompileCodeInst, fsWF_pub, fsWF_slot, sessionClassesAbs appear in public theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSimPubXQ
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LiftCompilePad
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.ReductionDsl.OpQuerySess

/-!
# Per-Step Extra-Time Bound for the `pubRed` 1-Stage FS Simulation (`Session/FsSimPubXStep`, C6B)

**Not trusted.** Building blocks for the `pubRed` instance of `FsInstAdv1SimRW` (SESS-FS-1):
`pub_xStep` bounds the exact extra time `exactX` of one lifted `pubRed` handle step by
`fsPubXMax ℓ n q` (via `FsSimPubXQ.pubQC_XQ_le`), `pubHandle_cost` bounds the handle's DSL cost,
and `advDflt_congr_heq` transports a function of an `advDflt` answer along an index equality
(used for the `hdflt` conjunct). The assembly `pubRed_instSimRW` itself lands separately.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.HKDF (DerivedMessageKeys)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessage aesCbcDecrypt
  aesCbcEncrypt computeMac currentVersion macLength maxForwardJumps serializeContent)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lPubOf lWire)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SessPrimArgs SlotG WireG advDflt advWire fsQ
  gameOf sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt fsSlotCount)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMMacros
  RAMSnapshot RAMWidthOK RAMWordWindow WireCodec packBits)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (AtomicPureOp AtomicSort AtomicSymOp B BV128 BV256 Comp CostedReduction Env Expr
  FSAEADTag GameCodec IdKey Iface OTCCATag Ops PK PlainT PtT Sig Ty U32 U64 U8 Var atomicFsOps
  atomicPureOps atomicSig derivedMsgKeysT fig8HdrT fig8PubAdT fig8PubAdV fsRecvStOfV fsRecvStT
  fsRecvStV fsRrDec fsRrT fsSendStOfV fsSendStT fsSendStV fsaeadPubCodec fsaeadPubTargetIface lctOfV
  lctT lctV lpubOfV lpubT lpubV salt32OfV salt32V saltPrfTargetIface signalParsedT slotAdOfV
  slotAdT slotAdV slotOtccaCodec slotOtccaTargetIface wireOtccaTargetIface wireSaltCtOfV
  wireSaltCtT wireSaltCtV wireSignalHdrOfV wireSignalHdrT wireSignalHdrV)
open SessionPrim (SessOp instBitCodecSessCod instInhabitedSessCod sessPrimImpl sessPrimSpec symEval)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bitVec lawfulBitCodec_bool lawfulBitCodec_unit)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLSaltRedAtomic
  fsLWireRedAtomic fsPubRedAtomic fsSlotSaltRedAtomic fsSlotWireRedAtomic lSaltMacroBundle
  lWireMacroBundle pubMacroBundle slotSwMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureExpr
  compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr
  eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 fitPlainExpr idKeyLitExpr
  lHeaderExpr lIdsExpr lPubOfExpr lPubOfExpr_eval opPtEncPk opPure opSym optBytesEqExpr
  optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl SampQTbl TEmbed
  guardQ liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl symIn symOut symOutInv symOutInv_symOut
  symOut_symOutInv)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueriesIn.mono queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compMFTbl compMFTbl_OK compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1 RedHolesRB compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra exprReq loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_bind_subset gsupp_pure_subset
  gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (withInlineE_extR withInlineE_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs opFitsK regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (redQueriesIn_inlRed)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK Repr_valFitsW regX)
open Computational.Proofs.WordRAM.Compile.Interface (Repr regFp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encodeList_const_length
  encode_vector_const_length)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (
  lawful_libsignalMsgPublicPart lawful_publicKey)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm saltPrfCod_adm
  sessCodIn sessCodLay_layEnc sessCodTy slotOtccaCod_adm wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf ptBitsOf_spec
  sLayPt sLayPt_layEnc sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_bits flatSer_time_le
  flatTimeConst fsaeadPubChalSer fsaeadPubChalSer_bits_inr regQ_ge13 saltPrfChalSer
  saltPrfChalSer_bits_inr sessDomSer slotOtccaChalSer slotOtccaChalSer_bits_inr symOpDomSer tyFlat
  tyFlat_noTbl valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Session.ClassesInst (Classes.inter qbClasses)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code fsCovAdv fsLiftRest1 fsPadIface
  fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsDst fsFB fsHB
  fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubCC fsPubTD fsPubTS fsPubXMax
  fsSlotAnsCap fsSlotCC fsWF_pub fsWF_slot fsWireAnsCap fsaeadPubQC saltPrfQC
  serNatOKP_of_nwTSerCode slotOtccaQC wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsCongrInst (fsWF_pub_default fsWF_slot_default
  natLeavesLt_mono valFitsW_of_sLay_fits)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsEMF fsEMF0 fsEMF0_extR
  fsEMF0_opTableOKSize fsOpB fsOpB0 lWireAd66)
open Computational.Proofs.WordRAM.Session.FsLiftCost (pubRed_hcost)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI assoc6Val assoc6Val_fsPubQLOfQ
  flatNSer flatNSer_bits fsCrOptTSer fsPubQL fsPubQLOfQ fsPubQL_adm fsPubQL_layEnc fsPubRTSer
  fsPubRTSer_bits_arm0 fsPubRTSer_bits_arm1 fsPubRTSer_bits_arm2 fsPubRTSer_bits_arm3 fsRecvStTSer
  listTimeSum ofNSerI oneStageGameCodecCode slotQ_adm slotQ_layEnc slotRTSer slotRTSer_bits_inl
  slotRTSer_bits_inr tserList tserOpt tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn fsaeadPubTargetIfaceR
  fsaeadPubWireSurjR saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR
  wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimBase (flatDesConst fsCovPrimAns fsEMF0_extOKOn_false
  fsEMF_extOKOn_false fsPubPadA fsSaltPadA fsSlotPadA fsWirePadA fsaeadPub_ans_layEnc padDomCodec
  padPairCodec phaseDesAssoc6Code_desOK_flat phaseDesCode_desOK_flat saltPrf_ans_layEnc
  slotOtcca_ans_layEnc valFitsW_of_fsPubPadA valFitsW_of_fsSaltPadA valFitsW_of_fsSlotPadA
  valFitsW_of_fsWirePadA wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsPubAnsCap
  fits_fsSlotAnsCap fits_fsWireAnsCap lSaltRed_gen_session lWireRed_gen_session pubRed_gen_session
  slotSaltRed_gen_session slotWireRed_gen_session)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstAdv1SimRW)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij saltPrfWireBij
  slotOtccaWireBij wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fsQueryFit
  queryFitClasses sessQueryMaxFs sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sessSendMaxFs
  sessSendMaxSlot sessionClassesAbs slotQueryFit)
open Computational.Proofs.WordRAM.Session.LinkInst (natFitClasses sessionClasses)
open Computational.Proofs.WordRAM.Session.MapsCongr (wireGameFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs (encode_lPubOf_le_encode_lct)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length encode_pk_length)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)

open Computational.Proofs.WordRAM.Session.FsSim1Inst (lPubOfExpr_fits_and_x liftE_of_qFree
  qFree_of_exprOps valFitsW_fsPubQenc)
open Computational.Proofs.WordRAM.Session.FsSimPubXQ (pubQC_XQ_le)

namespace Computational.Proofs.WordRAM.Session.FsSimPubXStep

theorem cost_liftC_of_ops {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps
        (fun o => (tbl o).isSome = false) c →
      (liftC I Emb tbl stbl c).cost = c.cost := by
  intro Γ t c h
  induction c with
  | ret e =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, liftE_of_qFree I Emb tbl stbl e (qFree_of_exprOps tbl e h)]; rfl
  | bind c k ihc ihk =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, Comp.cost, ihc h.1, ihk h.2]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl b h.1, ↓reduceIte, Comp.cost, ihc h.2.1, ihd h.2.2]
  | sample s e =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    have hq := qFree_of_exprOps tbl e h
    dsimp only [liftC]
    split
    · simp only [hq, ↓reduceIte]; rfl
    · simp only [hq, ↓reduceIte]; rfl
  | query g e =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl e h, ↓reduceIte]; rfl
  | iter n e body ih | findM K e body ih | anyM K e body ih | mapM K e body ih =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl e h.1, ↓reduceIte, Comp.cost, ih h.2]
  | consumeFirstM K l p mk ih =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl l h.1, qFree_of_exprOps tbl mk h.2.2, Bool.and_self,
      ↓reduceIte, Comp.cost, ih h.2.1]
  | foldM K l z f ih =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl l h.1, qFree_of_exprOps tbl z h.2.1, Bool.and_self,
      ↓reduceIte, Comp.cost, ih h.2.2]

theorem pubHandle_cost {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))).handle.cost ≤
      40 * ℓ + 2 ^ 17 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed]
  rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_cost, cost_liftC_of_ops _ _ _ _ _ ?hops,
    Computational.Proofs.WordRAM.Compile.ReSamp.cost_reSampC]
  case hops =>
    refine Computational.Proofs.WordRAM.Session.FsExtCode.compOps_reSampC _ _ ?_
    dsimp only [fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
      CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps,
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps, lPubOfExpr, opPure, compilePureExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
      Expr.renameM, fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
      Option.isSome_none, and_self]
  dsimp only [fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  simp only [Comp.cost, Expr.cost, lPubOfExpr, opPure, compilePureExpr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
    Expr.renameM]
  have hd : (atomicFsOps ℓ Pt C encT).cost (Sum.inl (.bytesLit 8 (List.replicate 8 0#8))) = 16 := rfl
  have he : (atomicFsOps ℓ Pt C encT).cost (Sum.inl .bytesAppend8) = 2 := rfl
  have hf : (atomicFsOps ℓ Pt C encT).cost (Sum.inl .signalMsgParse) = ℓ / 32 + 18 := rfl
  rw [hd, he, hf]
  omega



theorem gsupp_pure_eq' {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {α : Type} (a : α) :
    gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) = {a} := by
  ext x; simp [gsupp]

theorem sSup_image_const_zero {α : Type} (s : Set α) :
    sSup ((fun _ => (0 : ℕ)) '' s) = 0 := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  · simp [h.image_const]

section LPubLemmas
variable {Pt : Type} {ℓ : ℕ} {C : Crypto} {encT : Pt → PublicKey}

theorem lPubOfExpr_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) :
    Expr.renameM ξ (lPubOfExpr ℓ Pt C encT cV) = lPubOfExpr ℓ Pt C encT (Expr.renameM ξ cV) :=
  rfl

theorem qFree_lPubOfExpr {ι' : Type} {T' : OracleSpec ι'}
    (R : OpQTbl (Ops.sum (ReductionDsl.atomicPtEncOps ℓ encT) (ReductionDsl.atomicSymOps ℓ Pt C)) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) :
    qFree (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none' (atomicPureOps ℓ Pt)) R) (lPubOfExpr ℓ Pt C encT cV) =
      qFree (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none' (atomicPureOps ℓ Pt)) R) cV := by
  simp [lPubOfExpr, opPure, qFree, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none']

theorem exprExtra_lPubOfExpr_congr (E : ExtCode (atomicFsOps ℓ Pt C encT))
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (cV' : Expr (atomicFsOps ℓ Pt C encT) Δ wireSaltCtT) (ρ : Env Γ) (ρ' : Env Δ)
    (hv : cV.eval ρ = cV'.eval ρ') (hx : exprExtra E cV ρ = exprExtra E cV' ρ') :
    exprExtra E (lPubOfExpr ℓ Pt C encT cV) ρ = exprExtra E (lPubOfExpr ℓ Pt C encT cV') ρ' := by
  simp only [lPubOfExpr, opPure, exprExtra, Expr.eval, Env.get, hv, hx]

end LPubLemmas

theorem pub_EC_queryX {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n q : ℕ) (hw0 : 0 < w) (C : Crypto)
    (idA idB : IdentityKey) (encT : Pt → PublicKey) (g) (x) :
    (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC.queryX g x =
      (fsaeadPubQC ℓ Pt C encT w hw0 n q).XQ g x + 6 := rfl

set_option maxHeartbeats 1000000 in
theorem pub_xStep {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n q : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) (C : Crypto)
    (idA idB : IdentityKey) (encT : Pt → PublicKey) (s : Bool) (t : (FsG Pt ℓ).Domain)
    (hqf : fsQueryFit ℓ n t) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) {qep : ℕ}
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hNat : natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) :
    exactX (fsPubPadA ℓ Pt C encT w hw0 n q)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC
      (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))).handle
      (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))
      ≤ fsPubXMax ℓ n q := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  have hqVF := valFitsW_fsPubQenc hWin hℓ hW t hqf hNat
  have hEv : ∀ (c : ℕ × LCt) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT (Γ := lctT (ℓ := ℓ) (Pt := Pt) :: Γ)
        (Expr.snd (Expr.var Var.zero))).eval (Env.cons (lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := by
    intro c Γ ρ
    rw [lPubOfExpr_eval]
    simp [Expr.eval, lctV]
  have hcE : ∀ c : ℕ × LCt, 9 * c.2.1.1.length + 1 ≤ (BitCodec.encode c).length := by
    intro c
    rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c.2,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c.2.1,
      encode_bytes_length]
    omega
  rcases t with (((((⟨a, p, msg⟩ | ⟨a, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · simp only [liftC, liftE, guardQ, qFree, fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self]
    dsimp only [fsQueryFit] at hqf
    simp only [exactX, exprExtra, Expr.eval, Sum.elim, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get, zero_add, add_zero, sSup_image_const_zero]
    refine csSup_le' ?_
    rintro _ ⟨r, hr, rfl⟩
    cases mem_gsupp_pure hr
    have hx := pubQC_XQ_le (ℓ := ℓ) (n := n) (q := q) hw0 C encT .tr ((a, lpubV p), msg)
    have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr).bits
        ((a, lpubV p), msg)).length ≤ sessSendMaxFs ℓ + 16 := by
      rw [fsaeadPubChalSer_bits_inr,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len]
      have hq : (fsaeadPubWireBij ℓ Pt).toQ .tr ((a, lpubV p), msg) =
          .inl (.inl (.inl (.inl (.inl ((a, p), msg))))) := by
        show Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          ((a, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)), msg))))) = _
        rw [Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV]
      rw [hq]
      simp only [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len] at hqf ⊢
      omega
    beta_reduce
    refine le_trans (le_of_eq (pub_EC_queryX ℓ w n q hw0 C idA idB encT _ _))
      ((Nat.add_le_add_right hx 6).trans ?_)
    dsimp only [fsPubAnsCap, sessSendMaxFs, fsPubXMax] at hbits ⊢
    omega
  · simp only [liftC, liftE, guardQ, qFree, fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self]
    dsimp only [fsQueryFit] at hqf
    simp only [exactX, exprExtra, Expr.eval, Sum.elim, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get, zero_add, add_zero, sSup_image_const_zero]
    refine csSup_le' ?_
    rintro _ ⟨r, hr, rfl⟩
    cases mem_gsupp_pure hr
    have hx := pubQC_XQ_le (ℓ := ℓ) (n := n) (q := q) hw0 C encT .ch ((a, lpubV p0), (m0, m1))
    have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch).bits
        ((a, lpubV p0), (m0, m1))).length ≤ sessSendMaxFs ℓ + 16 := by
      rw [fsaeadPubChalSer_bits_inr,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len]
      have hq : (fsaeadPubWireBij ℓ Pt).toQ .ch ((a, lpubV p0), (m0, m1)) =
          .inl (.inl (.inl (.inl (.inr ((a, p0), (m0, m1)))))) := by
        show Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr
          ((a, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p0)), (m0, m1)))))) = _
        rw [Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV]
      rw [hq]
      simp only [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len] at hqf ⊢
      omega
    beta_reduce
    refine le_trans (le_of_eq (pub_EC_queryX ℓ w n q hw0 C idA idB encT _ _))
      ((Nat.add_le_add_right hx 6).trans ?_)
    dsimp only [fsPubAnsCap, sessSendMaxFs, fsPubXMax] at hbits ⊢
    omega
  · simp only [liftC, liftE, guardQ, qFree, fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self]
    dsimp only [fsQueryFit] at hqf
    simp only [exactX, exprExtra, Expr.eval, Sum.elim, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get, zero_add, add_zero, sSup_image_const_zero]
    refine csSup_le' ?_
    rintro _ ⟨r, hr, rfl⟩
    cases mem_gsupp_pure hr
    have hx := pubQC_XQ_le (ℓ := ℓ) (n := n) (q := q) hw0 C encT .cs ()
    have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cs).bits
        ()).length ≤ 16 := by
      rw [fsaeadPubChalSer_bits_inr,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len]
      have hq : (fsaeadPubWireBij ℓ Pt).toQ .cs () = .inl (.inl (.inl (.inr ()))) := rfl
      rw [hq]
      simp only [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
        encode_unit_length]
      omega
    beta_reduce
    refine le_trans (le_of_eq (pub_EC_queryX ℓ w n q hw0 C idA idB encT _ _))
      ((Nat.add_le_add_right hx 6).trans ?_)
    dsimp only [fsPubAnsCap, fsPubXMax] at hbits ⊢
    omega
  · simp only [liftC, liftE, guardQ, qFree, fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self]
    dsimp only [fsQueryFit] at hqf
    simp only [exactX, exprExtra, Expr.eval, Sum.elim, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get, zero_add, add_zero, sSup_image_const_zero]
    refine le_trans (Nat.add_le_add_left (csSup_le' (a := 0) ?_) _) ?_
    · rintro _ ⟨r, _, rfl⟩
      cases r <;> exact le_rfl
    rw [Nat.add_zero]
    refine csSup_le' ?_
    rintro _ ⟨r, hr, rfl⟩
    cases mem_gsupp_pure hr
    have hx := pubQC_XQ_le (ℓ := ℓ) (n := n) (q := q) hw0 C encT .cr ()
    have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr).bits
        ()).length ≤ 16 := by
      rw [fsaeadPubChalSer_bits_inr,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len]
      have hq : (fsaeadPubWireBij ℓ Pt).toQ .cr () = .inl (.inl (.inr ())) := rfl
      rw [hq]
      simp only [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
        encode_unit_length]
      omega
    beta_reduce
    refine le_trans (le_of_eq (pub_EC_queryX ℓ w n q hw0 C idA idB encT _ _))
      ((Nat.add_le_add_right hx 6).trans ?_)
    dsimp only [fsPubAnsCap, fsPubXMax] at hbits ⊢
    omega
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
        ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        compilePureExpr, Expr.wkTop1, lPubOfExpr_renameM,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self]
    split
    swap
    · exact absurd rfl ‹_›
    simp only [Comp.inlR]
    dsimp only [fsQueryFit] at hqf
    simp only [exactX, exprExtra, Expr.eval, Sum.elim, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get, zero_add, add_zero, sSup_image_const_zero]
    simp only [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len (a, c)] at hqf
    have hcLen : 9 * c.2.1.1.length + 1 ≤ sessQueryMaxFs ℓ n := by
      have := hcE c; omega
    obtain ⟨_, hPubX⟩ := lPubOfExpr_fits_and_x C encT hWin hℓ hW a (lctV c) s
      hqVF.1 hqVF.2 hcLen
    erw [hEv c]
    refine le_trans (Nat.add_le_add_right (le_trans (le_of_eq
      (exprExtra_lPubOfExpr_congr _ _ _ _ _ ?_ ?_)) hPubX) _) ?_
    · rfl
    · rfl
    rcases hp : lPubOf protoSignalCodec c.2 with _ | p
    · dsimp only [Option.map, Option.elim]
      dsimp only [fsPubXMax]; omega
    · dsimp only [Option.map, Option.elim]
      have hpLen := encode_lPubOf_le_encode_lct hp
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (csSup_le' (a := 0) ?_) _) _) ?_
      · rintro _ ⟨r, _, rfl⟩
        rcases r with _ | (_ | ⟨_, _ | _⟩) <;> exact le_rfl
      rw [Nat.add_zero]
      refine le_trans (Nat.add_le_add_left (csSup_le' (a :=
        (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC.queryX
          (Sum.inl (Sum.inr (Sum.inr FSAEADTag.dl))) ((a, lpubV p), lctV c)) ?_) _) ?_
      · rintro _ ⟨r, hr, rfl⟩
        cases mem_gsupp_pure hr
        exact le_rfl
      have hx := pubQC_XQ_le (ℓ := ℓ) (n := n) (q := q) hw0 C encT .dl ((a, lpubV p), lctV c)
      have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl).bits
          ((a, lpubV p), lctV c)).length ≤ 2 * sessQueryMaxFs ℓ n + 16 := by
        rw [fsaeadPubChalSer_bits_inr,
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len]
        have hq : (fsaeadPubWireBij ℓ Pt).toQ .dl ((a, lpubV p), lctV c) = .inl (.inr ((a, p), c)) := by
          show Sum.inl (Sum.inr ((a, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)), lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c))) = _
          rw [Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV,
            Computational.Proofs.WordRAM.Session.FsWireSurj.lctOfV_lctV]
        rw [hq]
        have hc2 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c
        simp only [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len,
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len ((a, p), c),
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len (a, p)]
        omega
      refine le_trans (Nat.add_le_add_left (le_trans (le_of_eq
        (pub_EC_queryX ℓ w n q hw0 C idA idB encT _ _)) (Nat.add_le_add_right hx 6)) _) ?_
      dsimp only [fsPubAnsCap, sessQueryMaxFs, fsPubXMax] at hbits hcLen ⊢
      omega
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
        ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        compilePureExpr, Expr.wkTop1, lPubOfExpr_renameM,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self]
    split
    swap
    · exact absurd rfl ‹_›
    simp only [Comp.inlR]
    dsimp only [fsQueryFit] at hqf
    simp only [exactX, exprExtra, Expr.eval, Sum.elim, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get, zero_add, add_zero, sSup_image_const_zero]
    simp only [
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len (a, c)] at hqf
    have hcLen : 9 * c.2.1.1.length + 1 ≤ sessQueryMaxFs ℓ n := by
      have := hcE c; omega
    obtain ⟨_, hPubX⟩ := lPubOfExpr_fits_and_x C encT hWin hℓ hW a (lctV c) s
      hqVF.1 hqVF.2 hcLen
    try rw [max_self]
    erw [hEv c]
    refine le_trans (Nat.add_le_add_right (le_trans (le_of_eq
      (exprExtra_lPubOfExpr_congr _ _ _ _ _ ?_ ?_)) hPubX) _) ?_
    · rfl
    · rfl
    rcases hp : lPubOf protoSignalCodec c.2 with _ | p
    · dsimp only [Option.map, Option.elim]
      dsimp only [fsPubXMax]; omega
    · dsimp only [Option.map, Option.elim]
      have hpLen := encode_lPubOf_le_encode_lct hp
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (csSup_le' (a := 0) ?_) _) _) ?_
      · rintro _ ⟨r, _, rfl⟩
        rcases r with _ | (_ | ⟨_, _ | _⟩) <;> exact le_rfl
      rw [Nat.add_zero]
      refine le_trans (Nat.add_le_add_left (csSup_le' (a :=
        (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).pubRed.EC.queryX
          (Sum.inl (Sum.inr (Sum.inr FSAEADTag.ij))) ((a, lpubV p), lctV c)) ?_) _) ?_
      · rintro _ ⟨r, hr, rfl⟩
        cases mem_gsupp_pure hr
        exact le_rfl
      have hx := pubQC_XQ_le (ℓ := ℓ) (n := n) (q := q) hw0 C encT .ij ((a, lpubV p), lctV c)
      have hbits : ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij).bits
          ((a, lpubV p), lctV c)).length ≤ 2 * sessQueryMaxFs ℓ n + 16 := by
        rw [fsaeadPubChalSer_bits_inr,
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len]
        have hq : (fsaeadPubWireBij ℓ Pt).toQ .ij ((a, lpubV p), lctV c) = .inr ((a, p), c) := by
          show Sum.inr ((a, lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)), lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c)) = _
          rw [Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV,
            Computational.Proofs.WordRAM.Session.FsWireSurj.lctOfV_lctV]
        rw [hq]
        have hc2 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c
        simp only [
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len ((a, p), c),
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len (a, p)]
        omega
      refine le_trans (Nat.add_le_add_left (le_trans (le_of_eq
        (pub_EC_queryX ℓ w n q hw0 C idA idB encT _ _)) (Nat.add_le_add_right hx 6)) _) ?_
      dsimp only [fsPubAnsCap, sessQueryMaxFs, fsPubXMax] at hbits hcLen ⊢
      omega


/-- Transport of a function applied to `advDflt` along an index equality (heterogeneous). -/
theorem advDflt_congr_heq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] {ιW : Type}
    (W : OracleSpec ιW) [∀ t, Inhabited (W t)] {β : Type}
    {i j : ℕ ⊕ (SessionPrim.SessPrimQuery ℓ Pt ⊕ ιW)} (h : i = j)
    (f : (unifSpec + (sessPrimSpec ℓ Pt + W)) i → β)
    (f' : (unifSpec + (sessPrimSpec ℓ Pt + W)) j → β) (hf : HEq f f') :
    f (advDflt ℓ Pt W i) = f' (advDflt ℓ Pt W j) := by
  subst h
  cases hf
  rfl



end Computational.Proofs.WordRAM.Session.FsSimPubXStep
