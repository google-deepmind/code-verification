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
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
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
# Concrete 1-Stage Simulation for `lWireRed` (`lWireRed_instSimRW`, SESS-FS-5)

**Not trusted.** Shared `fsSlotCC` / `slotOtccaCodec` helpers (`valFitsW_slotQenc`, `desStep_slot`,
`slotRT_time_inl`, `slotRT_time_inr`, `wireOtcca_serStep_of_len`) plus the complete concrete
1-stage Word-RAM simulation `lWireRed_instSimRW` (`SESS-FS-5`) matching `FsSliceInst.FsSimResidual`.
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

open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCovPrimCode)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compNodes_inlR compNodes_reSampC'
  compQFit_of_queriesIn desFin_oneStage desInit_oneStage encode_vec8_length fsCovPrimAns_dflt
  fsCovPrimAns_simAdv fsDelta gsuppFiniteAll_of_padA hmax_fs_fits inOK_of_len_le_slot
  natLeavesLt_of_natLeavesFit' nativeWire_decodeOut serFin_oneStage serInit_oneStage
  slotClass_unpack slotG_range_lawful)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (advDflt_congr_heq cost_liftC_of_ops
  gsupp_pure_eq' sSup_image_const_zero)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_liftC_le)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_len_le
  encode_option_none_len encode_option_some_len encode_prod_len wireOtcca_shortAnsAt)
open Computational.Proofs.WordRAM.Session.FsLiftCost (lWireRed_hcost)

namespace Computational.Proofs.WordRAM.Session.FsSimLWireBase

/-! ## 1. Shared `fsSlotCC` / `slotOtccaCodec` helpers (reusable for FS-2..5) -/

theorem slotQueryFit_le_slot {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (t : (SlotG Pt ℓ).Domain) (hqf : slotQueryFit ℓ n t) :
    (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n := by
  cases t with
  | inl x =>
      change (BitCodec.encode (Sum.inl x : (SlotG Pt ℓ).Domain)).length ≤ sessSendMaxSlot ℓ at hqf
      unfold sessSendMaxSlot at hqf
      unfold sessQueryMaxSlot
      omega
  | inr x => exact hqf

theorem valFitsW_slotQenc {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (SlotG Pt ℓ).Domain)
    (hqf : slotQueryFit ℓ n t)
    (hNat : natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) :
    ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) := by
  refine valFitsW_of_sLay_fits (slotOtccaCodec ℓ Pt).Q (adm_noTbl _ slotQ_adm)
    ((slotOtccaCodec ℓ Pt).qenc t)
    (natLeavesLt_of_natLeavesFit' _ (adm_noTbl _ slotQ_adm) _ hNat) ?_
  rw [← sLayPt_layEnc_eq_sLay, slotQ_layEnc]
  exact (inOK_of_len_le_slot hWin hℓ hW (BitCodec.encode t) (slotQueryFit_le_slot t hqf)).1

theorem desStep_slot {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I)
      (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := fsSlotCC ℓ Pt w hw0 n q
    let ws := (advWire ℓ Pt W (gameOf (SlotG Pt ℓ)) () ()).withBridge
      (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    ∃ InD : List Bool → (slotOtccaCodec ℓ Pt).Q.denote → Prop,
      DesOK (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
            (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)).step RL.handle) 0
        (cc.desLen (slotOtccaCodec ℓ Pt).Q) (fsHB ℓ n) cc.tD (slotOtccaCodec ℓ Pt).Q InD ∧
      ∀ t, Q_in t → InD (ws.game.encQ t) ((slotOtccaCodec ℓ Pt).qenc t) ∧
        InOK w (fsHB ℓ n) (ws.game.encQ t) := by
  intro hw0 _ _ cc ws Q_in
  have hw192 : w ≤ 192 := hWin.2
  refine ⟨fun bs vR => ∃ t : (SlotG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t ∧
      vR = (slotOtccaCodec ℓ Pt).qenc t, ?_, fun t ht => ⟨⟨t, ht, rfl, rfl⟩, ?_⟩⟩
  · have hblk := blockAt_stepN_des w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)
    dsimp only [cc, fsSlotCC, oneStageGameCodecCode] at hblk ⊢
    have hfc : flatDesConst (slotOtccaCodec ℓ Pt).Q ≤ 4096 := by simp [flatDesConst]
    have hflat : tyFlat (slotOtccaCodec ℓ Pt).Q = true := by
      simp only [tyFlat, Bool.and_self]
    have hIn : ∀ (bs : List Bool) (vR : (slotOtccaCodec ℓ Pt).Q.denote),
        (∃ t : (SlotG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t ∧
          vR = (slotOtccaCodec ℓ Pt).qenc t) →
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (slotOtccaCodec ℓ Pt).Q (adm_noTbl _ slotQ_adm)) vR ∧
          ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q vR ∧
          1 + (66 * bs.length + flatDesConst (slotOtccaCodec ℓ Pt).Q + w + 16) ≤
            fsOtherTD ℓ n - 3 := by
      intro bs vR h
      obtain ⟨t, ⟨hqf, hNat⟩, hbs, hvR⟩ := h
      subst hbs; subst hvR
      have hle := slotQueryFit_le_slot t hqf
      refine ⟨(slotQ_layEnc t).symm, valFitsW_slotQenc hWin hℓ hW t hqf hNat, ?_⟩
      unfold sessQueryMaxSlot at hle; unfold fsOtherTD
      omega
    have key := phaseDesCode_desOK_flat
      (spec := wireSpec (fsPadIface ℓ Pt C encT W I))
      hw0 hPt (slotOtccaCodec ℓ Pt).Q slotQ_adm hflat RAMMacros.none _ 0 (fsHB ℓ n)
      (fsOtherTD ℓ n - 3) _ hIn hblk
    rwa [show 3 + (fsOtherTD ℓ n - 3) = fsOtherTD ℓ n by unfold fsOtherTD; omega] at key
  · exact inOK_of_len_le_slot hWin hℓ hW _ (slotQueryFit_le_slot t ht.1)

theorem slotRT_time_inl {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ : ℕ} (w : ℕ)
    (o : Option (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) :
    (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time (.inl o) ≤
      48 * ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl o)).length + 2 ^ 12 := by
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (.opt wireSaltCtT) rfl [true] o
  have hc : flatTimeConst (S := atomicSig ℓ Pt) (.opt wireSaltCtT) [true] ≤ 1024 :=
    Nat.le_of_ble_eq_true rfl
  have hn : (navCode ([] : List Bool)).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  dsimp only [slotRTSer, tserUntaggedSum, ofNSerI, flatNSer] at ht hc hn ⊢
  omega

theorem slotRT_time_inr {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ : ℕ} (w : ℕ)
    (o : Option (PlainT (ℓ := ℓ) (Pt := Pt)).denote) :
    (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time (.inr o) ≤
      48 * ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr o)).length + 2 ^ 12 := by
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (.opt PlainT) rfl [true] o
  have hc : flatTimeConst (S := atomicSig ℓ Pt) (.opt PlainT) [true] ≤ 1024 :=
    Nat.le_of_ble_eq_true rfl
  have hn : (navCode ([] : List Bool)).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  dsimp only [slotRTSer, tserUntaggedSum, ofNSerI, flatNSer] at ht hc hn ⊢
  omega

theorem slotRT_inl_tS_ok {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ q : ℕ} (w : ℕ)
    (o : Option (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)
    (ho : ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 24) :
    2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time (.inl o) + 5) ≤ fsOtherTS ℓ q := by
  have ht := slotRT_time_inl (ℓ := ℓ) (Pt := Pt) w o
  rw [slotRTSer_bits_inl] at ht
  have hb : (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ 48 * ℓ + 2 ^ 24 + 1 := by
    cases o with
    | none => change 1 ≤ _; omega
    | some ct =>
        have hct := ho ct rfl
        rw [Option.map_some, encode_option_some_len]; omega
  unfold fsOtherTS; omega

theorem slotRT_inr_tS_ok {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ q : ℕ} (w : ℕ)
    (o : Option (PlainT (ℓ := ℓ) (Pt := Pt)).denote) :
    2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time (.inr o) + 5) ≤ fsOtherTS ℓ q := by
  have ht := slotRT_time_inr (ℓ := ℓ) (Pt := Pt) w o
  rw [slotRTSer_bits_inr] at ht
  have hb : (BitCodec.encode o).length ≤ 8 * ℓ + 1 := by
    cases o with
    | none => change 1 ≤ _; omega
    | some m =>
        have hm : (BitCodec.encode m).length = 8 * ℓ := encode_vec8_length m
        rw [encode_option_some_len, hm]; omega
  unfold fsOtherTS; omega

theorem serStep_slot_inl {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {ℓ w n q Δ : ℕ} {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I)
      (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool)
    (hlS : ∀ offs dst o,
      ((Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC RL.handle)
        offs dst o).length = compLen E EC RL.handle)
    (a : ℕ × (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
    (m : Plain ℓ) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := fsSlotCC ℓ Pt w hw0 n q
    let ws := (advWire ℓ Pt W (gameOf (SlotG Pt ℓ)) () ()).withBridge
      (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    let P_out : (slotOtccaCodec ℓ Pt).R.denote → Prop := fun r =>
      match r with
      | .inl o => ∀ ct, o = some ct →
          (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 24
      | .inr _ => False
    let Out : List Bool → (slotOtccaCodec ℓ Pt).R.denote → Prop := fun bs r =>
      bs = (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits r
    Computational.Proofs.WordRAM.Session.SpkExtCode.SerNatOKP
      (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
      (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC
        (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
          (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)).step RL.handle)
      (cc.desLen (slotOtccaCodec ℓ Pt).Q + 5 + compLen E EC RL.handle + 7 + 2)
      (cc.serLen (slotOtccaCodec ℓ Pt).R) (fsHB ℓ n)
      (Hmax (fsHB ℓ n) Δ (fsQ q)) cc.tS (slotOtccaCodec ℓ Pt).R P_out
      (fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs regHp) c.data.mem
        (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m)))
        (c.data.mem (fsFB ℓ n + 1))) Out ∧
    ∀ bs r, P_out r → Out bs r →
      ws.game.decR (.inl (a, m)) bs = (slotOtccaCodec ℓ Pt).rdec (.inl (a, m)) r := by
  intro hw0 _ _ cc ws P_out Out
  constructor
  · have hblk := blockAt_stepN_ser w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)
      (hlS [0, 1] fsDst (cc.desLen (slotOtccaCodec ℓ Pt).Q + 5))
    dsimp only [cc, fsSlotCC, oneStageGameCodecCode] at hblk ⊢
    exact serNatOKP_of_nwTSerCode hw0 (slotRTSer (ℓ := ℓ) (Pt := Pt) w)
      (P := P_out) (fun v hv => by
        rcases v with o | o
        · exact slotRT_inl_tS_ok (ℓ := ℓ) (q := q) w o hv
        · exact hv.elim) hblk
  · intro bs r hr hbs
    rcases r with o | o
    · subst hbs
      rw [slotRTSer_bits_inl]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inl (a, m)))
        (slotG_range_lawful hPtL (.inl (a, m))) default (o.map wireSaltCtOfV)
    · exact hr.elim

theorem serStep_slot_inr {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {ℓ w n q Δ : ℕ} {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I)
      (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool)
    (hlS : ∀ offs dst o,
      ((Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC RL.handle)
        offs dst o).length = compLen E EC RL.handle)
    (a : ℕ × (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
    (c : CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := fsSlotCC ℓ Pt w hw0 n q
    let ws := (advWire ℓ Pt W (gameOf (SlotG Pt ℓ)) () ()).withBridge
      (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    let P_out : (slotOtccaCodec ℓ Pt).R.denote → Prop := fun r =>
      match r with | .inl _ => False | .inr _ => True
    let Out : List Bool → (slotOtccaCodec ℓ Pt).R.denote → Prop := fun bs r =>
      bs = (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits r
    Computational.Proofs.WordRAM.Session.SpkExtCode.SerNatOKP
      (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
      (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC
        (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
          (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)).step RL.handle)
      (cc.desLen (slotOtccaCodec ℓ Pt).Q + 5 + compLen E EC RL.handle + 7 + 2)
      (cc.serLen (slotOtccaCodec ℓ Pt).R) (fsHB ℓ n)
      (Hmax (fsHB ℓ n) Δ (fsQ q)) cc.tS (slotOtccaCodec ℓ Pt).R P_out
      (fun cfg => Repr w (aEnc ℓ Pt) (fsHB ℓ n) (cfg.data.regs regHp) cfg.data.mem
        (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c)))
        (cfg.data.mem (fsFB ℓ n + 1))) Out ∧
    ∀ bs r, P_out r → Out bs r →
      ws.game.decR (.inr (a, c)) bs = (slotOtccaCodec ℓ Pt).rdec (.inr (a, c)) r := by
  intro hw0 _ _ cc ws P_out Out
  constructor
  · have hblk := blockAt_stepN_ser w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)
      (hlS [0, 1] fsDst (cc.desLen (slotOtccaCodec ℓ Pt).Q + 5))
    dsimp only [cc, fsSlotCC, oneStageGameCodecCode] at hblk ⊢
    exact serNatOKP_of_nwTSerCode hw0 (slotRTSer (ℓ := ℓ) (Pt := Pt) w)
      (P := P_out) (fun v hv => by
        rcases v with o | o
        · exact hv.elim
        · exact slotRT_inr_tS_ok (ℓ := ℓ) (q := q) w o) hblk
  · intro bs r hr hbs
    rcases r with o | o
    · exact hr.elim
    · subst hbs
      rw [slotRTSer_bits_inr]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inr (a, c)))
        (slotG_range_lawful hPtL (.inr (a, c))) default o

/-! ## 2. `fsTblAdv` node-post, `.ptEncPk` `XQ`, and `wireOtcca` `XQ` / `shortAns` bounds -/

theorem fsTbl_post_le4 {Pt : Type} [Zero Pt] {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : (fsTbl ℓ Pt pe C encT o).isSome = true) :
    Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes
      (((fsTbl ℓ Pt pe C encT o).get h).post) ≤ 4 := by
  rcases o with o | o | o
  · simp [fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none'] at h
  · cases o; show 1 ≤ 4; omega
  · cases o <;> (show 1 ≤ 4; omega)

theorem fsCov_ptEnc_XQ_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (p : Pt) :
    (wireOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inl ⟨.inr (.inl .ptEncPk), rfl⟩)) p ≤
      2 ^ 19 := by
  obtain ⟨k, hk, hp⟩ := hPt
  have ht := Computational.Proofs.WordRAM.Native.SessQuerySer.prefixedFlatSer_time_le
    (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ([false] ++ Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpTagBits .ptEnc)
    (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomTy ℓ Pt .ptEnc) rfl p
  have hfc : flatTimeConst (S := atomicSig ℓ Pt)
      (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomTy ℓ Pt .ptEnc) [] ≤ 256 :=
    Nat.le_of_ble_eq_true rfl
  have htag : ([false] ++
      Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpTagBits .ptEnc).length ≤ 16 := by
    change ([false] ++ BitCodec.encode (3 : ℕ)).length ≤ 16
    have h3 : (BitCodec.encode (3 : ℕ)).length ≤ 15 :=
      (Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le 3).trans (by
        show 2 * ReductionDsl.bits 3 + 2 ≤ 15; decide)
    simp only [List.length_append, List.length_singleton]; omega
  have hbits : ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).bits p).length ≤
      540 := by
    change (([false] ++ Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpTagBits .ptEnc) ++
      (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomTy ℓ Pt .ptEnc) rfl []).bits p).length ≤
      540
    rw [List.length_append]
    change _ + (BitCodec.encode p).length ≤ 540
    rw [hp p]; omega
  change 2 * (5 + (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).time p + 5) +
    (((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).bits p).length + 2 ^ 12) + 4 +
    (66 * 2 ^ 12 + 2 ^ 16) + 12 ≤ 2 ^ 19
  change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).time p ≤
    48 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).bits p).length + _ at ht
  omega

theorem wireGameFit_enc_len {ℓ : ℕ} (C : Crypto)
    (ids : CryptoGames.LibsignalAead.SerializedIdentityKeys)
    (h : CryptoGames.LibsignalSession.SignalHeader) (m : Plain ℓ)
    (y : Option (List (BitVec 8) × BitVec 64))
    (hy : wireGameFit (CryptoGames.Ratchet.LibsignalInst.lWire C
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec ℓ) (.inl (ids, h, m)) y) :
    (BitCodec.encode y).length ≤ 1 + (BitCodec.encode (ids, h, m)).length + 9 * ℓ + 2 ^ 18 := by
  obtain ⟨st, st', hmem⟩ := hy
  have hfit := wireOtcca_shortAnsAt C ℓ (.inl (ids, h, m)) st y st' hmem
  change (false :: (BitCodec.encode (ids, h, m) ++ BitCodec.encode y)).length ≤
    (false :: BitCodec.encode (ids, h, m)).length +
      ((false :: BitCodec.encode (ids, h, m)).length + 9 * ℓ + 2 ^ 18) at hfit
  simp only [List.length_cons, List.length_append] at hfit
  omega

theorem wireGameFit_dec_len {ℓ : ℕ} (C : Crypto)
    (ids : CryptoGames.LibsignalAead.SerializedIdentityKeys)
    (ser : List (BitVec 8)) (tag : BitVec 64)
    (y : Option (CryptoGames.LibsignalSession.SignalHeader × List (BitVec 8)))
    (hy : wireGameFit (CryptoGames.Ratchet.LibsignalInst.lWire C
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec ℓ) (.inr (ids, ser, tag)) y) :
    (BitCodec.encode y).length ≤ 1 + (BitCodec.encode (ids, ser, tag)).length + 9 * ℓ + 2 ^ 18 := by
  obtain ⟨st, st', hmem⟩ := hy
  have hfit := wireOtcca_shortAnsAt C ℓ (.inr (ids, ser, tag)) st y st' hmem
  change (true :: (BitCodec.encode (ids, ser, tag) ++ BitCodec.encode y)).length ≤
    (true :: BitCodec.encode (ids, ser, tag)).length +
      ((true :: BitCodec.encode (ids, ser, tag)).length + 9 * ℓ + 2 ^ 18) at hfit
  simp only [List.length_cons, List.length_append] at hfit
  omega

theorem encode_ids_len (ids : CryptoGames.LibsignalAead.SerializedIdentityKeys) :
    (BitCodec.encode ids).length = 528 := by
  exact encode_vec8_length ids

theorem encode_signalHeader_len (h : CryptoGames.LibsignalSession.SignalHeader) :
    (BitCodec.encode h).length =
      328 + (BitCodec.encode h.pqRatchet).length + (BitCodec.encode h.addresses).length := by
  change (BitCodec.encode (h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter,
    h.pqRatchet, h.addresses)).length = _
  simp only [encode_prod_len, encode_pk_length]
  have hv : (BitCodec.encode h.messageVersion).length = 8 := by simp [encode_bitVec_length]
  have hc1 : (BitCodec.encode h.counter).length = 32 := by simp [encode_bitVec_length]
  have hc2 : (BitCodec.encode h.previousCounter).length = 32 := by simp [encode_bitVec_length]
  omega

theorem encode_pub_parts_le (pub : CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) :
    (BitCodec.encode pub.pqmsg).length + (BitCodec.encode pub.addrs).length ≤
      (BitCodec.encode pub).length := by
  change _ ≤ (BitCodec.encode (pub.pn, pub.pqmsg, pub.salt, pub.addrs)).length
  simp only [encode_prod_len]
  omega

theorem encode_slotAd_pub_le {Pt : Type} [BitCodec Pt]
    (a : ℕ × (CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) :
    (BitCodec.encode a.2.2.pqmsg).length + (BitCodec.encode a.2.2.addrs).length ≤
      (BitCodec.encode a).length := by
  have h1 := encode_pub_parts_le a.2.2
  rw [encode_prod_len, encode_prod_len]
  omega

theorem wireQC_XQ_enc_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    (x : ((wireOtccaTargetIface ℓ Pt).dom .enc).denote) :
    (wireOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr .enc))) x ≤
      97 * (530 + (BitCodec.encode (wireSignalHdrOfV x.2.1)).length + 8 * ℓ) +
        67 * fsWireAnsCap ℓ n .enc + 2 ^ 18 := by
  rcases x with ⟨ad, hdr, m⟩
  have hfb := flatSer_bits (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (.prod wireSignalHdrT PlainT) (rfl : tyFlat _ = true) [true] (hdr, m)
  have hsh : ((wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).bitCodec
      (tyFlat_noTbl wireSignalHdrT rfl)).encode hdr =
      BitCodec.encode (wireSignalHdrOfV hdr) := by
    rw [← sLay_layEnc wireSignalHdrT _ hdr]
    exact Computational.Proofs.WordRAM.Native.SessAnsBridge.sLay_wireSignalHdr_layEnc _ hdr
  have hm : (BitCodec.encode m).length = 8 * ℓ := encode_vec8_length m
  have hlen : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.prod wireSignalHdrT PlainT) (rfl : tyFlat _ = true) [true]).bits (hdr, m)).length =
      (BitCodec.encode (wireSignalHdrOfV hdr)).length + 8 * ℓ := by
    erw [hfb]
    change (((wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode hdr ++
      BitCodec.encode m).length = _
    rw [List.length_append, hsh, hm]
  dsimp only [wireOtccaQC]
  rw [hlen]
  omega

theorem wireQC_XQ_dec_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    (x : ((wireOtccaTargetIface ℓ Pt).dom .dec).denote) :
    (wireOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr .dec))) x ≤
      97 * (530 + (BitCodec.encode x.2.1).length + 64) +
        67 * fsWireAnsCap ℓ n .dec + 2 ^ 18 := by
  rcases x with ⟨ad, ser, tag⟩
  have hfb := flatSer_bits (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (.prod (B 32) U64) (rfl : tyFlat _ = true) [true] (ser, tag)
  have hlen : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.prod (B 32) U64) (rfl : tyFlat _ = true) [true]).bits (ser, tag)).length =
      (BitCodec.encode ser).length + 64 := by
    erw [hfb]
    change (BitCodec.encode ser ++ BitCodec.encode tag).length = _
    rw [List.length_append]
    have ht : (BitCodec.encode tag).length = 64 := encode_bitVec_length tag
    omega
  dsimp only [wireOtccaQC]
  rw [hlen]
  omega

theorem lWire_init_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) :
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR))).init ≤ 400 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed]
  rw [compNodes_inlR]
  refine (compNodes_liftC_le _ _ _ _ (fsTbl_post_le4 C encT _) _).trans ?_
  rw [compNodes_reSampC']
  simp only [fsLWireRedAtomic, compilePureRed, CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
    compilePureComp, compilePureExpr,
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
    Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]
  omega

theorem lWire_finish_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) :
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR))).finish ≤ 1500 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed]
  rw [compNodes_inlR]
  refine (compNodes_liftC_le _ _ _ _ (fsTbl_post_le4 C encT _) _).trans ?_
  rw [compNodes_reSampC']
  simp only [fsLWireRedAtomic, compilePureRed, CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
    CryptoGames.Ratchet.LibsignalInst.Costed.lWireFinishC,
    CryptoGames.Ratchet.LibsignalInst.Costed.sampleWireBoolC,
    CryptoGames.Ratchet.LibsignalInst.Costed.orE,
    lWireMacroBundle, compilePureComp, compilePureExpr, Expr.v0, Expr.v1,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
    Comp.renameM, Expr.renameM,
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
    Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]
  omega

theorem qFree_renameM_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (f : ∀ ⦃a⦄, Var Γ a → Var Δ a) (e : Expr O Γ t),
      qFree tbl (e.renameM f) = qFree tbl e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .nil | _, _, _, _, .none => rfl
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .tget a b | _, _, _, f, .appendL _ a b => by
    simp only [Expr.renameM, qFree, qFree_renameM_eq tbl _ a, qFree_renameM_eq tbl _ b]
  | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a
  | _, _, _, f, .not a | _, _, _, f, .fst a | _, _, _, f, .snd a | _, _, _, f, .inl a
  | _, _, _, f, .inr a | _, _, _, f, .some a | _, _, _, f, .op _ a | _, _, _, f, .len a
  | _, _, _, f, .tconst a => by
    simp only [Expr.renameM, qFree, qFree_renameM_eq tbl _ a]
  | _, _, _, f, .ite c a b | _, _, _, f, .caseOpt c a b | _, _, _, f, .caseSum c a b
  | _, _, _, f, .foldrB _ c a b | _, _, _, f, .tset c a b => by
    simp only [Expr.renameM, qFree, qFree_renameM_eq tbl _ c,
      qFree_renameM_eq tbl _ a, qFree_renameM_eq tbl _ b]
  | _, _, _, f, .letE a b | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b
  | _, _, _, f, .mapB _ a b => by
    simp only [Expr.renameM, qFree, qFree_renameM_eq tbl _ a, qFree_renameM_eq tbl _ b]


private theorem exprNodes_pos' {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : 1 ≤ Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e := by
  cases e <;> simp [Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes] <;> omega


private theorem compNodes_guardQ_le' {S : Sig} {O : Ops S} {ι' ι0 : Type}
    {T' : OracleSpec ι'} {T0 : OracleSpec ι0} {I' : Iface S T0}
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (c : Comp O I' Γ t) :
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (guardQ tbl e c) ≤
      max (1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e)
        (Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c) := by
  unfold guardQ; split_ifs <;> simp [Computational.Proofs.WordRAM.Compile.CodeSize.compNodes]

theorem compNodes_liftE_le14 {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true),
      Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes (((tbl o).get h).post) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftE I Emb tbl stbl e) ≤
        14 * Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
      simp [liftE, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
        Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]
  | Γ, _, .op o a => by
      have iha := compNodes_liftE_le14 I Emb tbl stbl hpost a
      have ha1 := exprNodes_pos' a
      dsimp only [liftE]
      split_ifs with h
      · have hp : Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes
            (((tbl o).get h).postE Γ) ≤ 4 :=
          (Computational.Proofs.WordRAM.Session.SpkSessQuery.exprNodes_renameM _ _).le.trans (hpost o h)
        change 1 + Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftE I Emb tbl stbl a) +
          (1 + (1 + 1) + (1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes
            (((tbl o).get h).postE Γ))) ≤
          14 * (1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes a)
        omega
      · refine (compNodes_guardQ_le' tbl (.op o a) _).trans ?_
        simp only [Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
          Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      have iha := compNodes_liftE_le14 I Emb tbl stbl hpost a
      dsimp only [liftE]
      refine (compNodes_guardQ_le' tbl _ _).trans ?_
      simp only [Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
        Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => by
      have iha := compNodes_liftE_le14 I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le14 I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le' tbl _ _).trans ?_
      simp only [Comp.wk1, Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_renameM,
        Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
        Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]; omega
  | _, _, .letE a b => by
      have iha := compNodes_liftE_le14 I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le14 I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le' tbl _ _).trans ?_
      simp only [Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
        Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]; omega
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      have iha := compNodes_liftE_le14 I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le14 I Emb tbl stbl hpost b
      dsimp only [liftE]
      refine (compNodes_guardQ_le' tbl _ _).trans ?_
      simp only [Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_renameM,
        Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
        Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c => by
      have iha := compNodes_liftE_le14 I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le14 I Emb tbl stbl hpost b
      have ihc := compNodes_liftE_le14 I Emb tbl stbl hpost c
      dsimp only [liftE]
      refine (compNodes_guardQ_le' tbl _ _).trans ?_
      simp only [Comp.wk1, Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_renameM,
        Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
        Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]; omega
  | _, _, .caseSum a b c => by
      have iha := compNodes_liftE_le14 I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le14 I Emb tbl stbl hpost b
      have ihc := compNodes_liftE_le14 I Emb tbl stbl hpost c
      dsimp only [liftE]
      refine (compNodes_guardQ_le' tbl _ _).trans ?_
      simp only [Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_renameM,
        Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
        Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]; omega
  | _, _, .foldrB _ a b c => by
      have iha := compNodes_liftE_le14 I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le14 I Emb tbl stbl hpost b
      have ihc := compNodes_liftE_le14 I Emb tbl stbl hpost c
      have ha1 := exprNodes_pos' a
      have hb1 := exprNodes_pos' b
      have hc1 := exprNodes_pos' c
      dsimp only [liftE]
      refine (compNodes_guardQ_le' tbl _ _).trans ?_
      simp only [Comp.wk2, Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_renameM,
        Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
        Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]; omega
  | _, _, .tset a b c => by
      have iha := compNodes_liftE_le14 I Emb tbl stbl hpost a
      have ihb := compNodes_liftE_le14 I Emb tbl stbl hpost b
      have ihc := compNodes_liftE_le14 I Emb tbl stbl hpost c
      dsimp only [liftE]
      refine (compNodes_guardQ_le' tbl _ _).trans ?_
      simp only [Comp.wk2, Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_renameM,
        Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
        Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]; omega

private theorem compNodes_liftE_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true),
      Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes (((tbl o).get h).post) ≤ 4)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftE I Emb tbl stbl e) ≤
      if qFree tbl e = true then
        1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e
      else 14 * Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e := by
  by_cases hq : qFree tbl e = true
  · simp only [hq, ↓reduceIte]
    rw [Computational.Proofs.WordRAM.Session.FsSim1Inst.liftE_of_qFree I Emb tbl stbl e hq]
    simp [Computational.Proofs.WordRAM.Compile.CodeSize.compNodes]
  · have hfalse : qFree tbl e = false := Bool.eq_false_iff.mpr hq
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    exact compNodes_liftE_le14 I Emb tbl stbl hpost e

private theorem compNodes_liftC_sharp {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true),
      Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes (((tbl o).get h).post) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl c) ≤
        match c with
        | .ret e => if qFree tbl e then
            1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e
          else 14 * Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e
        | .bind c k =>
            1 + Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl c) +
              Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl k)
        | .ite b c d =>
            (if qFree tbl b then 1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes b
             else 3 + 14 * Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes b) +
              Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl c) +
              Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl d)
        | .caseOpt b c d =>
            (if qFree tbl b then 1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes b
             else 3 + 14 * Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes b) +
              Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl c) +
              Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl d)
        | .caseSum b c d =>
            (if qFree tbl b then 1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes b
             else 3 + 14 * Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes b) +
              Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl c) +
              Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl d)
        | .query _ e =>
            if qFree tbl e then 1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e
            else 3 + 14 * Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e
        | _ => 32 * Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c
  | _, _, .ret e => compNodes_liftE_qFree I Emb tbl stbl hpost e
  | _, _, .bind _ _ => by simp only [liftC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes]; omega
  | _, _, .ite b c d => by
      have hb := compNodes_liftE_le14 I Emb tbl stbl hpost b
      dsimp only [liftC]
      by_cases hq : qFree tbl b = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.wk1,
          Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_renameM,
          Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
          Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes] <;> omega
  | _, _, .caseOpt b c d => by
      have hb := compNodes_liftE_le14 I Emb tbl stbl hpost b
      dsimp only [liftC]
      by_cases hq : qFree tbl b = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.wk1,
          Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_renameM,
          Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
          Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes] <;> omega
  | _, _, .caseSum b c d => by
      have hb := compNodes_liftE_le14 I Emb tbl stbl hpost b
      dsimp only [liftC]
      by_cases hq : qFree tbl b = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true,
          Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_renameM,
          Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
          Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes] <;> omega
  | _, _, .query _ e => by
      have he := compNodes_liftE_le14 I Emb tbl stbl hpost e
      dsimp only [liftC]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes]
        exact le_rfl
      · simp only [hq, ↓reduceIte, Bool.false_eq_true,
          Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
          Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]
        omega
  | _, _, .sample _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ =>
      compNodes_liftC_le I Emb tbl stbl hpost _

private def sharpCN {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S T} (tbl : OpQTbl O T') :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => if qFree tbl e then
      1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e
    else 14 * Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e
  | _, _, .bind c k => 1 + sharpCN tbl c + sharpCN tbl k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      (if qFree tbl b then 1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes b
       else 3 + 14 * Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes b) +
        sharpCN tbl c + sharpCN tbl d
  | _, _, .query _ e =>
      if qFree tbl e then 1 + Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e
      else 3 + 14 * Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes e
  | _, _, c => 32 * Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c

private theorem compNodes_liftC_le_sharpCN {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true),
      Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes (((tbl o).get h).post) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl c) ≤
        sharpCN tbl c
  | _, _, .ret e => compNodes_liftE_qFree I Emb tbl stbl hpost e
  | _, _, .bind c k => by
      have h1 := compNodes_liftC_le_sharpCN I Emb tbl stbl hpost c
      have h2 := compNodes_liftC_le_sharpCN I Emb tbl stbl hpost k
      exact (compNodes_liftC_sharp I Emb tbl stbl hpost (.bind c k)).trans (by dsimp [sharpCN]; omega)
  | _, _, .ite b c d => by
      have h1 := compNodes_liftC_le_sharpCN I Emb tbl stbl hpost c
      have h2 := compNodes_liftC_le_sharpCN I Emb tbl stbl hpost d
      exact (compNodes_liftC_sharp I Emb tbl stbl hpost (.ite b c d)).trans (by dsimp [sharpCN]; omega)
  | _, _, .caseOpt b c d => by
      have h1 := compNodes_liftC_le_sharpCN I Emb tbl stbl hpost c
      have h2 := compNodes_liftC_le_sharpCN I Emb tbl stbl hpost d
      exact (compNodes_liftC_sharp I Emb tbl stbl hpost (.caseOpt b c d)).trans
        (by dsimp [sharpCN]; omega)
  | _, _, .caseSum b c d => by
      have h1 := compNodes_liftC_le_sharpCN I Emb tbl stbl hpost c
      have h2 := compNodes_liftC_le_sharpCN I Emb tbl stbl hpost d
      exact (compNodes_liftC_sharp I Emb tbl stbl hpost (.caseSum b c d)).trans
        (by dsimp [sharpCN]; omega)
  | _, _, .query g e => compNodes_liftC_sharp I Emb tbl stbl hpost (.query g e)
  | _, _, .sample _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ =>
      compNodes_liftC_le I Emb tbl stbl hpost _

private theorem sharpCN_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (f : ∀ s : I.smp.Samp, (I.smp.sDom s).denote → ProbComp (I.smp.sTy s).denote) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      sharpCN tbl (reSampC f c) = sharpCN tbl c
  | _, _, .ret _ | _, _, .query _ _ | _, _, .sample _ _ => rfl
  | _, _, .bind c k => by simp only [reSampC, sharpCN, sharpCN_reSampC tbl f c, sharpCN_reSampC tbl f k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      simp only [reSampC, sharpCN, sharpCN_reSampC tbl f c, sharpCN_reSampC tbl f d]
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _
  | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ =>
      congrArg (32 * ·) (compNodes_reSampC' f _)

theorem lWire_handle_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) :
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes
      (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR))).handle ≤ 4680 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed]
  rw [compNodes_inlR]
  refine (compNodes_liftC_le_sharpCN _ _ _ _ (fsTbl_post_le4 C encT _) _).trans ?_
  rw [sharpCN_reSampC]
  dsimp only [fsLWireRedAtomic, compilePureRed,
    CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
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
  simp only [sharpCN, Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
    ReductionDsl.Expr.wkTop1, Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
    lIdsExpr, lHeaderExpr, saltOfSlotAdExpr, eqSaltExpr, eqWireSignalHdrExpr,
    optBytesEqExpr, fitPlainExpr, opPure, opPtEncPk, pkLitExpr,
    qFree, fsTbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
    Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl,
    Option.isSome_none, Option.isSome_some, Option.map_none, Option.map_some,
    Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Expr.renameM, Comp.renameM,
    Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes]
  omega


/-! ## 3. Cost bounds and `fsEMF0` pure-op helpers for `lWireRed` -/

theorem lWire_init_cost {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) :
    (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR))).init.cost ≤
      100 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed]
  rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_cost,
    cost_liftC_of_ops _ _ _ _ _ (by
      refine Computational.Proofs.WordRAM.Session.FsExtCode.compOps_reSampC _ _ ?_
      simp [fsLWireRedAtomic, compilePureRed,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
        compilePureComp, compilePureExpr,
        Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps,
        Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps]),
    Computational.Proofs.WordRAM.Compile.ReSamp.cost_reSampC]
  simp [fsLWireRedAtomic, compilePureRed, CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
    compilePureComp, compilePureExpr, Comp.cost, Expr.cost]

theorem lWire_finish_cost {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) :
    (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR))).finish.cost ≤
      200 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed]
  rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_cost,
    cost_liftC_of_ops _ _ _ _ _ (by
      refine Computational.Proofs.WordRAM.Session.FsExtCode.compOps_reSampC _ _ ?_
      simp [fsLWireRedAtomic, compilePureRed,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireFinishC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleWireBoolC,
        CryptoGames.Ratchet.LibsignalInst.Costed.orE,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM, Expr.renameM,
        lWireMacroBundle, compilePureComp, compilePureExpr, Expr.v0, Expr.v1,
        Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps,
        Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps]),
    Computational.Proofs.WordRAM.Compile.ReSamp.cost_reSampC]
  simp [fsLWireRedAtomic, compilePureRed, CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
    CryptoGames.Ratchet.LibsignalInst.Costed.lWireFinishC,
    CryptoGames.Ratchet.LibsignalInst.Costed.sampleWireBoolC,
    CryptoGames.Ratchet.LibsignalInst.Costed.orE,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM, Expr.renameM,
    lWireMacroBundle, compilePureComp, compilePureExpr, Expr.v0, Expr.v1,
    Comp.cost, Expr.cost, wireOtccaTargetIface, ReductionDsl.bits]

private theorem lWire_handle_cost_pos {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (k : ℕ) :
    (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (k + 1)))).handle.cost ≤
      2 ^ 26 + 2 ^ 13 * (k + 1) := by
  have h1 : (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (k + 1)))).handle.cost =
      (liftRed (wireOtccaTargetIfaceR ℓ Pt w hw0)
        (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw0))
        (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (k + 1)))).handle.cost :=
    Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_cost _
  rw [h1]
  have htc := lWireRed_hcost (Pt := Pt) (ℓ := ℓ) C encT idOf (k + 1) 0
  simp only [fsCostedRedsInst, hℓ, ↓reduceIte] at htc
  have heq : (liftRed (wireOtccaTargetIfaceR ℓ Pt w hw0)
        (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw0))
        (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (k + 1)))).totalCost (k + 1) =
      (liftRed (wireOtccaTargetIface ℓ Pt)
        (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
        (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (k + 1))).totalCost (k + 1) :=
    Computational.Proofs.WordRAM.Session.FsReSamp.liftRed_reSampR_totalCost _ _ _ _ _
  rw [← heq] at htc
  unfold ReductionDsl.CostedReduction.totalCost at htc
  have hmul : (k + 1) * (liftRed (wireOtccaTargetIfaceR ℓ Pt w hw0)
        (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw0))
        (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (k + 1)))).handle.cost ≤
      CryptoVerification.E2E.ratchetFsAdapterBudgetN (k + 1) 0 := by
    have hm1 := le_max_right
      ((withOpQ (wireOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw0))).uCost)
      ((liftRed (wireOtccaTargetIfaceR ℓ Pt w hw0)
        (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw0))
        (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (k + 1)))).handle.cost +
        (slotOtccaCodec ℓ Pt).codecCost)
    have hm2 := Nat.mul_le_mul_left (k + 1) hm1
    nlinarith
  unfold CryptoVerification.E2E.ratchetFsAdapterBudgetN at hmul
  have hlog : Nat.log 2 0 = 0 := by simp
  rw [hlog] at hmul
  have hdiv : (k + 1) * (2 ^ 26 + 2 ^ 13 * (k + 1)) ≥
      2 ^ 24 * (k + 1 + 1) + 2 ^ 10 * (k + 1 + 1) ^ 2 + 2 ^ 12 * (k + 1 + 1) * 1 := by
    nlinarith
  nlinarith

theorem exprCost_renameM_eq {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (f : ∀ ⦃a⦄, Var Γ a → Var Δ a) (e : Expr O Γ t),
      (e.renameM f).cost = e.cost
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .nil | _, _, _, _, .none => rfl
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .tget a b | _, _, _, f, .appendL _ a b => by
    simp only [Expr.renameM, Expr.cost, exprCost_renameM_eq _ a, exprCost_renameM_eq _ b]
  | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a
  | _, _, _, f, .not a | _, _, _, f, .fst a | _, _, _, f, .snd a | _, _, _, f, .inl a
  | _, _, _, f, .inr a | _, _, _, f, .some a | _, _, _, f, .op _ a | _, _, _, f, .len a
  | _, _, _, f, .tconst a => by
    simp only [Expr.renameM, Expr.cost, exprCost_renameM_eq _ a]
  | _, _, _, f, .ite c a b | _, _, _, f, .caseOpt c a b | _, _, _, f, .caseSum c a b
  | _, _, _, f, .foldrB _ c a b | _, _, _, f, .tset c a b => by
    simp only [Expr.renameM, Expr.cost, exprCost_renameM_eq _ c,
      exprCost_renameM_eq _ a, exprCost_renameM_eq _ b]
  | _, _, _, f, .letE a b | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b
  | _, _, _, f, .mapB _ a b => by
    simp only [Expr.renameM, Expr.cost, exprCost_renameM_eq _ a, exprCost_renameM_eq _ b]

theorem compCost_renameM_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (f : ∀ ⦃a⦄, Var Γ a → Var Δ a) (c : Comp O I Γ t),
      (c.renameM f).cost = c.cost
  | _, _, _, f, .ret e | _, _, _, f, .sample _ e | _, _, _, f, .query _ e => by
    simp only [Comp.renameM, Comp.cost, exprCost_renameM_eq]
  | _, _, _, f, .bind c k => by
    simp only [Comp.renameM, Comp.cost, compCost_renameM_eq _ c, compCost_renameM_eq _ k]
  | _, _, _, f, .iter _ e b | _, _, _, f, .findM _ e b | _, _, _, f, .anyM _ e b
  | _, _, _, f, .mapM _ e b => by
    simp only [Comp.renameM, Comp.cost, exprCost_renameM_eq _ e, compCost_renameM_eq _ b]
  | _, _, _, f, .ite b c d | _, _, _, f, .caseOpt b c d | _, _, _, f, .caseSum b c d => by
    simp only [Comp.renameM, Comp.cost, exprCost_renameM_eq _ b,
      compCost_renameM_eq _ c, compCost_renameM_eq _ d]
  | _, _, _, f, .consumeFirstM _ l p mk => by
    simp only [Comp.renameM, Comp.cost, exprCost_renameM_eq _ l,
      compCost_renameM_eq _ p, exprCost_renameM_eq _ mk]
  | _, _, _, f, .foldM _ l z fn => by
    simp only [Comp.renameM, Comp.cost, exprCost_renameM_eq _ l,
      exprCost_renameM_eq _ z, compCost_renameM_eq _ fn]

theorem lWire_handle_cost {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) :
    (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR))).handle.cost ≤
      2 ^ 26 + 2 ^ 13 * qR := by
  cases qR with
  | succ k => exact lWire_handle_cost_pos hw0 hℓ C encT idOf k
  | zero =>
    have hcost_unlift :
        (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf 0).handle.cost ≤
          ℓ + 2 ^ 18 := by
      dsimp only [fsLWireRedAtomic, compilePureRed,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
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
      simp only [Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
        ReductionDsl.Expr.wkTop1, Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
        lIdsExpr, lHeaderExpr, saltOfSlotAdExpr, eqSaltExpr, eqWireSignalHdrExpr,
        optBytesEqExpr, fitPlainExpr, opPure, opPtEncPk, pkLitExpr,
        Expr.renameM, Comp.renameM, Comp.cost, Expr.cost, wireOtccaTargetIface,
        atomicFsOps, ReductionDsl.Ops.sum, Sum.elim,
        ReductionDsl.AtomicPureOp.cost,
        PNat.val_ofNat, List.Vector.toList_length, Nat.zero_mul]
      have hpk : (CryptoVerification.E2E.vecU8
          CryptoGames.Ratchet.LibsignalInst.dummyKey.bytes).length = 32 := by
        simp [CryptoVerification.E2E.vecU8, List.Vector.toList_length]
      have hb0 : ReductionDsl.bits 0 ≤ 2 := by decide
      have hb1 : ReductionDsl.bits 1 ≤ 2 := by decide
      have hb2 : ReductionDsl.bits 2 ≤ 2 := by decide
      try rw [hpk]
      omega
    have hpos : ∀ o : (atomicFsOps ℓ Pt C encT).Op, 1 ≤ (atomicFsOps ℓ Pt C encT).cost o := by
      rintro (o | o | o)
      · show 1 ≤ o.cost ℓ
        cases o <;> simp only [ReductionDsl.AtomicPureOp.cost] <;>
          first | omega | (exact Nat.le_trans (PNat.pos _) (Nat.le_add_right _ _))
                | (exact PNat.pos _)
      · cases o; show 1 ≤ 4; omega
      · cases o <;> simp only [atomicFsOps, ReductionDsl.Ops.sum, Sum.elim, ReductionDsl.AtomicSymOp.cost] <;> omega
    have hP : Computational.Proofs.ReductionDsl.OpQuery.PostLe
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) := by
      intro o h
      rcases o with o | o | o
      · simp [fsTblAdv, fsTbl,
          Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
          Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none'] at h
      · cases o; show 1 + 4 ≤ 9 * 4; omega
      · have ho : 1 ≤ (atomicFsOps ℓ Pt C encT).cost (.inr (.inr o)) := hpos (.inr (.inr o))
        cases o <;>
          (have hcost : ((fsTblAdv ℓ Pt C encT (WireG ℓ) (.inr (.inr _))).get h).post.cost = 1 := rfl;
           omega)
    dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed]
    rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_cost,
      Computational.Proofs.WordRAM.Session.FsReSamp.liftC_reSampC_cost]
    have h20 := (Computational.Proofs.ReductionDsl.OpQuery.liftC_cost_le'
      (I := wireOtccaTargetIface ℓ Pt)
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (tbl := fsTblAdv ℓ Pt C encT (WireG ℓ))
      (stbl := noStbl (wireOtccaTargetIface ℓ Pt))
      hpos hP (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf 0).handle).2
    omega

theorem fsEMF0_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (o : AtomicPureOp)
    (ho : Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB o = true)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl o) x ≤
      1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o x :=
  fsEMF0_opTableOKSize ℓ Pt C encT w hw64 (.inl o)
    (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB_covers ℓ Pt w hw64 o ho) x

/-! ## 4. Pure-op `exprExtra`, `valFitsW`, and `LWireOK` combinators -/

/-- Reachable state invariant for `lWireRed`: salt table length plus remaining fuel ≤ `fsQ q`,
and all stored slot indices are strictly `< fsQ q`. -/
@[expose] def lWireReach (q : ℕ) (k : ℕ)
    (s : List (BitVec 256 × ℕ) × (Bool × Bool)) : Prop :=
  s.1.length + k ≤ fsQ q ∧ ∀ e ∈ s.1, e.2 < fsQ q

/-- Per-query precondition on `fsPadIface … (WireG ℓ) (wireOtccaTargetIfaceR …)` queries
emitted by `lWireRed`. -/
@[expose] def lWireQ {Pt : Type} [BitCodec Pt] [Zero Pt] (ℓ w n : ℕ) (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ g' : (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
      ((fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)).dom g').denote →
        Prop
  | .inl (.inl _), _ => True
  | .inl (.inr (.inl s)), _ => nomatch s.2
  | .inl (.inr (.inr .enc)), (_, (h, m)) =>
      (BitCodec.encode (wireSignalHdrOfV h)).length + (BitCodec.encode m).length ≤
        sessSendMaxSlot ℓ + 328
  | .inl (.inr (.inr .dec)), (_, (ser, _)) =>
      (BitCodec.encode ser).length ≤ sessQueryMaxSlot ℓ n
  | .inr _, _ => False

theorem loopX_le_mul {α : Type} (K : ℕ) (xs : List α) (f : α → ℕ) (M : ℕ)
    (hf : ∀ x ∈ xs.take K, f x ≤ M) :
    loopX K xs f ≤ K * M := by
  unfold loopX
  have hmap : ∀ (ys : List α), (∀ x ∈ ys, f x ≤ M) → (ys.map f).sum ≤ ys.length * M := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have ha := hys a (by simp)
      have htl := ih (fun x hx => hys x (List.mem_cons_of_mem _ hx))
      omega
  have h1 := hmap (xs.take K) hf
  have hlen : (xs.take K).length ≤ K := by simp
  exact h1.trans (Nat.mul_le_mul_right M hlen)

theorem fits_of_le_pow32 {w x : ℕ} (hw64 : 64 ≤ w) (hx : x < 2 ^ 32) : Fits w x := by
  show x < 2 ^ w
  have : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem fits_fsQ {w q : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) : Fits w (fsQ q) := by
  refine fits_of_le_pow32 hw64 ?_
  unfold fsQ; omega

theorem valFitsW_bv256 {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (v : BitVec 256) : ValFitsW w (aEnc ℓ Pt) BV256 v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [encode_bitVec_length]
  exact fits_of_le_pow32 hw64 (by decide)

theorem valFitsW_u8 {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (v : BitVec 8) : ValFitsW w (aEnc ℓ Pt) U8 v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [encode_bitVec_length]
  exact fits_of_le_pow32 hw64 (by decide)

theorem valFitsW_u32 {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (v : BitVec 32) : ValFitsW w (aEnc ℓ Pt) U32 v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [encode_bitVec_length]
  exact fits_of_le_pow32 hw64 (by decide)

theorem valFitsW_u64 {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (v : BitVec 64) : ValFitsW w (aEnc ℓ Pt) U64 v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [encode_bitVec_length]
  exact fits_of_le_pow32 hw64 (by decide)

theorem valFitsW_pk {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (v : PublicKey) : ValFitsW w (aEnc ℓ Pt) PK v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [encode_pk_length]
  exact fits_of_le_pow32 hw64 (by decide)

theorem valFitsW_plain {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (hℓ : ℓ < 10 ^ 6) (v : Plain ℓ) : ValFitsW w (aEnc ℓ Pt) PlainT v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [encode_vec8_length]
  exact fits_of_le_pow32 hw64 (by omega)

theorem valFitsW_bytes_fixed {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    {m : ℕ+} (bs : List (BitVec 8)) (hl : bs.length ≤ 256) :
    ValFitsW w (aEnc ℓ Pt) (B m) bs := by
  show (BitCodec.encode bs).length < 2 ^ w
  rw [encode_bytes_length]
  exact fits_of_le_pow32 hw64 (by omega)

theorem valFitsW_wireSaltList {Pt : Type} [BitCodec Pt] {ℓ w q : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (salts : List (BitVec 256 × ℕ))
    (hlen : salts.length ≤ fsQ q) (h : ∀ e ∈ salts, e.2 < fsQ q) :
    ValFitsW w (aEnc ℓ Pt) (.list (.prod BV256 .nat)) salts := by
  have hfs : fsQ q < 2 ^ 32 := by unfold fsQ; omega
  refine ⟨fits_of_le_pow32 hw64 (by omega), fun e he => ⟨valFitsW_bv256 hw64 e.1, ?_⟩⟩
  exact fits_of_le_pow32 hw64 (Nat.lt_trans (h e he) hfs)

theorem bv256Eq_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (a b : BitVec 256) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl .bv256Eq) (a, b) ≤ 2 ^ 16 := by
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT .bv256Eq rfl (a, b)
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost .bv256Eq +
      1377 * compSz ℓ Pt w .bv256Eq (a, b) ≤ 2 ^ 16 := by
    simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    omega
  exact h.trans h1

theorem bytesLit66_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (bs : List (BitVec 8)) (hbs : bs.length = 66) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesLit 66 bs)) () ≤ 2 ^ 19 := by
  have hcov : Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB
      (.bytesLit 66 bs) = true := by
    change decide (bs.length ≤ Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK) = true
    rw [hbs]; decide
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT (.bytesLit 66 bs) hcov ()
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost (.bytesLit 66 bs) +
      1377 * compSz ℓ Pt w (.bytesLit 66 bs) () ≤ 2 ^ 19 := by
    simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io,
      PNat.val_ofNat, hbs]
    omega
  exact h.trans h1

theorem u8Lit_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (b : BitVec 8) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl (.u8Lit b)) () ≤ 2 ^ 15 := by
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT (.u8Lit b) rfl ()
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost (.u8Lit b) +
      1377 * compSz ℓ Pt w (.u8Lit b) () ≤ 2 ^ 15 := by
    change 1377 * 1 + 1377 * (1 + 1) ≤ 2 ^ 15; decide
  exact h.trans h1

theorem u32OfNat_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (hw192 : w ≤ 192) (C : Crypto) (encT : Pt → PublicKey) (x : ℕ) (hx : Fits w x) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl .u32OfNat) x ≤ 2 ^ 15 := by
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT .u32OfNat rfl x
  have hlt : x < 2 ^ 192 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hw192)
  have hbits : ReductionDsl.bits x ≤ 192 :=
    Computational.Proofs.WordRAM.Compile.CodeSizeReq.bits_le_of_lt_two_pow (by decide : 1 ≤ 192) hlt
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost .u32OfNat +
      1377 * compSz ℓ Pt w .u32OfNat x ≤ 2 ^ 15 := by
    simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    omega
  exact h.trans h1

theorem pbytesLit32_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (bs : List UInt8) (hbs : bs.length = 32) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl (.pbytesLit 32 bs)) () ≤ 2 ^ 19 := by
  have hcov : Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB
      (.pbytesLit 32 bs) = true := by
    change decide (bs.length ≤ Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK) = true
    rw [hbs]; decide
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT (.pbytesLit 32 bs) hcov ()
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost (.pbytesLit 32 bs) +
      1377 * compSz ℓ Pt w (.pbytesLit 32 bs) () ≤ 2 ^ 19 := by
    simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io,
      PNat.val_ofNat, hbs]
    omega
  exact h.trans h1

theorem pkOfPbytes_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (bs : List UInt8) (hbs : bs.length = 32) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl .pkOfPbytes) bs ≤ 2 ^ 17 := by
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT .pkOfPbytes rfl bs
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost .pkOfPbytes +
      1377 * compSz ℓ Pt w .pkOfPbytes bs ≤ 2 ^ 17 := by
    simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io, hbs]
    omega
  exact h.trans h1

theorem u8Eq_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (a b : BitVec 8) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl .u8Eq) (a, b) ≤ 2 ^ 15 := by
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT .u8Eq rfl (a, b)
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost .u8Eq +
      1377 * compSz ℓ Pt w .u8Eq (a, b) ≤ 2 ^ 15 := by
    simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    omega
  exact h.trans h1

theorem u32Eq_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (a b : BitVec 32) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl .u32Eq) (a, b) ≤ 2 ^ 15 := by
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT .u32Eq rfl (a, b)
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost .u32Eq +
      1377 * compSz ℓ Pt w .u32Eq (a, b) ≤ 2 ^ 15 := by
    simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    omega
  exact h.trans h1

theorem pkEq_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (a b : PublicKey) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl .pkEq) (a, b) ≤ 2 ^ 16 := by
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT .pkEq rfl (a, b)
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost .pkEq +
      1377 * compSz ℓ Pt w .pkEq (a, b) ≤ 2 ^ 16 := by
    simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    omega
  exact h.trans h1

theorem bytesEq32_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (a b : List (BitVec 8)) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) (a, b) ≤
      1377 * (min a.length b.length / w + 1) + 2 ^ 18 := by
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT (.bytesEq 32 32) rfl (a, b)
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) +
      1377 * compSz ℓ Pt w (.bytesEq 32 32) (a, b) ≤
      1377 * (min a.length b.length / w + 1) + 2 ^ 18 := by
    simp only [compSz, ReductionDsl.AtomicPureOp.cost, PNat.val_ofNat]
    omega
  exact h.trans h1

theorem fitPlain_opX_le {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (bs : List (BitVec 8)) :
    (fsEMF0 ℓ Pt C encT w).opX (.inl .fitPlain) bs ≤
      1377 * (2 * (ℓ / 32) + (bs.length + 31) / 32 + 4) := by
  have h := fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT .fitPlain rfl bs
  have h1 : 1377 * (atomicPureOps ℓ Pt).cost .fitPlain +
      1377 * compSz ℓ Pt w .fitPlain bs ≤
      1377 * (2 * (ℓ / 32) + (bs.length + 31) / 32 + 4) := by
    simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    omega
  exact h.trans h1

theorem lWire_ioW_fits {ℓ w n qep q : ℕ} (hw192 : w ≤ 192)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (k : ℕ) (hk : k ≤ n + 2 ^ 28) :
    Fits w (opFitsK * w * k) := by
  have hHead := sessionRAMTimeMax_fits_headroom hW
  show opFitsK * w * k < 2 ^ w
  have h1 : opFitsK * w * k ≤ 16 * (w + 1) * (n + 2 ^ 28) := by
    unfold opFitsK
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) hk
  have hq1 : 9 ≤ (q + 3) ^ 2 := by nlinarith
  have h2a : 16 * (w + 1) * 2 ^ 28 ≤ 16 * 193 * 2 ^ 28 := by omega
  have h2b : 16 * 193 * 2 ^ 28 ≤ 2 ^ 43 * 9 := by decide
  have h2c : 2 ^ 43 * 9 ≤ 2 ^ 43 * (q + 3) ^ 2 := Nat.mul_le_mul_left _ hq1
  have h3a : 16 * (w + 1) * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
    have ha : 16 * (w + 1) * n ≤ 16 * (w + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    have hb : 16 ≤ 2048 * (q + 3) := by omega
    have hc : 16 * ((w + 1) * (n + 1)) ≤ (2048 * (q + 3)) * ((w + 1) * (n + 1)) :=
      Nat.mul_le_mul_right _ hb
    have hd : 16 * (w + 1) * (n + 1) = 16 * ((w + 1) * (n + 1)) := by rw [Nat.mul_assoc]
    have he : 2048 * (w + 1) * (q + 3) * (n + 1) = (2048 * (q + 3)) * ((w + 1) * (n + 1)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have h4 : 16 * (w + 1) * (n + 2 ^ 28) = 16 * (w + 1) * n + 16 * (w + 1) * 2 ^ 28 :=
    Nat.mul_add _ _ _
  omega

/-- Unified `exactX + compFitsW + compQFit + gsupp` bundle for sub-computations of `lWireRed`. -/
structure LWireOK {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (n : ℕ) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)) Γ t)
    (ρ : Env Γ) (bx : ℕ) (P : t.denote → Prop) : Prop where
  hx : exactX (fsWirePadA ℓ Pt C encT w hw0 n) (fsEMF0 ℓ Pt C encT w)
    (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0)
      (wireOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode) c ρ ≤ bx
  hfit : compFitsW w (aEnc ℓ Pt) (fsWirePadA ℓ Pt C encT w hw0 n) c ρ
  hq : compQFit (fsWirePadA ℓ Pt C encT w hw0 n) (lWireQ ℓ w n hw0 C encT) c ρ
  hval : ∀ v ∈ gsupp (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0))
    (fsWirePadA ℓ Pt C encT w hw0 n) (wireEval c ρ), ValFitsW w (aEnc ℓ Pt) t v
  hpost : ∀ v ∈ gsupp (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0))
    (fsWirePadA ℓ Pt C encT w hw0 n) (wireEval c ρ), P v

theorem LWireOK.weaken {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} {hw0 : 0 < w} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)) Γ t}
    {ρ : Env Γ} {b₁ b₂ : ℕ} {P Q : t.denote → Prop}
    (h : LWireOK n hw0 C encT c ρ b₁ P) (hb : b₁ ≤ b₂) (hp : ∀ v, P v → Q v) :
    LWireOK n hw0 C encT c ρ b₂ Q where
  hx := h.hx.trans hb
  hfit := h.hfit
  hq := h.hq
  hval := h.hval
  hpost v hv := hp v (h.hpost v hv)

theorem LWireOK.bind {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} {hw0 : 0 < w} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)) Γ t}
    {k : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)) (t :: Γ) u}
    {ρ : Env Γ} {bc bk : ℕ} {Pc : t.denote → Prop} {Pk : u.denote → Prop}
    (hc : LWireOK n hw0 C encT c ρ bc Pc)
    (hk : ∀ x, Pc x → ValFitsW w (aEnc ℓ Pt) t x → LWireOK n hw0 C encT k (.cons x ρ) bk Pk) :
    LWireOK n hw0 C encT (.bind c k) ρ (bc + bk) Pk where
  hx := by
    dsimp only [exactX]
    have hs : sSup ((fun x => exactX (fsWirePadA ℓ Pt C encT w hw0 n) (fsEMF0 ℓ Pt C encT w)
        (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0)
          (wireOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode) k (.cons x ρ)) ''
        gsupp (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0))
          (fsWirePadA ℓ Pt C encT w hw0 n) (wireEval c ρ)) ≤ bk := by
      refine csSup_le' ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hk x (hc.hpost x hx) (hc.hval x hx)).hx
    exact Nat.add_le_add hc.hx hs
  hfit := ⟨hc.hfit, fun x hx =>
    ⟨hc.hval x hx, (hk x (hc.hpost x hx) (hc.hval x hx)).hfit⟩⟩
  hq := ⟨hc.hq, fun x hx => (hk x (hc.hpost x hx) (hc.hval x hx)).hq⟩
  hval v hv := by
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
    exact (hk x (hc.hpost x hx) (hc.hval x hx)).hval v hv'
  hpost v hv := by
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
    exact (hk x (hc.hpost x hx) (hc.hval x hx)).hpost v hv'

theorem LWireOK.ret {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} {hw0 : 0 < w} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (ρ : Env Γ) (bx : ℕ) (P : t.denote → Prop)
    (hx : exprExtra (fsEMF0 ℓ Pt C encT w) e ρ ≤ bx)
    (hfit : exprFitsW w (aEnc ℓ Pt) e ρ)
    (hval : ValFitsW w (aEnc ℓ Pt) t (e.eval ρ))
    (hp : P (e.eval ρ)) :
    LWireOK n hw0 C encT (.ret e) ρ bx P where
  hx := hx
  hfit := hfit
  hq := trivial
  hval v hv := by cases mem_gsupp_pure hv; exact hval
  hpost v hv := by cases mem_gsupp_pure hv; exact hp

theorem LWireOK.query {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} {hw0 : 0 < w} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (g : (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)).Tag)
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ
      ((fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)).dom g))
    (ρ : Env Γ) (be bq : ℕ)
    (P : ((fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)).cod g).denote → Prop)
    (hxe : exprExtra (fsEMF0 ℓ Pt C encT w) e ρ ≤ be)
    (hxq : (wireOtccaQC ℓ Pt C encT w hw0 n).XQ g (e.eval ρ) + 6 ≤ bq)
    (hfit : exprFitsW w (aEnc ℓ Pt) e ρ)
    (hq : lWireQ ℓ w n hw0 C encT g (e.eval ρ))
    (hval : ∀ y, fsWirePadA ℓ Pt C encT w hw0 n g (e.eval ρ) y → ValFitsW w (aEnc ℓ Pt) _ y)
    (hp : ∀ y, fsWirePadA ℓ Pt C encT w hw0 n g (e.eval ρ) y → P y) :
    LWireOK n hw0 C encT (.query g e) ρ (be + bq) P where
  hx := by
    change exprExtra _ e ρ + ((wireOtccaQC ℓ Pt C encT w hw0 n).XQ g (e.eval ρ) + 6) ≤ be + bq
    exact Nat.add_le_add hxe hxq
  hfit := ⟨hfit, hval⟩
  hq := hq
  hval v hv := hval v (gsupp_query_inr_subset _ g (e.eval ρ) hv)
  hpost v hv := hp v (gsupp_query_inr_subset _ g (e.eval ρ) hv)

theorem LWireOK.ite {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} {hw0 : 0 < w} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool)
    (ct cf : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)) Γ t)
    (ρ : Env Γ) (bb bc : ℕ) (P : t.denote → Prop)
    (hxb : exprExtra (fsEMF0 ℓ Pt C encT w) b ρ ≤ bb)
    (hfb : exprFitsW w (aEnc ℓ Pt) b ρ)
    (hbr : if b.eval ρ then LWireOK n hw0 C encT ct ρ bc P
           else LWireOK n hw0 C encT cf ρ bc P) :
    LWireOK n hw0 C encT (.ite b ct cf) ρ (bb + bc) P where
  hx := by
    dsimp only [exactX]
    cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    · exact Nat.add_le_add hxb hbr.hx
    · exact Nat.add_le_add hxb hbr.hx
  hfit := ⟨hfb, by
    cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbr ⊢ <;> exact hbr.hfit⟩
  hq := by
    dsimp only [compQFit]
    cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbr ⊢ <;> exact hbr.hq
  hval v hv := by
    dsimp only [wireEval] at hv
    cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbr hv
    · exact hbr.hval v hv
    · exact hbr.hval v hv
  hpost v hv := by
    dsimp only [wireEval] at hv
    cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbr hv
    · exact hbr.hpost v hv
    · exact hbr.hpost v hv

theorem LWireOK.caseOpt {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} {hw0 : 0 < w} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt a))
    (cn : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)) Γ t)
    (cs : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)) (a :: Γ) t)
    (ρ : Env Γ) (be bc : ℕ) (P : t.denote → Prop)
    (hxe : exprExtra (fsEMF0 ℓ Pt C encT w) e ρ ≤ be)
    (hfe : exprFitsW w (aEnc ℓ Pt) e ρ)
    (hn : e.eval ρ = none → LWireOK n hw0 C encT cn ρ bc P)
    (hs : ∀ x, e.eval ρ = some x → LWireOK n hw0 C encT cs (.cons x ρ) bc P) :
    LWireOK n hw0 C encT (.caseOpt e cn cs) ρ (be + bc) P where
  hx := by
    dsimp only [exactX]
    cases he : e.eval ρ with
    | none => exact Nat.add_le_add hxe (hn he).hx
    | some x => exact Nat.add_le_add hxe (hs x he).hx
  hfit := ⟨hfe, by cases he : e.eval ρ with | none => exact (hn he).hfit | some x => exact (hs x he).hfit⟩
  hq := by
    dsimp only [compQFit]
    cases he : e.eval ρ with
    | none => exact (hn he).hq
    | some x => exact (hs x he).hq
  hval v hv := by
    dsimp only [wireEval] at hv
    cases he : e.eval ρ with
    | none => exact (hn he).hval v (by simpa [he] using hv)
    | some x => exact (hs x he).hval v (by simpa [he] using hv)
  hpost v hv := by
    dsimp only [wireEval] at hv
    cases he : e.eval ρ with
    | none => exact (hn he).hpost v (by simpa [he] using hv)
    | some x => exact (hs x he).hpost v (by simpa [he] using hv)

end Computational.Proofs.WordRAM.Session.FsSimLWireBase
