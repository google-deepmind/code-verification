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
# Concrete 1-Stage Simulation for `pubRed` (`pubRed_instSimRW`, SESS-FS-1)

**Not trusted.** Completes `FsInstAdv1SimRW` for `cd.pubRed` (`SESS-FS-1`) by combining:
- `FsSim1Inst` shared 1-stage deserializer/serializer/node-count helpers,
- `FsSimPubXQ` per-tag challenge-query `XQ` bound (`pubQC_XQ_le`),
- `FsSimPubXStep` per-step `exactX` bound (`pub_xStep`), `pubHandle_cost`, and `advDflt_congr_heq`,
- `pub_serStep` (`slot`/`pub` reply serializer time & `decR` inverse), and
- `pub_fitsStep` (`compFitsW` preservation on the lifted `pubRed` handle).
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
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstAdv1SimRW RedHolesRBG)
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

open Computational.Proofs.WordRAM.Session.FsSim1Inst (compQFit_of_queriesIn desFin_oneStage
  desInit_oneStage desStep_pub fsClass_unpack fsCovPrimAns_dflt fsCovPrimAns_simAdv fsDelta
  fsG_range_lawful gsuppFiniteAll_of_padA hmax_fs_fits lPubOfExpr_fits_and_x nativeWire_decodeOut
  pubHandle_nodes serFin_oneStage serInit_oneStage valFitsW_fsPubQenc)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (advDflt_congr_heq lPubOfExpr_renameM
  pubHandle_cost pub_xStep qFree_lPubOfExpr)

namespace Computational.Proofs.WordRAM.Session.FsSimPubInst

section PubRTTime
variable {Pt : Type} [BitCodec Pt] {ℓ : ℕ}

theorem pubRT_time_arm0 (w : ℕ) (o : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inl o) ≤
      48 * ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inl o)).length + 2 ^ 12 := by
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt lctT) rfl
    ([] ++ [true]) o
  have hc : flatTimeConst (S := atomicSig ℓ Pt) (.opt lctT) ([] ++ [true]) ≤ 1024 :=
    Nat.le_of_ble_eq_true rfl
  have hn : (navCode ([] : List Bool)).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer] at ht hc hn ⊢
  omega

theorem pubRT_time_arm1 (w : ℕ) (o : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inl o)) ≤
      48 * ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inl o))).length + 2 ^ 12 := by
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt fsSendStT) rfl
    (([] ++ [true]) ++ [true]) o
  have hc : flatTimeConst (S := atomicSig ℓ Pt) (.opt fsSendStT) (([] ++ [true]) ++ [true]) ≤ 1024 :=
    Nat.le_of_ble_eq_true rfl
  have hn : (navCode ([] : List Bool)).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  have hn1 : (navCode ([] ++ [true] : List Bool)).length ≤ 32 := Nat.le_of_ble_eq_true rfl
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer] at ht hc hn hn1 ⊢
  omega

theorem pubRT_time_arm3 (w : ℕ) (o : Option (fsRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inr o))) ≤
      48 * ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr o)))).length + 2 ^ 12 := by
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (.opt (fsRrT (.prod lpubT PlainT))) rfl ((([] ++ [true]) ++ [true]) ++ [true]) o
  have hc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (fsRrT (.prod lpubT PlainT)))
      ((([] ++ [true]) ++ [true]) ++ [true]) ≤ 1024 :=
    Nat.le_of_ble_eq_true rfl
  have hn : (navCode ([] : List Bool)).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  have hn1 : (navCode ([] ++ [true] : List Bool)).length ≤ 32 := Nat.le_of_ble_eq_true rfl
  have hn2 : (navCode (([] ++ [true]) ++ [true] : List Bool)).length ≤ 32 :=
    Nat.le_of_ble_eq_true rfl
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer] at ht hc hn hn1 hn2 ⊢
  omega

theorem pubRT_listTime_le (w : ℕ) (sk : List (ℕ × BitVec 256)) :
    listTimeSum (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) rfl [false]).time sk ≤
      200 * (Computational.Proofs.WordRAM.Session.FsPhaseCodec.encodeListBits (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) rfl [false]).bits
        sk).length := by
  induction sk with
  | nil => simp [listTimeSum, Computational.Proofs.WordRAM.Session.FsPhaseCodec.encodeListBits]
  | cons e rest ih =>
      have he := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (.prod .nat BV256) rfl [false] e
      have hc : flatTimeConst (S := atomicSig ℓ Pt) (.prod .nat BV256) [false] ≤ 128 :=
        Nat.le_of_ble_eq_true rfl
      dsimp only [listTimeSum, Computational.Proofs.WordRAM.Session.FsPhaseCodec.encodeListBits, flatNSer] at he hc ih ⊢
      simp only [List.length_cons, List.length_append]
      omega

theorem pubRT_time_arm2 (w : ℕ)
    (o : Option ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)) :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inl o))) ≤
      200 * ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inl o)))).length +
        2 ^ 14 := by
  have hn : (navCode ([] : List Bool)).length ≤ 16 := Nat.le_of_ble_eq_true rfl
  have hn1 : (navCode ([] ++ [true] : List Bool)).length ≤ 32 := Nat.le_of_ble_eq_true rfl
  have hn2 : (navCode (([] ++ [true]) ++ [true] : List Bool)).length ≤ 32 :=
    Nat.le_of_ble_eq_true rfl
  rcases o with _ | ⟨ss, ck, idx, sk⟩
  · have hn3 : (navCode ((([] ++ [true]) ++ [true]) ++ [true] : List Bool)).length ≤ 32 :=
      Nat.le_of_ble_eq_true rfl
    dsimp only [fsPubRTSer, tserUntaggedSum, fsCrOptTSer, tserOpt] at hn hn1 hn2 hn3 ⊢
    omega
  · have hn3 : (navCode ((([] ++ [true]) ++ [true]) ++ [true] : List Bool)).length ≤ 32 :=
      Nat.le_of_ble_eq_true rfl
    have hn4 : (navCode (((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++
        [true]) ++ [true])).length ≤ 32 := Nat.le_of_ble_eq_true rfl
    have hn5 : (navCode ((((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++
        [true]) ++ [true]) ++ [true])).length ≤ 32 := Nat.le_of_ble_eq_true rfl
    have hss := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 fsSendStT rfl
      ((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [false]) ss
    have hck := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 BV256 rfl
      ((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true] ++ [false]) ck
    have hidx := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .nat rfl
      (((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true] ++ [true]) ++
        [false]) idx
    have hc1 : flatTimeConst (S := atomicSig ℓ Pt) fsSendStT
        ((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [false]) ≤ 1024 :=
      Nat.le_of_ble_eq_true rfl
    have hc2 : flatTimeConst (S := atomicSig ℓ Pt) BV256
        ((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true] ++ [false]) ≤
          1024 := Nat.le_of_ble_eq_true rfl
    have hc3 : flatTimeConst (S := atomicSig ℓ Pt) .nat
        (((((([] : List Bool) ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true] ++ [true]) ++
          [false]) ≤ 1024 := Nat.le_of_ble_eq_true rfl
    have hl := pubRT_listTime_le (ℓ := ℓ) (Pt := Pt) w sk
    dsimp only [fsPubRTSer, tserUntaggedSum, fsCrOptTSer, tserOpt, tserProd, fsRecvStTSer,
      tserList, flatNSer] at hn hn1 hn2 hn3 hn4 hn5 hss hck hidx hc1 hc2 hc3 hl ⊢
    simp only [List.length_cons, List.length_append] at hl ⊢
    omega

end PubRTTime

section PubRTBits
variable {Pt : Type} [BitCodec Pt] [Zero Pt] [Inhabited Pt] {ℓ : ℕ}


omit [Inhabited Pt] in
theorem pubRT_bits_tr (w : ℕ) (o : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inl o)).length =
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .tr)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .tr))) o).length := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer]
  erw [flatSer_bits]

omit [Inhabited Pt] in
theorem pubRT_bits_ch (w : ℕ) (o : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inl o)).length =
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .ch)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .ch))) o).length := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer]
  erw [flatSer_bits]

omit [Inhabited Pt] in
theorem pubRT_bits_cs (w : ℕ) (o : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inl o))).length =
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cs)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .cs))) o).length := by
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI, flatNSer]
  erw [flatSer_bits]

theorem pubRT_bits_cr (w : ℕ)
    (o : Option ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)) :
    ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inl o)))).length =
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cr)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .cr))) o).length := by
  rw [fsPubRTSer_bits_arm2, fsaeadPub_ans_layEnc .cr ()]
  rfl

end PubRTBits

theorem h1_get_z {S : ReductionDsl.Sig} {Γ : List (ReductionDsl.Ty S)} {t : ReductionDsl.Ty S}
    (x : t.denote) (ρ : ReductionDsl.Env Γ) : (ReductionDsl.Env.cons x ρ).get ReductionDsl.Var.zero = x := rfl
theorem h1_get_s {S : ReductionDsl.Sig} {Γ : List (ReductionDsl.Ty S)} {t u : ReductionDsl.Ty S}
    (x : u.denote) (ρ : ReductionDsl.Env Γ) (v : ReductionDsl.Var Γ t) :
    (ReductionDsl.Env.cons x ρ).get (ReductionDsl.Var.succ v) = ρ.get v := rfl

theorem pub_Pout_arm3 {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ n q : ℕ} (w : ℕ)
    (o : Option (fsRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote)
    (h : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr o)))).length ≤
      sessQueryMaxFs ℓ n + 9 * ℓ + 2 ^ 13) :
    2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inr o))) + 5) ≤ fsPubTS ℓ n q := by
  have := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w o
  dsimp only [sessQueryMaxFs, fsPubTS] at h ⊢
  omega

private theorem pub_serStep_tr_ch {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey)
    (t : (FsG Pt ℓ).Domain) (ht : ∃ x, t = .inl (.inl (.inl (.inl x)))) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    let S0 := fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []
    ∀ (s : RL0.σ.denote),
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + S0.time v.1 + 5) ≤ fsPubTS ℓ n q ∧
        (@nativeWire ((FsG Pt ℓ).Range t) (OracleRangeCodec.codec t)
          (OracleRangeCodec.dflt t)).decodeOut (S0.bits v.1) = (fsaeadPubCodec ℓ Pt).rdec t v.1 := by
  intro hw0 I_R I_pad _ _ A RL0 S0
  have hLaw := fsG_range_lawful hPtL t
  dsimp only [RL0, I_R, hw0]
  intro s v hv
  dsimp only [I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle] at hv
  rcases ht with ⟨⟨a, p, msg⟩ | ⟨a, ⟨p0, m0⟩, ⟨p1, m1⟩⟩, rfl⟩
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self] at hv
    simp only [Expr.eval, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
    erw [h1_get_s, h1_get_z] at hv
    simp only at hv
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx
    cases mem_gsupp_pure hy
    have hA : A (.inl (.inr (.inr .tr))) ((a, lpubV p), msg) x := gsupp_query_inr_subset A _ _ hx'
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .tr)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .tr))) x).length ≤ fsPubAnsCap ℓ q .tr :=
      hA.1
    have ht0 := pubRT_time_arm0 (ℓ := ℓ) (Pt := Pt) w x
    have hb := pubRT_bits_tr (ℓ := ℓ) (Pt := Pt) w x
    refine ⟨?_, ?_⟩
    swap
    · dsimp only [S0]; erw [fsPubRTSer_bits_arm0]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec _) hLaw _ _
    show 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inl x) + 5) ≤ fsPubTS ℓ n q
    have hbits := hb.trans_le hA1
    dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢
    omega
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self] at hv
    simp only [Expr.eval, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
    erw [h1_get_s, h1_get_z] at hv
    simp only at hv
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx
    cases mem_gsupp_pure hy
    have hA : A (.inl (.inr (.inr .ch))) ((a, lpubV p0), (m0, m1)) x := gsupp_query_inr_subset A _ _ hx'
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .ch)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .ch))) x).length ≤ fsPubAnsCap ℓ q .ch :=
      hA.1
    have ht0 := pubRT_time_arm0 (ℓ := ℓ) (Pt := Pt) w x
    have hb := pubRT_bits_ch (ℓ := ℓ) (Pt := Pt) w x
    refine ⟨?_, ?_⟩
    swap
    · dsimp only [S0]; erw [fsPubRTSer_bits_arm0]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec _) hLaw _ _
    show 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inl x) + 5) ≤ fsPubTS ℓ n q
    have hbits := hb.trans_le hA1
    dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢
    omega

private theorem pub_serStep_cs_cr {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey)
    (t : (FsG Pt ℓ).Domain)
    (ht : (∃ u, t = .inl (.inl (.inl (.inr u)))) ∨ (∃ u, t = .inl (.inl (.inr u)))) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    let S0 := fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []
    ∀ (s : RL0.σ.denote),
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + S0.time v.1 + 5) ≤ fsPubTS ℓ n q ∧
        (@nativeWire ((FsG Pt ℓ).Range t) (OracleRangeCodec.codec t)
          (OracleRangeCodec.dflt t)).decodeOut (S0.bits v.1) = (fsaeadPubCodec ℓ Pt).rdec t v.1 := by
  intro hw0 I_R I_pad _ _ A RL0 S0
  have hLaw := fsG_range_lawful hPtL t
  dsimp only [RL0, I_R, hw0]
  intro s v hv
  dsimp only [I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle] at hv
  rcases ht with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self] at hv
    simp only [Expr.eval, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
    erw [h1_get_s, h1_get_z] at hv
    simp only at hv
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx
    cases mem_gsupp_pure hy
    have hA : A (.inl (.inr (.inr .cs))) () x := gsupp_query_inr_subset A _ _ hx'
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cs)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .cs))) x).length ≤ fsPubAnsCap ℓ q .cs :=
      hA.1
    have ht0 := pubRT_time_arm1 (ℓ := ℓ) (Pt := Pt) w x
    have hb := pubRT_bits_cs (ℓ := ℓ) (Pt := Pt) w x
    refine ⟨?_, ?_⟩
    swap
    · dsimp only [S0]; erw [fsPubRTSer_bits_arm1]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec _) hLaw _ _
    show 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inl x)) + 5) ≤ fsPubTS ℓ n q
    have hbits := hb.trans_le hA1
    dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢
    omega
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self] at hv
    simp only [Expr.eval, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
    erw [h1_get_s, h1_get_z] at hv
    simp only at hv
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx
    cases mem_gsupp_pure hy
    have hA : A (.inl (.inr (.inr .cr))) () x := gsupp_query_inr_subset A _ _ hx'
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cr)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .cr))) x).length ≤ fsPubAnsCap ℓ q .cr :=
      hA.1
    have ht0 := pubRT_time_arm2 (ℓ := ℓ) (Pt := Pt) w x
    have hb := pubRT_bits_cr (ℓ := ℓ) (Pt := Pt) w x
    refine ⟨?_, ?_⟩
    swap
    · dsimp only [S0]; erw [fsPubRTSer_bits_arm2]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec _) hLaw _ _
    show 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inl x))) + 5) ≤ fsPubTS ℓ n q
    have hbits := hb.trans_le hA1
    dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢
    omega

private theorem pub_serStep_dl {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey)
    (t : (FsG Pt ℓ).Domain) (hqf : fsQueryFit ℓ n t) (ht : ∃ ac, t = .inl (.inr ac)) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    let S0 := fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []
    ∀ (s : RL0.σ.denote),
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + S0.time v.1 + 5) ≤ fsPubTS ℓ n q ∧
        (@nativeWire ((FsG Pt ℓ).Range t) (OracleRangeCodec.codec t)
          (OracleRangeCodec.dflt t)).decodeOut (S0.bits v.1) = (fsaeadPubCodec ℓ Pt).rdec t v.1 := by
  intro hw0 I_R I_pad _ _ A RL0 S0
  have hLaw := fsG_range_lawful hPtL t
  dsimp only [RL0, I_R, hw0]
  intro s v hv
  dsimp only [I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle] at hv
  have hEv : ∀ (c : ℕ × LCt) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT (Γ := lctT (ℓ := ℓ) (Pt := Pt) :: Γ)
        (Expr.snd (Expr.var Var.zero))).eval (Env.cons (lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := by
    intro c Γ ρ; rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]
  rcases ht with ⟨⟨a, c⟩, rfl⟩
  simp only [liftC, liftE, guardQ, qFree, fsTbl,
        ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        compilePureExpr, Expr.wkTop1, lPubOfExpr_renameM,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self] at hv
  rw [ite_eq_left] at hv
  swap
  · rfl
  simp only [Comp.inlR] at hv
  simp only [Expr.eval, wireEval,
    ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
  erw [h1_get_s, h1_get_z] at hv
  simp only at hv
  try erw [hEv c] at hv
  dsimp only [fsQueryFit] at hqf
  have hc2 : (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n := by
    simp only [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len (a, c)] at hqf
    have := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c
    omega
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · simp only [hp, Option.map] at hv
    cases mem_gsupp_pure hv
    refine ⟨?_, ?_⟩
    swap
    · dsimp only [S0]; erw [fsPubRTSer_bits_arm3]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec _) hLaw _ _
    apply pub_Pout_arm3 (n := n) (q := q)
    rw [fsPubRTSer_bits_arm3, Option.map_none,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_option_none_len]
    dsimp only [sessQueryMaxFs]; omega
  · simp only [hp, Option.map] at hv
    obtain ⟨x1, hx1, hv'⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1
    cases mem_gsupp_pure hy
    have hA : A (.inl (.inr (.inr .dl))) ((a, lpubV p), lctV c) x1 := gsupp_query_inr_subset A _ _ hx'
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .dl)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .dl))) x1).length ≤ fsPubAnsCap ℓ q .dl :=
      hA.1
    have hpLen := encode_lPubOf_le_encode_lct hp
    have hlpub : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p :=
      Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV p
    refine ⟨?_, ?_⟩
    swap
    · dsimp only [S0]; erw [fsPubRTSer_bits_arm3]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec _) hLaw _ _
    apply pub_Pout_arm3 (n := n) (q := q)
    rw [fsPubRTSer_bits_arm3]
    try erw [h1_get_z]
    rcases x1 with _ | (_ | ⟨st, _ | m⟩)
    · refine le_trans (b := 3) ?_ (by dsimp only [sessQueryMaxFs]; omega)
      exact Nat.le_of_ble_eq_true rfl
    · refine le_trans (b := 3) ?_ (by dsimp only [sessQueryMaxFs]; omega)
      exact Nat.le_of_ble_eq_true rfl
    · rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dl ((a, lpubV p), lctV c)
        (some (.inr (st, none)))] at hA1
      dsimp only [fsaeadPubWireBij, fsRrDec, OracleRangeCodec.codec, fsPubAnsCap] at hA1 ⊢
      exact hA1.trans (by dsimp only [sessQueryMaxFs]; omega)
    · change (true :: true :: (BitCodec.encode st ++
        (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)) ++ BitCodec.encode m)))).length ≤ _
      rw [hlpub]
      rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dl ((a, lpubV p), lctV c)
        (some (.inr (st, some m)))] at hA1
      change (true :: true :: (BitCodec.encode st ++ (true :: BitCodec.encode m))).length ≤
        9 * ℓ + 2 ^ 12 at hA1
      simp only [List.length_cons, List.length_append] at hA1 ⊢
      dsimp only [sessQueryMaxFs] at hc2 ⊢
      omega

private theorem pub_serStep_ij {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey)
    (t : (FsG Pt ℓ).Domain) (hqf : fsQueryFit ℓ n t) (ht : ∃ ac, t = .inr ac) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    let S0 := fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []
    ∀ (s : RL0.σ.denote),
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + S0.time v.1 + 5) ≤ fsPubTS ℓ n q ∧
        (@nativeWire ((FsG Pt ℓ).Range t) (OracleRangeCodec.codec t)
          (OracleRangeCodec.dflt t)).decodeOut (S0.bits v.1) = (fsaeadPubCodec ℓ Pt).rdec t v.1 := by
  intro hw0 I_R I_pad _ _ A RL0 S0
  have hLaw := fsG_range_lawful hPtL t
  dsimp only [RL0, I_R, hw0]
  intro s v hv
  dsimp only [I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle] at hv
  have hEv : ∀ (c : ℕ × LCt) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT (Γ := lctT (ℓ := ℓ) (Pt := Pt) :: Γ)
        (Expr.snd (Expr.var Var.zero))).eval (Env.cons (lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := by
    intro c Γ ρ; rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]
  rcases ht with ⟨⟨a, c⟩, rfl⟩
  simp only [liftC, liftE, guardQ, qFree, fsTbl,
        ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        compilePureExpr, Expr.wkTop1, lPubOfExpr_renameM,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self] at hv
  repeat (rw [ite_eq_left] at hv; swap; · rfl)
  simp only [Comp.inlR] at hv
  simp only [Expr.eval, wireEval,
    ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
  erw [h1_get_s, h1_get_z] at hv
  simp only at hv
  try erw [hEv c] at hv
  dsimp only [fsQueryFit] at hqf
  have hc2 : (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n := by
    simp only [
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len (a, c)] at hqf
    have := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c
    omega
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · simp only [hp, Option.map] at hv
    cases mem_gsupp_pure hv
    refine ⟨?_, ?_⟩
    swap
    · dsimp only [S0]; erw [fsPubRTSer_bits_arm3]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec _) hLaw _ _
    apply pub_Pout_arm3 (n := n) (q := q)
    rw [fsPubRTSer_bits_arm3]
    refine le_trans (b := 3) ?_ (by dsimp only [sessQueryMaxFs]; omega)
    cases s <;> exact Nat.le_of_ble_eq_true rfl
  · simp only [hp, Option.map] at hv
    obtain ⟨x1, hx1, hv'⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1
    cases mem_gsupp_pure hy
    have hA : A (.inl (.inr (.inr .ij))) ((a, lpubV p), lctV c) x1 := gsupp_query_inr_subset A _ _ hx'
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .ij)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .ij))) x1).length ≤ fsPubAnsCap ℓ q .ij :=
      hA.1
    have hpLen := encode_lPubOf_le_encode_lct hp
    have hlpub : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p :=
      Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV p
    refine ⟨?_, ?_⟩
    swap
    · dsimp only [S0]; erw [fsPubRTSer_bits_arm3]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec _) hLaw _ _
    apply pub_Pout_arm3 (n := n) (q := q)
    rw [fsPubRTSer_bits_arm3]
    try erw [h1_get_z]
    rcases x1 with _ | (_ | ⟨st, _ | m⟩)
    · refine le_trans (b := 3) ?_ (by dsimp only [sessQueryMaxFs]; omega)
      exact Nat.le_of_ble_eq_true rfl
    · refine le_trans (b := 3) ?_ (by dsimp only [sessQueryMaxFs]; omega)
      exact Nat.le_of_ble_eq_true rfl
    · rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .ij ((a, lpubV p), lctV c)
        (some (.inr (st, none)))] at hA1
      dsimp only [fsaeadPubWireBij, fsRrDec, OracleRangeCodec.codec, fsPubAnsCap] at hA1 ⊢
      exact hA1.trans (by dsimp only [sessQueryMaxFs]; omega)
    · change (true :: true :: (BitCodec.encode st ++
        (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)) ++ BitCodec.encode m)))).length ≤ _
      rw [hlpub]
      rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .ij ((a, lpubV p), lctV c)
        (some (.inr (st, some m)))] at hA1
      change (true :: true :: (BitCodec.encode st ++ (true :: BitCodec.encode m))).length ≤
        9 * ℓ + 2 ^ 12 at hA1
      simp only [List.length_cons, List.length_append] at hA1 ⊢
      dsimp only [sessQueryMaxFs] at hc2 ⊢
      omega

theorem pub_serStep {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q Δ : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R (fsaeadPubWireSurjR ℓ Pt w hw0)
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    let cc := fsPubCC ℓ Pt w hw0 n q
    let ws := (advWire ℓ Pt (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) () ()).withBridge (wireBridgeT I_pad)
    ∀ (m : ℕ) (t : (FsG Pt ℓ).Domain) (s : RL0.σ.denote), m < fsQ q →
      (fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) →
      True →
      ∃ (P_out : (fsaeadPubCodec ℓ Pt).R.denote → Prop)
        (Out : List Bool → (fsaeadPubCodec ℓ Pt).R.denote → Prop),
        (∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
          P_out v.1) ∧
        Computational.Proofs.WordRAM.Session.SpkExtCode.SerNatOKP (spec := wireSpec I_pad) w
          RAMMacros.none (aEnc ℓ Pt)
          (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w cd.pubRed.E cd.pubRed.EC
            (nativeRC cd.pubRed.E cd.pubRed.EC RL0 cc (fsFB ℓ n) (fsHB ℓ n) fsDst
              (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)).step RL0.handle)
          (cc.desLen (fsaeadPubCodec ℓ Pt).Q + 5 + compLen cd.pubRed.E cd.pubRed.EC RL0.handle + 7 + 2)
          (cc.serLen (fsaeadPubCodec ℓ Pt).R) (fsHB ℓ n)
          (Hmax (fsHB ℓ n) Δ (fsQ q)) cc.tS (fsaeadPubCodec ℓ Pt).R P_out
          (fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs regHp) c.data.mem
            (fsaeadPubCodec ℓ Pt).Q ((fsaeadPubCodec ℓ Pt).qenc t) (c.data.mem (fsFB ℓ n + 1))) Out ∧
        ∀ bs v, v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))) →
          Out bs v.1 → ws.game.decR t bs = (fsaeadPubCodec ℓ Pt).rdec t v.1 := by
  intro hw0 I_R I_pad _ _ cd A RL0 cc ws m t s hm ⟨hqf, hNat⟩ _
  let _ := hm; let _ := hNat
  have hFin : GsuppFiniteAll I_pad A :=
    gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h)
      (fun g₀ => ⟨fsaeadPubCod_adm g₀, fsPubAnsCap ℓ q g₀, fun _ _ h => h.1⟩)
      (fun _ _ _ h => h)
  have hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A cd.pubRed.E cd.pubRed.EC RL0 := by
    have h0 := pubRed_gen_session (n := n) (qep := qep) hWin hPtL hPtF C idA idB encT hℓ hq32 hW
    have h1 : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A cd.pubRed.E cd.pubRed.EC
        (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).pubRed)) :=
      h0
    have hR0_eq : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
        (fsQ q)).pubRed = fsPubRedAtomic (Pt := Pt) C ℓ encT := ite_eq_left hℓ
    rw [hR0_eq] at h1
    exact h1
  have hXS : CompXB A cd.pubRed.E cd.pubRed.EC RL0.handle
      (exactX A cd.pubRed.E cd.pubRed.EC RL0.handle) :=
    compXB_exactX A cd.pubRed.E cd.pubRed.EC hFin RL0.handle
  have hlS := (hGen.handle hXS).1
  let S0 := fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []
  let P_out : (fsaeadPubCodec ℓ Pt).R.denote → Prop := fun r =>
    2 * (5 + S0.time r + 5) ≤ fsPubTS ℓ n q
  have hblk := blockAt_stepN_ser w cd.pubRed.E cd.pubRed.EC RL0
    (fsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst
    (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)
    (hlS [0, 1] fsDst ((fsPubCC ℓ Pt w hw0 n q).desLen (fsaeadPubCodec ℓ Pt).Q + 5))
  dsimp only [fsPubCC, oneStageGameCodecCode] at hblk
  have hPv : ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
      2 * (5 + S0.time v.1 + 5) ≤ fsPubTS ℓ n q ∧
      (@nativeWire ((FsG Pt ℓ).Range t) (OracleRangeCodec.codec t)
        (OracleRangeCodec.dflt t)).decodeOut (S0.bits v.1) = (fsaeadPubCodec ℓ Pt).rdec t v.1 := by
    rcases t with ((((x | u) | u) | ac) | ac)
    · exact pub_serStep_tr_ch hWin hPtL C encT _ ⟨x, rfl⟩ s
    · exact pub_serStep_cs_cr hWin hPtL C encT _ (.inl ⟨u, rfl⟩) s
    · exact pub_serStep_cs_cr hWin hPtL C encT _ (.inr ⟨u, rfl⟩) s
    · exact pub_serStep_dl hWin hPtL C encT _ hqf ⟨ac, rfl⟩ s
    · exact pub_serStep_ij hWin hPtL C encT _ hqf ⟨ac, rfl⟩ s
  refine ⟨P_out, fun bs r => bs = S0.bits r, fun v hv => (hPv v hv).1,
    serNatOKP_of_nwTSerCode hw0 S0 (fun v hv => hv) hblk, ?_⟩
  intro bs v hv hbs
  subst hbs
  exact (hPv v hv).2

section LPubFits
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {C : Crypto} {encT : Pt → PublicKey}

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem exprFitsW_lPubOfExpr_congr (w : ℕ) {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (cV' : Expr (atomicFsOps ℓ Pt C encT) Δ wireSaltCtT) (ρ : Env Γ) (ρ' : Env Δ)
    (hv : cV.eval ρ = cV'.eval ρ') (hf : exprFitsW w (aEnc ℓ Pt) cV ρ ↔ exprFitsW w (aEnc ℓ Pt) cV' ρ') :
    exprFitsW w (aEnc ℓ Pt) (lPubOfExpr ℓ Pt C encT cV) ρ ↔
      exprFitsW w (aEnc ℓ Pt) (lPubOfExpr ℓ Pt C encT cV') ρ' := by
  simp only [lPubOfExpr, opPure, exprFitsW, Expr.eval, Env.get, hv, hf]

end LPubFits

private theorem pub_fitsStep_tr_ch {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (FsG Pt ℓ).Domain)
    (hQt : fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t)
    (ht : ∃ x, t = .inl (.inl (.inl (.inl x)))) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) := by
  intro hw0 I_R A RL0 s
  have hAnsFits := valFitsW_of_fsPubPadA (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw := hw0)
    (n := n) (q := q) (fits_fsPrimAnsCap hWin hℓ hW)
  have hqVF := valFitsW_fsPubQenc hWin hℓ hW t hQt.1 hQt.2
  dsimp only [RL0, I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  rcases ht with ⟨⟨a, p, msg⟩ | ⟨a, ⟨p0, m0⟩, ⟨p1, m1⟩⟩, rfl⟩
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self]
    simp only [compFitsW, Expr.eval, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get]
    erw [h1_get_s, h1_get_z]
    simp only
    refine And.intro (by trivial) (And.intro (And.intro (by trivial) ?_) ?_)
    · intro x hx
      cases mem_gsupp_pure hx
      exact ⟨⟨⟨hqVF.1, hqVF.2.1⟩, hqVF.2.2⟩, by simp only [exprFitsW], fun y hy => hAnsFits _ _ y hy⟩
    · intro x hx
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx
      cases mem_gsupp_pure hy
      have hA : A (.inl (.inr (.inr .tr))) ((a, lpubV p), msg) x := gsupp_query_inr_subset A _ _ hx'
      have hA' : fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inr (.inr .tr))) ((a, lpubV p), msg) x := hA
      exact ⟨hA'.2.2, by trivial⟩
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self]
    simp only [compFitsW, Expr.eval, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get]
    erw [h1_get_s, h1_get_z]
    simp only
    refine And.intro (by trivial) (And.intro (by trivial) (And.intro (And.intro (by trivial) ?_) ?_))
    · intro x hx
      cases mem_gsupp_pure hx
      exact ⟨⟨⟨hqVF.1, hqVF.2.1.1⟩, hqVF.2.1.2, hqVF.2.2.2⟩, by simp only [exprFitsW],
        fun y hy => hAnsFits _ _ y hy⟩
    · intro x hx
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx
      cases mem_gsupp_pure hy
      have hA : A (.inl (.inr (.inr .ch))) ((a, lpubV p0), (m0, m1)) x := gsupp_query_inr_subset A _ _ hx'
      have hA' : fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inr (.inr .ch))) ((a, lpubV p0), (m0, m1)) x := hA
      exact ⟨hA'.2.2, by trivial⟩

private theorem pub_fitsStep_cs_cr {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (FsG Pt ℓ).Domain)
    (ht : (∃ u, t = .inl (.inl (.inl (.inr u)))) ∨ (∃ u, t = .inl (.inl (.inr u)))) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) := by
  intro hw0 I_R A RL0 s
  have hAnsFits := valFitsW_of_fsPubPadA (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw := hw0)
    (n := n) (q := q) (fits_fsPrimAnsCap hWin hℓ hW)
  dsimp only [RL0, I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  rcases ht with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self]
    simp only [compFitsW, Expr.eval, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get]
    erw [h1_get_s, h1_get_z]
    simp only
    refine And.intro (by trivial) (And.intro (by trivial) (And.intro (by trivial)
      (And.intro (And.intro (by trivial) ?_) ?_)))
    · intro x hx
      cases mem_gsupp_pure hx
      exact ⟨by trivial, by trivial, fun y hy => hAnsFits _ _ y hy⟩
    · intro x hx
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx
      cases mem_gsupp_pure hy
      have hA : A (.inl (.inr (.inr .cs))) () x := gsupp_query_inr_subset A _ _ hx'
      have hA' : fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inr (.inr .cs))) () x := hA
      exact ⟨hA'.2.2, by trivial⟩
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte,
        Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
        lPubOfExpr, opPure, compilePureExpr,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
        CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
        Expr.renameM, Bool.and_self]
    simp only [compFitsW, Expr.eval, wireEval,
      ReductionDsl.FsAtomicMacros.mapPureVar, Env.get]
    erw [h1_get_s, h1_get_z]
    simp only
    refine And.intro (by trivial) (And.intro (by trivial) (And.intro (by trivial)
      (And.intro (by trivial) (And.intro (And.intro (by trivial) ?_) ?_))))
    · intro x hx
      cases mem_gsupp_pure hx
      exact ⟨by trivial, by trivial, fun y hy => hAnsFits _ _ y hy⟩
    · intro x hx
      obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx
      cases mem_gsupp_pure hy
      have hA : A (.inl (.inr (.inr .cr))) () x := gsupp_query_inr_subset A _ _ hx'
      have hA' : fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inr (.inr .cr))) () x := hA
      exact ⟨hA'.2.2, by (simp only [exprFitsW, true_and]; split <;> trivial)⟩

private theorem pub_fitsStep_dl {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (FsG Pt ℓ).Domain)
    (hQt : fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t)
    (ht : ∃ ac, t = .inl (.inr ac)) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) := by
  intro hw0 I_R A RL0 s
  obtain ⟨hqf, hNat⟩ := hQt
  have hAnsFits := valFitsW_of_fsPubPadA (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw := hw0)
    (n := n) (q := q) (fits_fsPrimAnsCap hWin hℓ hW)
  have hqVF := valFitsW_fsPubQenc hWin hℓ hW t hqf hNat
  dsimp only [RL0, I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  have hcE : ∀ c : ℕ × LCt, 9 * c.2.1.1.length + 1 ≤ (BitCodec.encode c).length := by
    intro c
    rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c.2,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c.2.1,
      encode_bytes_length]
    omega
  have hEv : ∀ (c : ℕ × LCt) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT (Γ := lctT (ℓ := ℓ) (Pt := Pt) :: Γ)
        (Expr.snd (Expr.var Var.zero))).eval (Env.cons (lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := by
    intro c Γ ρ; rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]
  have hEv2 : ∀ (h : (fig8HdrT (ℓ := ℓ) (Pt := Pt)).denote) (c : ℕ × LCt)
      {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT
        (Γ := Ty.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt)) :: Γ)
        (Expr.snd (Expr.snd (Expr.var Var.zero)))).eval (Env.cons (h, lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := by
    intro h c Γ ρ; rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]
  rcases ht with ⟨⟨a, c⟩, rfl⟩
  simp only [liftC, liftE, guardQ, qFree, fsTbl,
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
  simp only [compFitsW, Expr.eval, wireEval,
    ReductionDsl.FsAtomicMacros.mapPureVar, Env.get]
  try erw [h1_get_s, h1_get_z]
  simp only
  dsimp only [fsQueryFit] at hqf
  simp only [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len,
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len (a, c)] at hqf
  have hcLen : 9 * c.2.1.1.length + 1 ≤ sessQueryMaxFs ℓ n := by
    have := hcE c; omega
  obtain ⟨hPubF, _⟩ := lPubOfExpr_fits_and_x C encT hWin hℓ hW a (lctV c) s hqVF.1 hqVF.2 hcLen
  repeat refine ⟨trivial, ?_⟩
  refine ⟨⟨trivial, (exprFitsW_lPubOfExpr_congr w _ _ _ _ rfl Iff.rfl).2 hPubF⟩, ?_⟩
  erw [hEv c]
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · simp only [Option.map]
    trivial
  · simp only [Option.map]
    have hVal := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w (aEnc ℓ Pt) _ _
      (by exact ⟨⟨hqVF.1, hqVF.2⟩, trivial, ⟨hqVF.1, hqVF.2⟩, trivial⟩) hPubF
    rw [hEv2, hp] at hVal
    have hpv : ValFitsW w (aEnc ℓ Pt) (lpubT (ℓ := ℓ) (Pt := Pt)) (lpubV p) := hVal
    refine ⟨⟨by trivial, fun x1 hx1 => ?_⟩, fun x1 hx1 => ?_⟩
    · cases mem_gsupp_pure hx1
      exact ⟨by exact ⟨⟨hqVF.1, hpv⟩, hqVF.2⟩, trivial,
        fun y hy => hAnsFits _ _ y hy⟩
    · obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1
      cases mem_gsupp_pure hy
      have hA : A (.inl (.inr (.inr .dl))) ((a, lpubV p), lctV c) x1 := gsupp_query_inr_subset A _ _ hx'
      have hA' : fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inr (.inr .dl))) ((a, lpubV p), lctV c) x1 := hA
      refine ⟨hA'.2.2, ?_⟩
      rcases x1 with _ | (_ | ⟨st, _ | m⟩) <;> simp [exprFitsW, Expr.eval] <;>
        exact True.intro

private theorem pub_fitsStep_ij {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (FsG Pt ℓ).Domain)
    (hQt : fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t)
    (ht : ∃ ac, t = .inr ac) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) := by
  intro hw0 I_R A RL0 s
  obtain ⟨hqf, hNat⟩ := hQt
  have hAnsFits := valFitsW_of_fsPubPadA (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw := hw0)
    (n := n) (q := q) (fits_fsPrimAnsCap hWin hℓ hW)
  have hqVF := valFitsW_fsPubQenc hWin hℓ hW t hqf hNat
  dsimp only [RL0, I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  have hcE : ∀ c : ℕ × LCt, 9 * c.2.1.1.length + 1 ≤ (BitCodec.encode c).length := by
    intro c
    rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c.2,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c.2.1,
      encode_bytes_length]
    omega
  have hEv : ∀ (c : ℕ × LCt) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT (Γ := lctT (ℓ := ℓ) (Pt := Pt) :: Γ)
        (Expr.snd (Expr.var Var.zero))).eval (Env.cons (lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := by
    intro c Γ ρ; rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]
  have hEv2 : ∀ (h : (fig8HdrT (ℓ := ℓ) (Pt := Pt)).denote) (c : ℕ × LCt)
      {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT
        (Γ := Ty.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt)) :: Γ)
        (Expr.snd (Expr.snd (Expr.var Var.zero)))).eval (Env.cons (h, lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := by
    intro h c Γ ρ; rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]
  rcases ht with ⟨⟨a, c⟩, rfl⟩
  simp only [liftC, liftE, guardQ, qFree, fsTbl,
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
  simp only [compFitsW, Expr.eval, wireEval,
    ReductionDsl.FsAtomicMacros.mapPureVar, Env.get]
  try erw [h1_get_s, h1_get_z]
  simp only
  dsimp only [fsQueryFit] at hqf
  simp only [
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len (a, c)] at hqf
  have hcLen : 9 * c.2.1.1.length + 1 ≤ sessQueryMaxFs ℓ n := by
    have := hcE c; omega
  obtain ⟨hPubF, _⟩ := lPubOfExpr_fits_and_x C encT hWin hℓ hW a (lctV c) s hqVF.1 hqVF.2 hcLen
  repeat refine ⟨trivial, ?_⟩
  refine ⟨⟨trivial, (exprFitsW_lPubOfExpr_congr w _ _ _ _ rfl Iff.rfl).2 hPubF⟩, ?_⟩
  erw [hEv c]
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · simp only [Option.map]
    simp only [exprFitsW, and_self, ite_self]
  · simp only [Option.map]
    have hVal := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w (aEnc ℓ Pt) _ _
      (by exact ⟨⟨hqVF.1, hqVF.2⟩, trivial, ⟨hqVF.1, hqVF.2⟩, trivial⟩) hPubF
    rw [hEv2, hp] at hVal
    have hpv : ValFitsW w (aEnc ℓ Pt) (lpubT (ℓ := ℓ) (Pt := Pt)) (lpubV p) := hVal
    refine ⟨⟨by trivial, fun x1 hx1 => ?_⟩, fun x1 hx1 => ?_⟩
    · cases mem_gsupp_pure hx1
      exact ⟨by exact ⟨⟨hqVF.1, hpv⟩, hqVF.2⟩, trivial,
        fun y hy => hAnsFits _ _ y hy⟩
    · obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1
      cases mem_gsupp_pure hy
      have hA : A (.inl (.inr (.inr .ij))) ((a, lpubV p), lctV c) x1 := gsupp_query_inr_subset A _ _ hx'
      have hA' : fsPubPadA ℓ Pt C encT w hw0 n q (.inl (.inr (.inr .ij))) ((a, lpubV p), lctV c) x1 := hA
      refine ⟨hA'.2.2, ?_⟩
      rcases x1 with _ | (_ | ⟨st, _ | m⟩) <;> simp [exprFitsW, Expr.eval] <;>
        exact True.intro

theorem pub_fitsStep_core {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (t : (FsG Pt ℓ).Domain) (s : RL0.σ.denote),
      (fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) →
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) := by
  intro hw0 I_R A RL0 t s hQt
  rcases t with ((((x | u) | u) | ac) | ac)
  · exact pub_fitsStep_tr_ch hWin C encT hℓ hW _ hQt ⟨x, rfl⟩ s
  · exact pub_fitsStep_cs_cr hWin C encT hℓ hW _ (.inl ⟨u, rfl⟩) s
  · exact pub_fitsStep_cs_cr hWin C encT hℓ hW _ (.inr ⟨u, rfl⟩) s
  · exact pub_fitsStep_dl hWin C encT hℓ hW _ hQt ⟨ac, rfl⟩ s
  · exact pub_fitsStep_ij hWin C encT hℓ hW _ hQt ⟨ac, rfl⟩ s

theorem pub_fitsStep {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q Δ : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (m : ℕ) (t : (FsG Pt ℓ).Domain) snap (s : RL0.σ.denote), m < fsQ q →
      (fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) →
      InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ (fsQ q) RL0.σ (m + 1) snap s → True →
      compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) :=
  fun _ t _ s _ hQt _ _ => pub_fitsStep_core hWin C encT hℓ hW t s hQt

private theorem pub_xInit_fin {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    exactX A cd.pubRed.E cd.pubRed.EC RL0.init (.cons () .nil) ≤ fsPubXMax ℓ n q ∧
    (∀ st b, exactX A cd.pubRed.E cd.pubRed.EC RL0.finish (.cons st (.cons b .nil)) ≤
      fsPubXMax ℓ n q) ∧
    (compReq cd.pubRed.E cd.pubRed.EC RL0.init ≤ 4000 ∧
      compReq cd.pubRed.E cd.pubRed.EC RL0.handle ≤ 4000 ∧
      compReq cd.pubRed.E cd.pubRed.EC RL0.finish ≤ 4000) := by
  intro hw0 cd hI I_R _ _ A RL0
  have hw64 : 64 ≤ w := hWin.1
  have hbndParse := atomicSignalMsgParseTbl_bnd (ℓ := ℓ) (Pt := Pt) w hw64 (le_rfl : w ≤ w)
    (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl)
  have hExtR : Computational.Proofs.WordRAM.Compile.CodeSizeReq.ExtR 7 cd.pubRed.E :=
    Computational.Proofs.WordRAM.Session.FsExtCode.sumInl_extR
      (withInlineE_extR _ _
        (Computational.Proofs.WordRAM.Compile.CompMFTable.loopBase_extR' ℓ Pt)
        (Computational.Proofs.WordRAM.Compile.InlineTblBnd.TblBnd.orElse
          (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl_bnd ℓ Pt w hw64
            (N := w) (by omega) le_rfl)
          (hbndParse.mono (fun _ _ => le_rfl) le_rfl (by norm_num) (fun _ => Nat.zero_le _)))
        le_rfl)
  have hExtRC : Computational.Proofs.WordRAM.Compile.CodeSizeReq.ExtRC 7 cd.pubRed.EC :=
    Computational.Proofs.WordRAM.Compile.ExtAssembleC.asmExtRC
      (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw0)
      (fsaeadPubQC ℓ Pt C encT w hw0 n q)
      concreteCompMapCfmCode (by omega)
      (Computational.Proofs.WordRAM.Session.FsExtCode.fsAdvSampCode_R ℓ Pt C encT (FsPubG Pt ℓ) hw0 (by omega))
      ⟨by rintro ((_ | ⟨_, hs⟩ | _) | _)
          · exact (by decide : 1 + 2 ≤ 7)
          · exact nomatch hs
          · exact (by decide : 1 + 2 ≤ 7)
          · exact (by decide : 1 + 2 ≤ 7)⟩
      (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteCompMapCfmCode_R le_rfl)
  refine ⟨?_, fun _ _ => ?_, ?_, ?_, ?_⟩
  · simp only [RL0, fsLiftRest1, liftRestRed, liftRed, reSampR, reSampC, fsPubRedAtomic,
      ReductionDsl.OpQuery.inlRed, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg, Comp.inlR,
      liftC, liftE, guardQ, qFree, compilePureComp, compilePureExpr, Bool.and_self,
      ↓reduceIte, Expr.v1, exactX, exprExtra]
    all_goals (unfold fsPubXMax; omega)
  · simp only [RL0, fsLiftRest1, liftRestRed, liftRed, reSampR, reSampC, fsPubRedAtomic,
      ReductionDsl.OpQuery.inlRed, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg, Comp.inlR,
      liftC, liftE, guardQ, qFree, compilePureComp, compilePureExpr,
      Expr.v1, exactX, exprExtra]
    all_goals (unfold fsPubXMax; omega)
  · exact (Computational.Proofs.WordRAM.Compile.CodeSizeReq.compReq_le_nodes
      cd.pubRed.E cd.pubRed.EC (by decide : 4 ≤ 7) hExtR hExtRC RL0.init).trans
      ((Nat.mul_le_mul_left 7 (Nat.le_of_ble_eq_true rfl : _ ≤ 20)).trans (by decide))
  · exact (Computational.Proofs.WordRAM.Compile.CodeSizeReq.compReq_le_nodes
      cd.pubRed.E cd.pubRed.EC (by decide : 4 ≤ 7) hExtR hExtRC RL0.handle).trans
      ((Nat.mul_le_mul_left 7 (pubHandle_nodes (Pt := Pt) (ℓ := ℓ) hw0 C encT)).trans (by decide))
  · exact (Computational.Proofs.WordRAM.Compile.CodeSizeReq.compReq_le_nodes
      cd.pubRed.E cd.pubRed.EC (by decide : 4 ≤ 7) hExtR hExtRC RL0.finish).trans
      ((Nat.mul_le_mul_left 7 (Nat.le_of_ble_eq_true rfl : _ ≤ 20)).trans (by decide))

private theorem pub_natHoles {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let Q_in : (FsG Pt ℓ).Domain → Prop := fun t =>
      fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    NatCodecHolesRB (rIn := .unit) (aIn := .unit) 35 w RAMMacros.none (aEnc ℓ Pt) A Q_in cd.pubRed.E cd.pubRed.EC
      RL0 (fsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst
      (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsDelta ℓ n q)
      ((advWire ℓ Pt (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) () ()).withBridge (wireBridgeT I_pad))
      (fun _ _ => True) () (fsQ q) := by
  intro hw0 cd hI I_R I_pad _ _ A Q_in RL0
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hw192 : w ≤ 192 := hWin.2
  have hR0_eq : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
      (fsQ q)).pubRed = fsPubRedAtomic (Pt := Pt) C ℓ encT := ite_eq_left hℓ
  have hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A cd.pubRed.E cd.pubRed.EC RL0 := by
    have h0 := pubRed_gen_session hWin hPtL hPtF C idA idB encT hℓ hq32 hW
    have h1 : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A cd.pubRed.E cd.pubRed.EC
        (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).pubRed)) :=
      h0
    rw [hR0_eq] at h1; exact h1
  have hFin : GsuppFiniteAll I_pad A :=
    gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h)
      (fun g₀ => ⟨fsaeadPubCod_adm g₀, fsPubAnsCap ℓ q g₀, fun _ _ h => h.1⟩)
      (fun _ _ _ h => h)
  have hXI := compXB_exactX A cd.pubRed.E cd.pubRed.EC hFin RL0.init
  have hXS := compXB_exactX A cd.pubRed.E cd.pubRed.EC hFin RL0.handle
  have hXF := compXB_exactX A cd.pubRed.E cd.pubRed.EC hFin RL0.finish
  obtain ⟨hxI, hxF, hReqI, hReqS, hReqF⟩ :=
    pub_xInit_fin (Pt := Pt) (ℓ := ℓ) (n := n) (q := q) hWin C idA idB encT
  have hReqI' : compReq cd.pubRed.E cd.pubRed.EC RL0.init ≤ 4000 := hReqI
  have hReqS' : compReq cd.pubRed.E cd.pubRed.EC RL0.handle ≤ 4000 := hReqS
  have hReqF' : compReq cd.pubRed.E cd.pubRed.EC RL0.finish ≤ 4000 := hReqF
  have hLayI : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq cd.pubRed.E cd.pubRed.EC RL0.init) :=
    ⟨by decide, by unfold fsHB fsFB; omega, by unfold fsHB fsDst; omega⟩
  have hLayS : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq cd.pubRed.E cd.pubRed.EC RL0.handle) :=
    ⟨by decide, by unfold fsHB fsFB; omega, by unfold fsHB fsDst; omega⟩
  have hLayF : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq cd.pubRed.E cd.pubRed.EC RL0.finish) :=
    ⟨by decide, by unfold fsHB fsFB; omega, by unfold fsHB fsDst; omega⟩
  have hcInit : RL0.init.cost ≤ 20 := Nat.le_of_ble_eq_true rfl
  have hcFin : RL0.finish.cost ≤ 20 := Nat.le_of_ble_eq_true rfl
  have hcStep : RL0.handle.cost ≤ 40 * ℓ + 2 ^ 17 := pubHandle_cost hw0 C encT
  exact
    { hw0 := hw0
      extOK := fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
      xInit := ⟨_, hXI, hxI⟩
      xStep := ⟨_, hXS, fun _ t _ ended _ ⟨hqf, hNat⟩ _ _ =>
        pub_xStep hw0 hw192 C idA idB encT ended t hqf hWin hℓ hW hNat⟩
      xFin := ⟨_, hXF, fun _ _ s b _ _ _ => hxF s b⟩
      layInit := hLayI
      layStep := hLayS
      layFin := hLayF
      width := hmax_fs_fits hWin hℓ hW (le_rfl : fsPubTS ℓ n q ≤ _)
      ΔInit := by
        change fsPubTD ℓ n + (35 * RL0.init.cost + fsPubXMax ℓ n q) ≤ fsDelta ℓ n q
        unfold fsPubTD fsPubXMax fsDelta; omega
      ΔStep := by
        change fsPubTD ℓ n + (35 * RL0.handle.cost + fsPubXMax ℓ n q) ≤ fsDelta ℓ n q
        unfold fsPubTD fsPubXMax fsDelta; omega
      ΔFin := by
        change fsPubTD ℓ n + (35 * RL0.finish.cost + fsPubXMax ℓ n q) ≤ fsDelta ℓ n q
        unfold fsPubTD fsPubXMax fsDelta; omega
      desInit := desInit_oneStage hI (gameOf (FsG Pt ℓ)) hWin hPtEq hℓ hW
        cd.pubRed.E cd.pubRed.EC RL0 _ _ _ _ (fsPubTD ℓ n) (fsPubTS ℓ n q) (fsPubXMax ℓ n q)
        (by unfold fsPubTD; omega)
      desStep := desStep_pub hWin hPtEq hℓ hW cd.pubRed.E cd.pubRed.EC RL0
      desFin := desFin_oneStage hI (gameOf (FsG Pt ℓ)) hWin hPtEq hℓ hW
        cd.pubRed.E cd.pubRed.EC RL0 _ _ _ _ (fsPubTD ℓ n) (fsPubTS ℓ n q) (fsPubXMax ℓ n q)
        (by unfold fsPubTD; omega)
      serInit := serInit_oneStage hI (gameOf (FsG Pt ℓ)) hWin
        cd.pubRed.E cd.pubRed.EC RL0 _ _ _ _ (fsPubTD ℓ n) (fsPubTS ℓ n q) (fsPubXMax ℓ n q)
        (by unfold fsPubTS; omega) (hGen.init hXI).1
      serStep := pub_serStep hWin hPtL hPtF C idA idB encT hℓ hq32 hW
      serFin := fun _ _ _ _ _ => by
        obtain ⟨P_out, Out, hP, hSer, hDec⟩ := serFin_oneStage hI (gameOf (FsG Pt ℓ)) hWin A
          cd.pubRed.E cd.pubRed.EC RL0 _ _ _ _ (fsPubTD ℓ n) (fsPubTS ℓ n q) (fsPubXMax ℓ n q)
          (by unfold fsPubTS; omega) (hGen.finish hXF).1
        exact ⟨P_out, Out, fun v _ => hP v, hSer, fun bs v _ hO => hDec bs v hO⟩
      fitsInit := ⟨trivial, trivial⟩
      fitsStep := pub_fitsStep hWin C encT hℓ hW
      fitsFin := fun _ _ _ _ _ _ _ => trivial
      reachInit := fun _ _ => trivial
      reachStep := fun _ _ _ _ _ _ _ _ => trivial }

/-- **Theorem 1 of 5 (`pubRed_instSimRW`):** concrete Word-RAM simulation for `cd.pubRed`. -/
theorem pubRed_instSimRW {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hn : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let P := (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    FsInstAdv1SimRW P (fsWF_pub Pt ℓ w q) (fsaeadPubWireSurjR ℓ Pt w hw0) (gameOf (FsG Pt ℓ))
      Kc.fs w (fsQ q) cd.pubRed (reSampR (fsSampFn ℓ Pt w hw0) R0.pubRed) := by
  let _ := hn
  intro P hw0 cd R0 Kc
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  let hI := fsaeadPubWireSurjR ℓ Pt w hw0
  let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
  let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let A := fsPubPadA ℓ Pt C encT w hw0 n q
  let Q_in : (FsG Pt ℓ).Domain → Prop := fun t =>
    fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t
  let Q : ∀ g' : I_pad.Tag, (I_pad.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  have hR0_eq : R0.pubRed = fsPubRedAtomic (Pt := Pt) C ℓ encT := by
    simp only [R0, fsCostedRedsInst, hℓ, ↓reduceIte]
  rw [hR0_eq]
  let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
    (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
  have hQ_red : Computational.Proofs.WordRAM.Compile.CompileSimOn.RedQueriesIn
      (fun g' : I_pad.Tag => g'.isLeft = true) RL0 :=
    redQueriesIn_inlRed _ _ _
      ⟨QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
       QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
       QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _)⟩
  have hNatHoles := pub_natHoles hWin hPtL hPtF C idA idB encT hℓ hq32 hW
  refine ⟨Nat.le_of_ble_eq_true rfl, hwB, ⟨aEnc ℓ Pt, A, Q_in, Q,
    fun m snap s => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL0.σ m snap s,
    fun _ _ => True,
    ?_,
    compQFit_of_queriesIn RL0.init _ hQ_red.init,
    fun _ t s _ _ _ => compQFit_of_queriesIn RL0.handle _ hQ_red.handle,
    fun _ s b _ _ => compQFit_of_queriesIn RL0.finish _ hQ_red.finish,
    ?_, ?_, fun _ _ h => Bool.noConfusion h, ?_, fun _ hX => fsClass_unpack hX⟩⟩
  · refine (iff_of_eq ?_).mpr
        (RedHolesRBG.ofRB (NatCodecHolesRB.toRB hNatHoles (Nat.le_of_ble_eq_true rfl) hwB))
    congr 1
    show nativeRC cd.pubRed.E cd.pubRed.EC (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
        (reSampR (fsSampFn ℓ Pt w hw0) R0.pubRed)) (fsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n)
        (fsHB ℓ n) fsDst (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) = _
    rw [hR0_eq]
  · rintro ((o | ⟨_, hs⟩ | g₀) | _) x' _
    · exact fsCovPrimAns_dflt o x'
    · exact nomatch hs
    · have hEq : (fsPadIface ℓ Pt P.C P.encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).dec
            (Sum.inl (Sum.inr (Sum.inr g₀))) x'
            (advDflt ℓ Pt (FsPubG Pt ℓ) ((fsPadIface ℓ Pt P.C P.encT (FsPubG Pt ℓ)
              (fsaeadPubTargetIfaceR ℓ Pt w hw0)).enc (Sum.inl (Sum.inr (Sum.inr g₀))) x')) =
          (fsaeadPubWireBij ℓ Pt).ansBack g₀ x' default := by
        exact advDflt_congr_heq ℓ Pt (FsPubG Pt ℓ)
          ((fsPadSurj ℓ Pt P.C P.encT (FsPubG Pt ℓ) _ (fsaeadPubWireSurjR ℓ Pt w hw0)).enc_eq _ x')
          _ _ ((fsPadSurj ℓ Pt P.C P.encT (FsPubG Pt ℓ) _ (fsaeadPubWireSurjR ℓ Pt w hw0)).dec_heq _ x')
      rw [hEq]
      have hd := fsWF_pub_default (Pt := Pt) ℓ w q ((fsaeadPubWireBij ℓ Pt).toQ g₀ x')
      have hcap := hd.2.1
      have hofQ : ((fsaeadPubWireBij ℓ Pt).ofQ ((fsaeadPubWireBij ℓ Pt).toQ g₀ x')).1 = g₀ :=
        congrArg Sigma.fst ((fsaeadPubWireBij ℓ Pt).ofQ_toQ g₀ x')
      rw [hofQ] at hcap
      have hlay := fsaeadPub_ans_layEnc g₀ x'
        ((fsaeadPubWireBij ℓ Pt).ansBack g₀ x' default)
      rw [(fsaeadPubWireBij ℓ Pt).fwd_back g₀ x' default] at hlay
      exact ⟨hlay.symm ▸ hcap, hd.2.2 g₀ x' rfl, hd.1 g₀ x' rfl⟩
    · exact Bool.noConfusion ‹_›
  · intro o x' _ u hu
    exact fsCovPrimAns_simAdv hℓ P (FsPubG Pt ℓ) o x' u hu
  · intro g₀ x' _ y hWF
    have hcap := hWF.2.1
    have hofQ : ((fsaeadPubWireBij ℓ Pt).ofQ ((fsaeadPubWireSurjR ℓ Pt w hw0).toQ g₀ x')).1 = g₀ :=
      congrArg Sigma.fst ((fsaeadPubWireBij ℓ Pt).ofQ_toQ g₀ x')
    rw [hofQ] at hcap
    have hlay := fsaeadPub_ans_layEnc g₀ x' ((fsaeadPubWireBij ℓ Pt).ansBack g₀ x' y)
    rw [(fsaeadPubWireBij ℓ Pt).fwd_back g₀ x' y] at hlay
    exact ⟨hlay.symm ▸ hcap, hWF.2.2 g₀ x' rfl, hWF.1 g₀ x' rfl⟩



private theorem pub_runtime_tr_ch {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey)
    (t : (FsG Pt ℓ).Domain) (ht : ∃ x, t = .inl (.inl (.inl (.inl x)))) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
          (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTS ℓ n q ∧
        ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤
          sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧
        (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 =
          (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode
            ((fsaeadPubCodec ℓ Pt).rdec t v.1) := by
  intro hw0 hI I_R I_pad _ _ A RL0
  dsimp only [RL0, I_R, hw0]
  intro s v hv
  dsimp only [I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle] at hv
  rcases ht with ⟨⟨a, p, msg⟩ | ⟨a, ⟨p0, m0⟩, ⟨p1, m1⟩⟩, rfl⟩
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
      Option.isSome_none, Bool.not_false, ↓reduceIte,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
      lPubOfExpr, opPure, compilePureExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
      Expr.renameM, Bool.and_self] at hv
    simp only [Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
    erw [h1_get_s, h1_get_z] at hv; simp only at hv
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .tr)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .tr))) x).length ≤
        fsPubAnsCap ℓ q .tr := (gsupp_query_inr_subset A _ _ hx').1
    have ht0 := pubRT_time_arm0 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_tr (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    change 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inl x) + 5) ≤ fsPubTS ℓ n q ∧
      ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inl x)).length ≤
        sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧ _
    refine ⟨by dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap]; omega), ?_⟩
    erw [fsPubRTSer_bits_arm0]
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
      Option.isSome_none, Bool.not_false, ↓reduceIte,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
      lPubOfExpr, opPure, compilePureExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
      Expr.renameM, Bool.and_self] at hv
    simp only [Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
    erw [h1_get_s, h1_get_z] at hv; simp only at hv
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .ch)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .ch))) x).length ≤
        fsPubAnsCap ℓ q .ch := (gsupp_query_inr_subset A _ _ hx').1
    have ht0 := pubRT_time_arm0 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_ch (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    change 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inl x) + 5) ≤ fsPubTS ℓ n q ∧
      ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inl x)).length ≤
        sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧ _
    refine ⟨by dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap]; omega), ?_⟩
    erw [fsPubRTSer_bits_arm0]

private theorem pub_runtime_cs_cr {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey)
    (t : (FsG Pt ℓ).Domain)
    (ht : (∃ u, t = .inl (.inl (.inl (.inr u)))) ∨ (∃ u, t = .inl (.inl (.inr u)))) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
          (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTS ℓ n q ∧
        ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤
          sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧
        (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 =
          (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode
            ((fsaeadPubCodec ℓ Pt).rdec t v.1) := by
  intro hw0 hI I_R I_pad _ _ A RL0
  dsimp only [RL0, I_R, hw0]
  intro s v hv
  dsimp only [I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle] at hv
  rcases ht with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
      Option.isSome_none, Bool.not_false, ↓reduceIte,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
      lPubOfExpr, opPure, compilePureExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
      Expr.renameM, Bool.and_self] at hv
    simp only [Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
    erw [h1_get_s, h1_get_z] at hv; simp only at hv
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cs)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .cs))) x).length ≤
        fsPubAnsCap ℓ q .cs := (gsupp_query_inr_subset A _ _ hx').1
    have ht0 := pubRT_time_arm1 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_cs (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    change 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inl x)) + 5) ≤
        fsPubTS ℓ n q ∧
      ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inl x))).length ≤
        sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧ _
    refine ⟨by dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap]; omega), ?_⟩
    erw [fsPubRTSer_bits_arm1]
  · simp only [liftC, liftE, guardQ, qFree, fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
      Option.isSome_none, Bool.not_false, ↓reduceIte,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
      lPubOfExpr, opPure, compilePureExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
      Expr.renameM, Bool.and_self] at hv
    simp only [Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar, Env.get] at hv
    erw [h1_get_s, h1_get_z] at hv; simp only at hv
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hv'
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cr)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .cr))) x).length ≤
        fsPubAnsCap ℓ q .cr := (gsupp_query_inr_subset A _ _ hx').1
    have ht0 := pubRT_time_arm2 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_cr (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    change 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inl x))) + 5) ≤
        fsPubTS ℓ n q ∧
      ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inl x)))).length ≤
        sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧ _
    refine ⟨by dsimp only [fsPubAnsCap, fsPubTS] at hbits ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap]; omega), ?_⟩
    erw [fsPubRTSer_bits_arm2]

private theorem pub_runtime_dl {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey)
    (t : (FsG Pt ℓ).Domain) (hqf : fsQueryFit ℓ n t) (ht : ∃ ac, t = .inl (.inr ac)) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
          (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTS ℓ n q ∧
        ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤
          sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧
        (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 =
          (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode
            ((fsaeadPubCodec ℓ Pt).rdec t v.1) := by
  intro hw0 hI I_R I_pad _ _ A RL0
  dsimp only [RL0, I_R, hw0]
  intro s v hv
  dsimp only [I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle] at hv
  have hEv : ∀ (c : ℕ × LCt) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT (Γ := lctT (ℓ := ℓ) (Pt := Pt) :: Γ)
        (Expr.snd (Expr.var Var.zero))).eval (Env.cons (lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := by
    intro c Γ ρ; rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]
  rcases ht with ⟨⟨a, c⟩, rfl⟩
  simp only [liftC, liftE, guardQ, qFree, fsTbl, ↓reduceIte,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
      compilePureExpr, Expr.wkTop1, lPubOfExpr_renameM,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
      Expr.renameM, Bool.and_self] at hv
  rw [ite_eq_left] at hv; swap; · rfl
  simp only [Comp.inlR, Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar,
    Env.get] at hv
  erw [h1_get_s, h1_get_z] at hv; simp only at hv
  try erw [hEv c] at hv
  dsimp only [fsQueryFit] at hqf
  have hc2 : (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n := by
    simp only [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len (a, c)] at hqf
    have := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c
    omega
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · simp only [hp, Option.map] at hv
    cases mem_gsupp_pure hv
    have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr none)))).length ≤
        sessQueryMaxFs ℓ n + 9 * ℓ + 2 ^ 13 := by
      rw [fsPubRTSer_bits_arm3, Option.map_none,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_option_none_len]
      dsimp only [sessQueryMaxFs]; omega
    change 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inr none))) + 5) ≤
        fsPubTS ℓ n q ∧
      ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr none)))).length ≤
        sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧ _
    refine ⟨pub_Pout_arm3 (n := n) (q := q) w none hlen, by omega, ?_⟩
    erw [fsPubRTSer_bits_arm3]
  · simp only [hp, Option.map] at hv
    obtain ⟨x1, hx1, hv'⟩ := mem_gsupp_bind hv
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1; cases mem_gsupp_pure hy
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .dl)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .dl))) x1).length ≤
        fsPubAnsCap ℓ q .dl := (gsupp_query_inr_subset A _ _ hx').1
    have hpLen := encode_lPubOf_le_encode_lct hp
    have hlpub : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p :=
      Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV p
    have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤
        sessQueryMaxFs ℓ n + 9 * ℓ + 2 ^ 13 := by
      rcases mem_gsupp_pure hv' with rfl
      rw [fsPubRTSer_bits_arm3]
      try erw [h1_get_z]
      rcases x1 with _ | (_ | ⟨st, _ | m⟩)
      · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
      · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
      · rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dl ((a, lpubV p), lctV c)
          (some (.inr (st, none)))] at hA1
        dsimp only [fsaeadPubWireBij, fsRrDec, OracleRangeCodec.codec, fsPubAnsCap] at hA1 ⊢
        exact hA1.trans (by dsimp only [sessQueryMaxFs]; omega)
      · change (true :: true :: (BitCodec.encode st ++
          (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)) ++
            BitCodec.encode m)))).length ≤ _
        rw [hlpub]
        rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dl ((a, lpubV p), lctV c)
          (some (.inr (st, some m)))] at hA1
        change (true :: true :: (BitCodec.encode st ++ (true :: BitCodec.encode m))).length ≤
          9 * ℓ + 2 ^ 12 at hA1
        simp only [List.length_cons, List.length_append] at hA1 ⊢
        dsimp only [sessQueryMaxFs] at hc2 ⊢
        omega
    rcases mem_gsupp_pure hv' with rfl
    refine ⟨pub_Pout_arm3 (n := n) (q := q) w _ hlen, hlen.trans (by omega), ?_⟩
    erw [fsPubRTSer_bits_arm3]

private theorem pub_runtime_ij {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey)
    (t : (FsG Pt ℓ).Domain) (hqf : fsQueryFit ℓ n t) (ht : ∃ ac, t = .inr ac) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (s : RL0.σ.denote),
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
          (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTS ℓ n q ∧
        ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤
          sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧
        (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 =
          (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode
            ((fsaeadPubCodec ℓ Pt).rdec t v.1) := by
  intro hw0 hI I_R I_pad _ _ A RL0
  dsimp only [RL0, I_R, hw0]
  intro s v hv
  dsimp only [I_R, fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed,
    fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle] at hv
  have hEv : ∀ (c : ℕ × LCt) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      (lPubOfExpr ℓ Pt C encT (Γ := lctT (ℓ := ℓ) (Pt := Pt) :: Γ)
        (Expr.snd (Expr.var Var.zero))).eval (Env.cons (lctV c) ρ) =
        (lPubOf protoSignalCodec c.2).map lpubV := by
    intro c Γ ρ; rw [lPubOfExpr_eval]; simp [Expr.eval, lctV]
  rcases ht with ⟨⟨a, c⟩, rfl⟩
  simp only [liftC, liftE, guardQ, qFree, fsTbl, ↓reduceIte,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, Comp.inlR,
      compilePureExpr, Expr.wkTop1, lPubOfExpr_renameM,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
      Expr.renameM, Bool.and_self] at hv
  repeat (rw [ite_eq_left] at hv; swap; · rfl)
  simp only [Comp.inlR, Expr.eval, wireEval, ReductionDsl.FsAtomicMacros.mapPureVar,
    Env.get] at hv
  erw [h1_get_s, h1_get_z] at hv; simp only at hv
  try erw [hEv c] at hv
  dsimp only [fsQueryFit] at hqf
  have hc2 : (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n := by
    simp only [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len (a, c)] at hqf
    have := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len c
    omega
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · simp only [hp, Option.map] at hv
    cases mem_gsupp_pure hv
    let sb : Bool := s
    let rNone : Option (fsRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote :=
      if sb = true then none else some (Sum.inl ())
    have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr rNone)))).length ≤
        sessQueryMaxFs ℓ n + 9 * ℓ + 2 ^ 13 := by
      dsimp only [rNone]
      rw [fsPubRTSer_bits_arm3]
      refine le_trans (b := 3) ?_ (by dsimp only [sessQueryMaxFs]; omega)
      cases sb <;> exact Nat.le_of_ble_eq_true rfl
    change 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inr rNone))) + 5) ≤
        fsPubTS ℓ n q ∧
      ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr rNone)))).length ≤
        sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧ _
    refine ⟨pub_Pout_arm3 (n := n) (q := q) w rNone hlen, hlen.trans (by omega), ?_⟩
    erw [fsPubRTSer_bits_arm3]
  · simp only [hp, Option.map] at hv
    obtain ⟨x1, hx1, hv'⟩ := mem_gsupp_bind hv
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1; cases mem_gsupp_pure hy
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .ij)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) .ij))) x1).length ≤
        fsPubAnsCap ℓ q .ij := (gsupp_query_inr_subset A _ _ hx').1
    have hpLen := encode_lPubOf_le_encode_lct hp
    have hlpub : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p :=
      Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV p
    have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤
        sessQueryMaxFs ℓ n + 9 * ℓ + 2 ^ 13 := by
      rcases mem_gsupp_pure hv' with rfl
      rw [fsPubRTSer_bits_arm3]
      try erw [h1_get_z]
      rcases x1 with _ | (_ | ⟨st, _ | m⟩)
      · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
      · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
      · rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .ij ((a, lpubV p), lctV c)
          (some (.inr (st, none)))] at hA1
        dsimp only [fsaeadPubWireBij, fsRrDec, OracleRangeCodec.codec, fsPubAnsCap] at hA1 ⊢
        exact hA1.trans (by dsimp only [sessQueryMaxFs]; omega)
      · change (true :: true :: (BitCodec.encode st ++
          (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)) ++
            BitCodec.encode m)))).length ≤ _
        rw [hlpub]
        rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .ij ((a, lpubV p), lctV c)
          (some (.inr (st, some m)))] at hA1
        change (true :: true :: (BitCodec.encode st ++ (true :: BitCodec.encode m))).length ≤
          9 * ℓ + 2 ^ 12 at hA1
        simp only [List.length_cons, List.length_append] at hA1 ⊢
        dsimp only [sessQueryMaxFs] at hc2 ⊢
        omega
    rcases mem_gsupp_pure hv' with rfl
    refine ⟨pub_Pout_arm3 (n := n) (q := q) w _ hlen, hlen.trans (by omega), ?_⟩
    erw [fsPubRTSer_bits_arm3]

/-- **Pure runtime projection for `pubRed` (`#30`)** for `SessionTouchedLWire`. -/
public theorem pub_step_runtime {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let Q_in : (FsG Pt ℓ).Domain → Prop := fun t =>
      fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    exactX A cd.pubRed.E cd.pubRed.EC RL0.init (.cons () .nil) ≤ fsPubXMax ℓ n q ∧
    (∀ t st, Q_in t →
      exactX A cd.pubRed.E cd.pubRed.EC RL0.handle
        (.cons st (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ≤ fsPubXMax ℓ n q) ∧
    (∀ st b, exactX A cd.pubRed.E cd.pubRed.EC RL0.finish (.cons st (.cons b .nil)) ≤
      fsPubXMax ℓ n q) ∧
    compFitsW w (aEnc ℓ Pt) A RL0.init (.cons () .nil) ∧
    (∀ t st, Q_in t →
      compFitsW w (aEnc ℓ Pt) A RL0.handle
        (.cons st (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ st b, compFitsW w (aEnc ℓ Pt) A RL0.finish (.cons st (.cons b .nil))) ∧
    (compReq cd.pubRed.E cd.pubRed.EC RL0.init ≤ 4000 ∧
      compReq cd.pubRed.E cd.pubRed.EC RL0.handle ≤ 4000 ∧
      compReq cd.pubRed.E cd.pubRed.EC RL0.finish ≤ 4000) ∧
    (RL0.init.cost ≤ 20 ∧ RL0.handle.cost ≤ 40 * ℓ + 2 ^ 17 ∧ RL0.finish.cost ≤ 20) ∧
    (∀ t st, Q_in t →
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
          (.cons st (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTS ℓ n q ∧
        ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤
          sessQueryMaxFs ℓ n + 48 * ℓ + 2 ^ 25 * (fsQ q + 1) + 2 ^ 24 ∧
        (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 =
          (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode
            ((fsaeadPubCodec ℓ Pt).rdec t v.1)) := by
  let _ := hPtL; let _ := hPtF; let _ := hq32
  intro hw0 cd hI I_R I_pad _ _ A Q_in RL0
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨hxI, hxF, hReq⟩ :=
    pub_xInit_fin (Pt := Pt) (ℓ := ℓ) (n := n) (q := q) hWin C idA idB encT
  refine ⟨hxI, fun t st ⟨hqf, hNat⟩ => pub_xStep hw0 hw192 C idA idB encT st t hqf hWin hℓ hW hNat,
    hxF, ⟨trivial, trivial⟩, fun t st hQt => pub_fitsStep_core hWin C encT hℓ hW t st hQt,
    fun _ _ => trivial, hReq,
    ⟨Nat.le_of_ble_eq_true rfl, pubHandle_cost hw0 C encT, Nat.le_of_ble_eq_true rfl⟩, ?_⟩
  intro t s ⟨hqf, _⟩
  rcases t with ((((x | u) | u) | ac) | ac)
  · exact pub_runtime_tr_ch hWin C encT _ ⟨x, rfl⟩ s
  · exact pub_runtime_cs_cr hWin C encT _ (.inl ⟨u, rfl⟩) s
  · exact pub_runtime_cs_cr hWin C encT _ (.inr ⟨u, rfl⟩) s
  · exact pub_runtime_dl hWin C encT _ hqf ⟨ac, rfl⟩ s
  · exact pub_runtime_ij hWin C encT _ hqf ⟨ac, rfl⟩ s


end Computational.Proofs.WordRAM.Session.FsSimPubInst
