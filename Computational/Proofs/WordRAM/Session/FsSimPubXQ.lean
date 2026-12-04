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
# Challenge-Query `XQ` Bound for the `pubRed` 1-Stage FS Simulation (`Session/FsSimPubXQ`, C6B)

**Not trusted.** Standalone arithmetic on the `fsaeadPubQC` query code used by the `pubRed`
instance of `FsInstAdv1SimRW`: the per-tag `layK` of the answer layout is `≤ 4000`, the flat
challenge serializer constant is `≤ 1024`, and hence the per-query extra time is
`XQ ≤ 97 * |bits| + 4002 * fsPubAnsCap ℓ q g₀ + w + 2 ^ 13`. That fits under
`fsPubXMax ℓ n q`: the tightest case is `.cr`, where `4002 * 2 ^ 25 < 2 ^ 37`.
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

namespace Computational.Proofs.WordRAM.Session.FsSimPubXQ

/-- Structural `layK` of an admissible `sLayPt` (copy of the private `Fig8PhaseCodecs` helper). -/
@[expose] def pubSLayPtK {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Nat
  | .unit => 1
  | .bool => 25
  | .nat => 33
  | .base _ => 147
  | .opt t => pubSLayPtK t + 35
  | .prod t u => pubSLayPtK t + pubSLayPtK u + 12
  | .sum t u => pubSLayPtK t + pubSLayPtK u + 38
  | .list t => pubSLayPtK t + 47
  | .tbl _ => 0

theorem layK_sLayPt_eq_pubK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      adm ℓ Pt t = true → layK (sLayPt ℓ Pt t h) = pubSLayPtK t
  | .unit, _, _ => by simp [sLayPt, layK, pubSLayPtK]
  | .bool, _, _ => by simp [sLayPt, layK, pubSLayPtK]
  | .nat, _, _ => by simp [sLayPt, layK, pubSLayPtK]
  | .base b, _, ha => by
      cases b <;> first
        | exact Bool.noConfusion ha
        | simp [sLayPt, Computational.Proofs.WordRAM.Native.SessLayPt.aFramePt, Option.getD, layK,
          Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, pubSLayPtK]
  | .opt t, h, ha => by
      simp only [sLayPt, layK, pubSLayPtK, layK_sLayPt_eq_pubK t h ha]
  | .prod t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layK, pubSLayPtK, layK_sLayPt_eq_pubK t h.1 h1,
        layK_sLayPt_eq_pubK u h.2 h2]
  | .sum t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layK, pubSLayPtK, layK_sLayPt_eq_pubK t h.1 h1,
        layK_sLayPt_eq_pubK u h.2 h2]
  | .list t, h, ha => by
      simp only [sLayPt, layK, pubSLayPtK, layK_sLayPt_eq_pubK t h ha]
  | .tbl _, h, _ => h.elim

theorem pubLayK_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (g₀ : FSAEADTag) :
    layK (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀)
      (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) ≤ 4000 := by
  rw [layK_sLayPt_eq_pubK _ _ (fsaeadPubCod_adm g₀)]
  cases g₀ <;> simp [pubSLayPtK]

theorem pubFlatC_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (g₀ : FSAEADTag) :
    flatTimeConst ((fsaeadPubTargetIface ℓ Pt).dom g₀) [] ≤ 1024 := by
  cases g₀ <;> exact Nat.le_of_ble_eq_true rfl

theorem pubQC_XQ_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ} (hw0 : 0 < w) (C : Crypto)
    (encT : Pt → PublicKey) (g₀ : FSAEADTag) (x : ((fsaeadPubTargetIface ℓ Pt).dom g₀).denote) :
    (fsaeadPubQC ℓ Pt C encT w hw0 n q).XQ (.inl (.inr (.inr g₀))) x ≤
      97 * ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).bits x).length +
        4002 * fsPubAnsCap ℓ q g₀ + w + 2 ^ 13 := by
  have ht := Computational.Proofs.WordRAM.Native.SessQuerySer.prefixedFlatSer_time_le
    (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ([true] ++ Computational.Proofs.WordRAM.Native.SessQuerySer.fsaeadChalPrefix g₀)
    ((fsaeadPubTargetIface ℓ Pt).dom g₀)
    (Computational.Proofs.WordRAM.Native.SessQuerySer.fsaeadPubDom_tyFlat g₀) x
  have h2 := pubFlatC_le (ℓ := ℓ) (Pt := Pt) g₀
  have hlk := pubLayK_le (ℓ := ℓ) (Pt := Pt) g₀
  have hm := Nat.mul_le_mul_right (fsPubAnsCap ℓ q g₀ + 1) (Nat.add_le_add_right hlk 1)
  change 2 * (5 + (fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x + 5) +
      (((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).bits x).length +
        fsPubAnsCap ℓ q g₀) + 4 +
      ((layK (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀))) + 1) *
          (fsPubAnsCap ℓ q g₀ + 1) + w + 16) + 12 ≤ _
  change (fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x ≤
    48 * ((fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).bits x).length
    + _ at ht
  omega

end Computational.Proofs.WordRAM.Session.FsSimPubXQ
