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
# Run-Local Word-RAM Simulation for 1-Stage FS Reductions (`Session/FsSim1Inst`, SC2)

**Not trusted.** Discharges `FsSimW.FsInstAdv1SimRW` for all five 1-stage fields of
`fsCompileCodeInst` (`pubRed`, `slotSaltRed`, `lSaltRed`, `slotWireRed`, `lWireRed`) under
`RAMMacros.none` and `std3` axioms (with no `Function.Injective encT` assumption).

This file currently holds the shared helpers (§§1–4: class unpacking, primitive-answer caps,
`GsuppFiniteAll`, frame layout, 1-stage phase (de)serializers, `liftE_of_qFree`, and the
`pubHandle_nodes` code-size bound). They are public so per-field simulation files can reuse them.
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

namespace Computational.Proofs.WordRAM.Session.FsSim1Inst

/-! ## 1. Adversary Class Unpacking, Wire Decoding, and Primitive Answer Bounds -/

theorem nativeWire_decodeOut {α : Type} [BitCodec α] (hα : LawfulBitCodec α) (d v : α) :
    (nativeWire d).decodeOut (BitCodec.encode v) = v := by
  have h := hα v []
  rw [List.append_nil] at h
  simp [nativeWire, WireCodec.decodeOut, h]

theorem allGameQueries_and {κ α : Type} {G : OracleSpec κ} {P₁ P₂ : G.Domain → Prop}
    {oa : OracleComp (unifSpec + G) α}
    (h₁ : AllGameQueries P₁ oa) (h₂ : AllGameQueries P₂ oa) :
    AllGameQueries (fun q => P₁ q ∧ P₂ q) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind qy _ ih =>
      rcases qy with u | t
      · exact fun v => ih v (h₁ v) (h₂ v)
      · exact ⟨⟨h₁.1, h₂.1⟩, fun v => ih v (h₁.2 v) (h₂.2 v)⟩

theorem isQueryBoundP_isRight_of_matches_inr {κ α : Type} {G : OracleSpec κ}
    {oa : OracleComp (unifSpec + G) α} {k : ℕ}
    (h : oa.IsQueryBoundP (· matches Sum.inr _) k) :
    oa.IsQueryBoundP (fun q => q.isRight = true) k := by
  exact h.of_imp fun t ht => by cases t <;> [cases ht; rfl]

theorem fsClass_unpack {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ}
    {X : OracleComp (unifSpec + FsG Pt ℓ) Bool}
    (hX : (sessionClassesAbs Pt ℓ w n q).fs X) :
    IsQueryBoundP X (fun qy => qy.isRight = true) (fsQ q) ∧
      AllGameQueries (fun t => fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) X := by
  refine ⟨?_, allGameQueries_and hX.2.1 hX.1.2⟩
  have hqb : CryptoGames.FSAEAD.MakesAtMostQueries X (fsQ q) := hX.1.1
  unfold CryptoGames.FSAEAD.MakesAtMostQueries at hqb
  exact hqb.of_imp fun t ht => by cases t <;> [cases ht; rfl]

theorem slotClass_unpack {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ}
    {X : OracleComp (unifSpec + SlotG Pt ℓ) Bool}
    (hX : (sessionClassesAbs Pt ℓ w n q).slot X) :
    IsQueryBoundP X (fun qy => qy.isRight = true) (fsQ q) ∧
      AllGameQueries (fun t => slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) X :=
  by
    refine ⟨?_, allGameQueries_and hX.2.1 hX.1.2⟩
    have h1 := hX.1.1
    dsimp only [qbClasses] at h1
    unfold fsQ
    exact h1.of_imp fun t ht => by cases t <;> [cases ht; rfl]

theorem fsG_range_lawful {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (hPt : LawfulBitCodec Pt)
    (t : (FsG Pt ℓ).Domain) :
    @LawfulBitCodec ((FsG Pt ℓ).Range t) (OracleRangeCodec.codec t) := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; have := hPt
  rcases t with (((((_ | _) | _) | _) | _) | _) <;>
    (dsimp only [FsG, CryptoGames.FSAEAD.spec, OracleRangeCodec.codec]; lawful_codec)

theorem slotG_range_lawful {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (hPt : LawfulBitCodec Pt)
    (t : (SlotG Pt ℓ).Domain) :
    @LawfulBitCodec ((SlotG Pt ℓ).Range t) (OracleRangeCodec.codec t) := by
  have := lawful_libsignalMsgPublicPart; have := lawful_publicKey; have := hPt
  rcases t with _ | _ <;>
    (dsimp only [SlotG, CryptoGames.AEADScheme.otccaSpec, OracleRangeCodec.codec]; lawful_codec)

theorem encode_vec8_length {k : ℕ} (v : List.Vector (BitVec 8) k) :
    (BitCodec.encode v).length = 8 * k := by
  have hlist : ∀ xs : List (BitVec 8), (xs.flatMap BitCodec.encode).length = 8 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, encode_bitVec_length x, ih,
        List.length_cons]
      omega
  change (v.toList.flatMap BitCodec.encode).length = 8 * k
  rw [hlist, v.toList_length]

/-- `ptEnc` primitive answers fit `fsPrimAnsCap`. -/
theorem sessCod_ptEnc_fit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (n : ℕ) (pk : PublicKey) :
    ((instBitCodecSessCod ℓ Pt .ptEnc).encode pk).length ≤ fsPrimAnsCap ℓ n .ptEnc := by
  have h := encode_pk_length pk
  change (BitCodec.encode pk).length ≤ 2 ^ 12
  omega

/-- Default symmetric-primitive answers fit `fsPrimAnsCap`. -/
theorem sessCod_sym_dflt_fit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] (n : ℕ)
    (symOp : AtomicSymOp) :
    ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
      (@default _ (instInhabitedSessCod ℓ Pt (.sym symOp)))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp) := by
  cases symOp with
  | sessionKeyPairGen =>
    generalize (@default _ (instInhabitedSessCod ℓ Pt (.sym .sessionKeyPairGen))) = d
    obtain ⟨pk, sk⟩ := d
    change (BitCodec.encode pk ++ BitCodec.encode sk).length ≤ 2 ^ 12
    rw [List.length_append, encode_pk_length, encode_bitVec_length]
    omega
  | sessionRootCreateChain => change 1 ≤ 2 ^ 12; omega
  | chainStep => change 1 ≤ 2 ^ 12; omega
  | deriveMsgKeys =>
    generalize (@default _ (instInhabitedSessCod ℓ Pt (.sym .deriveMsgKeys))) = d
    obtain ⟨k1, k2, iv, ctr⟩ := d
    change (BitCodec.encode k1 ++ (BitCodec.encode k2 ++ (BitCodec.encode iv ++
      BitCodec.encode ctr))).length ≤ 2 ^ 12
    simp only [List.length_append, encode_bitVec_length]
    omega
  | aes256CbcEnc => change 1 ≤ 24 * ℓ + 2 ^ 16; omega
  | aes256CbcDec => change 1 ≤ 9 * ℓ + 2 ^ 12; omega
  | signalMsgEncode => change 1 ≤ 24 * ℓ + 2 ^ 16; omega
  | signalMsgVerifyMac => change 1 ≤ 2 ^ 12; omega
  | hmacSha256Op o =>
    generalize (@default _ (instInhabitedSessCod ℓ Pt (.sym (.hmacSha256Op o)))) = d
    change (BitCodec.encode (d : BitVec 256)).length ≤ 2 ^ 12
    rw [encode_bitVec_length]
    omega
  | aes256EncBlock =>
    generalize (@default _ (instInhabitedSessCod ℓ Pt (.sym .aes256EncBlock))) = d
    change (BitCodec.encode (d : BitVec 128)).length ≤ 2 ^ 12
    rw [encode_bitVec_length]
    omega
  | aes256DecBlock =>
    generalize (@default _ (instInhabitedSessCod ℓ Pt (.sym .aes256DecBlock))) = d
    change (BitCodec.encode (d : BitVec 128)).length ≤ 2 ^ 12
    rw [encode_bitVec_length]
    omega

/-- Honest symmetric-primitive answers fit `fsPrimAnsCap`. -/
theorem sessCod_symEval_fit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (n : ℕ) (C : Crypto)
    (symOp : AtomicSymOp) (x : SessionPrim.symDom ℓ symOp) :
    ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode (symEval ℓ C symOp x)).length ≤
      fsPrimAnsCap ℓ n (.sym symOp) := by
  cases symOp with
  | sessionKeyPairGen =>
    rcases symEval ℓ C .sessionKeyPairGen x with ⟨pk, sk⟩
    change (BitCodec.encode pk ++ BitCodec.encode sk).length ≤ 2 ^ 12
    rw [List.length_append, encode_pk_length, encode_bitVec_length]
    norm_num
  | sessionRootCreateChain =>
    rcases symEval ℓ C .sessionRootCreateChain x with _ | ⟨rk, ck⟩
    · change 1 ≤ 2 ^ 12; norm_num
    · change (true :: (BitCodec.encode rk ++ BitCodec.encode ck)).length ≤ 2 ^ 12
      simp only [List.length_cons, List.length_append, encode_bitVec_length]
      norm_num
  | chainStep =>
    rcases symEval ℓ C .chainStep x with _ | ⟨⟨ck, idx⟩, sd⟩
    · change 1 ≤ 2 ^ 12; norm_num
    · change (true :: ((BitCodec.encode ck ++ BitCodec.encode idx) ++
        BitCodec.encode sd)).length ≤ 2 ^ 12
      simp only [List.length_cons, List.length_append, encode_bitVec_length]
      norm_num
  | deriveMsgKeys =>
    rcases symEval ℓ C .deriveMsgKeys x with ⟨k1, k2, iv, ctr⟩
    change (BitCodec.encode k1 ++ (BitCodec.encode k2 ++ (BitCodec.encode iv ++
      BitCodec.encode ctr))).length ≤ 2 ^ 12
    simp only [List.length_append, encode_bitVec_length]
    norm_num
  | aes256CbcEnc =>
    dsimp only [symEval, fsPrimAnsCap]
    have htake : ((aesCbcEncrypt C.E x.1 x.2.1 x.2.2.toList).take
        (32 * (ℓ / 32 + 2))).length ≤ 32 * (ℓ / 32 + 2) := List.length_take_le _ _
    have hlen := encode_bytes_length ((aesCbcEncrypt C.E x.1 x.2.1
      x.2.2.toList).take (32 * (ℓ / 32 + 2)))
    change (BitCodec.encode ((aesCbcEncrypt C.E x.1 x.2.1 x.2.2.toList).take
        (32 * (ℓ / 32 + 2)))).length ≤ 24 * ℓ + 2 ^ 16
    omega
  | aes256CbcDec =>
    rcases symEval ℓ C .aes256CbcDec x with _ | m
    · change 1 ≤ 9 * ℓ + 2 ^ 12; omega
    · change (true :: BitCodec.encode m).length ≤ 9 * ℓ + 2 ^ 12
      rw [List.length_cons, encode_vec8_length m]
      omega
  | signalMsgEncode =>
    rcases x with ⟨⟨msgVer, senderRk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩
    dsimp only [symEval, fsPrimAnsCap]
    set bs := (CryptoGames.LibsignalSession.SignalMessage.new C.F protoSignalCodec msgVer macKey
      addr? senderRk ctr prevCtr ct idS idR pqMsg).serialized.take (32 * (2 * (ℓ / 32) + 24))
    have htake : bs.length ≤ 32 * (2 * (ℓ / 32) + 24) := List.length_take_le _ _
    have hlen := encode_bytes_length bs
    change (BitCodec.encode bs).length ≤ 24 * ℓ + 2 ^ 16
    omega
  | signalMsgVerifyMac =>
    rcases symEval ℓ C .signalMsgVerifyMac x with _ | _ <;> (change 1 ≤ 2 ^ 12; norm_num)
  | hmacSha256Op _ =>
    change (BitCodec.encode (symEval ℓ C _ x)).length ≤ 2 ^ 12
    rw [encode_bitVec_length]
    norm_num
  | aes256EncBlock =>
    change (BitCodec.encode (symEval ℓ C .aes256EncBlock x)).length ≤ 2 ^ 12
    rw [encode_bitVec_length]
    norm_num
  | aes256DecBlock =>
    change (BitCodec.encode (symEval ℓ C .aes256DecBlock x)).length ≤ 2 ^ 12
    rw [encode_bitVec_length]
    norm_num

theorem fsCovPrimAns_dflt {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ιW : Type} {W : OracleSpec ιW} [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTblAdv ℓ Pt C encT W o).isSome = true })
    (x' : ((fsPadIface ℓ Pt C encT W I).dom (.inl (.inl o))).denote) :
    fsCovPrimAns ℓ Pt n o
      ((fsPadIface ℓ Pt C encT W I).dec (.inl (.inl o)) x'
        (advDflt ℓ Pt W ((fsPadIface ℓ Pt C encT W I).enc (.inl (.inl o)) x'))) := by
  rcases o with ⟨_ | ptOp | symOp, ho⟩
  · exact nomatch ho
  · cases ptOp
    exact sessCod_ptEnc_fit ℓ Pt n _
  · let d₀ : SessionPrim.SessOp.Cod ℓ Pt (.sym symOp) :=
      @default _ (instInhabitedSessCod ℓ Pt (.sym symOp))
    change ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
        (sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp d₀))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp)
    have hinv : sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp d₀) = d₀ :=
      symOutInv_symOut ℓ Pt symOp d₀
    rw [hinv]
    exact sessCod_sym_dflt_fit ℓ Pt n symOp

theorem fsCovPrimAns_simAdv {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (_hℓ : ℓ < 10 ^ 6)
    (P : SessPrimArgs ℓ Pt) {ιW : Type} (W : OracleSpec ιW)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (o : { o : (atomicFsOps ℓ Pt P.C P.encT).Op // (fsTblAdv ℓ Pt P.C P.encT W o).isSome = true })
    (x' : ((fsPadIface ℓ Pt P.C P.encT W I).dom (.inl (.inl o))).denote)
    (u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range
      ((fsPadIface ℓ Pt P.C P.encT W I).enc (.inl (.inl o)) x'))
    (hu : u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc (.inl (.inl o)) x'))) :
    fsCovPrimAns ℓ Pt n o ((fsPadIface ℓ Pt P.C P.encT W I).dec (.inl (.inl o)) x' u) := by
  rcases o with ⟨_ | ptOp | symOp, ho⟩
  · exact nomatch ho
  · cases ptOp
    exact sessCod_ptEnc_fit ℓ Pt n _
  · let x₀ : (AtomicSymOp.dom ℓ Pt symOp).denote := x'
    have hu' : u = symEval ℓ P.C symOp (symIn ℓ Pt symOp x₀) := by
      change u ∈ support (liftM (pure (symEval ℓ P.C symOp (symIn ℓ Pt symOp x₀)) :
        ProbComp (SessionPrim.symCod ℓ symOp)) : OracleComp (unifSpec + W) _) at hu
      have hu2 : u ∈ ({symEval ℓ P.C symOp (symIn ℓ Pt symOp x₀)} :
          Set (SessionPrim.symCod ℓ symOp)) := by
        simpa [liftM, monadLift_pure, support_pure] using hu
      exact hu2
    subst hu'
    change ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
        (sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp
          (symEval ℓ P.C symOp (symIn ℓ Pt symOp x₀))))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp)
    have hinv : sessCodIn ℓ Pt (.sym symOp)
        (symOut ℓ Pt symOp (symEval ℓ P.C symOp (symIn ℓ Pt symOp x₀))) =
        symEval ℓ P.C symOp (symIn ℓ Pt symOp x₀) :=
      symOutInv_symOut ℓ Pt symOp _
    rw [hinv]
    exact sessCod_symEval_fit ℓ Pt n P.C symOp (symIn ℓ Pt symOp x₀)

/-! ## 2. `GsuppFiniteAll`, `compQFit`, Frame-Depth `LayoutOK`, and `Hmax` Word-Width Fit -/

theorem bitCodec_noTbl_lawful {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hPtL : LawfulBitCodec Pt) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), @LawfulBitCodec t.denote (t.bitCodec h) :=
  Computational.Proofs.WordRAM.DslBitCodecProofs.Ty.lawful_bitCodec
    (Computational.Proofs.WordRAM.DslBitCodecProofs.atomicSig_lawful ℓ Pt hPtL)

theorem finite_of_layEnc_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPtL : LawfulBitCodec Pt) (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (cap : ℕ) :
    {y : t.denote | (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length ≤ cap}.Finite := by
  let hnt := adm_noTbl t ha
  let _ : BitCodec t.denote := t.bitCodec hnt
  have hL : LawfulBitCodec t.denote := bitCodec_noTbl_lawful hPtL t hnt
  have hinj : Function.Injective (BitCodec.encode (α := t.denote)) := by
    intro a b hab
    have ha0 := hL a []
    have hb0 := hL b []
    rw [hab, hb0] at ha0
    exact (Prod.mk.inj (Option.some.inj ha0)).1.symm
  refine ((List.finite_length_le Bool cap).preimage hinj.injOn).subset ?_
  intro y hy
  simp only [Set.mem_ofPred_eq, sLayPt_layEnc] at hy
  exact hy

theorem finite_of_inj_encode {α : Type} (enc : α → List Bool)
    (hinj : Function.Injective enc) (cap : ℕ) :
    {y : α | (enc y).length ≤ cap}.Finite :=
  (List.finite_length_le Bool cap).preimage hinj.injOn

theorem inj_of_lawfulBitCodec {α : Type} [c : BitCodec α] (hL : @LawfulBitCodec α c) :
    Function.Injective c.encode := by
  intro x y hxy
  have hx := hL x []
  have hy := hL y []
  rw [List.append_nil] at hx hy
  rw [hxy, hy] at hx
  exact (Prod.mk.inj (Option.some.inj hx)).1.symm

theorem symCod_lawful (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (symOp : AtomicSymOp) :
    @LawfulBitCodec (SessionPrim.SessOp.Cod ℓ Pt (.sym symOp))
      (instBitCodecSessCod ℓ Pt (.sym symOp)) := by
  open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_prod lawfulBitCodec_bitVec
    lawfulBitCodec_option lawfulBitCodec_vector lawfulBitCodec_bool) in
  open Computational.Proofs.WordRAM.DslBitCodecProofs (lawfulBitCodec_publicKey lawfulBitCodec_bytes) in
  cases symOp with
  | sessionKeyPairGen =>
    exact lawfulBitCodec_prod lawfulBitCodec_publicKey (lawfulBitCodec_bitVec 256)
  | sessionRootCreateChain =>
    exact lawfulBitCodec_option
      (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_bitVec 256))
  | chainStep =>
    exact lawfulBitCodec_option (lawfulBitCodec_prod
      (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_bitVec 32))
      (lawfulBitCodec_bitVec 256))
  | deriveMsgKeys =>
    exact lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_prod
      (lawfulBitCodec_bitVec 256) (lawfulBitCodec_prod (lawfulBitCodec_bitVec 128)
        (lawfulBitCodec_bitVec 32)))
  | aes256CbcEnc | signalMsgEncode => exact lawfulBitCodec_bytes
  | aes256CbcDec => exact lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8))
  | signalMsgVerifyMac => exact lawfulBitCodec_bool
  | hmacSha256Op _ => exact lawfulBitCodec_bitVec 256
  | aes256EncBlock | aes256DecBlock => exact lawfulBitCodec_bitVec 128

/-- Primitive-answer sets cut out by `fsCovPrimAns` are finite. -/
theorem fsCovPrimAns_finite {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) :
    {y | fsCovPrimAns ℓ Pt n o y}.Finite := by
  rcases o with ⟨_ | ptOp | symOp, ho⟩
  · exact nomatch ho
  · cases ptOp
    exact finite_of_inj_encode (BitCodec.encode (α := PublicKey))
      (inj_of_lawfulBitCodec Computational.Proofs.WordRAM.DslBitCodecProofs.lawfulBitCodec_publicKey) _
  · refine finite_of_inj_encode
      (fun y => (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y))
      ?_ _
    intro y₁ y₂ heq
    have h₁₂ : symOutInv ℓ Pt symOp y₁ = symOutInv ℓ Pt symOp y₂ :=
      inj_of_lawfulBitCodec (symCod_lawful ℓ Pt symOp) heq
    have h := congrArg (symOut ℓ Pt symOp) h₁₂
    rwa [symOut_symOutInv, symOut_symOutInv] at h

theorem gsuppFiniteAll_of_padA {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hPtL : LawfulBitCodec Pt)
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (fsPadIface ℓ Pt C encT W I)}
    (hInl : ∀ (o : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTblAdv ℓ Pt C encT W o).isSome = true }) x y,
      A (.inl (.inl o)) x y → fsCovPrimAns ℓ Pt n o y)
    (hChal : ∀ g₀, ∃ (ha : adm ℓ Pt (I.cod g₀) = true) (cap : ℕ),
      ∀ x y, A (.inl (.inr (.inr g₀))) x y →
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g₀) (adm_noTbl _ ha)) y).length ≤ cap)
    (hInr : ∀ r x y, ¬ A (.inr r) x y) :
    GsuppFiniteAll (fsPadIface ℓ Pt C encT W I) A := by
  refine gsupp_finite_of_ansFinite A fun g x => ?_
  rcases g with (o | ⟨s, hs⟩ | g₀) | r
  · exact (fsCovPrimAns_finite o).subset fun y hy => hInl o x y hy
  · exact nomatch hs
  · obtain ⟨ha, cap, hcap⟩ := hChal g₀
    exact (finite_of_layEnc_le hPtL (I.cod g₀) ha cap).subset fun y hy => hcap x y hy
  · exact Set.finite_empty.subset fun y hy => hInr r x y hy

theorem compQFit_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {U : I.Tag → Prop}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) (hc : QueriesIn U c) :
    compQFit A (fun g _ => U g) c ρ := by
  revert ρ
  induction c with
  | ret _ | sample _ _ => intro _; trivial
  | query g a => intro _; exact hc
  | bind _ _ ih₁ ih₂ => intro ρ; exact ⟨ih₁ hc.1 ρ, fun _ _ => ih₂ hc.2 _⟩
  | ite b _ _ iht ihf =>
    intro ρ
    dsimp only [compQFit]
    cases b.eval ρ <;> [exact ihf hc.2 ρ; exact iht hc.1 ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ
    dsimp only [compQFit]
    cases e.eval ρ <;> [exact ihn hc.1 ρ; exact ihs hc.2 _]
  | caseSum e _ _ ihl ihr =>
    intro ρ
    dsimp only [compQFit]
    cases e.eval ρ <;> [exact ihl hc.1 _; exact ihr hc.2 _]
  | iter _ _ _ ih => intro _ _ _ _ _; exact ih hc _
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro _ _ _; exact ih hc _
  | foldM _ _ _ _ ih => intro _ _ _ _ _ _ _; exact ih hc _

/-! ### Shared `Hmax` + `fsDelta` Width & Layout Helpers -/

/-- Uniform per-phase heap-growth ceiling `Δ` for all five 1-stage FS reductions. -/
@[expose] def fsDelta (ℓ n q : ℕ) : ℕ :=
  2 ^ 40 * (fsQ q + 1) + 2500 * n + 2 ^ 24 * ℓ

theorem hmax_fs_fits {ℓ w n qep q tS : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (htS : tS ≤ 220 * n + 2 ^ 18 * ℓ + 2 ^ 35 * (fsQ q + 1)) :
    Fits w (Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) + tS) := by
  have hw64 : 64 ≤ w := hWin.1
  have hHead := sessionRAMTimeMax_fits_headroom hW
  have hfsQ1 : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hfsQ2 : fsQ q ≤ 2 * q := Nat.min_le_left _ _
  have hℓ' : ℓ ≤ 2 ^ 20 := by omega
  unfold Fits Hmax fsHB fsFB sessQueryMaxSlot fsDelta
  generalize fsQ q = a at hfsQ1 hfsQ2 htS ⊢
  have hA : (a + 2) * ℓ ≤ (a + 2) * 2 ^ 20 := Nat.mul_le_mul_left _ hℓ'
  have hN : (a + 2) * n ≤ (q + 4) * n := Nat.mul_le_mul_right _ (by omega)
  have hKey : 2 ^ 40 * ((a + 2) * (a + 1)) + 2 ^ 44 * (a + 2) + 2 ^ 35 * (a + 1) + 2 ^ 40 ≤
      2 ^ 43 * (q + 3) ^ 2 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have ha0 : a = 0 := by omega
      subst ha0
      norm_num
    · have h1 : (a + 2) * (a + 1) ≤ (q + 4) * (q + 3) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
  have hB : (q + 4) * n ≤ 2 * ((q + 3) * (n + 1)) := by nlinarith
  have hC : 65 * ((q + 3) * (n + 1)) ≤ (w + 1) * ((q + 3) * (n + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hD : 2048 * (w + 1) * (q + 3) * (n + 1) = 2048 * ((w + 1) * ((q + 3) * (n + 1))) := by
    ring
  nlinarith

/-! ## 3. Shared 1-Stage Phase Deserializer & Serializer Proofs (`init`, `fin`, `step`) -/

theorem inOK_of_len_le_slot {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (bs : List Bool) (hbs : bs.length ≤ sessQueryMaxSlot ℓ n) :
    InOK w (fsHB ℓ n) bs := by
  have hw0 := pos_of_ramWordWindow hWin
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hw1 : 1 ≤ 1024 * w := by have := hWin.1; omega
  have hpk := packBits_length_le hw0 bs
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt
      (hbs.trans ((show sessQueryMaxSlot ℓ n ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 by
        omega).trans (Nat.le_mul_of_pos_left _ hw1))) h48
  · unfold fsHB fsFB
    omega

theorem desInit_oneStage {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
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
      .unit .unit .bool .bool)
    (qDes : ℕ → List (MainSecurity.RAMInstr numRegs)) (qDesLen : ℕ)
    (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) Computational.Proofs.WordRAM.Compile.QueryG.regQ
        (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) Computational.Proofs.WordRAM.Compile.QueryG.regQ
        (fsaeadPubCodec ℓ Pt).R [])
    (tD tS xMax : ℕ) (htD : 2 ^ 16 ≤ tD) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := oneStageGameCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 qDes qDesLen hqD rSer tD tS
    let ws := (advWire ℓ Pt W g () ()).withBridge (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    ∃ InD : List Bool → Unit → Prop,
      DesOK (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax).init RL.init) 1
        (cc.desLen .unit) (fsHB ℓ n) cc.tD .unit InD ∧
      InD (ws.cIn.encode ()) () ∧ InOK w (fsHB ℓ n) (ws.cIn.encode ()) := by
  intro hw0 _ _ cc ws
  have hw192 : w ≤ 192 := hWin.2
  refine ⟨fun bs v => bs = [] ∧ v = (), ?_, ⟨rfl, rfl⟩, ?_⟩
  · have hblk := blockAt_initN_des w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax
    dsimp only [cc, oneStageGameCodecCode] at hblk ⊢
    have hEqT : tD = 3 + (tD - 3) := by omega
    rw [hEqT]
    refine phaseDesCode_desOK_flat hw0 hPt .unit rfl rfl RAMMacros.none _ 1 (fsHB ℓ n) (tD - 3)
      (fun bs v => bs = [] ∧ v = ()) (fun bs v ⟨hbs, hv⟩ => ?_) hblk
    subst hbs; subst hv
    exact ⟨by rw [sLayPt_layEnc]; rfl, trivial,
      by simp [flatDesConst]; omega⟩
  · refine inOK_of_len_le_slot hWin hℓ hW _ ?_
    simp [ws, advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge, encode_unit_length]

theorem desFin_oneStage {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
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
      .unit .unit .bool .bool)
    (qDes : ℕ → List (MainSecurity.RAMInstr numRegs)) (qDesLen : ℕ)
    (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) Computational.Proofs.WordRAM.Compile.QueryG.regQ
        (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) Computational.Proofs.WordRAM.Compile.QueryG.regQ
        (fsaeadPubCodec ℓ Pt).R [])
    (tD tS xMax : ℕ) (htD : 2 ^ 16 ≤ tD) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := oneStageGameCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 qDes qDesLen hqD rSer tD tS
    let ws := (advWire ℓ Pt W g () ()).withBridge (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    ∃ InD : List Bool → Bool → Prop,
      DesOK (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax).fin RL.finish) 0
        (cc.desLen .bool) (fsHB ℓ n) cc.tD .bool InD ∧
      ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w (fsHB ℓ n) (ws.cAOut.encode b) := by
  intro hw0 _ _ cc ws
  have hw192 : w ≤ 192 := hWin.2
  refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun b => ⟨rfl, ?_⟩⟩
  · have hblk := blockAt_finN_des w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax
    dsimp only [cc, oneStageGameCodecCode] at hblk ⊢
    have hEqT : tD = 3 + (tD - 3) := by omega
    rw [hEqT]
    refine phaseDesCode_desOK_flat hw0 hPt .bool rfl rfl RAMMacros.none _ 0 (fsHB ℓ n) (tD - 3)
      (fun bs v => bs = BitCodec.encode v) (fun bs v hbs => ?_) hblk
    subst hbs
    refine ⟨by rw [sLayPt_layEnc], trivial, ?_⟩
    rw [encode_bool_length]; simp [flatDesConst]; omega
  · refine inOK_of_len_le_slot hWin hℓ hW _ ?_
    simp only [ws, advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge,
      encode_bool_length, sessQueryMaxSlot]
    omega

theorem serInit_oneStage {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW κ : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (hWin : RAMWordWindow w)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I) G Cd
      .unit .unit .bool .bool)
    (qDes : ℕ → List (MainSecurity.RAMInstr numRegs)) (qDesLen : ℕ)
    (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) Computational.Proofs.WordRAM.Compile.QueryG.regQ
        (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) Computational.Proofs.WordRAM.Compile.QueryG.regQ
        (fsaeadPubCodec ℓ Pt).R [])
    (tD tS xMax : ℕ) (htS : 2 ^ 10 ≤ tS)
    (hlI : ∀ offs dst o,
      ((Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC RL.init) offs dst
        o).length = compLen E EC RL.init) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := oneStageGameCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 qDes qDesLen hqD rSer tD tS
    let ws := (advWire ℓ Pt W g () ()).withBridge (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    ∃ Out : List Bool → Unit → Prop,
      Computational.Proofs.WordRAM.Session.SpkExtCode.SerNatOKP
        (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax).init RL.init)
        (1 + cc.desLen .unit + 5 + compLen E EC RL.init + 7 + 2) (cc.serLen .unit) (fsHB ℓ n)
        (Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q)) cc.tS .unit (fun _ => True) (fun _ => True)
        Out ∧
      ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r := by
  intro hw0 _ _ cc ws
  let S0 := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  refine ⟨fun bs r => bs = S0.bits r, ?_, fun _ r _ => Subsingleton.elim _ r⟩
  have hblk := blockAt_initN_ser w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax
    (hlI [1] fsDst (1 + cc.desLen .unit + 5))
  dsimp only [cc, oneStageGameCodecCode] at hblk ⊢
  refine serNatOKP_of_nwTSerCode hw0 S0 (fun v _ => ?_) hblk
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl [] v
  dsimp only [S0, ofNSerI, flatNSer]
  have h0 : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits v).length = 0 :=
    rfl
  have hc0 : flatTimeConst (S := atomicSig ℓ Pt) .unit [] = 0 := rfl
  rw [h0, hc0] at ht
  omega

theorem serFin_oneStage {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW κ : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (hWin : RAMWordWindow w)
    (_A : AnsPred (fsPadIface ℓ Pt C encT W I))
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I) G Cd
      .unit .unit .bool .bool)
    (qDes : ℕ → List (MainSecurity.RAMInstr numRegs)) (qDesLen : ℕ)
    (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) Computational.Proofs.WordRAM.Compile.QueryG.regQ
        (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) Computational.Proofs.WordRAM.Compile.QueryG.regQ
        (fsaeadPubCodec ℓ Pt).R [])
    (tD tS xMax : ℕ) (htS : 2 ^ 10 ≤ tS)
    (hlF : ∀ offs dst o,
      ((Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC RL.finish) offs dst
        o).length = compLen E EC RL.finish) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := oneStageGameCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 qDes qDesLen hqD rSer tD tS
    let ws := (advWire ℓ Pt W g () ()).withBridge (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    ∃ (P_out : Bool → Prop) (Out : List Bool → Bool → Prop),
      (∀ v, P_out v) ∧
      Computational.Proofs.WordRAM.Session.SpkExtCode.SerNatOKP
        (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax).fin RL.finish)
        (cc.desLen .bool + 5 + compLen E EC RL.finish + 3 + 2) (cc.serLen .bool) (fsHB ℓ n)
        (Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q)) cc.tS .bool P_out (fun _ => True) Out ∧
      ∀ bs v, Out bs v → ws.cOut.decodeOut bs = v := by
  intro hw0 _ _ cc ws
  let S0 := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  refine ⟨fun _ => True, fun bs v => bs = S0.bits v, fun _ => trivial, ?_, fun bs v hbs => ?_⟩
  · have hblk := blockAt_finN_ser w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax
      (hlF [0, 1] fsDst (cc.desLen .bool + 5))
    dsimp only [cc, oneStageGameCodecCode] at hblk ⊢
    refine serNatOKP_of_nwTSerCode hw0 S0 (fun v _ => ?_) hblk
    have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl [] v
    dsimp only [S0, ofNSerI, flatNSer]
    have hb : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).bits v).length = 1 := by
      cases v <;> rfl
    have hc0 : flatTimeConst (S := atomicSig ℓ Pt) .bool [] ≤ 64 := Nat.le_of_ble_eq_true rfl
    rw [hb] at ht
    omega
  · subst hbs
    have hb : S0.bits v = BitCodec.encode v := by
      cases v <;> rfl
    rw [hb]
    exact nativeWire_decodeOut lawfulBitCodec_bool false v

/-! ## 4. Shared `liftE_of_qFree`, Code-Size Bounds, and `pubRed` Step Helpers -/

theorem liftE_of_qFree {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      qFree tbl e = true → liftE I Emb tbl stbl e = .ret e := by
  intro _ _ e hq
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
    have ho : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    simp only [liftE, ho, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte]
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte]

theorem compNodes_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I' : Iface S T) (Rt : ReductionDsl.OpQuery.RestQ S T)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I' Γ t) :
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (Comp.inlR I' Rt c) =
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c := by
  induction c <;> simp only [Comp.inlR, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, *] <;> rfl

theorem compNodes_reSampC' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (reSampC f c) =
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c := by
  induction c <;> simp [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, *] <;> rfl

theorem qFree_of_exprOps {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps
      (fun o => (tbl o).isSome = false) e) : qFree tbl e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps] at h
    simp only [qFree, h.1, ih h.2, Bool.not_false, Bool.and_self]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps] at h
    simp only [qFree, ih h]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps] at h
    simp only [qFree, iha h.1, ihb h.2, Bool.and_self]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps] at h
    simp only [qFree, iha h.1, ihb h.2.1, ihc h.2.2, Bool.and_self]

theorem compNodes_liftC_of_ops {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps
        (fun o => (tbl o).isSome = false) c →
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (liftC I Emb tbl stbl c) =
        Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c := by
  intro Γ t c h
  induction c with
  | ret e =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, liftE_of_qFree I Emb tbl stbl e (qFree_of_exprOps tbl e h)]; rfl
  | bind c k ihc ihk =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, ihc h.1, ihk h.2]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl b h.1, ↓reduceIte,
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, ihc h.2.1, ihd h.2.2]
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
    simp only [liftC, qFree_of_exprOps tbl e h.1, ↓reduceIte,
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, ih h.2]
  | consumeFirstM K l p mk ih =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl l h.1, qFree_of_exprOps tbl mk h.2.2, Bool.and_self,
      ↓reduceIte, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, ih h.2.1]
  | foldM K l z f ih =>
    simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps] at h
    simp only [liftC, qFree_of_exprOps tbl l h.1, qFree_of_exprOps tbl z h.2.1, Bool.and_self,
      ↓reduceIte, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, ih h.2.2]

private theorem pubHandle_ops {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps
      (fun o => (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ) o).isSome = false)
      (reSampC (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT).handle) := by
  refine Computational.Proofs.WordRAM.Session.FsExtCode.compOps_reSampC _ _ ?_
  dsimp only [fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  simp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps,
    Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps, lPubOfExpr, opPure, compilePureExpr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
    Expr.renameM, fsTblAdv, fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map_none,
    Option.isSome_none, and_self]

theorem pubHandle_nodes {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes
      (fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))).handle ≤ 500 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, ReductionDsl.OpQuery.inlRed]
  rw [compNodes_inlR, compNodes_liftC_of_ops _ _ _ _ _ (pubHandle_ops hw0 C encT), compNodes_reSampC']
  dsimp only [fsPubRedAtomic, compilePureRed, CryptoGames.FSAEAD.Costed.pubRedProg,
    CryptoGames.FSAEAD.Costed.pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  simp only [Computational.Proofs.WordRAM.Compile.CodeSize.compNodes,
    Computational.Proofs.WordRAM.Compile.CodeSize.exprNodes, lPubOfExpr, opPure, compilePureExpr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
    CryptoGames.FSAEAD.Costed.withPubE, ReductionDsl.FsAtomicMacros.compWkTop1, Comp.renameM,
    Expr.renameM]
  omega
theorem natLeavesLt_of_natLeavesFit' {S : Sig} {w : ℕ} :
    ∀ (t : Ty S), t.NoTbl → ∀ (v : t.denote), NatFieldsFit.Ty.NatLeavesFit w t v →
      NatLeavesLt (2 ^ w) t v
  | .base _, _, _, _ => trivial
  | .unit, _, _, _ => trivial
  | .bool, _, _, _ => trivial
  | .nat, _, _, hn => hn
  | .opt _, _, none, _ => trivial
  | .opt t, h, some a, hv => natLeavesLt_of_natLeavesFit' t h a hv
  | .prod t u, h, (a, b), hv =>
      ⟨natLeavesLt_of_natLeavesFit' t h.1 a hv.1, natLeavesLt_of_natLeavesFit' u h.2 b hv.2⟩
  | .sum t _, h, .inl a, hv => natLeavesLt_of_natLeavesFit' t h.1 a hv
  | .sum _ u, h, .inr b, hv => natLeavesLt_of_natLeavesFit' u h.2 b hv
  | .list t, h, _, hv => fun x hx => natLeavesLt_of_natLeavesFit' t h x (hv x hx)
  | .tbl _, h, _, _ => h.elim

theorem natLeavesLt_fsPubQLOfQ {Pt : Type} [BitCodec Pt] {ℓ w : ℕ}
    (t : (FsG Pt ℓ).Domain)
    (hNat : natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) :
    NatLeavesLt (2 ^ w) (fsPubQL ℓ Pt) (fsPubQLOfQ t) := by
  rcases t with (((((⟨h, p, m⟩ | ⟨h, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨h, c⟩) | ⟨h, c⟩) <;>
    exact natLeavesLt_of_natLeavesFit' (fsPubQL ℓ Pt) (adm_noTbl _ fsPubQL_adm) _ hNat

theorem valFitsW_fsPubQLOfQ {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (FsG Pt ℓ).Domain)
    (hqf : fsQueryFit ℓ n t)
    (hNat : natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) :
    ValFitsW w (aEnc ℓ Pt) (fsPubQL ℓ Pt) (fsPubQLOfQ t) := by
  refine valFitsW_of_sLay_fits (fsPubQL ℓ Pt) (adm_noTbl _ fsPubQL_adm) (fsPubQLOfQ t)
    (natLeavesLt_fsPubQLOfQ t hNat) ?_
  rw [← sLayPt_layEnc_eq_sLay, fsPubQL_layEnc]
  have hle : (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n := by
    rcases t with (((((_ | _) | _) | _) | _) | _) <;>
      { simp only [fsQueryFit, sessSendMaxFs, sessQueryMaxFs, sessQueryMaxSlot] at hqf ⊢; omega }
  exact (inOK_of_len_le_slot hWin hℓ hW (BitCodec.encode t) hle).1

theorem valFitsW_fsPubQenc {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (FsG Pt ℓ).Domain)
    (hqf : fsQueryFit ℓ n t)
    (hNat : natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t) :
    ValFitsW w (aEnc ℓ Pt) (fsaeadPubCodec ℓ Pt).Q ((fsaeadPubCodec ℓ Pt).qenc t) := by
  have h0 := valFitsW_fsPubQLOfQ hWin hℓ hW t hqf hNat
  rw [← assoc6Val_fsPubQLOfQ t]
  generalize fsPubQLOfQ t = v at h0
  rcases v with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> exact h0

theorem desStep_pub {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
        (fsaeadPubTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
        (fsaeadPubTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) .unit .unit .bool .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let cc := fsPubCC ℓ Pt w hw0 n q
    let ws := (advWire ℓ Pt (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) () ()).withBridge
      (wireBridgeT (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)))
    let Q_in : (FsG Pt ℓ).Domain → Prop := fun t =>
      fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t
    ∃ InD : List Bool → (fsaeadPubCodec ℓ Pt).Q.denote → Prop,
      DesOK (spec := wireSpec (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ)
          (fsaeadPubTargetIfaceR ℓ Pt w hw0))) w RAMMacros.none (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
            (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)).step RL.handle) 0
        (cc.desLen (fsaeadPubCodec ℓ Pt).Q) (fsHB ℓ n) cc.tD (fsaeadPubCodec ℓ Pt).Q InD ∧
      ∀ t, Q_in t → InD (ws.game.encQ t) ((fsaeadPubCodec ℓ Pt).qenc t) ∧
        InOK w (fsHB ℓ n) (ws.game.encQ t) := by
  intro hw0 hI _ _ cc ws Q_in
  have hw192 : w ≤ 192 := hWin.2
  refine ⟨fun bs vR => ∃ t : (FsG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t ∧
      vR = (fsaeadPubCodec ℓ Pt).qenc t, ?_, fun t ht => ⟨⟨t, ht, rfl, rfl⟩, ?_⟩⟩
  · have hblk := blockAt_stepN_des w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)
    dsimp only [cc, fsPubCC, oneStageGameCodecCode] at hblk ⊢
    have hfc : flatDesConst (fsPubQL ℓ Pt) ≤ 4096 := by simp [flatDesConst]
    have hflat : tyFlat (fsPubQL ℓ Pt) = true := by
      simp only [tyFlat, Bool.and_self]
    have hIn : ∀ (bs : List Bool) (vR : (fsaeadPubCodec ℓ Pt).Q.denote),
        (∃ t : (FsG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t ∧
          vR = (fsaeadPubCodec ℓ Pt).qenc t) →
        ∃ vL : (fsPubQL ℓ Pt).denote, assoc6Val vL = vR ∧
          bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (fsPubQL ℓ Pt) (adm_noTbl _ fsPubQL_adm)) vL ∧
          ValFitsW w (aEnc ℓ Pt) (fsPubQL ℓ Pt) vL ∧
          1 + (66 * bs.length + flatDesConst (fsPubQL ℓ Pt) + w + 16) + 104 ≤ fsPubTD ℓ n - 3 := by
      intro bs vR h
      obtain ⟨t, ⟨hqf, hNat⟩, hbs, hvR⟩ := h
      subst hbs; subst hvR
      have hle : (BitCodec.encode t).length ≤ sessQueryMaxFs ℓ n := by
        rcases t with (((((_ | _) | _) | _) | _) | _) <;>
          { simp only [fsQueryFit, sessSendMaxFs, sessQueryMaxFs] at hqf ⊢; omega }
      refine ⟨fsPubQLOfQ t, assoc6Val_fsPubQLOfQ t, (fsPubQL_layEnc t).symm,
        valFitsW_fsPubQLOfQ hWin hℓ hW t hqf hNat, ?_⟩
      unfold sessQueryMaxFs at hle; unfold fsPubTD
      omega
    have key := phaseDesAssoc6Code_desOK_flat
      (spec := wireSpec (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)))
      hw0 hPt _ _ _ _ _ _ fsPubQL_adm hflat RAMMacros.none _ 0 (fsHB ℓ n) (fsPubTD ℓ n - 3)
      _ hIn hblk
    rwa [show 3 + (fsPubTD ℓ n - 3) = fsPubTD ℓ n by unfold fsPubTD; omega] at key
  · refine inOK_of_len_le_slot hWin hℓ hW _ ?_
    have hqf := ht.1
    change (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n
    rcases t with (((((_ | _) | _) | _) | _) | _) <;>
      { simp only [fsQueryFit, sessSendMaxFs, sessQueryMaxFs, sessQueryMaxSlot] at hqf ⊢; omega }

theorem lPubOfExpr_fits_and_x {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (h : (fig8HdrT (ℓ := ℓ) (Pt := Pt)).denote)
    (c : (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (ended : Bool)
    (_hh : ValFitsW w (aEnc ℓ Pt) fig8HdrT h)
    (_hc : ValFitsW w (aEnc ℓ Pt) lctT c)
    (hcLen : 9 * c.2.1.1.length + 1 ≤ sessQueryMaxFs ℓ n) :
    let E_full := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let ρ : Env [.prod fig8HdrT lctT, .bool, (fsaeadPubCodec ℓ Pt).Q] :=
      .cons (h, c) (.cons ended (.cons (.inr (.inr (.inr (.inr (.inl (h, c)))))) .nil))
    exprFitsW w (aEnc ℓ Pt) (lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero)))) ρ ∧
    exprExtra E_full (lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero)))) ρ ≤
      60 * n + 2 ^ 16 * ℓ + 2 ^ 28 := by
  intro E_full ρ
  have hw64 : 64 ≤ w := hWin.1
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have h1024 : 1 ≤ 1024 * w := by omega
  have hAppLen : (c.2.1.1 ++ List.replicate 8 0#8).length = c.2.1.1.length + 8 := by
    rw [List.length_append, List.length_replicate]
  have hcS : 9 * c.2.1.1.length + 1 ≤ sessQueryMaxSlot ℓ n := by
    unfold sessQueryMaxSlot; unfold sessQueryMaxFs at hcLen; omega
  have hLitFit : ValFitsW w (aEnc ℓ Pt) (B 32) (List.replicate 8 0#8) := by
    show (BitCodec.encode (List.replicate 8 0#8 : Bytes)).length < 2 ^ w
    rw [encode_bytes_length, List.length_replicate]
    exact lt_of_lt_of_le (by decide : 9 * 8 + 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hAppFit : ValFitsW w (aEnc ℓ Pt) (B 32) (c.2.1.1 ++ List.replicate 8 0#8) := by
    show (BitCodec.encode (c.2.1.1 ++ List.replicate 8 0#8 : Bytes)).length < 2 ^ w
    rw [encode_bytes_length, hAppLen]
    refine lt_of_le_of_lt ?_ h48
    have : 9 * (c.2.1.1.length + 8) + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
      omega
    exact this.trans (Nat.le_mul_of_pos_left _ h1024)
  have hParseOutFit : ValFitsW w (aEnc ℓ Pt) (.opt signalParsedT)
      ((atomicPureOps ℓ Pt).eval .signalMsgParse (c.2.1.1 ++ List.replicate 8 0#8)) := by
    dsimp only [atomicPureOps, AtomicPureOp.eval]
    split
    · rename_i m _
      have h2pow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
      have h8 : ValFitsW w (aEnc ℓ Pt) U8 m.messageVersion := by
        show (BitCodec.encode m.messageVersion).length < 2 ^ w
        rw [encode_bitVec_length]; exact lt_of_lt_of_le (by decide) h2pow64
      have hpk : ValFitsW w (aEnc ℓ Pt) PK m.senderRatchetKey := by
        show (BitCodec.encode m.senderRatchetKey).length < 2 ^ w
        rw [encode_pk_length]; exact lt_of_lt_of_le (by decide) h2pow64
      have h32a : ValFitsW w (aEnc ℓ Pt) U32 m.counter := by
        show (BitCodec.encode m.counter).length < 2 ^ w
        rw [encode_bitVec_length]; exact lt_of_lt_of_le (by decide) h2pow64
      have h32b : ValFitsW w (aEnc ℓ Pt) U32 m.previousCounter := by
        show (BitCodec.encode m.previousCounter).length < 2 ^ w
        rw [encode_bitVec_length]; exact lt_of_lt_of_le (by decide) h2pow64
      have hbTake : ∀ bs : Bytes,
          ValFitsW w (aEnc ℓ Pt) (B 32)
            (bs.take ((c.2.1.1 ++ List.replicate 8 0#8).length)) := fun bs => by
        show (BitCodec.encode (bs.take _)).length < 2 ^ w
        rw [encode_bytes_length, hAppLen]
        have ht := List.length_take_le (c.2.1.1.length + 8) bs
        refine lt_of_le_of_lt ?_ h48
        have : 9 * (bs.take (c.2.1.1.length + 8)).length + 1 ≤
            sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          omega
        exact this.trans (Nat.le_mul_of_pos_left _ h1024)
      refine ⟨⟨h8, hpk, h32a, h32b⟩, hbTake m.ciphertext, hbTake m.pqRatchet, ?_⟩
      rcases m.addresses with _ | ad
      · trivial
      · exact hbTake ad
    · trivial
  have hk : opFitsK = 16 := rfl
  have hioLit : (atomicPureOps ℓ Pt).ioW (.bytesLit 8 (List.replicate 8 0#8)) () ≤ 4 := by
    unfold Ops.ioW; simp [AtomicPureOp.eval, Ty.io, AtomicSort.io]
  have hioApp : (atomicPureOps ℓ Pt).ioW .bytesAppend8 (c.2.1.1, List.replicate 8 0#8) ≤
      2 * (c.2.1.1.length / 32) + 12 := by
    have hm : (c.2.1.1 ++ List.take 8 (List.replicate 8 (0#8 : BitVec 8))).length =
        c.2.1.1.length + 8 := hAppLen
    unfold Ops.ioW
    simp only [AtomicPureOp.eval, B, Ty.io, atomicSig, AtomicSort.io, List.length_replicate]
    omega
  have hioParse : (atomicPureOps ℓ Pt).ioW .signalMsgParse (c.2.1.1 ++ List.replicate 8 0#8) ≤
      4 * (c.2.1.1.length / 32) + 40 := by
    unfold Ops.ioW
    dsimp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval]
    split
    · rename_i m _
      have h1 := List.length_take_le ((c.2.1.1 ++ List.replicate 8 0#8).length) m.ciphertext
      have h2 := List.length_take_le ((c.2.1.1 ++ List.replicate 8 0#8).length) m.pqRatchet
      rcases m.addresses with _ | ad
      · simp only [Option.map_none, B,
          Ty.io, atomicSig, AtomicSort.io, hAppLen] at h1 h2 ⊢
        omega
      · have h3 := List.length_take_le ((c.2.1.1 ++ List.replicate 8 0#8).length) ad
        simp only [Option.map_some, B,
          Ty.io, atomicSig, AtomicSort.io, hAppLen] at h1 h2 h3 ⊢
        omega
    · simp only [B, Ty.io, atomicSig, AtomicSort.io, hAppLen]
      omega
  have hIoLit : Fits w (opFitsK * w *
      ((atomicPureOps ℓ Pt).ioW (.bytesLit 8 (List.replicate 8 0#8)) () + 1)) := by
    refine lt_of_le_of_lt ?_ h48
    rw [hk]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right w (by decide : 16 ≤ 1024)) (by omega)
  have hIoApp : Fits w (opFitsK * w *
      ((atomicPureOps ℓ Pt).ioW .bytesAppend8 (c.2.1.1, List.replicate 8 0#8) + 1)) := by
    refine lt_of_le_of_lt ?_ h48
    rw [hk]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right w (by decide : 16 ≤ 1024)) (by omega)
  have hIoParse : Fits w (opFitsK * w *
      ((atomicPureOps ℓ Pt).ioW .signalMsgParse (c.2.1.1 ++ List.replicate 8 0#8) + 1)) := by
    refine lt_of_le_of_lt ?_ h48
    rw [hk]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right w (by decide : 16 ≤ 1024)) (by omega)
  refine ⟨?_, ?_⟩
  · dsimp only [lPubOfExpr, opPure, exprFitsW, Expr.eval]
    refine ⟨trivial, ⟨⟨⟨trivial, trivial, hLitFit, hIoLit⟩, hAppFit, hIoApp⟩,
      hParseOutFit, hIoParse⟩, ?_⟩
    split <;> trivial
  · -- Bound `exprExtra E_full` via `compEMF_opTableOKSize` (`compMFTbl` covers all three ops).
    have hEq : ∀ o, (compMFTbl ℓ Pt w).Covers o → ∀ x : ((atomicPureOps ℓ Pt).dom o).denote,
        E_full.opX (.inl o) x = (Computational.Proofs.WordRAM.Compile.CompMFTable.compEMF ℓ Pt w).opX o x := by
      intro o hc x
      cases hio : compMFTbl ℓ Pt w o with
      | none => exact absurd hio hc
      | some io =>
        have hor : (compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w) o = some io := by
          simp [InlineTbl.orElse, hio]
        show (inlineE ((compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w))).opX o x =
          (inlineE (compMFTbl ℓ Pt w)).opX o x
        unfold inlineE
        rw [Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE_opX_some _ _ hor,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE_opX_some _ _ hio]
    have hop : ∀ o, Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB o = true → ∀ x,
        E_full.opX (.inl o) x ≤
          1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o x := fun o ho x => by
      have hc := Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB_covers ℓ Pt w hw64 o ho
      rw [hEq o hc x]
      exact Computational.Proofs.WordRAM.Compile.CompMFTable.compEMF_opTableOKSize ℓ Pt w hw64 o hc x
    have hopParse := hop .signalMsgParse rfl (c.2.1.1 ++ List.replicate 8 0#8)
    have hopApp := hop .bytesAppend8 rfl (c.2.1.1, List.replicate 8 0#8)
    have hopLit := hop (.bytesLit 8 (List.replicate 8 0#8)) (by decide) ()
    have hszParse : compSz ℓ Pt w .signalMsgParse (c.2.1.1 ++ List.replicate 8 0#8) =
        (atomicPureOps ℓ Pt).ioW .signalMsgParse (c.2.1.1 ++ List.replicate 8 0#8) := rfl
    have hszApp : compSz ℓ Pt w .bytesAppend8 (c.2.1.1, List.replicate 8 0#8) =
        (atomicPureOps ℓ Pt).ioW .bytesAppend8 (c.2.1.1, List.replicate 8 0#8) := rfl
    have hszLit : compSz ℓ Pt w (.bytesLit 8 (List.replicate 8 0#8)) () =
        (atomicPureOps ℓ Pt).ioW (.bytesLit 8 (List.replicate 8 0#8)) () := rfl
    have hcParse : (atomicPureOps ℓ Pt).cost .signalMsgParse = ℓ / 32 + 18 := rfl
    have hcApp : (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 := rfl
    have hcLit : (atomicPureOps ℓ Pt).cost (.bytesLit 8 (List.replicate 8 0#8)) = 16 := rfl
    dsimp only [lPubOfExpr, opPure, exprExtra, Expr.eval]
    simp only [Nat.zero_add, Nat.add_zero]
    rw [show (atomicFsOps ℓ Pt C encT).eval (Sum.inl (.bytesLit 8 (List.replicate 8 0#8))) () =
      List.replicate 8 0#8 from rfl]
    rw [show (((Env.cons (ρ.get Var.zero).2.2 ρ).get Var.zero).1.1) = c.2.1.1 from rfl]
    rw [show (atomicFsOps ℓ Pt C encT).eval (Sum.inl .bytesAppend8) (c.2.1.1, List.replicate 8 0#8) =
      c.2.1.1 ++ List.replicate 8 0#8 from rfl]
    unfold sessQueryMaxFs at hcLen
    generalize (atomicFsOps ℓ Pt C encT).eval (Sum.inl AtomicPureOp.signalMsgParse)
      (c.2.1.1 ++ List.replicate 8 0#8) = r
    cases r <;> dsimp only [Option.elim] <;> omega

end Computational.Proofs.WordRAM.Session.FsSim1Inst
