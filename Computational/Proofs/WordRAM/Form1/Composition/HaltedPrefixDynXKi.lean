/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHalted  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryModelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBKi
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay

/-!
# Guarded Dynamic `dynX` Bound for Shared `prefixKiStepHaltedC` (`HaltedPrefixDynXKi`, L3 `#67`)

Untrusted, proofs only (`Computational/Proofs/`). Proves `dynX_prefixKiStepHaltedC_le`: in context
`Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S), drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q]`
(the shared call site of `prefixKiStepHaltedC` in both `prefixHandlePreHalted:492` and
`prefixHandlePostHalted:519`), under `SetupFits32 S`, `RAMWordWindow w`,
`PrefixTrackAInv S ℓ b qStart s`, wire bit-length `≤ sessionIOBound ℓ qep n`, and
`Bundle32OkProp (.inl (.inl kq))`, the dynamic site work `dynX` of
`prefixKiStepHaltedC subs0 (onlineClampedBudget b) .v2 .v0` is bounded by
`22000 * min handlePre.cost handlePost.cost + 480 * (nIO + 1)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXKi

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ HandshakeHdr KeyIndQuery PreKeyBundleInput
  Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open _root_.ReductionDsl (AtomicPqxdhOp AtomicPureOp AtomicSort Comp Env Expr Iface Ops PB Sig Ty
  Var atomicE2EOps atomicPureOps atomicSig bits bundleT bundleV drKeyT e2eSessionTargetIface hdrT
  hdrV keyIndQT keyIndQenc keyIndRT sidT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhBaseMirrorE bhDrvAcceptIkOkE bhDrvInitiateIkOkE
  bhDrvKiQueryOkE bhE2EMirrorE bhNoOpkRespPromotedE bhOpkRespPromotedE drvBase drvConsumedOpks
  drvCorrPrins drvRevSpks e2eDrvStateTy e2eInstMetaTy e2eMirrorBaseTy e2eMirrorPrinEntryTy
  imOpkId imRespPrin imRespSpkIdx kiQueryOkE kqAsAcceptOPK? kqAsCorruptIK? kqAsGenOPK?
  kqAsGenSPK? kqAsInitPrin? kqAsInitiateNoOPK? kqAsInitiateOPK? kqAsRevealSpkSk? kqInitSend? kqR1
  kqR10 kqR11 kqR12 kqR2 kqR3 kqR4 kqR5 kqR6 kqR7 kqR8 kqR9 krAsAcceptFreshResp? krAsBundleResp?
  krAsCorrResp? krAsDrKeyResp? krAsHdrResp? krAsInitPrinResp? krAsPkResp? krAsSpkSkResp? krR1
  krR2 krR3 krR4 krR5 krR6 krR7 krR8 krR9 mbBundles mbOpks mbPrins mbSends optSumLeft?
  optSumRight? optZipE sumLeft? sumRight?)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castExpr liftE2EExpr liftE2EOp
  liftPureOp liftSamp liftSessionComp)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (acceptNoOpkBFuel acceptOpkBFuel corruptBFuel
  genOpkBFuel genSpkBFuel initPrin1KeyBFuel initiateCFuel initiateNoOpkBFuel initiateOpkBFuel natEqE
  registerB revealBFuel revealSpkBFuel ro1KeyRealB testBFuel)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext anyMV bindV bndIkB bndOpkB bndPqB bndPqId
  bndPqSig bndSpkB bndSpkId bndSpkSig buildSecretsE caseOptV checkProvCFuel checkSeenEFuel
  dhNonZeroE dhOptNonZeroE e2eInitiatorEntryTy e2eKeyIndStateTy e2eOpkEntryTy e2ePrincipalEntryTy
  e2eRespEntryTy e2eSpkBundleEntryTy eAny eCaseOpt eCaseSum eFind eLet eMap encECWideE encKEME
  findHonestCFuel findMV finValE hdrEkA hdrIkA hdrPqId hdrSpkId honestPeerCFuel ieRand ieReal
  ieSetRandE ieSetTestedE ieSid isAdvRegC isGameOpkCFuel isGameSpkCFuel isNoneE isSomeE
  isTestableEFuel koskBundleOkCFuel koskSenderOkCFuel letV mkStepAPqxdhHooks nat2EqE nat3EqE nat4EqE
  oeCons oePk oeSetConsE oeSk optEqByE optMapE optPb32EqE optPu32EqE orE partnerC partnerRandKeyCFuel
  peIkPk peSec0 peSecSign rAcceptFreshE rBundleE rDrKeyE rHdrE rInitUnfreshE rNoneE rSpkSkE reRand
  reReal reSetTestedE reSid recordRespCFuel resolveSigPkCFuel rsE sBytes32C sDrKey96C sKemKeyGenC
  sRandom64C setAcceptNoOpkE setAcceptOpkE setRespE setSessE sidEqE sidKeyE stAdv stOpk stPrin
  stResp stSecb stSeen stSess stSpk stUsedNoOpk stUsedOpk v zero32E acceptKeysC bePqPk bePqSk
  beSpkPk beSpkSk optPow8C)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (drvHaltedTy prefixKiStepHaltedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.TablesHonest (cost_e2eCryptoOp cost_e2ePureOp e2eCryptoOp
  e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Iface.addRest OpQTbl SampQTbl TEmbed liftC qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2ePbTake e2eRawTbl modelRawTbl
  pqxdhRawEnc pqxdhRawEntry pqxdhRawPost)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (OpFreeExpr
  exprWork_eq_zero_of_opFree qFree_of_opFree)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpCod_adm e2eOpGuardCap
  e2eOpRawExt e2eOpSer e2eOpSer_bits isPow8E2EOp layKB layK_sLay_le pqxdhOpDomSer_time_le
  prefixLiftAnsPred prefixLiftQueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (CSpec CSpecE2E
  DrKeyShort E2EComp E2EExpr ESpec ESpecE2E HdrShort InitEntryShort Pow8CodecOK PrefixTrackAInv
  RespEntryShort WSpec bundle32OkProp_initiateNoOPK_iff bundle32OkProp_initiateOPK_iff
  castComp_eq_self castExpr_eq_self cspecE2E_anyMV cspecE2E_anyMV_opFree cspecE2E_bind
  cspecE2E_bindV cspecE2E_caseOptV cspecE2E_caseOptV_max cspecE2E_caseOptV_opFree
  cspecE2E_caseSumV_max cspecE2E_caseSumV_opFree cspecE2E_elim cspecE2E_findMV
  cspecE2E_findMV_opFree cspecE2E_ite cspecE2E_ite_max cspecE2E_ite_opFree cspecE2E_le
  cspecE2E_leT cspecE2E_letV cspecE2E_letV_opFree cspecE2E_mono cspecE2E_ret cspecE2E_ret_opFree
  cspecE2E_ret_opFree_le cspec_anyM cspec_bind cspec_caseOpt cspec_caseSum cspec_findM cspec_ite
  cspec_lift1Comp cspec_reSamp_cast_sample cspec_ret cspec_sample_noStbl env_get_succ env_get_zero
  especE2E_and especE2E_andT especE2E_bv256ToPbytes32 especE2E_cons especE2E_consT
  especE2E_eAny especE2E_eAny_opFree especE2E_eCaseOpt especE2E_eCaseOpt_max
  especE2E_eCaseOpt_opFree especE2E_eCaseSum especE2E_eCaseSum_max especE2E_eCaseSum_opFree
  especE2E_eFind especE2E_eFind_opFree especE2E_eLet especE2E_eLet_opFree especE2E_eMap
  especE2E_eMap_opFree especE2E_eqN especE2E_eqNT especE2E_finEq especE2E_finVal especE2E_fst
  especE2E_inlT especE2E_inrT especE2E_iteT especE2E_ite_opFree especE2E_le especE2E_leT
  especE2E_mono especE2E_not especE2E_notT especE2E_opFree especE2E_opFree_list
  especE2E_opFree_mem especE2E_opFree_true especE2E_orE especE2E_pair especE2E_pairConj
  especE2E_pairT especE2E_pbytesCat_short especE2E_pbytesCons1568_wire especE2E_pbytesCons_short
  especE2E_pbytesEq_pair_left especE2E_pbytesEq_pair_right especE2E_pbytesEq_short
  especE2E_pbytesLen_wire especE2E_pbytesLit32 especE2E_pbytesWiden_short especE2E_pow8_tight
  especE2E_pu32Eq especE2E_pu32OfNat32 especE2E_pu32ToNat especE2E_pureOp especE2E_snd
  especE2E_some especE2E_someT espec_and espec_anyB espec_caseOpt espec_caseSum espec_cast_op
  espec_cons espec_eqN espec_findB espec_fst espec_inl espec_inr espec_ite espec_letE espec_mapB
  espec_not espec_opFree espec_op_none espec_op_some espec_pair espec_pbytesEq_short
  espec_pow8_32_tight espec_qFree espec_snd espec_some lift_eval_v_cons lift_eval_v_refl
  pow8CodecOK_inst siteDInl siteDInlR siteDPureE2E tightLiftSiteD0 tightPureOpW
  tightPureOpW_pbytesTakeK_le tightSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  e2eSessionWireBijR isNonHmacE2EOp prefixLiftIface prefixWireBij)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)

private abbrev EPB {ℓ : ℕ} := @CryptoVerification.E2E.Costed.PB ℓ
private abbrev EFinT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.FinT ℓ
private abbrev EPU32 {ℓ : ℕ} := @CryptoVerification.E2E.Costed.PU32 ℓ
private abbrev EBV256 {ℓ : ℕ} := @CryptoVerification.E2E.Costed.BV256 ℓ
private abbrev EBundleT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.bundleT ℓ
private abbrev EHdrT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.hdrT ℓ
private abbrev EDrKeyT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.drKeyT ℓ
private abbrev EKiQT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.keyIndQT ℓ
private abbrev EKiRT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.keyIndRT ℓ
private abbrev ESidT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.sidT ℓ

/-! ## §1. `sessionIOBound` Slack, Wire Byte-Length Lemmas, `OpFreeExpr`, & `ESpecE2E` / `CSpecE2E` -/

private theorem sessionIOBound_ge_pow23 (ℓ qep n : ℕ) :
    2 ^ 23 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound
  omega

private theorem bhG_ki_wire_len_eq {S : Setup} {ℓ : ℕ} (kq : KeyIndQuery S) :
    (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length =
      2 + (BitCodec.encode kq).length := by
  change (false :: false :: BitCodec.encode kq).length = _
  simp only [List.length_cons]
  omega

private theorem wire_roQuery_len_le {S : Setup} {ℓ : ℕ} (sec : SignalPqxdh.Bytes) :
    9 * sec.length ≤
      (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length := by
  rw [bhG_ki_wire_len_eq]
  delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append, encode_bytes_len]
  omega

private theorem wire_registerKey_len_le {S : Setup} {ℓ : ℕ} (sk : SignalPqxdh.Bytes) :
    9 * sk.length ≤
      (BitCodec.encode (.inl (.inl (.registerKey sk)) : (BhG S ℓ).Domain)).length := by
  rw [bhG_ki_wire_len_eq]
  delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append, encode_bytes_len]
  omega

private theorem encode_bundle_fields_le (bnd : PreKeyBundleInput) :
    9 * bnd.spkSig.length + 9 * bnd.pqspkB.length + 9 * bnd.pqspkSig.length ≤
      (BitCodec.encode bnd).length := by
  delta SignalPqxdh.NativeCodecs.instBitCodecPreKeyBundleInput
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append, encode_bytes_len]
  omega

private theorem wire_initiateOPK_bundle_len_le {S : Setup} {ℓ : ℕ}
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bnd : PreKeyBundleInput) :
    9 * bnd.spkSig.length + 9 * bnd.pqspkB.length + 9 * bnd.pqspkSig.length ≤
      (BitCodec.encode (.inl (.inl (.initiateOPK u i bnd)) : (BhG S ℓ).Domain)).length := by
  have hb := encode_bundle_fields_le bnd
  rw [bhG_ki_wire_len_eq]
  delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append]
  omega

private theorem wire_initiateNoOPK_bundle_len_le {S : Setup} {ℓ : ℕ}
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bnd : PreKeyBundleInput) :
    9 * bnd.spkSig.length + 9 * bnd.pqspkB.length + 9 * bnd.pqspkSig.length ≤
      (BitCodec.encode (.inl (.inl (.initiateNoOPK u i bnd)) : (BhG S ℓ).Domain)).length := by
  have hb := encode_bundle_fields_le bnd
  rw [bhG_ki_wire_len_eq]
  delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append]
  omega

private theorem encode_hdr_fields_le (hdr : HandshakeHdr) :
    9 * hdr.ikAPk.length + 9 * hdr.ekAPk.length + 9 * hdr.kemCt.length ≤
      (BitCodec.encode hdr).length := by
  delta SignalPqxdh.NativeCodecs.instBitCodecHandshakeHdr
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append, encode_bytes_len]
  omega

private theorem wire_acceptOPK_hdr_len_le {S : Setup} {ℓ : ℕ}
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr) :
    9 * hdr.ikAPk.length + 9 * hdr.ekAPk.length + 9 * hdr.kemCt.length ≤
      (BitCodec.encode (.inl (.inl (.acceptOPK k j o hdr)) : (BhG S ℓ).Domain)).length := by
  have hh := encode_hdr_fields_le hdr
  rw [bhG_ki_wire_len_eq]
  delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append]
  omega

private theorem wire_acceptNoOPK_hdr_len_le {S : Setup} {ℓ : ℕ}
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : HandshakeHdr) :
    9 * hdr.ikAPk.length + 9 * hdr.ekAPk.length + 9 * hdr.kemCt.length ≤
      (BitCodec.encode (.inl (.inl (.acceptNoOPK k j l hdr)) : (BhG S ℓ).Domain)).length := by
  have hh := encode_hdr_fields_le hdr
  rw [bhG_ki_wire_len_eq]
  delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append]
  omega

local macro "ev_dsimp" : tactic => `(tactic|
  dsimp only [v, Ext.wk, Ext.step, Ext.refl, liftE2EExpr, liftCtx, liftVar, Expr.eval,
    lift_eval_v_cons, lift_eval_v_refl, Env.get, env_get_zero, env_get_succ])

local macro "ev_dsimp" "at" h:ident : tactic => `(tactic|
  dsimp only [v, Ext.wk, Ext.step, Ext.refl, liftE2EExpr, liftCtx, liftVar, Expr.eval,
    lift_eval_v_cons, lift_eval_v_refl, Env.get, env_get_zero, env_get_succ] at $h:ident)

section LiftedCombinators

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

private theorem ofT {t : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ t}
    (hof : OpFreeExpr (liftE2EExpr (Pt := Pt) e) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs e ρ (fun _ => True) 0 :=
  especE2E_opFree_true (hWin := hWin) (qcs := qcs) hof

private theorem retOF_le {t : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ t} {B : ℕ}
    (hof : OpFreeExpr (liftE2EExpr (Pt := Pt) e) = true := by rfl) :
    CSpecE2E ℓ w MP hWin qcs (.ret e) ρ (fun _ => True) B :=
  cspecE2E_ret_opFree_le (hWin := hWin) (qcs := qcs) hof

private theorem retOF0 {t : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ t}
    (hof : OpFreeExpr (liftE2EExpr (Pt := Pt) e) = true := by rfl) :
    CSpecE2E ℓ w MP hWin qcs (.ret e) ρ (fun _ => True) 0 :=
  cspecE2E_ret_opFree (hWin := hWin) (qcs := qcs) hof

private theorem retNone0 {a : Ty (e2eSig ℓ)} {P : (liftTy (Pt := Pt) a).denote → Prop} :
    CSpecE2E ℓ w MP hWin qcs (.ret (.none : E2EExpr ℓ MP Γ (.opt a))) ρ
      (fun o => ∀ x ∈ o, P x) 0 :=
  cspecE2E_ret (especE2E_opFree rfl (fun _ h => nomatch h))

private theorem especE2E_natEqE {a b : E2EExpr ℓ MP Γ .nat} {Q₁ Q₂ : ℕ → Prop} {Q : Bool → Prop}
    {B₁ B₂ : ℕ} (ha : ESpecE2E ℓ w MP hWin qcs a ρ Q₁ B₁)
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ Q₂ B₂)
    (hQ : ∀ x y, Q₁ x → Q₂ y → Q (decide (x = y))) :
    ESpecE2E ℓ w MP hWin qcs (natEqE a b) ρ Q (B₁ + B₂) := especE2E_eqN ha hb hQ

private theorem especE2E_natEqET {a b : E2EExpr ℓ MP Γ .nat} {Q₁ Q₂ : ℕ → Prop} {B₁ B₂ : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ Q₁ B₁) (hb : ESpecE2E ℓ w MP hWin qcs b ρ Q₂ B₂) :
    ESpecE2E ℓ w MP hWin qcs (natEqE a b) ρ (fun _ => True) (B₁ + B₂) := especE2E_eqNT ha hb

private theorem cspecE2E_ite_sub {t : Ty (e2eSig ℓ)} {b : E2EExpr ℓ MP Γ .bool} {c d : E2EComp ℓ MP Γ t}
    {Qb : Bool → Prop} {Q : (liftTy (Pt := Pt) t).denote → Prop} {Bb B : ℕ}
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ Qb Bb) (hBb : Bb ≤ B)
    (hc : Qb true → CSpecE2E ℓ w MP hWin qcs c ρ Q (B - Bb))
    (hd : Qb false → CSpecE2E ℓ w MP hWin qcs d ρ Q (B - Bb)) :
    CSpecE2E ℓ w MP hWin qcs (.ite b c d) ρ Q B :=
  cspecE2E_le (cspecE2E_ite hb hc hd) (Nat.add_sub_of_le hBb).le

private theorem cspecE2E_letV_of {a b : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ a}
    {k : Var (a :: Γ) a → E2EComp ℓ MP (a :: Γ) b}
    {Qa : (liftTy (Pt := Pt) a).denote → Prop} {Q : (liftTy (Pt := Pt) b).denote → Prop} {B : ℕ}
    (he : OpFreeExpr (liftE2EExpr (Pt := Pt) e) = true)
    (hQa : Qa ((liftE2EExpr (Pt := Pt) e).eval ρ))
    (hk : ∀ x, Qa x → CSpecE2E ℓ w MP hWin qcs (k .zero) (.cons x ρ) Q B) :
    CSpecE2E ℓ w MP hWin qcs (letV e k) ρ Q B :=
  cspecE2E_le (cspecE2E_letV (especE2E_opFree he hQa) hk) (Nat.zero_add B).le

private theorem cspecE2E_ite_zero_left {t : Ty (e2eSig ℓ)} {b : E2EExpr ℓ MP Γ .bool}
    {c d : E2EComp ℓ MP Γ t} {Qb : Bool → Prop} {Q : (liftTy (Pt := Pt) t).denote → Prop}
    {Bb B : ℕ}
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ Qb Bb)
    (hc : Qb true → CSpecE2E ℓ w MP hWin qcs c ρ Q 0)
    (hd : Qb false → CSpecE2E ℓ w MP hWin qcs d ρ Q B) :
    CSpecE2E ℓ w MP hWin qcs (.ite b c d) ρ Q (Bb + B) :=
  cspecE2E_ite hb (fun h => cspecE2E_le (hc h) (Nat.zero_le B)) hd

private theorem cspecE2E_ite_of_zero_left {t : Ty (e2eSig ℓ)} {b : E2EExpr ℓ MP Γ .bool}
    {c d : E2EComp ℓ MP Γ t} {Q : (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (hb : OpFreeExpr (liftE2EExpr (Pt := Pt) b) = true := by rfl)
    (hc : CSpecE2E ℓ w MP hWin qcs c ρ Q 0)
    (hd : CSpecE2E ℓ w MP hWin qcs d ρ Q B) :
    CSpecE2E ℓ w MP hWin qcs (.ite b c d) ρ Q B :=
  cspecE2E_le (cspecE2E_ite_zero_left (especE2E_opFree_true hb) (fun _ => hc) (fun _ => hd))
    (Nat.zero_add B).le

private theorem cspecE2E_caseOptV_zero_left {a t : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ (.opt a)}
    {n : E2EComp ℓ MP Γ t} {s : Var (a :: Γ) a → E2EComp ℓ MP (a :: Γ) t}
    {Qe : Option (liftTy (Pt := Pt) a).denote → Prop} {Q : (liftTy (Pt := Pt) t).denote → Prop}
    {Be B : ℕ}
    (he : ESpecE2E ℓ w MP hWin qcs e ρ Qe Be)
    (hn : Qe none → CSpecE2E ℓ w MP hWin qcs n ρ Q 0)
    (hs : ∀ v0, Qe (some v0) → CSpecE2E ℓ w MP hWin qcs (s .zero) (.cons v0 ρ) Q B) :
    CSpecE2E ℓ w MP hWin qcs (caseOptV e n s) ρ Q (Be + B) :=
  cspecE2E_caseOptV he (fun h => cspecE2E_le (hn h) (Nat.zero_le B)) hs

private theorem cspecE2E_caseOptV_of_zero_left {a t : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ (.opt a)}
    {n : E2EComp ℓ MP Γ t} {s : Var (a :: Γ) a → E2EComp ℓ MP (a :: Γ) t}
    {P : (liftTy (Pt := Pt) a).denote → Prop} {Q : (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (he : OpFreeExpr (liftE2EExpr (Pt := Pt) e) = true)
    (hP : ∀ x ∈ (liftE2EExpr (Pt := Pt) e).eval ρ, P x)
    (hn : CSpecE2E ℓ w MP hWin qcs n ρ Q 0)
    (hs : ∀ v0, P v0 → CSpecE2E ℓ w MP hWin qcs (s .zero) (.cons v0 ρ) Q B) :
    CSpecE2E ℓ w MP hWin qcs (caseOptV e n s) ρ Q B :=
  cspecE2E_le
    (cspecE2E_caseOptV_zero_left (especE2E_opFree_mem he hP) (fun _ => hn)
      (fun v0 hv0 => hs v0 (hv0 v0 rfl)))
    (Nat.zero_add B).le

private theorem especE2E_eLet_of {a b : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ a}
    {k : Var (a :: Γ) a → E2EExpr ℓ MP (a :: Γ) b}
    {Qa : (liftTy (Pt := Pt) a).denote → Prop} {Q : (liftTy (Pt := Pt) b).denote → Prop} {B : ℕ}
    (he : OpFreeExpr (liftE2EExpr (Pt := Pt) e) = true)
    (hQa : Qa ((liftE2EExpr (Pt := Pt) e).eval ρ))
    (hk : ∀ x, Qa x → ESpecE2E ℓ w MP hWin qcs (k .zero) (.cons x ρ) Q B) :
    ESpecE2E ℓ w MP hWin qcs (eLet e k) ρ Q B :=
  especE2E_le (especE2E_eLet (especE2E_opFree he hQa) hk) (Nat.zero_add B).le

private theorem especE2E_eCaseOpt_of_zero_left {a t : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ (.opt a)}
    {n : E2EExpr ℓ MP Γ t} {s : Var (a :: Γ) a → E2EExpr ℓ MP (a :: Γ) t}
    {P : (liftTy (Pt := Pt) a).denote → Prop} {Q : (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (he : OpFreeExpr (liftE2EExpr (Pt := Pt) e) = true)
    (hP : ∀ x ∈ (liftE2EExpr (Pt := Pt) e).eval ρ, P x)
    (hn : ESpecE2E ℓ w MP hWin qcs n ρ Q 0)
    (hs : ∀ v0, P v0 → ESpecE2E ℓ w MP hWin qcs (s .zero) (.cons v0 ρ) Q B) :
    ESpecE2E ℓ w MP hWin qcs (eCaseOpt e n s) ρ Q B :=
  especE2E_le
    (especE2E_eCaseOpt (especE2E_opFree_mem he hP)
      (fun _ => especE2E_le hn (Nat.zero_le B))
      (fun v0 hv0 => hs v0 (hv0 v0 rfl)))
    (Nat.zero_add B).le

private theorem especE2E_eFind_mem {a : Ty (e2eSig ℓ)} (K Bp : ℕ)
    {ls : E2EExpr ℓ MP Γ (.list a)} {p : Var (a :: Γ) a → E2EExpr ℓ MP (a :: Γ) .bool}
    {P : (liftTy (Pt := Pt) a).denote → Prop}
    (hls : OpFreeExpr (liftE2EExpr (Pt := Pt) ls) = true)
    (hP : ∀ e ∈ (liftE2EExpr (Pt := Pt) ls).eval ρ, P e)
    (hp : ∀ e, P e → ESpecE2E ℓ w MP hWin qcs (p .zero) (.cons e ρ) (fun _ => True) Bp) :
    ESpecE2E ℓ w MP hWin qcs (eFind K ls p) ρ (fun o => ∀ e ∈ o, P e) (K * Bp) :=
  especE2E_le
    (especE2E_eFind K (Ql := fun xs => ∀ e ∈ xs, P e) (Bp := Bp)
      (especE2E_opFree_list hls hP)
      (fun _ hxs e he => hp e (hxs e (List.mem_of_mem_take he)))
      (fun _ hxs => ⟨(fun _ h => nomatch h), fun v0 hv0 e he => by
        cases he; exact hxs v0 (List.mem_of_mem_take hv0)⟩))
    (Nat.zero_add _).le

private theorem especE2E_eFind_true {a : Ty (e2eSig ℓ)} (K Bp : ℕ)
    {ls : E2EExpr ℓ MP Γ (.list a)} {p : Var (a :: Γ) a → E2EExpr ℓ MP (a :: Γ) .bool}
    (hls : OpFreeExpr (liftE2EExpr (Pt := Pt) ls) = true := by rfl)
    (hp : ∀ e, ESpecE2E ℓ w MP hWin qcs (p .zero) (.cons e ρ) (fun _ => True) Bp) :
    ESpecE2E ℓ w MP hWin qcs (eFind K ls p) ρ (fun _ => True) (K * Bp) :=
  especE2E_leT (especE2E_eFind_mem K Bp hls (fun _ _ => trivial) (fun e _ => hp e)) le_rfl

private theorem especE2E_eAny_of {a : Ty (e2eSig ℓ)} (K Bp : ℕ)
    {ls : E2EExpr ℓ MP Γ (.list a)} {p : Var (a :: Γ) a → E2EExpr ℓ MP (a :: Γ) .bool}
    {P : (liftTy (Pt := Pt) a).denote → Prop}
    (hls : OpFreeExpr (liftE2EExpr (Pt := Pt) ls) = true)
    (hP : ∀ e ∈ (liftE2EExpr (Pt := Pt) ls).eval ρ, P e)
    (hp : ∀ e, P e → ESpecE2E ℓ w MP hWin qcs (p .zero) (.cons e ρ) (fun _ => True) Bp) :
    ESpecE2E ℓ w MP hWin qcs (eAny K ls p) ρ (fun _ => True) (K * Bp) :=
  especE2E_le
    (especE2E_eAny K (Ql := fun xs => ∀ e ∈ xs, P e) (Bp := Bp)
      (especE2E_opFree_list hls hP)
      (fun _ hxs e he => hp e (hxs e (List.mem_of_mem_take he))))
    (Nat.zero_add _).le

private theorem especE2E_lenEq32 {xE : E2EExpr ℓ MP Γ (EPB 32)} {L : ℕ}
    (hx : OpFreeExpr (liftE2EExpr (Pt := Pt) xE) = true)
    (hL : 9 * ((liftE2EExpr (Pt := Pt) xE).eval ρ).length ≤ L) :
    ESpecE2E ℓ w MP hWin qcs (natEqE (e2ePureOp (.pbytesLen 32) xE) (.nat 32)) ρ
      (fun b => b = true → ((liftE2EExpr (Pt := Pt) xE).eval ρ).length = 32)
      (12 * L + 120000) := by
  apply especE2E_le
  · exact especE2E_natEqE
      (especE2E_pbytesLen_wire 32 (by decide) (L := L)
        (P0 := fun x => x = (liftE2EExpr (Pt := Pt) xE).eval ρ)
        (especE2E_opFree hx ⟨hL, rfl⟩))
      (especE2E_opFree (e := (.nat 32)) rfl (Q := fun y => y = 32) rfl)
      (fun _ _ ⟨_, hx1, hx2⟩ hy ht => by cases hx1; cases hy; cases hx2; exact of_decide_eq_true ht)
  · omega

private theorem especE2E_and_impR {a b : E2EExpr ℓ MP Γ .bool} {P : Prop} {Ba Bb : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ (fun _ => True) Ba)
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ (fun v => v = true → P) Bb) :
    ESpecE2E ℓ w MP hWin qcs (.and a b) ρ (fun v => v = true → P) (Ba + Bb) :=
  especE2E_and ha hb (fun _ _ _ h2 ht => h2 (Bool.and_eq_true_iff.1 ht).2)

private theorem especE2E_and_impBoth {a b : E2EExpr ℓ MP Γ .bool} {P Q : Prop} {Ba Bb : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ (fun v => v = true → P) Ba)
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ (fun v => v = true → Q) Bb) :
    ESpecE2E ℓ w MP hWin qcs (.and a b) ρ (fun v => v = true → P ∧ Q) (Ba + Bb) :=
  especE2E_and ha hb (fun _ _ h1 h2 ht => by
    obtain ⟨ht1, ht2⟩ := Bool.and_eq_true_iff.1 ht; exact ⟨h1 ht1, h2 ht2⟩)

private theorem especE2E_not_impFalse {a : E2EExpr ℓ MP Γ .bool} {P : Prop} {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ (fun v => v = true → P) Ba) :
    ESpecE2E ℓ w MP hWin qcs (.not a) ρ (fun v => v = false → P) Ba :=
  especE2E_not ha (fun b hb hf => match b, hb, hf with | true, hb, _ => hb rfl)

private theorem especE2E_pu32OfNat {aE : E2EExpr ℓ MP Γ .nat} {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun n => n < 2 ^ 32) Ba) :
    ESpecE2E ℓ w MP hWin qcs (e2ePureOp .pu32OfNat aE) ρ (fun _ => True) (Ba + 5000) :=
  especE2E_pu32OfNat32 ha

end LiftedCombinators

/-! ### Tight `AtomicPqxdhOp` `XQ`, Post-Op, & `CSpecE2E` Bounds -/

private def isKiPqxdhOp : AtomicPqxdhOp → Bool
  | .pow8 | .sigPkGen => false
  | _ => true

/-- Unified tight `XQ` bound (`98 * qlen + 10 * w + 35000000`, `0 * ℓ` and `0 * nIO` constant) for
every KI non-`.pow8` `AtomicPqxdhOp`. -/
private theorem prefixLiftQueryCode_XQ_pqxdh_nonpow8 (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (op : AtomicPqxdhOp) (hki : isKiPqxdhOp op = true)
    (x : (AtomicPqxdhOp.dom ℓ Pt op).denote) :
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr op))), rfl⟩)
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g0 x ≤
      98 * (BitCodec.encode (⟨g0, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
          ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length +
        10 * w + 35000000 := by
  intro g0
  let Bij := prefixWireBij ℓ Pt MP w hw0
  let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
    .inr (.inr (.inr (.inr op)))
  change (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inl ⟨o0, rfl⟩)) x ≤
    98 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, rfl⟩)) x)).length + 10 * w + 35000000
  have hnh : isNonHmacE2EOp o0 = true := rfl
  have hpowF : isPow8E2EOp o0 = false := by
    cases op <;> first | exact Bool.noConfusion hki | rfl
  have hst : (e2eOpSer MP (e2eSessionTargetIfaceR ℓ Pt w hw0) w o0 rfl hnh).1 = 0 := rfl
  have hRawStat : ∀ n, e2eOpRawExt ℓ o0 n = 2 ^ 17 := fun _ => rfl
  have hCap : e2eOpGuardCap ℓ o0 ≤ 65536 := by
    cases op <;> first | exact Bool.noConfusion hki | (dsimp only [o0, e2eOpGuardCap]; omega)
  have hb : ((e2eOpSer MP (e2eSessionTargetIfaceR ℓ Pt w hw0) w o0 rfl hnh).2.bits x).length =
      (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, rfl⟩)) x)).length :=
    congrArg List.length (e2eOpSer_bits MP (e2eSessionTargetIfaceR ℓ Pt w hw0)
      (e2eSessionWireBijR ℓ Pt w hw0) w o0 rfl hnh x)
  have ht : (e2eOpSer MP (e2eSessionTargetIfaceR ℓ Pt w hw0) w o0 rfl hnh).2.time x ≤
      48 * ((e2eOpSer MP (e2eSessionTargetIfaceR ℓ Pt w hw0) w o0 rfl hnh).2.bits x).length +
        200 :=
    pqxdhOpDomSer_time_le (ℓ := ℓ) (Pt := Pt) w (by decide : 13 ≤ regQ.val) [false, false] op x
  rw [hb] at ht
  have hk : layK (sLay ℓ Pt
      ((e2eIface ℓ Pt (SessG ℓ) MP (e2eSessionTargetIfaceR ℓ Pt w hw0)).cod
        (.inl (.inl ⟨o0, rfl⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP (e2eSessionTargetIfaceR ℓ Pt w hw0) o0 rfl))) ≤ 500 := by
    cases op <;> (
      refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
      dsimp only [o0, e2eIface, Computational.Proofs.ReductionDsl.OpQuery.liftIface, Iface.addRest,
        withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl, pqxdhRawEntry, AtomicPqxdhOp.cod,
        drKeyT, PB, layKB]
      decide)
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hCap 1)
  simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true,
    ↓reduceIte, hRawStat]
  unfold ndesTD
  dsimp only [Bij] at hst ht hmul ⊢
  omega

/-- Extracts the encoded answer bit-length bound `≤ 65536` from `prefixLiftAnsPred` on any
KI non-`.pow8` `AtomicPqxdhOp`. -/
private theorem pqxdh_nonpow8_ans_len_le {Pt : Type} [BitCodec Pt]
    (ℓ w capM capS : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (op : AtomicPqxdhOp) (hki : isKiPqxdhOp op = true)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr op))))).isSome = true)
    (x : (AtomicPqxdhOp.dom ℓ Pt op).denote)
    (r : (AtomicPqxdhOp.cod ℓ Pt op).denote)
    (hAns : prefixLiftAnsPred ℓ Pt MP w hw0 capM capS
      (.inl (.inl ⟨.inr (.inr (.inr (.inr op))), ho⟩)) x r) :
    (BitCodec.encode (pqxdhRawEnc ℓ Pt op x r)).length ≤ 65536 := by
  have hnh : isNonHmacE2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr op)))) = true := by
    cases op <;> rfl
  have hgcap : e2eOpGuardCap ℓ (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr op)))) ≤ 65536 := by
    cases op <;> first | exact Bool.noConfusion hki | (dsimp only [e2eOpGuardCap]; omega)
  have hShort :
      (false :: false :: (BitCodec.encode
          (Computational.Proofs.ReductionDsl.OpQueryE2E.pqxdhQ ℓ Pt op x) ++
        BitCodec.encode (pqxdhRawEnc ℓ Pt op x r))).length ≤
      (false :: false :: BitCodec.encode
          (Computational.Proofs.ReductionDsl.OpQueryE2E.pqxdhQ ℓ Pt op x)).length +
        e2eOpGuardCap ℓ (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr op)))) :=
    hAns hnh
  simp only [List.length_cons, List.length_append] at hShort
  omega

/-- Bundled tight `XQ` + answer-length facts on `qcs` for all KI `AtomicPqxdhOp`s. -/
private def PqxdhCodecOK {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ℓ w capS : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS) : Prop :=
  Pow8CodecOK MP hWin qcs ∧
  (∀ (op : AtomicPqxdhOp), isKiPqxdhOp op = true →
    ∀ (x : (AtomicPqxdhOp.dom ℓ Pt op).denote),
      qcs.qc.XQ (.inl (.inl ⟨.inr (.inr (.inr (.inr op))), rfl⟩)) x + 6 ≤
        98 * (2 + (BitCodec.encode
          (Computational.Proofs.ReductionDsl.OpQueryE2E.pqxdhQ ℓ Pt op x)).length) +
          36000000) ∧
  (∀ (op : AtomicPqxdhOp), isKiPqxdhOp op = true →
    ∀ (x : (AtomicPqxdhOp.dom ℓ Pt op).denote) (r : (AtomicPqxdhOp.cod ℓ Pt op).denote),
      qcs.A (.inl (.inl ⟨.inr (.inr (.inr (.inr op))), rfl⟩)) x r →
      (BitCodec.encode (pqxdhRawEnc ℓ Pt op x r)).length ≤ 65536)

private theorem pqxdhCodecOK_inst {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    PqxdhCodecOK MP hWin (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr) := by
  refine ⟨pow8CodecOK_inst ℓ qep w n MP hWin hLaw hPtW hP hSpqr, ?_, ?_⟩
  · intro op hki x
    have hXQ := prefixLiftQueryCode_XQ_pqxdh_nonpow8 ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
      Pt MP (hwPos hWin) (hwFour hWin) op hki x
    have hw192 : w ≤ 192 := hWin.2
    have hbij : (BitCodec.encode (⟨.inl (.inl ⟨.inr (.inr (.inr (.inr op))), rfl⟩), x⟩ :
          Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
            ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length =
        2 + (BitCodec.encode
          (Computational.Proofs.ReductionDsl.OpQueryE2E.pqxdhQ ℓ Pt op x)).length := by
      change (false :: false :: BitCodec.encode
        (Computational.Proofs.ReductionDsl.OpQueryE2E.pqxdhQ ℓ Pt op x)).length = _
      simp only [List.length_cons]
      omega
    dsimp only [prefixLiftQueryCodecSpecInst] at hXQ ⊢
    rw [hbij] at hXQ
    omega
  · intro op hki x r hAns
    exact pqxdh_nonpow8_ans_len_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n) MP (hwPos hWin)
      op hki rfl x r hAns

section PqxdhPrimSpecs

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

private theorem especE2E_pow8 (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (EPB 32)} {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun pk => pk.length ≤ 32) Ba) :
    ESpecE2E ℓ w MP hWin qcs (e2eCryptoOp .pow8 aE) ρ (fun out => out.length ≤ 32) (Ba + 1300000) :=
  especE2E_pow8_tight hPq.1 ha

private theorem cspecE2E_callPrim_pow8 (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (EPB 32)} {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun pk => pk.length ≤ 32) Ba) :
    CSpecE2E ℓ w MP hWin qcs (.ret (e2eCryptoOp .pow8 aE)) ρ (fun out => out.length ≤ 32) (Ba + 1300000) :=
  cspecE2E_ret (especE2E_pow8 hPq ha)

local macro "cspec_prim " op:term:arg ha:term:arg bq:term:arg bp:term:arg : tactic =>
  `(tactic| (
    unfold CSpecE2E
    dsimp only [mkStepAPqxdhHooks, e2eCryptoOp, liftSessionComp, liftE2EExpr, liftE2EOp, reSampC]
    refine WSpec.mono
      (cspec_ret (espec_cast_op _ _ _ _ _
        (espec_op_some (O := atomicE2EOps _ _ _ _ _ _)
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr ($op : AtomicPqxdhOp))))) rfl $ha (Bq := $bq) (Bp := $bp) ?_ ?_)))
      (fun _ hy => hy) (by omega)))

local macro "pqxdh_hq " hPq:term:arg op:term:arg x:term:arg n:term:arg bn:term:arg : tactic =>
  `(tactic| (
    dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, tightSiteD,
      AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl]
    have hq := ($hPq).2.1 ($op : AtomicPqxdhOp) rfl $x
    dsimp only [Computational.Proofs.ReductionDsl.OpQueryE2E.pqxdhQ] at hq
    delta SignalPqxdh.NativeCodecs.instBitCodecPrimQuery at hq
    simp only [SignalPqxdh.NativeCodecs.enc, List.length_append, encode_bytes_len] at hq
    have := encode_nat_length_le $n; have : bits $n ≤ $bn := by decide))

private theorem cspecE2E_callPrim_x25519Base (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (EPB 32)} {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun sk => sk.length ≤ 32) Ba) :
    CSpecE2E ℓ w MP hWin qcs (.ret (e2eCryptoOp .x25519Base aE)) ρ
      (fun out => out.length ≤ 32) (Ba + 37000000) := by
  cspec_prim .x25519Base ha 36100000 900000
  · intro sk hsk; change SignalPqxdh.Bytes at sk; pqxdh_hq hPq .x25519Base sk 1 2
    change sk.length ≤ 32 at hsk; omega
  · intro sk rawOut _ hAns; have hlen := hPq.2.2 .x25519Base rfl sk rawOut hAns
    refine ⟨List.length_take_le 32 _, ?_⟩
    change 0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) rawOut ≤ 900000
    have hle := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 rawOut
    change SignalPqxdh.Bytes at rawOut; change (BitCodec.encode rawOut).length ≤ 65536 at hlen
    rw [encode_bytes_len] at hlen; have : (32 : ℕ+).val = 32 := rfl; omega

private theorem cspecE2E_callPrim_x25519 (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (.prod (EPB 32) (EPB 32))} {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun p => p.1.length ≤ 32 ∧ p.2.length ≤ 32) Ba) :
    CSpecE2E ℓ w MP hWin qcs (.ret (e2eCryptoOp .x25519 aE)) ρ
      (fun out => out.length ≤ 32) (Ba + 37000000) := by
  cspec_prim .x25519 ha 36100000 900000
  · rintro ⟨b1, b2⟩ ⟨h1, h2⟩; pqxdh_hq hPq .x25519 (b1, b2) 0 2
    change SignalPqxdh.Bytes at b1 b2; dsimp only at h1 h2; change b1.length ≤ 32 at h1; change b2.length ≤ 32 at h2; omega
  · intro p rawOut _ hAns; have hlen := hPq.2.2 .x25519 rfl p rawOut hAns
    refine ⟨List.length_take_le 32 _, ?_⟩
    change 0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) rawOut ≤ 900000
    have hle := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 rawOut
    change SignalPqxdh.Bytes at rawOut; change (BitCodec.encode rawOut).length ≤ 65536 at hlen
    rw [encode_bytes_len] at hlen; have : (32 : ℕ+).val = 32 := rfl; omega

private theorem cspecE2E_callPrim_isCanonical (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (EPB 32)} {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun pk => pk.length ≤ 32) Ba) :
    CSpecE2E ℓ w MP hWin qcs (.ret (e2eCryptoOp .isCanonical aE)) ρ
      (fun _ => True) (Ba + 36100000) := by
  cspec_prim .isCanonical ha 36100000 0
  · intro pk hpk; change SignalPqxdh.Bytes at pk; pqxdh_hq hPq .isCanonical pk 2 3
    change pk.length ≤ 32 at hpk; omega
  · intro _ _ _ _; exact ⟨trivial, le_rfl⟩

private theorem cspecE2E_callPrim_sigSign (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (.prod (EPB 32) (.prod (EPB 1569) (EPB 64)))} {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ
      (fun x => x.1.length ≤ 32 ∧ x.2.1.length ≤ 1569 ∧ x.2.2.length ≤ 64) Ba) :
    CSpecE2E ℓ w MP hWin qcs (.ret (e2eCryptoOp .sigSign aE)) ρ
      (fun out => out.length ≤ 64) (Ba + 39000000) := by
  cspec_prim .sigSign ha 38000000 1000000
  · rintro ⟨b1, b2, b3⟩ ⟨h1, h2, h3⟩; pqxdh_hq hPq .sigSign (b1, b2, b3) 5 4
    change SignalPqxdh.Bytes at b1 b2 b3; dsimp only at h1 h2 h3
    change b1.length ≤ 32 at h1; change b2.length ≤ 1569 at h2; change b3.length ≤ 64 at h3; omega
  · intro x rawOut _ hAns; have hlen := hPq.2.2 .sigSign rfl x rawOut hAns
    refine ⟨List.length_take_le 64 _, ?_⟩
    change 0 + tightPureOpW ℓ Pt w (.pbytesTakeK 64 64) rawOut ≤ 1000000
    have hle := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 64 rawOut
    change SignalPqxdh.Bytes at rawOut; change (BitCodec.encode rawOut).length ≤ 65536 at hlen
    rw [encode_bytes_len] at hlen; have : (64 : ℕ+).val = 64 := rfl; omega

private theorem cspecE2E_callPrim_sigVerify (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (.prod (EPB 32) (.prod (EPB 1569) (EPB 64)))} {Ba L : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ
      (fun x => x.1.length ≤ 32 ∧ 9 * x.2.1.length + 9 * x.2.2.length ≤ L) Ba) :
    CSpecE2E ℓ w MP hWin qcs (.ret (e2eCryptoOp .sigVerify aE)) ρ
      (fun _ => True) (Ba + 98 * L + 36100000) := by
  cspec_prim .sigVerify ha (98 * L + 36100000) 0
  · rintro ⟨b1, b2, b3⟩ ⟨h1, h2⟩; pqxdh_hq hPq .sigVerify (b1, b2, b3) 6 4
    change SignalPqxdh.Bytes at b1 b2 b3; dsimp only at h1 h2
    change b1.length ≤ 32 at h1; change 9 * b2.length + 9 * b3.length ≤ L at h2; omega
  · intro _ _ _ _; exact ⟨trivial, le_rfl⟩

private theorem cspecE2E_callPrim_kemKeyGen (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (EPB 64)} {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun seed => seed.length ≤ 64) Ba) :
    CSpecE2E ℓ w MP hWin qcs (.ret (e2eCryptoOp .kemKeyGen aE)) ρ
      (fun out => out.1.length ≤ 1568 ∧ out.2.length ≤ 3168) (Ba + 53000000) := by
  cspec_prim .kemKeyGen ha 36100000 16900000
  · intro seed hseed; change SignalPqxdh.Bytes at seed; pqxdh_hq hPq .kemKeyGen seed 7 4
    change seed.length ≤ 64 at hseed; omega
  · intro seed rawOut _ hAns; have hlen := hPq.2.2 .kemKeyGen rfl seed rawOut hAns
    refine ⟨⟨List.length_take_le 1568 _, List.length_take_le 3168 _⟩, ?_⟩
    change (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 1568 1568) rawOut.1) +
      (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 3168 3168) rawOut.2) ≤ 16900000
    have h1 := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 1568 rawOut.1
    have h2 := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 3168 rawOut.2
    change SignalPqxdh.Bytes × SignalPqxdh.Bytes at rawOut
    change (BitCodec.encode rawOut.1 ++ BitCodec.encode rawOut.2).length ≤ 65536 at hlen
    rw [List.length_append, encode_bytes_len, encode_bytes_len] at hlen
    have : (1568 : ℕ+).val = 1568 := rfl; have : (3168 : ℕ+).val = 3168 := rfl; omega

private theorem cspecE2E_callPrim_kemEncaps (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (.prod (EPB 1568) (EPB 32))} {Ba L : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun p => 9 * p.1.length ≤ L ∧ p.2.length ≤ 32) Ba) :
    CSpecE2E ℓ w MP hWin qcs (.ret (e2eCryptoOp .kemEncaps aE)) ρ
      (fun out => ∀ sc ∈ out, sc.1.length ≤ 32 ∧ sc.2.length ≤ 1568) (Ba + 98 * L + 43000000) := by
  cspec_prim .kemEncaps ha (98 * L + 36100000) 6900000
  · rintro ⟨b1, b2⟩ ⟨h1, h2⟩; pqxdh_hq hPq .kemEncaps (b1, b2) 8 5
    change SignalPqxdh.Bytes at b1 b2; dsimp only at h1 h2
    change 9 * b1.length ≤ L at h1; change b2.length ≤ 32 at h2; omega
  · intro p rawOut _ hAns; have hlen := hPq.2.2 .kemEncaps rfl p rawOut hAns
    rcases rawOut with _ | ⟨ss, ct⟩
    · exact ⟨(fun _ h => nomatch h), Nat.zero_le _⟩
    · let s1 : SignalPqxdh.Bytes := ss; let c1 : SignalPqxdh.Bytes := ct
      change (true :: (BitCodec.encode s1 ++ BitCodec.encode c1)).length ≤ 65536 at hlen
      simp only [List.length_cons, List.length_append, encode_bytes_len] at hlen
      refine ⟨fun sc hsc => by
          change sc ∈ (some (s1.take 32, c1.take 1568) : Option (SignalPqxdh.Bytes × SignalPqxdh.Bytes)) at hsc
          cases hsc; exact ⟨List.length_take_le 32 s1, List.length_take_le 1568 c1⟩, ?_⟩
      change 0 + ((0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) s1) +
        (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 1568 1568) c1)) ≤ 6900000
      have h1 := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 s1
      have h2 := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 1568 c1
      have : (32 : ℕ+).val = 32 := rfl; have : (1568 : ℕ+).val = 1568 := rfl; omega

private theorem cspecE2E_callPrim_kemDecaps (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (.prod (EPB 3168) (EPB 1568))} {Ba L : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun p => p.1.length ≤ 3168 ∧ 9 * p.2.length ≤ L) Ba) :
    CSpecE2E ℓ w MP hWin qcs (.ret (e2eCryptoOp .kemDecaps aE)) ρ
      (fun out => ∀ ss ∈ out, ss.length ≤ 32) (Ba + 98 * L + 40000000) := by
  cspec_prim .kemDecaps ha (98 * L + 39000000) 1000000
  · rintro ⟨b1, b2⟩ ⟨h1, h2⟩; pqxdh_hq hPq .kemDecaps (b1, b2) 9 5
    change SignalPqxdh.Bytes at b1 b2; dsimp only at h1 h2
    change b1.length ≤ 3168 at h1; change 9 * b2.length ≤ L at h2; omega
  · intro p rawOut _ hAns; have hlen := hPq.2.2 .kemDecaps rfl p rawOut hAns
    rcases rawOut with _ | ss
    · exact ⟨(fun _ h => nomatch h), Nat.zero_le _⟩
    · let s1 : SignalPqxdh.Bytes := ss
      change (true :: BitCodec.encode s1).length ≤ 65536 at hlen
      simp only [List.length_cons, encode_bytes_len] at hlen
      refine ⟨fun s0 hs0 => by
          change s0 ∈ (some (s1.take 32) : Option SignalPqxdh.Bytes) at hs0
          cases hs0; exact List.length_take_le 32 s1, ?_⟩
      change 0 + (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) s1) ≤ 1000000
      have h1 := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 s1
      have : (32 : ℕ+).val = 32 := rfl; omega

private theorem cspecE2E_callPrim_hkdfDerive96 (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : E2EExpr ℓ MP Γ (EPB 192)} {Ba L : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun ikm => 9 * ikm.length ≤ L) Ba) :
    CSpecE2E ℓ w MP hWin qcs (.ret (e2eCryptoOp .hkdfDerive96 aE)) ρ
      (fun dk => DrKeyShort (ℓ := ℓ) (Pt := Pt) dk) (Ba + 98 * L + 39000000) := by
  cspec_prim .hkdfDerive96 ha (98 * L + 36100000) 2900000
  · intro ikm hikm; change SignalPqxdh.Bytes at ikm; pqxdh_hq hPq .hkdfDerive96 ikm 10 5
    change 9 * ikm.length ≤ L at hikm; omega
  · intro ikm rawOut _ hAns; have hlen := hPq.2.2 .hkdfDerive96 rfl ikm rawOut hAns
    refine ⟨⟨List.length_take_le 32 _, List.length_take_le 32 _, List.length_take_le 32 _⟩, ?_⟩
    change (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) rawOut.1) +
      ((0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) rawOut.2.1) +
        (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) rawOut.2.2)) ≤ 2900000
    have h1 := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 rawOut.1
    have h2 := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 rawOut.2.1
    have h3 := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 rawOut.2.2
    change SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.Bytes at rawOut
    change (BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := ℓ) (Pt := Pt) rawOut : SignalPqxdh.DRKey)).length ≤ 65536 at hlen
    delta SignalPqxdh.NativeCodecs.instBitCodecDRKey at hlen
    dsimp only [_root_.ReductionDsl.drKeyOfV] at hlen
    change (BitCodec.encode rawOut.1 ++ BitCodec.encode rawOut.2.1 ++ BitCodec.encode rawOut.2.2).length ≤ 65536 at hlen
    simp only [List.length_append, encode_bytes_len] at hlen
    have : (32 : ℕ+).val = 32 := rfl; omega

end PqxdhPrimSpecs

/-! ## §2. State Invariant Extraction & Shared `PqxdhSimTypes` / `kiQueryOkE` Helpers -/

private abbrev KiStDen (S : Setup) (ℓ : ℕ) (Pt : Type) : Type :=
  Bool ×
    List (ℕ × (liftTy (ℓ := ℓ) (Pt := Pt) e2ePrincipalEntryTy).denote) ×
    List ((ℕ × ℕ) × (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy).denote) ×
    List ((ℕ × ℕ × ℕ) × (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy).denote) ×
    List (liftTy (Pt := Pt) (e2eInitiatorEntryTy ℓ S)).denote ×
    List (liftTy (Pt := Pt) (e2eRespEntryTy ℓ S)).denote ×
    List (ℕ × ℕ × ℕ) ×
    List (ℕ × ℕ × ℕ) ×
    List (ℕ × UInt32 × UInt32 × SignalPqxdh.Bytes) ×
    List (SignalPqxdh.Bytes × (drKeyT (ℓ := ℓ) (Pt := Pt)).denote) ×
    List (SignalPqxdh.Bytes × SignalPqxdh.Bytes)

private def KiStInv {S : Setup} {ℓ : ℕ} {Pt : Type} (st : KiStDen S ℓ Pt) : Prop :=
  (∀ e ∈ st.2.1,
    e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 32 ∧ e.2.2.2.2.1.length ≤ 32) ∧
  (∀ e ∈ st.2.2.1,
    e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 64 ∧
    e.2.2.2.2.1.length ≤ 3168 ∧ e.2.2.2.2.2.1.length ≤ 1568 ∧ e.2.2.2.2.2.2.1.length ≤ 64) ∧
  (∀ e ∈ st.2.2.2.1, e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32) ∧
  (∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie) ∧
  (∀ re ∈ st.2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re) ∧
  (∀ ke ∈ st.2.2.2.2.2.2.2.2.1, ke.2.2.2.length ≤ 32) ∧
  (∀ ae ∈ st.2.2.2.2.2.2.2.2.2.2, ae.1.length ≤ 32 ∧ ae.2.length ≤ 32)

private theorem KiStInv.prin {S : Setup} {ℓ : ℕ} {Pt : Type} {st : KiStDen S ℓ Pt}
    (h : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) st) :
    ∀ e ∈ st.2.1,
      e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧
      e.2.2.2.1.length ≤ 32 ∧ e.2.2.2.2.1.length ≤ 32 := h.1

private theorem KiStInv.spk {S : Setup} {ℓ : ℕ} {Pt : Type} {st : KiStDen S ℓ Pt}
    (h : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) st) :
    ∀ e ∈ st.2.2.1,
      e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 64 ∧
      e.2.2.2.2.1.length ≤ 3168 ∧ e.2.2.2.2.2.1.length ≤ 1568 ∧
      e.2.2.2.2.2.2.1.length ≤ 64 := h.2.1

private theorem KiStInv.opk {S : Setup} {ℓ : ℕ} {Pt : Type} {st : KiStDen S ℓ Pt}
    (h : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) st) :
    ∀ e ∈ st.2.2.2.1, e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 := h.2.2.1

private theorem KiStInv.sess {S : Setup} {ℓ : ℕ} {Pt : Type} {st : KiStDen S ℓ Pt}
    (h : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) st) :
    ∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie := h.2.2.2.1

private theorem KiStInv.resp {S : Setup} {ℓ : ℕ} {Pt : Type} {st : KiStDen S ℓ Pt}
    (h : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) st) :
    ∀ re ∈ st.2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re := h.2.2.2.2.1

private theorem KiStInv.seen {S : Setup} {ℓ : ℕ} {Pt : Type} {st : KiStDen S ℓ Pt}
    (h : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) st) :
    ∀ ke ∈ st.2.2.2.2.2.2.2.2.1, ke.2.2.2.length ≤ 32 := h.2.2.2.2.2.1

private theorem KiStInv.adv {S : Setup} {ℓ : ℕ} {Pt : Type} {st : KiStDen S ℓ Pt}
    (h : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) st) :
    ∀ ae ∈ st.2.2.2.2.2.2.2.2.2.2, ae.1.length ≤ 32 ∧ ae.2.length ≤ 32 := h.2.2.2.2.2.2

private theorem kiStInv_of_trackAInv {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart : ℕ}
    {Pt : Type} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hs : PrefixTrackAInv S ℓ b qStart s) :
    KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1 :=
  ⟨fun e he =>
      ⟨(hs.1.2.2.1 e he).1, hs.1.2.1.1.1 e he, (hs.1.2.2.1 e he).2, hs.2.stPrin_signPk e he⟩,
   fun e he =>
      ⟨hs.1.2.2.2.1 e he, hs.1.2.1.1.2.1 e he, (hs.2.stSpk_extra e he).1,
       (hs.2.stSpk_extra e he).2.1, (hs.2.stSpk_extra e he).2.2.1, (hs.2.stSpk_extra e he).2.2.2⟩,
   fun e he => ⟨hs.2.stOpk_sk e he, hs.1.2.1.1.2.2.1 e he⟩,
   hs.2.stSess_short,
   hs.2.stResp_short,
   hs.2.stSeen_short,
   fun e he => ⟨hs.2.stAdv_sk e he, hs.1.2.1.1.2.2.2 e he⟩⟩

section SharedHelpers

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
  {S : Setup} {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

private abbrev H0 (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
    (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)

private theorem cspecE2E_sampBv256
    :
    CSpecE2E ℓ w MP hWin qcs (H0 ℓ MP).sampBv256 ρ (fun _ => True) 6 := by
  unfold CSpecE2E
  dsimp only [H0, mkStepAPqxdhHooks, liftSessionComp, liftSamp, liftE2EExpr]
  refine cspec_reSamp_cast_sample _ _ _ _ _ ρ ?_
  refine WSpec.mono
    (cspec_sample_noStbl
      (I := e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
      (E := modelE ℓ Pt (SessG ℓ))
      (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
      (A := fun g x y => qcs.A (.inl g) x y)
      (W := tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (.base .bv256)
      (Qe := fun _ => True) (Q := fun _ => True) (Be := 0) (Bs := 6)
      (espec_qFree .unit ρ rfl (Q := fun _ => True) trivial le_rfl)
      (fun _ _ => ⟨by
        dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, tightSiteD,
          AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl]
        exact le_rfl, fun _ _ => trivial⟩))
    (fun _ _ => trivial) (by omega)

attribute [local irreducible] ESpecE2E CSpecE2E

private theorem especE2E_finValH0 {N : ℕ} (hN : N ≤ 2 ^ 32)
    {aE : E2EExpr ℓ MP Γ (EFinT N)}
    {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun _ => True) Ba) :
    ESpecE2E ℓ w MP hWin qcs (finValE (H0 ℓ MP) aE) ρ (fun y => y < 2 ^ 32) (Ba + 5000) := by
  dsimp only [finValE, H0, mkStepAPqxdhHooks]
  exact especE2E_finVal hN ha

private theorem especE2E_finValH0T {N : ℕ} (hN : N ≤ 2 ^ 32)
    {aE : E2EExpr ℓ MP Γ (EFinT N)}
    {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun _ => True) Ba) :
    ESpecE2E ℓ w MP hWin qcs (finValE (H0 ℓ MP) aE) ρ (fun _ => True) (Ba + 5000) :=
  especE2E_leT (especE2E_finValH0 hN ha) le_rfl

private theorem cspecE2E_sBytes32C
    :
    CSpecE2E ℓ w MP hWin qcs (sBytes32C (H0 ℓ MP)) ρ (fun out => out.length ≤ 32) 70000 := by
  dsimp only [sBytes32C]
  refine cspecE2E_le
    (cspecE2E_bindV cspecE2E_sampBv256 fun bv _ =>
      cspecE2E_ret (especE2E_bv256ToPbytes32
        ofT))
    (by omega)

private theorem cspecE2E_sRandom64C
    :
    CSpecE2E ℓ w MP hWin qcs (sRandom64C (H0 ℓ MP)) ρ (fun out => out.length ≤ 64) 500000 := by
  dsimp only [sRandom64C]
  refine cspecE2E_le
    (cspecE2E_bindV cspecE2E_sBytes32C fun b1 hb1 =>
      cspecE2E_bindV cspecE2E_sBytes32C fun b2 hb2 =>
        cspecE2E_ret
          (especE2E_pbytesCat_short 32 32 (by decide) (by decide)
            (especE2E_opFree rfl ⟨hb1, hb2⟩)))
    (by omega)

private theorem cspecE2E_sDrKey96C
    :
    CSpecE2E ℓ w MP hWin qcs (sDrKey96C (H0 ℓ MP)) ρ
      (fun dk => DrKeyShort (ℓ := ℓ) (Pt := Pt) dk) 250000 := by
  dsimp only [sDrKey96C]
  refine cspecE2E_le
    (cspecE2E_bindV cspecE2E_sBytes32C fun rk hrk =>
      cspecE2E_bindV cspecE2E_sBytes32C fun ck hck =>
        cspecE2E_bindV cspecE2E_sBytes32C fun pk hpk =>
          cspecE2E_ret
            (especE2E_opFree rfl ⟨hrk, hck, hpk⟩))
    (by omega)

private theorem cspecE2E_sKemKeyGenC (hPq : PqxdhCodecOK MP hWin qcs)
    :
    CSpecE2E ℓ w MP hWin qcs (sKemKeyGenC (H0 ℓ MP)) ρ
      (fun out => out.1.length ≤ 1568 ∧ out.2.length ≤ 3168) 54000000 := by
  dsimp only [sKemKeyGenC]
  refine cspecE2E_le
    (cspecE2E_bindV cspecE2E_sRandom64C fun seed hseed =>
      cspecE2E_callPrim_kemKeyGen hPq
        (especE2E_opFree rfl hseed))
    (by omega)

private theorem especE2E_encECWideE
    {pkE : E2EExpr ℓ MP Γ
    (EPB 32)}
    {Ba : ℕ}
    (hpk : ESpecE2E ℓ w MP hWin qcs pkE ρ (fun pk => pk.length ≤ 32) Ba) :
    ESpecE2E ℓ w MP hWin qcs (encECWideE (H0 ℓ MP) pkE) ρ
      (fun out => out.length ≤ 33) (Ba + 5500000) := by
  dsimp only [encECWideE, H0, mkStepAPqxdhHooks]
  refine especE2E_le
    (especE2E_pbytesWiden_short 33 1536 (by decide) (by decide) (cap := 33)
      (especE2E_pbytesCons_short SignalPqxdh.TAG_EC_DJB 32 (by decide) hpk)
      (by decide))
    (by omega)

private theorem especE2E_encKEME_short
    {pkE : E2EExpr ℓ MP Γ
    (EPB 1568)}
    {Ba : ℕ}
    (hpk : ESpecE2E ℓ w MP hWin qcs pkE ρ (fun pk => pk.length ≤ 1568) Ba) :
    ESpecE2E ℓ w MP hWin qcs (encKEME (H0 ℓ MP) pkE) ρ
      (fun out => out.length ≤ 1569) (Ba + 2700000) :=
  especE2E_pbytesCons_short SignalPqxdh.TAG_KYBER_1024 1568 (by decide) hpk

private theorem especE2E_encKEME_wire
    {pkE : E2EExpr ℓ MP Γ
    (EPB 1568)}
    {Ba L : ℕ}
    (hpk : ESpecE2E ℓ w MP hWin qcs pkE ρ (fun pk => 9 * pk.length ≤ L) Ba) :
    ESpecE2E ℓ w MP hWin qcs (encKEME (H0 ℓ MP) pkE) ρ
      (fun out => 9 * out.length ≤ L + 9) (Ba + 12 * L + 2600000) :=
  especE2E_pbytesCons1568_wire SignalPqxdh.TAG_KYBER_1024 hpk

private theorem especE2E_dhNonZeroE
    {dhE : E2EExpr ℓ MP Γ
    (EPB 32)}
    {Ba : ℕ}
    (hdh : ESpecE2E ℓ w MP hWin qcs dhE ρ (fun _ => True) Ba) :
    ESpecE2E ℓ w MP hWin qcs (dhNonZeroE (H0 ℓ MP) dhE) ρ (fun _ => True) (Ba + 120000) := by
  dsimp only [dhNonZeroE, zero32E, H0, mkStepAPqxdhHooks]
  refine especE2E_leT
    (especE2E_notT
      (especE2E_pbytesEq_short 32 32 (cap := 32)
        (especE2E_pair hdh
          (especE2E_pbytesLit32 (List.replicate 32 0) (by simp))
          (fun _ z _ hz => (Nat.min_le_right _ _).trans hz))
        (by decide))) (by omega)

private theorem especE2E_dhOptNonZeroE
    {dhE : E2EExpr ℓ MP Γ (.opt (EPB 32))} {Ba : ℕ}
    (hdh : ESpecE2E ℓ w MP hWin qcs dhE ρ (fun _ => True) Ba) :
    ESpecE2E ℓ w MP hWin qcs (dhOptNonZeroE (H0 ℓ MP) dhE) ρ (fun _ => True) (Ba + 120000) := by
  dsimp only [dhOptNonZeroE]
  exact especE2E_leT (especE2E_eCaseOpt_max hdh (fun _ => ofT) (fun _ _ => especE2E_dhNonZeroE ofT))
    (by omega)

private theorem especE2E_buildSecretsE
    {dh1 dh2 dh3 : E2EExpr ℓ MP Γ (EPB 32)} {dh4? : E2EExpr ℓ MP Γ (.opt (EPB 32))}
    {ss : E2EExpr ℓ MP Γ (EPB 32)}
    (h1 : OpFreeExpr (liftE2EExpr (Pt := Pt) dh1) = true)
    (h1L : ((liftE2EExpr (Pt := Pt) dh1).eval ρ).length ≤ 32)
    (h2 : OpFreeExpr (liftE2EExpr (Pt := Pt) dh2) = true)
    (h2L : ((liftE2EExpr (Pt := Pt) dh2).eval ρ).length ≤ 32)
    (h3 : OpFreeExpr (liftE2EExpr (Pt := Pt) dh3) = true)
    (h3L : ((liftE2EExpr (Pt := Pt) dh3).eval ρ).length ≤ 32)
    (h4 : OpFreeExpr (liftE2EExpr (Pt := Pt) dh4?) = true)
    (h4L : ∀ d ∈ (liftE2EExpr (Pt := Pt) dh4?).eval ρ, d.length ≤ 32)
    (h5 : OpFreeExpr (liftE2EExpr (Pt := Pt) ss) = true)
    (h5L : ((liftE2EExpr (Pt := Pt) ss).eval ρ).length ≤ 32) :
    ESpecE2E ℓ w MP hWin qcs (buildSecretsE (H0 ℓ MP) dh1 dh2 dh3 dh4? ss) ρ
      (fun out => out.length ≤ 192) 5000000 := by
  dsimp only [buildSecretsE, H0, mkStepAPqxdhHooks]
  have hf32 : SignalPqxdh.F_X25519.length ≤ 32 := by decide
  have hc1 := especE2E_pbytesCat_short (hWin := hWin) (qcs := qcs) 32 32 (by decide) (by decide)
    (especE2E_pairConj (especE2E_pbytesLit32 SignalPqxdh.F_X25519 hf32)
      (especE2E_opFree (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) h1 h1L))
  have hc2 := especE2E_pbytesCat_short (hWin := hWin) (qcs := qcs) 64 32 (by decide) (by decide)
    (especE2E_pairConj hc1
      (especE2E_opFree (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) h2 h2L))
  have hc3 := especE2E_pbytesCat_short (hWin := hWin) (qcs := qcs) 96 32 (by decide) (by decide)
    (especE2E_pairConj hc2
      (especE2E_opFree (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) h3 h3L))
  have h45 := especE2E_opFree (hWin := hWin) (qcs := qcs) (e := .pair dh4? ss) (ρ := ρ)
    (Q := fun (q : Option SignalPqxdh.Bytes × SignalPqxdh.Bytes) =>
      (∀ d ∈ q.1, d.length ≤ 32) ∧ q.2.length ≤ 32)
    (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [h4, h5]; rfl) ⟨h4L, h5L⟩
  apply especE2E_le
  · apply especE2E_eLet
    · exact especE2E_pair hc3 h45
        (Q := fun (p : SignalPqxdh.Bytes × Option SignalPqxdh.Bytes × SignalPqxdh.Bytes) =>
          p.1.length ≤ 128 ∧ (∀ d ∈ p.2.1, d.length ≤ 32) ∧ p.2.2.length ≤ 32)
        (fun _ _ a b => ⟨a, b.1, b.2⟩)
    · rintro p ⟨hp1, hp4, hp5⟩
      apply especE2E_eCaseOpt_max
      · exact especE2E_opFree_mem rfl hp4
      · intro _
        exact especE2E_mono
          (especE2E_pbytesWiden_short 160 32 (by decide) (by decide) (cap := 160)
            (especE2E_pbytesCat_short 128 32 (by decide) (by decide)
              (especE2E_opFree rfl ⟨hp1, hp5⟩)) (by decide))
          (fun _ hy => by omega) le_rfl
      · intro d hd
        apply especE2E_mono
        · apply especE2E_pbytesCat_short 160 32 (by decide) (by decide)
          apply especE2E_pair
          · apply especE2E_pbytesCat_short 128 32 (by decide) (by decide)
            exact especE2E_opFree rfl ⟨hp1, hd d rfl⟩
          · exact especE2E_opFree (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) rfl hp5
          · exact fun _ _ h1 h2 => ⟨h1, h2⟩
        · intro _ hy; dsimp only [PNat.val_ofNat] at hy; omega
        · exact le_rfl
  · omega

private theorem especE2E_sidKeyE (hS : SetupFits32 S)
    {sE : E2EExpr ℓ MP Γ (ESidT S)}
    (hsE : OpFreeExpr (liftE2EExpr (Pt := Pt) sE) = true) :
    ESpecE2E ℓ w MP hWin qcs (sidKeyE (H0 ℓ MP) sE) ρ (fun _ => True) 15000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNoOpk⟩ := hS
  dsimp only [sidKeyE, finValE, H0, mkStepAPqxdhHooks]
  apply especE2E_leT
  · apply especE2E_eCaseSum_max
    · exact especE2E_opFree_true hsE
    · intro _ _; exact especE2E_pairT ofT (especE2E_pairT (especE2E_finVal hId ofT)
        (especE2E_pairT (especE2E_finVal hSOpk ofT) ofT))
    · intro _ _
      apply especE2E_eCaseSum_max
      · exact ofT
      · intro _ _; exact especE2E_pairT ofT (especE2E_pairT (especE2E_finVal hId ofT)
          (especE2E_pairT (especE2E_finVal hSNoOpk ofT) ofT))
      · intro _ _
        apply especE2E_eCaseSum_max
        · exact ofT
        · intro _ _; exact especE2E_pairT ofT (especE2E_pairT (especE2E_finVal hId ofT)
            (especE2E_pairT (especE2E_finVal hRecv ofT) (especE2E_finVal hOpk ofT)))
        · intro _ _; exact especE2E_pairT ofT (especE2E_pairT (especE2E_finVal hId ofT)
            (especE2E_pairT (especE2E_finVal hRecv ofT) (especE2E_finVal hNoOpk ofT)))
  · omega

private theorem especE2E_nat2EqE {a b : E2EExpr ℓ MP Γ (.prod .nat .nat)} {Ba Bb : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ (fun _ => True) Ba)
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ (fun _ => True) Bb) :
    ESpecE2E ℓ w MP hWin qcs (nat2EqE a b) ρ (fun _ => True) (2 * Ba + 2 * Bb) := by
  dsimp only [nat2EqE]
  exact especE2E_leT (especE2E_andT
    (especE2E_eqNT (especE2E_fst (Q := fun _ => True) ha fun _ _ => trivial)
      (especE2E_fst (Q := fun _ => True) hb fun _ _ => trivial))
    (especE2E_eqNT (especE2E_snd (Q := fun _ => True) ha fun _ _ => trivial)
      (especE2E_snd (Q := fun _ => True) hb fun _ _ => trivial)))
    (by omega)

private theorem especE2E_nat3EqE {a b : E2EExpr ℓ MP Γ (.prod .nat (.prod .nat .nat))} {Ba Bb : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ (fun _ => True) Ba)
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ (fun _ => True) Bb) :
    ESpecE2E ℓ w MP hWin qcs (nat3EqE a b) ρ (fun _ => True) (3 * Ba + 3 * Bb) := by
  dsimp only [nat3EqE]
  exact especE2E_leT (especE2E_andT
    (especE2E_eqNT (especE2E_fst (Q := fun _ => True) ha fun _ _ => trivial)
      (especE2E_fst (Q := fun _ => True) hb fun _ _ => trivial))
    (especE2E_nat2EqE (especE2E_snd (Q := fun _ => True) ha fun _ _ => trivial)
      (especE2E_snd (Q := fun _ => True) hb fun _ _ => trivial)))
    (by omega)

private theorem especE2E_nat4EqE
    {a b : E2EExpr ℓ MP Γ (.prod .nat (.prod .nat (.prod .nat .nat)))} {Ba Bb : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ (fun _ => True) Ba)
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ (fun _ => True) Bb) :
    ESpecE2E ℓ w MP hWin qcs (nat4EqE a b) ρ (fun _ => True) (4 * Ba + 4 * Bb) := by
  dsimp only [nat4EqE]
  exact especE2E_leT (especE2E_andT
    (especE2E_eqNT (especE2E_fst (Q := fun _ => True) ha fun _ _ => trivial)
      (especE2E_fst (Q := fun _ => True) hb fun _ _ => trivial))
    (especE2E_nat3EqE (especE2E_snd (Q := fun _ => True) ha fun _ _ => trivial)
      (especE2E_snd (Q := fun _ => True) hb fun _ _ => trivial)))
    (by omega)

private theorem especE2E_sidEqE (hS : SetupFits32 S)
    {a b : E2EExpr ℓ MP Γ (ESidT S)}
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) a) = true)
    (hb : OpFreeExpr (liftE2EExpr (Pt := Pt) b) = true) :
    ESpecE2E ℓ w MP hWin qcs (sidEqE (H0 ℓ MP) a b) ρ (fun _ => True) 120000 :=
  especE2E_leT (especE2E_nat4EqE (especE2E_sidKeyE hS ha) (especE2E_sidKeyE hS hb)) (by omega)

private theorem especE2E_optPu32EqE {a b : E2EExpr ℓ MP Γ (.opt EPU32)} {Ba Bb : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ (fun _ => True) Ba)
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ (fun _ => True) Bb) :
    ESpecE2E ℓ w MP hWin qcs (optPu32EqE (H0 ℓ MP) a b) ρ (fun _ => True) (Ba + Bb + 8000) := by
  dsimp only [optPu32EqE, optEqByE, H0, mkStepAPqxdhHooks]
  apply especE2E_leT
  · apply especE2E_eLet
    · exact especE2E_pairT ha hb
    · intro _ _
      apply especE2E_eCaseOpt_max
      · exact ofT
      · exact fun _ => ofT
      · intro _ _
        apply especE2E_eCaseOpt_max
        · exact ofT
        · exact fun _ => ofT
        · exact fun _ _ => especE2E_pu32Eq ofT
  · omega

private theorem especE2E_optPb32EqE {a b : E2EExpr ℓ MP Γ (.opt (EPB 32))}
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) a) = true)
    (haL : ∀ u ∈ (liftE2EExpr (Pt := Pt) a).eval ρ, u.length ≤ 32)
    (hb : OpFreeExpr (liftE2EExpr (Pt := Pt) b) = true) :
    ESpecE2E ℓ w MP hWin qcs (optPb32EqE (H0 ℓ MP) a b) ρ (fun _ => True) 3500 := by
  dsimp only [optPb32EqE, optEqByE, H0, mkStepAPqxdhHooks]
  apply especE2E_leT
  · apply especE2E_eLet_of
      (Qa := fun (ab : Option SignalPqxdh.Bytes × Option SignalPqxdh.Bytes) => ∀ u ∈ ab.1, u.length ≤ 32)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [ha, hb]; rfl
    · exact haL
    · intro _ hab
      apply especE2E_eCaseOpt_of_zero_left
      · rfl
      · exact hab
      · exact ofT
      · intro x hx
        apply especE2E_eCaseOpt_of_zero_left
        · rfl
        · exact fun _ _ => trivial
        · exact ofT
        · exact fun _ _ =>
            especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide) (especE2E_opFree rfl hx) ofT
  · omega

private theorem especE2E_checkSeenEFuel (nFuel : ℕ)
    {usedE : E2EExpr ℓ MP Γ (.list (.prod .nat (.prod EPU32 (.prod EPU32 (EPB 32)))))}
    {kE : E2EExpr ℓ MP Γ .nat} {pqIdE spkIdE : E2EExpr ℓ MP Γ EPU32}
    {ekAE : E2EExpr ℓ MP Γ (EPB 32)} {Bk : ℕ}
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) usedE) = true)
    (huL : ∀ ke ∈ (liftE2EExpr (Pt := Pt) usedE).eval ρ, ke.2.2.2.length ≤ 32)
    (hk : ESpecE2E ℓ w MP hWin qcs kE ρ (fun _ => True) Bk)
    (hpq : OpFreeExpr (liftE2EExpr (Pt := Pt) pqIdE) = true)
    (hspk : OpFreeExpr (liftE2EExpr (Pt := Pt) spkIdE) = true)
    (hek : OpFreeExpr (liftE2EExpr (Pt := Pt) ekAE) = true) :
    ESpecE2E ℓ w MP hWin qcs
      (checkSeenEFuel (S := S) (H0 ℓ MP) nFuel usedE kE pqIdE spkIdE ekAE)
      ρ (fun _ => True) (Bk + 20000 * min nFuel S.N_recv_tot) := by
  dsimp only [checkSeenEFuel, H0, mkStepAPqxdhHooks]
  apply especE2E_leT
  · apply especE2E_eLet
    · exact especE2E_pair
        (Q := fun p => ∀ ke ∈ p.1, ke.2.2.2.length ≤ 32)
        (especE2E_opFree_list hu huL)
        (especE2E_pairT hk (especE2E_pairT (especE2E_opFree_true hpq)
          (especE2E_pairT (especE2E_opFree_true hspk) (especE2E_opFree_true hek))))
        fun _ _ h1 _ => h1
    · intro _ hp
      apply especE2E_iteT
      · apply especE2E_eAny_of (min nFuel S.N_recv_tot) 20000
        · rfl
        · exact hp
        · intro e he
          exact especE2E_leT
            (especE2E_andT ofT (especE2E_andT (especE2E_pu32Eq ofT)
              (especE2E_andT (especE2E_pu32Eq ofT)
                (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide) (especE2E_opFree rfl he) ofT))))
            (by omega)
      · exact ofT
      · exact ofT
  · omega

private theorem especE2E_isTestableEFuel (hS : SetupFits32 S) (nFuel : ℕ)
    {stE : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)} {sidE : E2EExpr ℓ MP Γ (ESidT S)}
    (hst : OpFreeExpr (liftE2EExpr (Pt := Pt) stE) = true)
    (hsid : OpFreeExpr (liftE2EExpr (Pt := Pt) sidE) = true) :
    ESpecE2E ℓ w MP hWin qcs (isTestableEFuel (H0 ℓ MP) nFuel stE sidE) ρ (fun _ => True)
      (120000 * min nFuel S.N_send_tot + 120000 * min nFuel S.N_recv_tot) := by
  dsimp only [isTestableEFuel]
  apply especE2E_leT
  · apply especE2E_eLet_of (Qa := fun _ => True)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hst, hsid]; rfl
    · exact trivial
    · intro _ _
      apply especE2E_eCaseOpt_max
      · exact especE2E_eFind_true (min nFuel S.N_send_tot) 120000 rfl fun _ => especE2E_sidEqE hS rfl rfl
      · intro _
        apply especE2E_eCaseOpt_max
        · exact especE2E_eFind_true (min nFuel S.N_recv_tot) 120000 rfl fun _ => especE2E_sidEqE hS rfl rfl
        · exact fun _ => ofT
        · exact fun _ _ => ofT
      · exact fun _ _ => ofT
  · omega

private theorem cspecE2E_findHonestCFuel (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {psE : E2EExpr ℓ MP Γ (.list (.prod .nat e2ePrincipalEntryTy))}
    {ikE : E2EExpr ℓ MP Γ (EPB 32)}
    (hps : OpFreeExpr (liftE2EExpr (Pt := Pt) psE) = true)
    (hpsL : ∀ e ∈ (liftE2EExpr (Pt := Pt) psE).eval ρ, e.2.2.1.length ≤ 32)
    (hik : OpFreeExpr (liftE2EExpr (Pt := Pt) ikE) = true)
    (hikL : ((liftE2EExpr (Pt := Pt) ikE).eval ρ).length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs (findHonestCFuel (S := S) (H0 ℓ MP) nFuel psE ikE) ρ
      (fun out => ∀ pe ∈ out, pe ∈ (liftE2EExpr (Pt := Pt) psE).eval ρ)
      (1303500 * min nFuel S.N_id + 1300000) := by
  let tPE := liftTy (ℓ := ℓ) (Pt := Pt) (.prod .nat e2ePrincipalEntryTy)
  let ps0 := (liftE2EExpr (Pt := Pt) psE).eval ρ
  dsimp only [findHonestCFuel, H0, mkStepAPqxdhHooks]
  apply cspecE2E_le
  · apply cspecE2E_letV_of
      (Qa := fun (pi : List tPE.denote × SignalPqxdh.Bytes) =>
        pi.1 = ps0 ∧ (∀ e ∈ pi.1, e.2.2.1.length ≤ 32) ∧ pi.2.length ≤ 32)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hps, hik]; rfl
    · exact ⟨rfl, hpsL, hikL⟩
    · rintro _ ⟨hpi0, hpi1, hpi2⟩
      apply cspecE2E_bindV
      · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hpi2)
      · intro _ hpIk
        apply cspecE2E_findMV (min nFuel S.N_id)
          (Ql := fun xs => xs = ps0 ∧ ∀ e ∈ xs, e.2.2.1.length ≤ 32) (Bp := 1303500)
        · exact especE2E_opFree rfl ⟨hpi0, hpi1⟩
        · intro _ hxs e he
          apply cspecE2E_leT
          · apply cspecE2E_bindV
            · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl (hxs.2 e (List.mem_of_mem_take he)))
            · intro _ _
              exact cspecE2E_ret (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
                (especE2E_opFree rfl hpIk) ofT)
          · omega
        · exact fun _ hxs => ⟨(fun _ h => nomatch h), fun _ hv0 _ hpe => by
            cases hpe; change _ ∈ ps0; rw [← hxs.1]; exact List.mem_of_mem_take hv0⟩
  · omega

private theorem cspecE2E_isAdvRegC (hPq : PqxdhCodecOK MP hWin qcs) (nAdv : ℕ)
    {advE : E2EExpr ℓ MP Γ (.list (.prod (EPB 32) (EPB 32)))}
    {pkE : E2EExpr ℓ MP Γ (EPB 32)}
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) advE) = true)
    (haL : ∀ e ∈ (liftE2EExpr (Pt := Pt) advE).eval ρ, e.2.length ≤ 32)
    (hpk : OpFreeExpr (liftE2EExpr (Pt := Pt) pkE) = true)
    (hpkL : ((liftE2EExpr (Pt := Pt) pkE).eval ρ).length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs (isAdvRegC (H0 ℓ MP) nAdv advE pkE) ρ (fun _ => True)
      (1303500 * nAdv + 1300000) := by
  dsimp only [isAdvRegC, H0, mkStepAPqxdhHooks]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of
      (Qa := fun (ap : List (SignalPqxdh.Bytes × SignalPqxdh.Bytes) × SignalPqxdh.Bytes) =>
        (∀ e ∈ ap.1, e.2.length ≤ 32) ∧ ap.2.length ≤ 32)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [ha, hpk]; rfl
    · exact ⟨haL, hpkL⟩
    · rintro _ ⟨hap1, hap2⟩
      apply cspecE2E_bindV
      · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hap2)
      · intro _ hpPk
        apply cspecE2E_anyMV nAdv (Bp := 1303500)
        · exact especE2E_opFree_list rfl hap1
        · intro _ hxs e he
          apply cspecE2E_leT
          · apply cspecE2E_bindV
            · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl (hxs e (List.mem_of_mem_take he)))
            · intro _ _
              exact cspecE2E_ret (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
                (especE2E_opFree rfl hpPk) ofT)
          · omega
  · omega

private theorem cspecE2E_isGameSpkCFuel (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {bsE : E2EExpr ℓ MP Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy))}
    {pkE : E2EExpr ℓ MP Γ (EPB 32)}
    (hbs : OpFreeExpr (liftE2EExpr (Pt := Pt) bsE) = true)
    (hbsL : ∀ e ∈ (liftE2EExpr (Pt := Pt) bsE).eval ρ, e.2.2.1.length ≤ 32)
    (hpk : OpFreeExpr (liftE2EExpr (Pt := Pt) pkE) = true)
    (hpkL : ((liftE2EExpr (Pt := Pt) pkE).eval ρ).length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs (isGameSpkCFuel (S := S) (H0 ℓ MP) nFuel bsE pkE) ρ (fun _ => True)
      (1303500 * min nFuel S.N_spk_tot + 1300000) := by
  let tBE := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)
  dsimp only [isGameSpkCFuel, H0, mkStepAPqxdhHooks]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of
      (Qa := fun (bp : List tBE.denote × SignalPqxdh.Bytes) =>
        (∀ e ∈ bp.1, e.2.2.1.length ≤ 32) ∧ bp.2.length ≤ 32)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hbs, hpk]; rfl
    · exact ⟨hbsL, hpkL⟩
    · rintro _ ⟨hbp1, hbp2⟩
      apply cspecE2E_bindV
      · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hbp2)
      · intro _ hpPk
        apply cspecE2E_anyMV (min nFuel S.N_spk_tot) (Bp := 1303500)
        · exact especE2E_opFree_list rfl hbp1
        · intro _ hxs b hb
          apply cspecE2E_leT
          · apply cspecE2E_bindV
            · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl (hxs b (List.mem_of_mem_take hb)))
            · intro _ _
              exact cspecE2E_ret (especE2E_pbytesEq_pair_right 32 32 (cap := 32) (by decide)
                ofT (especE2E_opFree rfl hpPk))
          · omega
  · omega

private theorem cspecE2E_isGameOpkCFuel (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {osE : E2EExpr ℓ MP Γ (.list (.prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy))}
    {pkE : E2EExpr ℓ MP Γ (EPB 32)}
    (hos : OpFreeExpr (liftE2EExpr (Pt := Pt) osE) = true)
    (hosL : ∀ e ∈ (liftE2EExpr (Pt := Pt) osE).eval ρ, e.2.2.1.length ≤ 32)
    (hpk : OpFreeExpr (liftE2EExpr (Pt := Pt) pkE) = true)
    (hpkL : ((liftE2EExpr (Pt := Pt) pkE).eval ρ).length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs (isGameOpkCFuel (S := S) (H0 ℓ MP) nFuel osE pkE) ρ (fun _ => True)
      (1303500 * min nFuel S.N_opk_tot + 1300000) := by
  let tOE := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy)
  dsimp only [isGameOpkCFuel, H0, mkStepAPqxdhHooks]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of
      (Qa := fun (op : List tOE.denote × SignalPqxdh.Bytes) =>
        (∀ e ∈ op.1, e.2.2.1.length ≤ 32) ∧ op.2.length ≤ 32)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hos, hpk]; rfl
    · exact ⟨hosL, hpkL⟩
    · rintro _ ⟨hop1, hop2⟩
      apply cspecE2E_bindV
      · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hop2)
      · intro _ hpPk
        apply cspecE2E_anyMV (min nFuel S.N_opk_tot) (Bp := 1303500)
        · exact especE2E_opFree_list rfl hop1
        · intro _ hxs o ho
          apply cspecE2E_leT
          · apply cspecE2E_bindV
            · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl (hxs o (List.mem_of_mem_take ho)))
            · intro _ _
              exact cspecE2E_ret (especE2E_pbytesEq_pair_right 32 32 (cap := 32) (by decide)
                ofT (especE2E_opFree rfl hpPk))
          · omega
  · omega

private theorem cspecE2E_koskBundleOkCFuel (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {stE : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)} {bndE : E2EExpr ℓ MP Γ EBundleT}
    (hst : OpFreeExpr (liftE2EExpr (Pt := Pt) stE) = true)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) stE).eval ρ))
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true)
    (hbIk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).1.length ≤ 32)
    (hbSpk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.1.length ≤ 32)
    (hbOpk : ∀ o ∈ ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.1, o.2.length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs (koskBundleOkCFuel (H0 ℓ MP) nFuel stE bndE) ρ (fun _ => True)
      (1303500 * min nFuel S.N_id + 1303500 * min nFuel S.N_spk_tot +
        1303500 * min nFuel S.N_opk_tot + 3910500 * nFuel + 8000000) := by
  dsimp only [koskBundleOkCFuel]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of
      (Qa := fun (sb : KiStDen S ℓ Pt × (liftTy (Pt := Pt) EBundleT).denote) =>
        KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) sb.1 ∧
        sb.2.1.length ≤ 32 ∧ sb.2.2.2.1.length ≤ 32 ∧ (∀ o ∈ sb.2.2.2.2.2.1, o.2.length ≤ 32))
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hst, hbnd]; rfl
    · exact ⟨hstInv, hbIk, hbSpk, hbOpk⟩
    · rintro _ ⟨hsb, hik, hspk, hopk⟩
      apply cspecE2E_bindV
      · exact cspecE2E_findHonestCFuel (S := S) hPq nFuel rfl (fun e he => (hsb.prin e he).2.1) rfl hik
      · intro _ _
        apply cspecE2E_bindV
        · exact cspecE2E_isAdvRegC hPq nFuel rfl (fun e he => (hsb.adv e he).2) rfl hik
        · intro _ _
          apply cspecE2E_bindV
          · exact cspecE2E_isGameSpkCFuel (S := S) hPq nFuel rfl (fun e he => (hsb.spk e he).2.1) rfl hspk
          · intro _ _
            apply cspecE2E_bindV
            · exact cspecE2E_isAdvRegC hPq nFuel rfl (fun e he => (hsb.adv e he).2) rfl hspk
            · intro _ _
              apply cspecE2E_bindV
              · apply cspecE2E_caseOptV_of_zero_left
                · rfl
                · exact hopk
                · exact retOF0
                · intro _ hopk1
                  apply cspecE2E_bindV
                  · exact cspecE2E_isGameOpkCFuel (S := S) hPq nFuel rfl (fun e he => (hsb.opk e he).2) rfl hopk1
                  · intro _ _
                    apply cspecE2E_bindV
                    · exact cspecE2E_isAdvRegC hPq nFuel rfl (fun e he => (hsb.adv e he).2) rfl hopk1
                    · exact fun _ _ => retOF0
              · exact fun _ _ => retOF0
  · omega

private theorem cspecE2E_koskSenderOkCFuel (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {stE : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)} {ikE : E2EExpr ℓ MP Γ (EPB 32)}
    (hst : OpFreeExpr (liftE2EExpr (Pt := Pt) stE) = true)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) stE).eval ρ))
    (hik : OpFreeExpr (liftE2EExpr (Pt := Pt) ikE) = true)
    (hikL : ((liftE2EExpr (Pt := Pt) ikE).eval ρ).length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs (koskSenderOkCFuel (H0 ℓ MP) nFuel stE ikE) ρ (fun _ => True)
      (1303500 * min nFuel S.N_id + 1303500 * nFuel + 2600000) := by
  dsimp only [koskSenderOkCFuel]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of
      (Qa := fun (si : KiStDen S ℓ Pt × SignalPqxdh.Bytes) =>
        KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) si.1 ∧ si.2.length ≤ 32)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hst, hik]; rfl
    · exact ⟨hstInv, hikL⟩
    · rintro _ ⟨hsi, hik1⟩
      apply cspecE2E_bindV
      · exact cspecE2E_findHonestCFuel (S := S) hPq nFuel rfl (fun e he => (hsi.prin e he).2.1) rfl hik1
      · intro _ _
        apply cspecE2E_bindV
        · exact cspecE2E_isAdvRegC hPq nFuel rfl (fun e he => (hsi.adv e he).2) rfl hik1
        · exact fun _ _ => retOF0
  · omega

private theorem cspecE2E_resolveSigPkCFuel (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {psE : E2EExpr ℓ MP Γ (.list (.prod .nat e2ePrincipalEntryTy))}
    {ikE : E2EExpr ℓ MP Γ (EPB 32)}
    (hps : OpFreeExpr (liftE2EExpr (Pt := Pt) psE) = true)
    (hpsIk : ∀ e ∈ (liftE2EExpr (Pt := Pt) psE).eval ρ, e.2.2.1.length ≤ 32)
    (hpsSig : ∀ e ∈ (liftE2EExpr (Pt := Pt) psE).eval ρ, e.2.2.2.2.1.length ≤ 32)
    (hik : OpFreeExpr (liftE2EExpr (Pt := Pt) ikE) = true)
    (hikL : ((liftE2EExpr (Pt := Pt) ikE).eval ρ).length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs (resolveSigPkCFuel (S := S) (H0 ℓ MP) nFuel psE ikE) ρ
      (fun out => out.length ≤ 32) (1303500 * min nFuel S.N_id + 1300000) := by
  let tPE := liftTy (ℓ := ℓ) (Pt := Pt) (.prod .nat e2ePrincipalEntryTy)
  dsimp only [resolveSigPkCFuel]
  apply cspecE2E_le
  · apply cspecE2E_letV_of
      (Qa := fun (pi : List tPE.denote × SignalPqxdh.Bytes) =>
        (∀ e ∈ pi.1, e.2.2.1.length ≤ 32) ∧ (∀ e ∈ pi.1, e.2.2.2.2.1.length ≤ 32) ∧
        pi.2.length ≤ 32)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hps, hik]; rfl
    · exact ⟨hpsIk, hpsSig, hikL⟩
    · rintro _ ⟨h1, h2, h3⟩
      apply cspecE2E_bindV
      · exact cspecE2E_findHonestCFuel (S := S) hPq nFuel rfl h1 rfl h3
      · intro h hh
        exact cspecE2E_ret (especE2E_opFree rfl (by rcases h with _ | pe; exact h3; exact h2 pe (hh pe rfl)))
  · omega

private theorem cspecE2E_honestPeerCFuel (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {psE : E2EExpr ℓ MP Γ (.list (.prod .nat e2ePrincipalEntryTy))}
    {ikE : E2EExpr ℓ MP Γ (EPB 32)}
    (hps : OpFreeExpr (liftE2EExpr (Pt := Pt) psE) = true)
    (hpsIk : ∀ e ∈ (liftE2EExpr (Pt := Pt) psE).eval ρ, e.2.2.1.length ≤ 32)
    (hik : OpFreeExpr (liftE2EExpr (Pt := Pt) ikE) = true)
    (hikL : ((liftE2EExpr (Pt := Pt) ikE).eval ρ).length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs (honestPeerCFuel (S := S) (H0 ℓ MP) nFuel psE ikE) ρ
      (fun _ => True) (1303500 * min nFuel S.N_id + 1300000) := by
  dsimp only [honestPeerCFuel]
  apply cspecE2E_leT
  · apply cspecE2E_bindV
    · exact cspecE2E_findHonestCFuel (S := S) hPq nFuel hps hpsIk hik hikL
    · exact fun _ _ => retOF0
  · omega

private theorem cspecE2E_checkProvCFuel (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {stE : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)} {bndE : E2EExpr ℓ MP Γ EBundleT}
    (hst : OpFreeExpr (liftE2EExpr (Pt := Pt) stE) = true)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) stE).eval ρ))
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true)
    (hbIk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).1.length ≤ 32)
    (hbSpk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.1.length ≤ 32)
    (hbOpk : ∀ o ∈ ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.1, o.2.length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs (checkProvCFuel (H0 ℓ MP) nFuel stE bndE) ρ (fun _ => True)
      (1303500 * min nFuel S.N_id + 1307000 * min nFuel S.N_spk_tot +
        1303500 * min nFuel S.N_opk_tot + 4000000) := by
  dsimp only [checkProvCFuel, H0, mkStepAPqxdhHooks]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of
      (Qa := fun (sb : KiStDen S ℓ Pt × (liftTy (Pt := Pt) EBundleT).denote) =>
        KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) sb.1 ∧
        sb.2.1.length ≤ 32 ∧ sb.2.2.2.1.length ≤ 32 ∧ (∀ o ∈ sb.2.2.2.2.2.1, o.2.length ≤ 32))
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hst, hbnd]; rfl
    · exact ⟨hstInv, hbIk, hbSpk, hbOpk⟩
    · rintro _ ⟨hsb, hik, hspk, hopk⟩
      apply cspecE2E_bindV
      · exact cspecE2E_findHonestCFuel (S := S) hPq nFuel rfl (fun e he => (hsb.prin e he).2.1) rfl hik
      · intro _ _
        apply cspecE2E_caseOptV_of_zero_left
        · rfl
        · exact fun _ _ => trivial
        · exact retOF0
        · intro _ _
          apply cspecE2E_bindV
          · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hspk)
          · intro _ hpBndSpk
            apply cspecE2E_bindV
            · apply cspecE2E_anyMV (min nFuel S.N_spk_tot) (Bp := 1303500)
              · exact especE2E_opFree_list rfl (fun e he => (hsb.spk e he).2.1)
              · intro _ hxs b hb
                apply cspecE2E_leT
                · apply cspecE2E_bindV
                  · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl (hxs b (List.mem_of_mem_take hb)))
                  · intro _ _
                    exact cspecE2E_ret (especE2E_andT ofT
                      (especE2E_pbytesEq_pair_right 32 32 (cap := 32) (by decide) ofT (especE2E_opFree rfl hpBndSpk)))
                · omega
            · intro _ _
              apply cspecE2E_letV
              · apply especE2E_eAny_of (min nFuel S.N_spk_tot) 3500
                · rfl
                · exact fun e he => (hsb.spk e he).2.2.2.2.1
                · intro _ hb
                  exact especE2E_leT (especE2E_andT ofT
                    (especE2E_pbytesEq_pair_left 1568 1568 (cap := 1568) (by decide) (especE2E_opFree rfl hb) ofT))
                    (by omega)
              · intro _ _
                apply cspecE2E_bindV
                · apply cspecE2E_caseOptV_of_zero_left
                  · rfl
                  · exact hopk
                  · exact retOF0
                  · intro _ hopk1
                    apply cspecE2E_bindV
                    · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hopk1)
                    · intro _ hpOpk
                      apply cspecE2E_anyMV (min nFuel S.N_opk_tot) (Bp := 1303500)
                      · exact especE2E_opFree_list rfl (fun e he => (hsb.opk e he).2)
                      · intro _ hxs o ho
                        apply cspecE2E_leT
                        · apply cspecE2E_bindV
                          · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl (hxs o (List.mem_of_mem_take ho)))
                          · intro _ _
                            exact cspecE2E_ret (especE2E_andT ofT
                              (especE2E_pbytesEq_pair_right 32 32 (cap := 32) (by decide) ofT (especE2E_opFree rfl hpOpk)))
                        · omega
                · exact fun _ _ => retOF0
  · omega

private theorem cspecE2E_optPow8C (hPq : PqxdhCodecOK MP hWin qcs)
    {pkE : E2EExpr ℓ MP Γ (.opt (EPB 32))}
    (hpk : OpFreeExpr (liftE2EExpr (Pt := Pt) pkE) = true)
    (hpkL : ∀ u ∈ (liftE2EExpr (Pt := Pt) pkE).eval ρ, u.length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs (optPow8C (H0 ℓ MP) pkE) ρ
      (fun out => ∀ u ∈ out, u.length ≤ 32) 1300000 := by
  dsimp only [optPow8C]
  apply cspecE2E_le
  · apply cspecE2E_caseOptV_of_zero_left
    · exact hpk
    · exact hpkL
    · exact retNone0
    · intro _ hpk1
      apply cspecE2E_bindV
      · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hpk1)
      · intro _ hp
        exact cspecE2E_ret (especE2E_opFree rfl fun _ hu => by cases hu; exact hp)
  · omega

private theorem cspecE2E_partnerC (hPq : PqxdhCodecOK MP hWin qcs)
    {sE : E2EExpr ℓ MP Γ (e2eInitiatorEntryTy ℓ S)}
    {rE : E2EExpr ℓ MP Γ (e2eRespEntryTy ℓ S)}
    (hs : OpFreeExpr (liftE2EExpr (Pt := Pt) sE) = true)
    (hsL : InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hr : OpFreeExpr (liftE2EExpr (Pt := Pt) rE) = true)
    (hrL : RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) rE).eval ρ)) :
    CSpecE2E ℓ w MP hWin qcs (partnerC (H0 ℓ MP) sE rE) ρ (fun _ => True) 10430000 := by
  dsimp only [partnerC, H0, mkStepAPqxdhHooks]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of
      (Qa := fun (sr : (liftTy (Pt := Pt) (e2eInitiatorEntryTy ℓ S)).denote ×
          (liftTy (Pt := Pt) (e2eRespEntryTy ℓ S)).denote) =>
        InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) sr.1 ∧
        RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) sr.2)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hs, hr]; rfl
    · exact ⟨hsL, hrL⟩
    · rintro _ ⟨hs1, hr1⟩
      apply cspecE2E_bindV; · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hs1.2.2.2.2.2.2.1)
      intro _ hsIkA
      apply cspecE2E_bindV; · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hr1.2.2.2.2.1.1)
      intro _ _
      apply cspecE2E_bindV; · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hs1.1)
      intro _ hsIkB
      apply cspecE2E_bindV; · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hr1.1)
      intro _ _
      apply cspecE2E_bindV; · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hs1.2.1)
      intro _ hsSpk
      apply cspecE2E_bindV; · exact cspecE2E_callPrim_pow8 hPq (especE2E_opFree rfl hr1.2.1)
      intro _ _
      apply cspecE2E_bindV; · exact cspecE2E_optPow8C hPq rfl hs1.2.2.1
      intro _ hsOpk
      apply cspecE2E_bindV; · exact cspecE2E_optPow8C hPq rfl hr1.2.2.1
      intro _ _
      exact cspecE2E_ret
        (especE2E_andT (especE2E_andT (especE2E_andT (especE2E_andT (especE2E_andT (especE2E_andT
          (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide) (especE2E_opFree rfl hsIkA) ofT)
          (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide) (especE2E_opFree rfl hsIkB) ofT))
          (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide) (especE2E_opFree rfl hsSpk) ofT))
          (especE2E_optPb32EqE rfl hsOpk rfl))
          (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide) (especE2E_opFree rfl hs1.2.2.2.2.2.2.2.1) ofT))
          (especE2E_pbytesEq_pair_right 1568 1568 (cap := 1568) (by decide) ofT (especE2E_opFree rfl hr1.2.2.2.1)))
          (especE2E_pbytesEq_pair_left 1568 1568 (cap := 1568) (by decide) (especE2E_opFree rfl hs1.2.2.2.2.2.2.2.2) ofT))
  · omega

private theorem cspecE2E_partnerRandKeyCFuel (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {rsE : E2EExpr ℓ MP Γ (.list (e2eRespEntryTy ℓ S))}
    {sE : E2EExpr ℓ MP Γ (e2eInitiatorEntryTy ℓ S)}
    (hrs : OpFreeExpr (liftE2EExpr (Pt := Pt) rsE) = true)
    (hrsL : ∀ re ∈ (liftE2EExpr (Pt := Pt) rsE).eval ρ, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re)
    (hs : OpFreeExpr (liftE2EExpr (Pt := Pt) sE) = true)
    (hsL : InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    CSpecE2E ℓ w MP hWin qcs (partnerRandKeyCFuel (H0 ℓ MP) nFuel rsE sE) ρ
      (fun out => ∀ rk ∈ out, DrKeyShort (ℓ := ℓ) (Pt := Pt) rk)
      (10430000 * min nFuel S.N_recv_tot) := by
  let tRE := liftTy (ℓ := ℓ) (Pt := Pt) (e2eRespEntryTy ℓ S)
  let tIE := liftTy (ℓ := ℓ) (Pt := Pt) (e2eInitiatorEntryTy ℓ S)
  dsimp only [partnerRandKeyCFuel]
  apply cspecE2E_le
  · apply cspecE2E_letV_of
      (Qa := fun (rs : List tRE.denote × tIE.denote) =>
        (∀ re ∈ rs.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re) ∧
        InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) rs.2)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hrs, hs]; rfl
    · exact ⟨hrsL, hsL⟩
    · rintro _ ⟨hrs1, hs1⟩
      apply cspecE2E_bindV
      · apply cspecE2E_findMV (min nFuel S.N_recv_tot) (Bp := 10430000)
          (Q := fun (fnd : Option tRE.denote) => ∀ re ∈ fnd, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re)
        · exact especE2E_opFree_list rfl hrs1
        · exact fun _ hxs r hr => cspecE2E_partnerC hPq rfl hs1 rfl (hxs r (List.mem_of_mem_take hr))
        · exact fun _ hxs => ⟨(fun _ h => nomatch h), fun r hr _ hre => by
            cases hre; exact hxs r (List.mem_of_mem_take hr)⟩
      · intro fnd hfnd
        exact cspecE2E_ret (especE2E_opFree rfl (by
          rcases fnd with _ | r0
          · intro _ h; nomatch h
          · intro _ hrk; cases hrk; exact (hfnd r0 rfl).2.2.2.2.2.2))
  · omega

private theorem cspecE2E_recordRespCFuel (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {stE : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)} {rE : E2EExpr ℓ MP Γ (e2eRespEntryTy ℓ S)}
    {Bst : ℕ}
    (hst : ESpecE2E ℓ w MP hWin qcs stE ρ
      (fun st => ∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie) Bst)
    (hr : OpFreeExpr (liftE2EExpr (Pt := Pt) rE) = true)
    (hrL : RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) rE).eval ρ)) :
    CSpecE2E ℓ w MP hWin qcs (recordRespCFuel (H0 ℓ MP) nFuel stE rE) ρ (fun _ => True)
      (Bst + 10430000 * min nFuel S.N_send_tot + 250000) := by
  dsimp only [recordRespCFuel]
  apply cspecE2E_leT
  · apply cspecE2E_letV
    · exact especE2E_pairConj hst (especE2E_opFree hr hrL)
    · rintro _ ⟨hs1, hr1⟩
      apply cspecE2E_bindV
      · apply cspecE2E_findMV (min nFuel S.N_send_tot) (Q := fun _ => True) (Bp := 10430000)
        · exact especE2E_opFree_list rfl hs1
        · exact fun _ hxs s hs0 => cspecE2E_partnerC hPq rfl (hxs s (List.mem_of_mem_take hs0)) rfl hr1
        · exact fun _ _ => ⟨trivial, fun _ _ => trivial⟩
      · intro _ _
        apply cspecE2E_bindV
        · apply cspecE2E_caseOptV_max
          · exact ofT
          · exact fun _ => cspecE2E_leT cspecE2E_sDrKey96C le_rfl
          · exact fun _ _ => retOF0
        · exact fun _ _ => retOF0
  · omega

private theorem cspecE2E_acceptKeysC (hPq : PqxdhCodecOK MP hWin qcs)
    {ikBSk spkBSk : E2EExpr ℓ MP Γ (EPB 32)} {opkBSk? : E2EExpr ℓ MP Γ (.opt (EPB 32))}
    {pqspkBSk : E2EExpr ℓ MP Γ (EPB 3168)} {tp rp : E2EExpr ℓ MP Γ .bool}
    {hdrE : E2EExpr ℓ MP Γ EHdrT} {L : ℕ}
    (h1 : OpFreeExpr (liftE2EExpr (Pt := Pt) ikBSk) = true)
    (h1L : ((liftE2EExpr (Pt := Pt) ikBSk).eval ρ).length ≤ 32)
    (h2 : OpFreeExpr (liftE2EExpr (Pt := Pt) spkBSk) = true)
    (h2L : ((liftE2EExpr (Pt := Pt) spkBSk).eval ρ).length ≤ 32)
    (h3 : OpFreeExpr (liftE2EExpr (Pt := Pt) opkBSk?) = true)
    (h3L : ∀ sk ∈ (liftE2EExpr (Pt := Pt) opkBSk?).eval ρ, sk.length ≤ 32)
    (h4 : OpFreeExpr (liftE2EExpr (Pt := Pt) pqspkBSk) = true)
    (h4L : ((liftE2EExpr (Pt := Pt) pqspkBSk).eval ρ).length ≤ 3168)
    (h5 : OpFreeExpr (liftE2EExpr (Pt := Pt) tp) = true)
    (h6 : OpFreeExpr (liftE2EExpr (Pt := Pt) rp) = true)
    (h7 : OpFreeExpr (liftE2EExpr (Pt := Pt) hdrE) = true)
    (h7Ik : ((liftE2EExpr (Pt := Pt) hdrE).eval ρ).1.length ≤ 32)
    (h7Ek : ((liftE2EExpr (Pt := Pt) hdrE).eval ρ).2.1.length ≤ 32)
    (h7Ct : 9 * ((liftE2EExpr (Pt := Pt) hdrE).eval ρ).2.2.2.2.2.length ≤ L) :
    CSpecE2E ℓ w MP hWin qcs
      (acceptKeysC (H0 ℓ MP) ikBSk spkBSk opkBSk? pqspkBSk tp rp hdrE)
      ρ (fun out => ∀ dk ∈ out, DrKeyShort (ℓ := ℓ) (Pt := Pt) dk)
      (110 * L + 275000000) := by
  let tInp := liftTy (ℓ := ℓ) (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.accInpTy ℓ)
  dsimp only [acceptKeysC, H0, mkStepAPqxdhHooks]
  apply cspecE2E_le
  · apply cspecE2E_letV_of
      (Qa := fun (inp : tInp.denote) =>
        inp.1.length ≤ 32 ∧ inp.2.1.length ≤ 32 ∧ (∀ sk ∈ inp.2.2.1, sk.length ≤ 32) ∧
        inp.2.2.2.1.length ≤ 3168 ∧ inp.2.2.2.2.2.2.1.length ≤ 32 ∧
        inp.2.2.2.2.2.2.2.1.length ≤ 32 ∧ 9 * inp.2.2.2.2.2.2.2.2.2.2.2.length ≤ L)
    · dsimp only [OpFreeExpr, liftE2EExpr]; rw [h1, h2, h3, h4, h5, h6, h7]; rfl
    · exact ⟨h1L, h2L, h3L, h4L, h7Ik, h7Ek, h7Ct⟩
    · rintro inp ⟨hikB, hspkB, hopkB, hpqB, hikA, hekA, hct⟩
      apply cspecE2E_ite_zero_left
      · exact especE2E_notT (especE2E_andT ofT (especE2E_andT ofT (especE2E_andT
          (especE2E_eqNT (especE2E_pbytesLen_wire 32 (by decide) (L := 288) (P0 := fun _ => True)
            (especE2E_opFree rfl ⟨by change 9 * inp.2.2.2.2.2.2.1.length ≤ 288; omega, trivial⟩)) ofT)
          (especE2E_eqNT (especE2E_pbytesLen_wire 32 (by decide) (L := 288) (P0 := fun _ => True)
            (especE2E_opFree rfl ⟨by change 9 * inp.2.2.2.2.2.2.2.1.length ≤ 288; omega, trivial⟩)) ofT))))
      · exact fun _ => retNone0
      · intro _
        apply cspecE2E_bindV; · exact cspecE2E_callPrim_isCanonical hPq (especE2E_opFree rfl hekA)
        intro _ _
        apply cspecE2E_ite_of_zero_left; · rfl
        · exact retNone0
        apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519 hPq (especE2E_opFree rfl ⟨hspkB, hikA⟩)
        intro _ hdh1
        apply cspecE2E_ite_zero_left; · exact especE2E_notT (especE2E_dhNonZeroE ofT)
        · exact fun _ => retNone0
        intro _
        apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519 hPq (especE2E_opFree rfl ⟨hikB, hekA⟩)
        intro _ hdh2
        apply cspecE2E_ite_zero_left; · exact especE2E_notT (especE2E_dhNonZeroE ofT)
        · exact fun _ => retNone0
        intro _
        apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519 hPq (especE2E_opFree rfl ⟨hspkB, hekA⟩)
        intro _ hdh3
        apply cspecE2E_ite_zero_left; · exact especE2E_notT (especE2E_dhNonZeroE ofT)
        · exact fun _ => retNone0
        intro _
        apply cspecE2E_bindV
          (Qa := fun (out : Option (Option SignalPqxdh.Bytes)) => ∀ o ∈ out, ∀ d ∈ o, d.length ≤ 32)
        · apply cspecE2E_caseOptV_of_zero_left; · rfl
          · exact fun _ _ => trivial
          · apply cspecE2E_caseOptV_of_zero_left; · rfl
            · exact fun _ _ => trivial
            · exact cspecE2E_ret (especE2E_opFree rfl fun _ ho => by cases ho; intro _ hd; nomatch hd)
            · exact fun _ _ => retNone0
          · intro _ _
            apply cspecE2E_caseOptV_of_zero_left; · rfl
            · exact hopkB
            · exact retNone0
            · intro _ hosk
              apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519 hPq (especE2E_opFree rfl ⟨hosk, hekA⟩)
              intro _ hdh4
              exact cspecE2E_ret (especE2E_opFree rfl fun _ ho => by
                cases ho; intro _ hd; cases hd; exact hdh4)
        · intro _ hdh4Opt
          apply cspecE2E_caseOptV_of_zero_left; · rfl
          · exact hdh4Opt
          · exact retNone0
          · intro _ hdh4?
            apply cspecE2E_ite_zero_left; · exact especE2E_notT (especE2E_dhOptNonZeroE ofT)
            · exact fun _ => retNone0
            intro _
            apply cspecE2E_ite_zero_left
            · exact especE2E_notT (especE2E_eqNT (especE2E_pbytesLen_wire 1568 (by decide) (L := L)
                (P0 := fun _ => True) (especE2E_opFree rfl ⟨hct, trivial⟩)) ofT)
            · exact fun _ => retNone0
            · intro _
              apply cspecE2E_bindV; · exact cspecE2E_callPrim_kemDecaps hPq (L := L) (especE2E_opFree rfl ⟨hpqB, hct⟩)
              intro _ hss?
              apply cspecE2E_caseOptV_of_zero_left; · rfl
              · exact hss?
              · exact retNone0
              · intro _ hss
                apply cspecE2E_bindV
                · exact cspecE2E_callPrim_hkdfDerive96 hPq (L := 1728)
                    (especE2E_mono (especE2E_buildSecretsE rfl hdh1 rfl hdh2 rfl hdh3 rfl hdh4? rfl hss)
                      (fun _ hy => by omega) le_rfl)
                · intro _ hdk
                  exact cspecE2E_ret (especE2E_opFree rfl fun _ hd => by cases hd; exact hdk)
  · omega

/-! ### `kiQueryOkE` Dynamic Bound -/

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem kqAsInitiateOPK_ik_short (kq : KeyIndQuery S)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq))) :
    ∀ uib ∈ (liftE2EExpr (Pt := Pt)
        (kqAsInitiateOPK? (.var .zero : E2EExpr ℓ MP [EKiQT S] (EKiQT S)))).eval
      (.cons (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil),
      uib.2.2.1.length ≤ 32 := by
  cases kq with
  | initiateOPK u i bnd =>
      intro _ huib
      dsimp only [kqAsInitiateOPK?, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?, sumRight?,
        liftE2EExpr, liftVar, Expr.v0, Expr.eval, Env.get, keyIndQenc, bundleV] at huib
      cases huib; exact hb32.1.le
  | _ =>
      intro _ huib
      dsimp only [kqAsInitiateOPK?, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?, sumRight?,
        liftE2EExpr, liftVar, Expr.v0, Expr.eval, Env.get, keyIndQenc] at huib
      nomatch huib

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem kqAsInitiateNoOPK_ik_short (kq : KeyIndQuery S)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq))) :
    ∀ uib ∈ (liftE2EExpr (Pt := Pt)
        (kqAsInitiateNoOPK? (.var .zero : E2EExpr ℓ MP [EKiQT S] (EKiQT S)))).eval
      (.cons (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil),
      uib.2.2.1.length ≤ 32 := by
  cases kq with
  | initiateNoOPK u i bnd =>
      intro _ huib
      dsimp only [kqAsInitiateNoOPK?, kqR5, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?,
        sumRight?, liftE2EExpr, liftVar, Expr.v0, Expr.eval, Env.get, keyIndQenc, bundleV] at huib
      cases huib; exact hb32.1.le
  | _ =>
      intro _ huib
      dsimp only [kqAsInitiateNoOPK?, kqR5, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?,
        sumRight?, liftE2EExpr, liftVar, Expr.v0, Expr.eval, Env.get, keyIndQenc] at huib
      nomatch huib

private theorem especE2E_bhDrvAcceptIkOkE (nPrins : ℕ)
    {dsE : E2EExpr ℓ MP Γ (e2eMirrorBaseTy S ℓ)} {hdrE : E2EExpr ℓ MP Γ EHdrT}
    (hds : OpFreeExpr (liftE2EExpr (Pt := Pt) dsE) = true)
    (hmb : ∀ e ∈ ((liftE2EExpr (Pt := Pt) dsE).eval ρ).1, e.2.length ≤ 32)
    (hhdr : OpFreeExpr (liftE2EExpr (Pt := Pt) hdrE) = true) :
    ESpecE2E ℓ w MP hWin qcs (bhDrvAcceptIkOkE nPrins dsE hdrE) ρ
      (fun _ => True) (3500 * nPrins) := by
  let tMP := (liftTy (ℓ := ℓ) (Pt := Pt) (e2eMirrorPrinEntryTy S)).denote
  dsimp only [bhDrvAcceptIkOkE]
  apply especE2E_leT
  · apply especE2E_eLet_of
      (Qa := fun (p : List tMP × SignalPqxdh.Bytes) => ∀ e ∈ p.1, e.2.length ≤ 32)
    · dsimp only [mbPrins, hdrIkA, liftE2EExpr, OpFreeExpr]; rw [hds, hhdr]; rfl
    · exact hmb
    · intro _ hp
      exact especE2E_eAny_of nPrins 3500 rfl hp fun _ he =>
        especE2E_leT (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
          (especE2E_opFree rfl he) ofT) (by omega)
  · omega

private theorem especE2E_bhDrvInitiateIkOkE (hPq : PqxdhCodecOK MP hWin qcs) (nPrins : ℕ)
    {dsE : E2EExpr ℓ MP Γ (e2eMirrorBaseTy S ℓ)} {bndE : E2EExpr ℓ MP Γ EBundleT}
    (hds : OpFreeExpr (liftE2EExpr (Pt := Pt) dsE) = true)
    (hmb : ∀ e ∈ ((liftE2EExpr (Pt := Pt) dsE).eval ρ).1, e.2.length ≤ 32)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true)
    (hbIk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).1.length ≤ 32) :
    ESpecE2E ℓ w MP hWin qcs (bhDrvInitiateIkOkE nPrins dsE bndE) ρ
      (fun _ => True) (1307000 * nPrins + 1300000) := by
  let tMP := (liftTy (ℓ := ℓ) (Pt := Pt) (e2eMirrorPrinEntryTy S)).denote
  dsimp only [bhDrvInitiateIkOkE]
  apply especE2E_leT
  · apply especE2E_eLet
    · exact especE2E_pairConj
        (especE2E_opFree (e := mbPrins dsE) (Q := fun (xs : List tMP) => ∀ e ∈ xs, e.2.length ≤ 32) hds hmb)
        (especE2E_pairConj
          (especE2E_opFree (e := bndIkB bndE) (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) hbnd hbIk)
          (especE2E_pow8 hPq (especE2E_opFree (e := bndIkB bndE) hbnd hbIk)))
    · rintro _ ⟨hp1, _, _⟩
      apply especE2E_notT
      exact especE2E_eAny_of nPrins 1307000 rfl hp1 fun _ he =>
        especE2E_leT (especE2E_andT
          (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
            (especE2E_pow8 hPq (especE2E_opFree rfl he)) ofT)
          (especE2E_notT (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
            (especE2E_opFree rfl he) ofT))) (by omega)
  · omega

private theorem especE2E_bhNoOpkRespPromotedE (hS : SetupFits32 S) (nInst : ℕ)
    {metaE : E2EExpr ℓ MP Γ (.list (e2eInstMetaTy S ℓ))} {uE : E2EExpr ℓ MP Γ (EFinT S.N_id)}
    (hm : OpFreeExpr (liftE2EExpr (Pt := Pt) metaE) = true)
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true) :
    ESpecE2E ℓ w MP hWin qcs (bhNoOpkRespPromotedE nInst metaE uE) ρ
      (fun _ => True) (10000 * nInst) := by
  dsimp only [bhNoOpkRespPromotedE]
  apply especE2E_leT
  · apply especE2E_eLet_of (Qa := fun _ => True)
    · dsimp only [liftE2EExpr, OpFreeExpr]; rw [hm, hu]; rfl
    · exact trivial
    · intro _ _
      exact especE2E_eAny_of nInst 10000 rfl (fun _ _ => trivial) fun _ _ =>
        especE2E_leT (especE2E_andT
          (especE2E_eCaseOpt_of_zero_left rfl (fun _ _ => trivial) ofT fun _ _ => especE2E_finEq hS.1 ofT)
          ofT) (by omega)
  · omega

private theorem especE2E_bhOpkRespPromotedE (hS : SetupFits32 S) (nInst : ℕ)
    {metaE : E2EExpr ℓ MP Γ (.list (e2eInstMetaTy S ℓ))}
    {uE : E2EExpr ℓ MP Γ (EFinT S.N_id)} {jE : E2EExpr ℓ MP Γ (EFinT S.N_recv)}
    {oE : E2EExpr ℓ MP Γ (EFinT S.N_opk)}
    (hm : OpFreeExpr (liftE2EExpr (Pt := Pt) metaE) = true)
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true)
    (hj : OpFreeExpr (liftE2EExpr (Pt := Pt) jE) = true)
    (ho : OpFreeExpr (liftE2EExpr (Pt := Pt) oE) = true) :
    ESpecE2E ℓ w MP hWin qcs (bhOpkRespPromotedE nInst metaE uE jE oE) ρ
      (fun _ => True) (76000 * nInst + 5000) := by
  dsimp only [bhOpkRespPromotedE]
  apply especE2E_leT
  · apply especE2E_eLet
    · exact especE2E_pairT (especE2E_opFree_true hm) (especE2E_pairT (especE2E_opFree_true hu)
        (especE2E_pairT (especE2E_opFree_true hj) (especE2E_finVal hS.2.2.1 (especE2E_opFree_true ho))))
    · intro _ _
      exact especE2E_eAny_of nInst 76000 rfl (fun _ _ => trivial) fun _ _ =>
        especE2E_leT (especE2E_andT
          (especE2E_andT
            (especE2E_eCaseOpt_of_zero_left rfl (fun _ _ => trivial) ofT fun _ _ => especE2E_finEq hS.1 ofT)
            (especE2E_eCaseOpt_of_zero_left rfl (fun _ _ => trivial) ofT fun _ _ => especE2E_finEq hS.2.1 ofT))
          (especE2E_eCaseOpt_of_zero_left rfl (fun _ _ => trivial) ofT fun _ _ =>
            especE2E_eqNT (especE2E_pu32ToNat ofT) ofT)) (by omega)
  · omega

private theorem especE2E_kiQueryOkE (hS : SetupFits32 S)
    (hPq : PqxdhCodecOK MP hWin qcs) (nPrins nInst : ℕ)
    (σv : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote)
    (kq : KeyIndQuery S)
    (hmb : ∀ e ∈ σv.1.1, e.2.length ≤ 32)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq))) :
    ESpecE2E ℓ w MP hWin qcs
      (kiQueryOkE nPrins nInst (.fst (.var .zero)) (.snd (.var .zero)))
      (Env.cons (σv, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil :
        Env (liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (EKiQT S)]))
      (fun _ => True) (1307000 * nPrins + 76000 * nInst + 1305000) := by
  let τ0 : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (EKiQT S)
  let τ1 : Ty (e2eSig ℓ) := .prod (e2eMirrorBaseTy S ℓ) (EKiQT S)
  have hOpk := kqAsInitiateOPK_ik_short (Pt := Pt) (MP := MP) kq hb32
  have hNoOpk := kqAsInitiateNoOPK_ik_short (Pt := Pt) (MP := MP) kq hb32
  dsimp only [kiQueryOkE, bhDrvKiQueryOkE]
  apply especE2E_leT
  · apply especE2E_eLet_of
      (Qa := fun (p : (liftTy (Pt := Pt) τ0).denote) =>
        (∀ e ∈ p.1.1.1, e.2.length ≤ 32) ∧ p.2 = keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)
    · rfl
    · exact ⟨hmb, rfl⟩
    · rintro _ ⟨hpMb, hpKq⟩
      apply especE2E_andT
      · apply especE2E_eLet_of
          (Qa := fun (dq : (liftTy (Pt := Pt) τ1).denote) =>
            (∀ e ∈ dq.1.1, e.2.length ≤ 32) ∧ dq.2 = keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)
        · rfl
        · exact ⟨hpMb, hpKq⟩
        · rintro _ ⟨hdqMb, hdqKq⟩
          apply especE2E_iteT
          · exact ofT
          · exact ofT
          · apply especE2E_eCaseOpt_max
            · exact especE2E_opFree_mem rfl (by
                dsimp only [kqAsInitiateOPK?, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?,
                  sumRight?, Expr.v0]; ev_dsimp; rw [hdqKq]; exact hOpk)
            · intro _
              apply especE2E_eCaseOpt_max
              · exact especE2E_opFree_mem rfl (by
                  dsimp only [kqAsInitiateNoOPK?, kqR5, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?,
                    sumRight?, Expr.v0]; ev_dsimp; rw [hdqKq]; exact hNoOpk)
              · intro _
                exact especE2E_eCaseOpt_of_zero_left rfl (fun _ _ => trivial) ofT fun _ _ =>
                  especE2E_bhDrvAcceptIkOkE nPrins rfl (by ev_dsimp; exact hdqMb) rfl
              · intro uib huib
                exact especE2E_andT ofT (especE2E_bhDrvInitiateIkOkE hPq nPrins rfl
                  (by ev_dsimp; exact hdqMb) rfl (by ev_dsimp; exact huib uib rfl))
            · intro uib huib
              exact especE2E_andT ofT (especE2E_bhDrvInitiateIkOkE hPq nPrins rfl
                (by ev_dsimp; exact hdqMb) rfl (by ev_dsimp; exact huib uib rfl))
      · apply especE2E_eCaseOpt_max
        · exact ofT
        · intro _
          exact especE2E_eCaseOpt_of_zero_left rfl (fun _ _ => trivial) ofT fun _ _ =>
            especE2E_notT (especE2E_bhOpkRespPromotedE hS nInst rfl rfl rfl rfl)
        · exact fun _ _ => especE2E_notT (especE2E_bhNoOpkRespPromotedE hS nInst rfl rfl)
  · omega

end SharedHelpers

/-! ## §3. Per-Branch `CSpecE2E` Bounds for All 14 `pqxdh1KeyRealBodyClampedG` Arms -/

section BranchSpecs

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}

section BranchPriv
variable {S : Setup} {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

private theorem especE2E_rBundleE
    {bE : E2EExpr ℓ MP Γ
    EBundleT}
    {Bb : ℕ}
    (hb : ESpecE2E ℓ w MP hWin qcs bE ρ (fun _ => True) Bb) :
    ESpecE2E ℓ w MP hWin qcs (rBundleE bE) ρ (fun _ => True) Bb := by
  dsimp only [rBundleE]
  exact especE2E_inrT (especE2E_inrT (especE2E_inrT (especE2E_inrT (especE2E_inlT hb))))

private theorem cspecE2E_initPrin1KeyBFuel (hS : SetupFits32 S)
    (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr ℓ MP Γ (EFinT S.N_id))
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true) :
    CSpecE2E ℓ w MP hWin qcs
      (initPrin1KeyBFuel (H0 ℓ MP) nFuel stV uE) ρ (fun _ => True) 40000000 := by
  dsimp only [initPrin1KeyBFuel, finValE]
  apply cspecE2E_leT
  · apply cspecE2E_letV
    · exact especE2E_finVal hS.1 (especE2E_opFree_true hu)
    · intro _ _
      apply cspecE2E_ite_of_zero_left; · rfl
      · exact retOF0
      apply cspecE2E_bindV; · exact cspecE2E_sBytes32C
      intro _ hsec
      apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519Base hPq (especE2E_opFree rfl hsec)
      exact fun _ _ => retOF0
  · omega

private theorem cspecE2E_corruptBFuel (hS : SetupFits32 S) (nFuel : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr ℓ MP Γ (EFinT S.N_id))
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true) :
    CSpecE2E ℓ w MP hWin qcs
      (corruptBFuel (H0 ℓ MP) nFuel stV uE) ρ (fun _ => True) 10000 := by
  dsimp only [corruptBFuel, finValE]
  apply cspecE2E_leT
  · apply cspecE2E_letV
    · exact especE2E_finVal hS.1 (especE2E_opFree_true hu)
    · intro _ _
      exact cspecE2E_caseOptV_of_zero_left rfl (fun _ _ => trivial) retOF0 fun _ _ => retOF0
  · omega

private theorem cspecE2E_genSpkBFuel (hS : SetupFits32 S)
    (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : E2EExpr ℓ MP Γ (EFinT S.N_id)) (jE : E2EExpr ℓ MP Γ (EFinT S.N_recv))
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true)
    (hj : OpFreeExpr (liftE2EExpr (Pt := Pt) jE) = true) :
    CSpecE2E ℓ w MP hWin qcs
      (genSpkBFuel (H0 ℓ MP) nFuel stV uE jE) ρ (fun _ => True) 200000000 := by
  dsimp only [genSpkBFuel, finValE, H0, mkStepAPqxdhHooks]
  apply cspecE2E_leT
  · apply cspecE2E_letV
    · exact especE2E_pair (Q := fun p => p.2 < 2 ^ 32)
        (especE2E_finVal hS.1 (especE2E_opFree_true hu))
        (especE2E_finVal hS.2.1 (especE2E_opFree_true hj)) fun _ _ _ h2 => h2
    · intro _ huj
      apply cspecE2E_ite_of_zero_left; · rfl
      · exact retOF0
      apply cspecE2E_caseOptV_zero_left
      · exact especE2E_eFind_mem (min nFuel S.N_id) 0 rfl
          (by dsimp only [stPrin]; ev_dsimp; exact fun e he => (hstInv.prin e he).2.2.1)
          fun _ _ => ofT
      · exact fun _ => retOF0
      · intro uFound huFound
        have hsecSign : uFound.2.2.2.1.length ≤ 32 := huFound uFound rfl
        apply cspecE2E_bindV; · exact cspecE2E_sBytes32C
        intro _ hspkSk
        apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519Base hPq (especE2E_opFree rfl hspkSk)
        intro _ hspkPk
        apply cspecE2E_bindV; · exact cspecE2E_sRandom64C
        intro _ hrSpk
        apply cspecE2E_bindV
        · exact cspecE2E_callPrim_sigSign hPq
            (especE2E_pair
              (especE2E_opFree (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) rfl
                (by dsimp only [peSecSign]; ev_dsimp; exact hsecSign))
              (especE2E_pairConj
                (especE2E_mono (Q' := fun (y : SignalPqxdh.Bytes) => y.length ≤ 1569)
                  (especE2E_encECWideE (especE2E_opFree rfl (by ev_dsimp; exact hspkPk)))
                  (fun _ hy => by omega) le_rfl)
                (especE2E_opFree (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 64) rfl
                  (by ev_dsimp; exact hrSpk)))
              fun _ _ a b => ⟨a, b.1, b.2⟩)
        · intro _ _
          apply cspecE2E_bindV; · exact cspecE2E_sKemKeyGenC hPq
          intro _ hpqKp
          apply cspecE2E_bindV; · exact cspecE2E_sRandom64C
          intro _ hrPq
          apply cspecE2E_bindV
          · exact cspecE2E_callPrim_sigSign hPq
              (especE2E_pair
                (especE2E_opFree (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) rfl
                  (by dsimp only [peSecSign]; ev_dsimp; exact hsecSign))
                (especE2E_pairConj
                  (especE2E_encKEME_short (especE2E_opFree rfl (by ev_dsimp; exact hpqKp.1)))
                  (especE2E_opFree (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 64) rfl
                    (by ev_dsimp; exact hrPq)))
                fun _ _ a b => ⟨a, b.1, b.2⟩)
          · intro _ _
            exact cspecE2E_ret (especE2E_pairT (especE2E_rBundleE
              (especE2E_pairT ofT (especE2E_pairT (especE2E_pu32OfNat (especE2E_opFree rfl huj))
                (especE2E_pairT ofT (especE2E_pairT ofT (especE2E_pairT ofT
                  (especE2E_pairT (especE2E_pu32OfNat (especE2E_opFree rfl huj)) ofT))))))) ofT)
  · omega

private theorem cspecE2E_genOpkBFuel (hS : SetupFits32 S)
    (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : E2EExpr ℓ MP Γ (EFinT S.N_id)) (jE : E2EExpr ℓ MP Γ (EFinT S.N_recv))
    (oE : E2EExpr ℓ MP Γ (EFinT S.N_opk))
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true)
    (hj : OpFreeExpr (liftE2EExpr (Pt := Pt) jE) = true)
    (ho : OpFreeExpr (liftE2EExpr (Pt := Pt) oE) = true) :
    CSpecE2E ℓ w MP hWin qcs
      (genOpkBFuel (H0 ℓ MP) nFuel stV uE jE oE) ρ (fun _ => True) 40000000 := by
  dsimp only [genOpkBFuel, finValE]
  apply cspecE2E_leT
  · apply cspecE2E_letV
    · exact especE2E_pairT (especE2E_finVal hS.1 (especE2E_opFree_true hu))
        (especE2E_pairT (especE2E_finVal hS.2.1 (especE2E_opFree_true hj))
          (especE2E_finVal hS.2.2.1 (especE2E_opFree_true ho)))
    · intro _ _
      apply cspecE2E_ite_of_zero_left; · rfl
      · exact retOF0
      apply cspecE2E_bindV; · exact cspecE2E_sBytes32C
      intro _ hopkSk
      apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519Base hPq (especE2E_opFree rfl hopkSk)
      exact fun _ _ => retOF0
  · omega

private theorem cspecE2E_initiateCFuel (hS : SetupFits32 S)
    (hPq : PqxdhCodecOK MP hWin qcs) (nFuel L : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sidE : E2EExpr ℓ MP Γ (ESidT S))
    (uE : E2EExpr ℓ MP Γ (EFinT S.N_id)) (bndE : E2EExpr ℓ MP Γ EBundleT)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
    (hsid : OpFreeExpr (liftE2EExpr (Pt := Pt) sidE) = true)
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true)
    (hbIk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).1.length ≤ 32)
    (hbSpk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.1.length ≤ 32)
    (hbOpk : ∀ o ∈ ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.1, o.2.length ≤ 32)
    (hbWire : 9 * ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.1.length +
      9 * ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.2.2.1.length +
      9 * ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.2.2.2.length ≤ L) :
    CSpecE2E ℓ w MP hWin qcs
      (initiateCFuel (H0 ℓ MP) nFuel stV sidE uE bndE) ρ (fun _ => True)
      (6517500 * min nFuel S.N_id + 2610500 * min nFuel S.N_spk_tot +
        2607000 * min nFuel S.N_opk_tot + 120000 * min nFuel S.N_send_tot +
        10430000 * min nFuel S.N_recv_tot + 3910500 * nFuel + 306 * L + 400000000) := by
  let BndDen := SignalPqxdh.Bytes × UInt32 × SignalPqxdh.Bytes × SignalPqxdh.Bytes ×
    Option (UInt32 × SignalPqxdh.Bytes) × UInt32 × SignalPqxdh.Bytes × SignalPqxdh.Bytes
  let BndOk : BndDen → Prop := fun b =>
    b.1.length ≤ 32 ∧ b.2.2.1.length ≤ 32 ∧ (∀ o ∈ b.2.2.2.2.1, o.2.length ≤ 32) ∧
    9 * b.2.2.2.1.length + 9 * b.2.2.2.2.2.2.1.length + 9 * b.2.2.2.2.2.2.2.length ≤ L
  dsimp only [initiateCFuel]
  apply cspecE2E_leT
  · apply cspecE2E_letV
      (Qa := fun (sub : (liftTy (ℓ := ℓ) (Pt := Pt) (ESidT S)).denote × ℕ × BndDen) => BndOk sub.2.2)
    · exact especE2E_pair (especE2E_opFree_true hsid)
        (especE2E_pair (Q := fun (p : ℕ × BndDen) => BndOk p.2)
          (especE2E_finValH0 hS.1 (especE2E_opFree_true hu))
          (especE2E_opFree (Q := BndOk) hbnd ⟨hbIk, hbSpk, hbOpk, hbWire⟩)
          fun _ _ _ h => h) fun _ _ _ h => h
    · rintro sub ⟨hsIk, hsSpk, hsOpk, hsWire⟩
      apply cspecE2E_ite_zero_left
      · exact especE2E_eAny_of (min nFuel S.N_send_tot) 120000 rfl (fun _ _ => trivial)
          fun _ _ => especE2E_sidEqE hS rfl rfl
      · exact fun _ => retOF0
      · intro _
        apply cspecE2E_caseOptV_zero_left
        · exact especE2E_eFind_mem (min nFuel S.N_id) 0 rfl
            (P := fun (e : (liftTy (Pt := Pt) (.prod .nat e2ePrincipalEntryTy)).denote) =>
              e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32)
            (by dsimp only [stPrin]; ev_dsimp; exact fun e he => ⟨(hstInv.prin e he).1, (hstInv.prin e he).2.1⟩)
            fun _ _ => ofT
        · exact fun _ => retOF0
        · intro uFound huFound
          have huSec0 : uFound.2.1.length ≤ 32 := (huFound uFound rfl).1
          have huIkPk : uFound.2.2.1.length ≤ 32 := (huFound uFound rfl).2
          apply cspecE2E_bindV
          · exact cspecE2E_koskBundleOkCFuel hPq nFuel rfl hstInv rfl hsIk hsSpk hsOpk
          · intro _ _
            apply cspecE2E_ite_of_zero_left; · rfl
            · exact retOF0
            apply cspecE2E_bindV; · exact cspecE2E_sBytes32C
            intro _ hekASk
            apply cspecE2E_bindV; · exact cspecE2E_sBytes32C
            intro _ hkemCoins
            apply cspecE2E_bindV
            · exact cspecE2E_resolveSigPkCFuel (S := S) hPq nFuel rfl
                (fun e he => (hstInv.prin e he).2.1) (fun e he => (hstInv.prin e he).2.2.2) rfl hsIk
            · intro _ hsigPkB
              apply cspecE2E_le (B' := 3910500 * min nFuel S.N_id + 1307000 * min nFuel S.N_spk_tot +
                1303500 * min nFuel S.N_opk_tot + 10430000 * min nFuel S.N_recv_tot + 306 * L + 361000000)
              · apply cspecE2E_bindV
                · exact cspecE2E_callPrim_sigVerify hPq (L := L + 297)
                    (especE2E_pair
                      (especE2E_opFree (Q := fun (z : SignalPqxdh.Bytes) => z.length ≤ 32) rfl
                        (by ev_dsimp; exact hsigPkB))
                      (especE2E_pair
                        (Q := fun (p : SignalPqxdh.Bytes × SignalPqxdh.Bytes) =>
                          9 * p.1.length + 9 * p.2.length ≤ L + 297)
                        (especE2E_encECWideE (especE2E_opFree rfl (by dsimp only [bndSpkB]; ev_dsimp; exact hsSpk)))
                        (especE2E_opFree (Q := fun (z : SignalPqxdh.Bytes) => 9 * z.length ≤ L) rfl
                          (by dsimp only [bndSpkSig]; ev_dsimp; omega))
                        fun _ _ h1 h2 => by dsimp only; omega)
                      fun _ _ a b => ⟨a, b⟩)
                · intro _ _
                  apply cspecE2E_bindV
                  · apply cspecE2E_callPrim_sigVerify hPq (L := L + 9)
                    apply especE2E_pair
                    · exact especE2E_opFree (Q := fun (z : SignalPqxdh.Bytes) => z.length ≤ 32) rfl
                        (by ev_dsimp; exact hsigPkB)
                    · show ESpecE2E ℓ w MP hWin qcs
                        (.pair (encKEME (H0 ℓ MP) (bndPqB (v Var.zero).snd.snd))
                          (bndPqSig (v Var.zero).snd.snd)) _
                        (fun (p : SignalPqxdh.Bytes × SignalPqxdh.Bytes) =>
                          9 * p.1.length + 9 * p.2.length ≤ L + 9) (12 * L + 2600000 + 0)
                      apply especE2E_pair
                      · apply especE2E_le (B' := 12 * L + 2600000)
                        · apply especE2E_encKEME_wire (L := 9 * sub.2.2.2.2.2.2.2.2.1.length)
                          apply especE2E_opFree
                          · rfl
                          · dsimp only [bndPqB]; ev_dsimp; exact le_rfl
                        · omega
                      · exact especE2E_opFree
                          (Q := fun (z : SignalPqxdh.Bytes) =>
                            9 * z.length ≤ 9 * sub.2.2.2.2.2.2.2.2.2.length)
                          rfl (by dsimp only [bndPqSig]; ev_dsimp; exact le_rfl)
                      · exact fun _ _ h1 h2 => by dsimp only; omega
                    · exact fun _ _ a b => ⟨a, b⟩
                  · intro _ _
                    apply cspecE2E_ite_of_zero_left; · rfl
                    · exact retOF0
                    apply cspecE2E_bindV
                    · exact cspecE2E_callPrim_kemEncaps hPq (L := L)
                        (especE2E_opFree rfl (by dsimp only [bndPqB]; ev_dsimp; exact ⟨by omega, hkemCoins⟩))
                    · intro _ henc?
                      apply cspecE2E_caseOptV_of_zero_left; · rfl
                      · exact henc?
                      · exact retOF0
                      · rintro _ ⟨hsc1, hsc2⟩
                        apply cspecE2E_le (B' := 3910500 * min nFuel S.N_id +
                          1307000 * min nFuel S.N_spk_tot + 1303500 * min nFuel S.N_opk_tot +
                          10430000 * min nFuel S.N_recv_tot + 237000000)
                        · apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519Base hPq (especE2E_opFree rfl hekASk)
                          intro _ hekAPk
                          apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519 hPq (especE2E_opFree rfl ⟨huSec0, hsSpk⟩)
                          intro _ hdh1
                          apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519 hPq (especE2E_opFree rfl ⟨hekASk, hsIk⟩)
                          intro _ hdh2
                          apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519 hPq (especE2E_opFree rfl ⟨hekASk, hsSpk⟩)
                          intro _ hdh3
                          apply cspecE2E_bindV
                            (Qa := fun (o : Option SignalPqxdh.Bytes) => ∀ d ∈ o, d.length ≤ 32)
                          · apply cspecE2E_caseOptV_of_zero_left; · rfl
                            · exact hsOpk
                            · exact retNone0
                            · intro _ hopk1
                              apply cspecE2E_bindV; · exact cspecE2E_callPrim_x25519 hPq (especE2E_opFree rfl ⟨hekASk, hopk1⟩)
                              intro _ hd
                              exact cspecE2E_ret (especE2E_opFree rfl fun _ hu => by cases hu; exact hd)
                          · intro _ hdh4?
                            apply cspecE2E_bindV
                            · exact cspecE2E_callPrim_hkdfDerive96 hPq (L := 1728)
                                (especE2E_mono (especE2E_buildSecretsE rfl hdh1 rfl hdh2 rfl hdh3 rfl hdh4? rfl hsc1)
                                  (fun _ hy => by omega) le_rfl)
                            · intro _ hdrKeyReal
                              apply cspecE2E_bindV
                              · exact cspecE2E_honestPeerCFuel (S := S) hPq nFuel rfl
                                  (fun e he => (hstInv.prin e he).2.1) rfl hsIk
                              · intro _ _
                                apply cspecE2E_bindV
                                · exact cspecE2E_checkProvCFuel hPq nFuel rfl hstInv rfl hsIk hsSpk hsOpk
                                · intro _ _
                                  apply cspecE2E_letV_of
                                    (Qa := fun (hdrOut : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
                                      HdrShort (ℓ := ℓ) (Pt := Pt) hdrOut)
                                  · rfl
                                  · exact ⟨huIkPk, hekAPk, hsc2⟩
                                  · intro _ hhdrOut
                                    apply cspecE2E_letV_of
                                      (Qa := fun (sessV : (liftTy (Pt := Pt) (e2eInitiatorEntryTy ℓ S)).denote) =>
                                        InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) sessV)
                                    · rfl
                                    · exact ⟨hsIk, hsSpk, (by
                                        intro _ hpk
                                        dsimp only [optMapE, eCaseOpt, bndOpkB] at hpk; ev_dsimp at hpk
                                        rcases hopt : sub.2.2.2.2.2.2.1 with _ | o0
                                        · rw [hopt] at hpk; nomatch hpk
                                        · rw [hopt] at hpk; cases hpk; exact hsOpk o0 (by simp [hopt])),
                                        hekASk, hdrKeyReal, hdrKeyReal, hhdrOut⟩
                                    · intro _ hsessV
                                      apply cspecE2E_bindV
                                      · exact cspecE2E_partnerRandKeyCFuel hPq nFuel rfl hstInv.resp rfl hsessV
                                      · intro _ _
                                        apply cspecE2E_bindV
                                        · apply cspecE2E_caseOptV_max
                                          · exact ofT
                                          · exact fun _ => cspecE2E_leT cspecE2E_sDrKey96C le_rfl
                                          · exact fun _ _ => retOF0
                                        · intro _ _
                                          apply cspecE2E_bindV
                                          · exact cspecE2E_findHonestCFuel (S := S) hPq nFuel rfl
                                              (fun e he => (hstInv.prin e he).2.1) rfl hsIk
                                          · exact fun _ _ => retOF0
                        · omega
              · omega
  · omega

private theorem cspecE2E_acceptOpkBFuel (hS : SetupFits32 S)
    (hPq : PqxdhCodecOK MP hWin qcs) (nFuel L : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (kE : E2EExpr ℓ MP Γ (EFinT S.N_id)) (jE : E2EExpr ℓ MP Γ (EFinT S.N_recv))
    (oE : E2EExpr ℓ MP Γ (EFinT S.N_opk)) (hdrE : E2EExpr ℓ MP Γ EHdrT)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
    (hk : OpFreeExpr (liftE2EExpr (Pt := Pt) kE) = true)
    (hj : OpFreeExpr (liftE2EExpr (Pt := Pt) jE) = true)
    (ho : OpFreeExpr (liftE2EExpr (Pt := Pt) oE) = true)
    (hhdr : OpFreeExpr (liftE2EExpr (Pt := Pt) hdrE) = true)
    (hWire : 9 * ((liftE2EExpr (Pt := Pt) hdrE).eval ρ).1.length +
      9 * ((liftE2EExpr (Pt := Pt) hdrE).eval ρ).2.1.length +
      9 * ((liftE2EExpr (Pt := Pt) hdrE).eval ρ).2.2.2.2.2.length ≤ L) :
    CSpecE2E ℓ w MP hWin qcs
      (acceptOpkBFuel (H0 ℓ MP) nFuel stV kE jE oE hdrE) ρ (fun _ => True)
      (2612000 * min nFuel S.N_id + 20000 * min nFuel S.N_spk_tot +
        135000 * min nFuel S.N_opk_tot + 10430000 * min nFuel S.N_send_tot +
        20000 * min nFuel S.N_recv_tot + 1303500 * nFuel + 134 * L + 285000000) := by
  dsimp only [acceptOpkBFuel]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of
      (Qa := fun (args : (Fin S.N_id × Fin S.N_recv × Fin S.N_opk) × (hdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
        9 * args.2.1.length + 9 * args.2.2.1.length + 9 * args.2.2.2.2.2.2.length ≤ L)
    · dsimp only [OpFreeExpr, liftE2EExpr]; rw [hk, hj, ho, hhdr]; rfl
    · exact hWire
    · intro args hargs
      apply cspecE2E_ite_zero_left
      · dsimp only [finValE, H0, mkStepAPqxdhHooks]
        exact especE2E_not_impFalse (especE2E_and_impR
          (especE2E_pu32Eq (especE2E_pairT ofT (especE2E_pu32OfNat (especE2E_finVal hS.2.1 ofT))))
          (especE2E_and_impR
            (especE2E_pu32Eq (especE2E_pairT ofT (especE2E_pu32OfNat (especE2E_finVal hS.2.1 ofT))))
            (especE2E_and_impR
              (especE2E_optPu32EqE ofT (especE2E_someT (especE2E_pu32OfNat (especE2E_finVal hS.2.2.1 ofT))))
              (especE2E_and_impBoth
                (especE2E_lenEq32 (L := L) rfl (by dsimp only [hdrIkA]; ev_dsimp; omega))
                (especE2E_lenEq32 (L := L) rfl (by dsimp only [hdrEkA]; ev_dsimp; omega))))))
      · exact fun _ => retOF0
      · intro hb
        have hIk32 : args.2.1.length ≤ 32 := (hb rfl).1.le
        have hEk32 : args.2.2.1.length ≤ 32 := (hb rfl).2.le
        have hCtL : 9 * args.2.2.2.2.2.2.length ≤ L := by omega
        apply cspecE2E_ite_zero_left
        · exact especE2E_eAny_of (min nFuel S.N_opk_tot) 45000 rfl (fun _ _ => trivial) fun _ _ =>
            especE2E_leT (especE2E_nat3EqE ofT (especE2E_pairT (especE2E_finValH0 hS.1 ofT)
              (especE2E_pairT (especE2E_finValH0 hS.2.1 ofT) (especE2E_finValH0 hS.2.2.1 ofT)))) (by omega)
        · exact fun _ => retOF0
        · intro _
          apply cspecE2E_bindV
          · exact cspecE2E_koskSenderOkCFuel hPq nFuel rfl (by ev_dsimp; exact hstInv) rfl
              (by dsimp only [hdrIkA]; ev_dsimp; exact hIk32)
          · intro _ _
            apply cspecE2E_ite_of_zero_left; · rfl
            · exact retOF0
            apply cspecE2E_caseOptV_zero_left
            · exact especE2E_eFind_mem (min nFuel S.N_id) 5000 rfl
                (P := fun (e : (liftTy (Pt := Pt) (.prod .nat e2ePrincipalEntryTy)).denote) =>
                  e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32)
                (by dsimp only [stPrin]; ev_dsimp; exact fun e he => ⟨(hstInv.prin e he).1, (hstInv.prin e he).2.1⟩)
                fun _ _ => especE2E_leT (especE2E_natEqET ofT (especE2E_finValH0 hS.1 ofT)) (by omega)
            · exact fun _ => retOF0
            · intro kFound hkFound; have hk0 := hkFound kFound rfl
              apply cspecE2E_caseOptV_zero_left
              · exact especE2E_eFind_mem (min nFuel S.N_spk_tot) 20000 rfl
                  (P := fun (e : (liftTy (Pt := Pt) (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)).denote) =>
                    e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧
                    e.2.2.2.2.1.length ≤ 3168 ∧ e.2.2.2.2.2.1.length ≤ 1568)
                  (by dsimp only [stSpk]; ev_dsimp; exact fun e he =>
                    ⟨(hstInv.spk e he).1, (hstInv.spk e he).2.1, (hstInv.spk e he).2.2.2.1, (hstInv.spk e he).2.2.2.2.1⟩)
                  fun _ _ => especE2E_leT (especE2E_nat2EqE ofT (especE2E_pairT
                    (especE2E_finValH0 hS.1 ofT) (especE2E_finValH0 hS.2.1 ofT))) (by omega)
              · exact fun _ => retOF0
              · intro bFound hbFound; have hb0 := hbFound bFound rfl
                apply cspecE2E_caseOptV_zero_left
                · exact especE2E_eFind_mem (min nFuel S.N_opk_tot) 45000 rfl
                    (P := fun (e : (liftTy (Pt := Pt) (.prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy)).denote) =>
                      e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32)
                    (by dsimp only [stOpk]; ev_dsimp; exact hstInv.opk)
                    fun _ _ => especE2E_leT (especE2E_nat3EqE ofT (especE2E_pairT (especE2E_finValH0 hS.1 ofT)
                      (especE2E_pairT (especE2E_finValH0 hS.2.1 ofT) (especE2E_finValH0 hS.2.2.1 ofT)))) (by omega)
                · exact fun _ => retOF0
                · intro oFound hoFound; have ho0 := hoFound oFound rfl
                  apply cspecE2E_ite_of_zero_left; · rfl
                  · exact retOF0
                  apply cspecE2E_letV
                  · exact especE2E_checkSeenEFuel (S := S) nFuel rfl
                      (by dsimp only [stSeen]; ev_dsimp; exact hstInv.seen)
                      (especE2E_finValH0T hS.1 ofT) rfl rfl rfl
                  · intro _ _
                    apply cspecE2E_bindV
                    · exact cspecE2E_acceptKeysC hPq (L := L)
                        rfl (by dsimp only [peSec0]; ev_dsimp; exact hk0.1)
                        rfl (by dsimp only [beSpkSk]; ev_dsimp; exact hb0.1)
                        rfl (by dsimp only [oeSk]; ev_dsimp; intro _ hsk; cases hsk; exact ho0.1)
                        rfl (by dsimp only [bePqSk]; ev_dsimp; exact hb0.2.2.1)
                        rfl rfl rfl (by ev_dsimp; exact hIk32) (by ev_dsimp; exact hEk32) (by ev_dsimp; exact hCtL)
                    · intro _ hacc?
                      apply cspecE2E_caseOptV_of_zero_left; · rfl
                      · exact hacc?
                      · exact retOF0
                      · intro _ hdrk
                        apply cspecE2E_bindV
                        · exact cspecE2E_findHonestCFuel (S := S) hPq nFuel rfl
                            (by dsimp only [stPrin]; ev_dsimp; exact fun e he => (hstInv.prin e he).2.1)
                            rfl (by dsimp only [hdrIkA]; ev_dsimp; exact hIk32)
                        · intro _ _
                          apply cspecE2E_bindV
                          · exact cspecE2E_recordRespCFuel hPq nFuel
                              (Bst := 45000 * min nFuel S.N_opk_tot + 15000)
                              (by
                                dsimp only [setAcceptOpkE]
                                apply especE2E_le
                                · apply especE2E_eLet
                                  · exact especE2E_pairConj
                                      (especE2E_opFree (Q := fun (st : KiStDen S ℓ Pt) =>
                                        ∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie)
                                        rfl (by ev_dsimp; exact hstInv.sess))
                                      (especE2E_pairT
                                        (especE2E_eMap (min nFuel S.N_opk_tot) (Qf := fun _ => True) (Bf := 45000) ofT
                                          fun _ _ _ _ => especE2E_leT (especE2E_iteT (especE2E_nat3EqE ofT
                                            (especE2E_pairT (especE2E_finValH0 hS.1 ofT)
                                              (especE2E_pairT (especE2E_finValH0 hS.2.1 ofT) (especE2E_finValH0 hS.2.2.1 ofT))))
                                            ofT ofT) (by omega))
                                        (especE2E_pairT (especE2E_consT (especE2E_pairT (especE2E_finValH0 hS.1 ofT)
                                          (especE2E_pairT (especE2E_finValH0 hS.2.1 ofT) (especE2E_finValH0 hS.2.2.1 ofT))) ofT) ofT))
                                  · exact fun _ hp => especE2E_opFree rfl (by ev_dsimp; exact hp.1)
                                · omega)
                              rfl (by
                                dsimp only [RespEntryShort, peIkPk, beSpkPk, oePk, bePqPk, isSomeE]; ev_dsimp
                                exact ⟨hk0.2, hb0.2.1, fun _ hpk => by cases hpk; exact ho0.2,
                                  hb0.2.2.2, ⟨hIk32, hEk32⟩, hdrk, hdrk⟩)
                          · exact fun _ _ => retOF0
  · omega

private theorem cspecE2E_acceptNoOpkBFuel (hS : SetupFits32 S)
    (hPq : PqxdhCodecOK MP hWin qcs) (nFuel L : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (kE : E2EExpr ℓ MP Γ (EFinT S.N_id)) (jE : E2EExpr ℓ MP Γ (EFinT S.N_recv))
    (lE : E2EExpr ℓ MP Γ (EFinT S.N_no_opk)) (hdrE : E2EExpr ℓ MP Γ EHdrT)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
    (hk : OpFreeExpr (liftE2EExpr (Pt := Pt) kE) = true)
    (hj : OpFreeExpr (liftE2EExpr (Pt := Pt) jE) = true)
    (hl : OpFreeExpr (liftE2EExpr (Pt := Pt) lE) = true)
    (hhdr : OpFreeExpr (liftE2EExpr (Pt := Pt) hdrE) = true)
    (hWire : 9 * ((liftE2EExpr (Pt := Pt) hdrE).eval ρ).1.length +
      9 * ((liftE2EExpr (Pt := Pt) hdrE).eval ρ).2.1.length +
      9 * ((liftE2EExpr (Pt := Pt) hdrE).eval ρ).2.2.2.2.2.length ≤ L) :
    CSpecE2E ℓ w MP hWin qcs
      (acceptNoOpkBFuel (H0 ℓ MP) nFuel stV kE jE lE hdrE) ρ (fun _ => True)
      (2612000 * min nFuel S.N_id + 20000 * min nFuel S.N_spk_tot +
        45000 * min nFuel S.N_no_opk_tot + 10430000 * min nFuel S.N_send_tot +
        20000 * min nFuel S.N_recv_tot + 1303500 * nFuel + 134 * L + 285000000) := by
  dsimp only [acceptNoOpkBFuel]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of
      (Qa := fun (args : (Fin S.N_id × Fin S.N_recv × Fin S.N_no_opk) × (hdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
        9 * args.2.1.length + 9 * args.2.2.1.length + 9 * args.2.2.2.2.2.2.length ≤ L)
    · dsimp only [OpFreeExpr, liftE2EExpr]; rw [hk, hj, hl, hhdr]; rfl
    · exact hWire
    · intro args hargs
      apply cspecE2E_ite_zero_left
      · dsimp only [finValE, H0, mkStepAPqxdhHooks]
        exact especE2E_not_impFalse (especE2E_and_impR
          (especE2E_pu32Eq (especE2E_pairT ofT (especE2E_pu32OfNat (especE2E_finVal hS.2.1 ofT))))
          (especE2E_and_impR
            (especE2E_pu32Eq (especE2E_pairT ofT (especE2E_pu32OfNat (especE2E_finVal hS.2.1 ofT))))
            (especE2E_and_impR ofT
              (especE2E_and_impBoth
                (especE2E_lenEq32 (L := L) rfl (by dsimp only [hdrIkA]; ev_dsimp; omega))
                (especE2E_lenEq32 (L := L) rfl (by dsimp only [hdrEkA]; ev_dsimp; omega))))))
      · exact fun _ => retOF0
      · intro hb
        have hIk32 : args.2.1.length ≤ 32 := (hb rfl).1.le
        have hEk32 : args.2.2.1.length ≤ 32 := (hb rfl).2.le
        have hCtL : 9 * args.2.2.2.2.2.2.length ≤ L := by omega
        apply cspecE2E_ite_zero_left
        · exact especE2E_eAny_of (min nFuel S.N_no_opk_tot) 45000 rfl (fun _ _ => trivial) fun _ _ =>
            especE2E_leT (especE2E_nat3EqE ofT (especE2E_pairT (especE2E_finValH0 hS.1 ofT)
              (especE2E_pairT (especE2E_finValH0 hS.2.1 ofT) (especE2E_finValH0 hS.2.2.2.1 ofT)))) (by omega)
        · exact fun _ => retOF0
        · intro _
          apply cspecE2E_bindV
          · exact cspecE2E_koskSenderOkCFuel hPq nFuel rfl (by ev_dsimp; exact hstInv) rfl
              (by dsimp only [hdrIkA]; ev_dsimp; exact hIk32)
          · intro _ _
            apply cspecE2E_ite_of_zero_left; · rfl
            · exact retOF0
            apply cspecE2E_caseOptV_zero_left
            · exact especE2E_eFind_mem (min nFuel S.N_id) 5000 rfl
                (P := fun (e : (liftTy (Pt := Pt) (.prod .nat e2ePrincipalEntryTy)).denote) =>
                  e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32)
                (by dsimp only [stPrin]; ev_dsimp; exact fun e he => ⟨(hstInv.prin e he).1, (hstInv.prin e he).2.1⟩)
                fun _ _ => especE2E_leT (especE2E_natEqET ofT (especE2E_finValH0 hS.1 ofT)) (by omega)
            · exact fun _ => retOF0
            · intro kFound hkFound; have hk0 := hkFound kFound rfl
              apply cspecE2E_caseOptV_zero_left
              · exact especE2E_eFind_mem (min nFuel S.N_spk_tot) 20000 rfl
                  (P := fun (e : (liftTy (Pt := Pt) (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)).denote) =>
                    e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧
                    e.2.2.2.2.1.length ≤ 3168 ∧ e.2.2.2.2.2.1.length ≤ 1568)
                  (by dsimp only [stSpk]; ev_dsimp; exact fun e he =>
                    ⟨(hstInv.spk e he).1, (hstInv.spk e he).2.1, (hstInv.spk e he).2.2.2.1, (hstInv.spk e he).2.2.2.2.1⟩)
                  fun _ _ => especE2E_leT (especE2E_nat2EqE ofT (especE2E_pairT
                    (especE2E_finValH0 hS.1 ofT) (especE2E_finValH0 hS.2.1 ofT))) (by omega)
              · exact fun _ => retOF0
              · intro bFound hbFound; have hb0 := hbFound bFound rfl
                apply cspecE2E_letV
                · exact especE2E_checkSeenEFuel (S := S) nFuel rfl
                    (by dsimp only [stSeen]; ev_dsimp; exact hstInv.seen)
                    (especE2E_finValH0T hS.1 ofT) rfl rfl rfl
                · intro _ _
                  apply cspecE2E_bindV
                  · exact cspecE2E_acceptKeysC hPq (L := L)
                      rfl (by dsimp only [peSec0]; ev_dsimp; exact hk0.1)
                      rfl (by dsimp only [beSpkSk]; ev_dsimp; exact hb0.1)
                      rfl (fun _ hsk => nomatch hsk)
                      rfl (by dsimp only [bePqSk]; ev_dsimp; exact hb0.2.2.1)
                      rfl rfl rfl (by ev_dsimp; exact hIk32) (by ev_dsimp; exact hEk32) (by ev_dsimp; exact hCtL)
                  · intro _ hacc?
                    apply cspecE2E_caseOptV_of_zero_left; · rfl
                    · exact hacc?
                    · exact retOF0
                    · intro _ hdrk
                      apply cspecE2E_bindV
                      · exact cspecE2E_findHonestCFuel (S := S) hPq nFuel rfl
                          (by dsimp only [stPrin]; ev_dsimp; exact fun e he => (hstInv.prin e he).2.1)
                          rfl (by dsimp only [hdrIkA]; ev_dsimp; exact hIk32)
                      · intro _ _
                        apply cspecE2E_bindV
                        · exact cspecE2E_recordRespCFuel hPq nFuel (Bst := 15000)
                            (by
                              dsimp only [setAcceptNoOpkE]
                              apply especE2E_le
                              · apply especE2E_eLet
                                · exact especE2E_pairConj
                                    (especE2E_opFree (Q := fun (st : KiStDen S ℓ Pt) =>
                                      ∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie)
                                      rfl (by ev_dsimp; exact hstInv.sess))
                                    (especE2E_pairT (especE2E_consT (especE2E_pairT (especE2E_finValH0 hS.1 ofT)
                                      (especE2E_pairT (especE2E_finValH0 hS.2.1 ofT) (especE2E_finValH0 hS.2.2.2.1 ofT))) ofT) ofT)
                                · exact fun _ hp => especE2E_opFree rfl (by ev_dsimp; exact hp.1)
                              · omega)
                            rfl (by
                              dsimp only [RespEntryShort, peIkPk, beSpkPk, oePk, bePqPk, isSomeE]; ev_dsimp
                              exact ⟨hk0.2, hb0.2.1, (fun _ hpk => nomatch hpk),
                                hb0.2.2.2, ⟨hIk32, hEk32⟩, hdrk, hdrk⟩)
                        · exact fun _ _ => retOF0
  · omega

private def TestOutPost {S : Setup}
    (st0 : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote)
    (out : (liftTy (Pt := Pt) (.prod EKiRT (e2eKeyIndStateTy ℓ S))).denote) :
    Prop :=
  out.2.2.2.1 = st0.2.2.1 ∧
  ∀ dk, out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) →
    (∃ ie ∈ st0.2.2.2.2.1,
      dk = ie.2.2.2.2.2.2.2.2.2.2.2.1 ∨ dk = ie.2.2.2.2.2.2.2.2.2.2.2.2.1) ∨
    (∃ re ∈ st0.2.2.2.2.2.1,
      dk = re.2.2.2.2.2.2.2.1 ∨ dk = re.2.2.2.2.2.2.2.2.1)

private theorem especE2E_rDrKey_ite
    (c : E2EExpr ℓ MP Γ .bool) (t f : E2EExpr ℓ MP Γ EDrKeyT)
    (hc : OpFreeExpr (liftE2EExpr (Pt := Pt) c) = true)
    (ht : OpFreeExpr (liftE2EExpr (Pt := Pt) t) = true)
    (hf : OpFreeExpr (liftE2EExpr (Pt := Pt) f) = true) :
    ESpecE2E ℓ w MP hWin qcs (rDrKeyE (.ite c t f)) ρ
      (fun out1 => ∀ dk, out1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) →
        dk = (liftE2EExpr (Pt := Pt) t).eval ρ ∨ dk = (liftE2EExpr (Pt := Pt) f).eval ρ) 0 := by
  refine especE2E_opFree (by simp [rDrKeyE, liftE2EExpr, OpFreeExpr, hc, ht, hf]) ?_
  intro dk hdk
  dsimp only [rDrKeyE, liftE2EExpr, Expr.eval] at hdk
  split_ifs at hdk <;> (rcases hdk; first | exact Or.inl rfl | exact Or.inr rfl)

private theorem especE2E_setRespE_spk
    (st : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S))
    (rs : E2EExpr ℓ MP Γ (.list (e2eRespEntryTy ℓ S)))
    {B : ℕ}
    (hst : OpFreeExpr (liftE2EExpr (Pt := Pt) st) = true)
    (hrs : ESpecE2E ℓ w MP hWin qcs rs ρ (fun _ => True) B) :
    ESpecE2E ℓ w MP hWin qcs (setRespE st rs) ρ
      (fun st' => st'.2.2.1 = ((liftE2EExpr (Pt := Pt) st).eval ρ).2.2.1) B := by
  dsimp only [setRespE]
  refine especE2E_mono
    (especE2E_eLet
      (Qx := fun (p : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote ×
          (liftTy (Pt := Pt) (.list (e2eRespEntryTy ℓ S))).denote) =>
        p.1.2.2.1 = ((liftE2EExpr (Pt := Pt) st).eval ρ).2.2.1) (Bb := 0)
      (especE2E_pair (Q₁ := fun x => x = (liftE2EExpr (Pt := Pt) st).eval ρ) (Q₂ := fun _ => True)
        (especE2E_opFree hst rfl) hrs (fun _ _ h1 _ => congrArg (fun x => x.2.2.1) h1))
      fun p hp => especE2E_opFree rfl (by
        dsimp only [stSecb, stPrin, stSpk, v, liftE2EExpr, Expr.eval, env_get_zero]; exact hp))
    (fun _ h => h) (by omega)

private theorem especE2E_setSessE_spk
    (st : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S))
    (ss : E2EExpr ℓ MP Γ (.list (e2eInitiatorEntryTy ℓ S)))
    {B : ℕ}
    (hst : OpFreeExpr (liftE2EExpr (Pt := Pt) st) = true)
    (hss : ESpecE2E ℓ w MP hWin qcs ss ρ (fun _ => True) B) :
    ESpecE2E ℓ w MP hWin qcs (setSessE st ss) ρ
      (fun st' => st'.2.2.1 = ((liftE2EExpr (Pt := Pt) st).eval ρ).2.2.1) B := by
  dsimp only [setSessE]
  refine especE2E_mono
    (especE2E_eLet
      (Qx := fun (p : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote ×
          (liftTy (Pt := Pt) (.list (e2eInitiatorEntryTy ℓ S))).denote) =>
        p.1.2.2.1 = ((liftE2EExpr (Pt := Pt) st).eval ρ).2.2.1) (Bb := 0)
      (especE2E_pair (Q₁ := fun x => x = (liftE2EExpr (Pt := Pt) st).eval ρ) (Q₂ := fun _ => True)
        (especE2E_opFree hst rfl) hss (fun _ _ h1 _ => congrArg (fun x => x.2.2.1) h1))
      fun p hp => especE2E_opFree rfl (by
        dsimp only [stSecb, stPrin, stSpk, v, liftE2EExpr, Expr.eval, env_get_zero]; exact hp))
    (fun _ h => h) (by omega)

private theorem especE2E_mapMarkResp (hS : SetupFits32 S) (K : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidV : Var Γ (ESidT S))
    :
    ESpecE2E ℓ w MP hWin qcs
      (eMap K (stResp (v stV)) fun x =>
        .ite (sidEqE (H0 ℓ MP) (reSid (v x)) (v sidV)) (reSetTestedE (v x)) (v x))
      ρ (fun _ => True) (0 + K * 120000) :=
  especE2E_leT
    (especE2E_eMap K (Qf := fun _ => True) (Bf := 120000)
      ofT
      (fun _ _ _ _ =>
        especE2E_leT
          (especE2E_iteT (especE2E_sidEqE hS rfl rfl)
            ofT ofT) (by omega))) le_rfl

private theorem especE2E_mapMarkSess (hS : SetupFits32 S) (K : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidV : Var Γ (ESidT S))
    :
    ESpecE2E ℓ w MP hWin qcs
      (eMap K (stSess (v stV)) fun x =>
        .ite (sidEqE (H0 ℓ MP) (ieSid (v x)) (v sidV)) (ieSetTestedE (v x)) (v x))
      ρ (fun _ => True) (0 + K * 120000) :=
  especE2E_leT
    (especE2E_eMap K (Qf := fun _ => True) (Bf := 120000)
      ofT
      (fun _ _ _ _ =>
        especE2E_leT
          (especE2E_iteT (especE2E_sidEqE hS rfl rfl)
            ofT ofT) (by omega))) le_rfl

private theorem cspecE2E_testBFuel_post (hS : SetupFits32 S) (nFuel : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sidE : E2EExpr ℓ MP Γ (ESidT S))
    (hsid : OpFreeExpr (liftE2EExpr (Pt := Pt) sidE) = true) :
    CSpecE2E ℓ w MP hWin qcs
      (testBFuel (H0 ℓ MP) nFuel stV sidE) ρ
      (TestOutPost (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
      (360000 * min nFuel S.N_send_tot + 360000 * min nFuel S.N_recv_tot) := by
  dsimp only [testBFuel]
  apply cspecE2E_le
  · apply cspecE2E_letV_of (Qa := fun _ => True)
    · exact hsid
    · exact trivial
    · intro _ _
      apply cspecE2E_ite_zero_left
      · exact especE2E_notT (especE2E_isTestableEFuel hS nFuel rfl rfl)
      · intro _; exact cspecE2E_ret (especE2E_opFree rfl (by
          dsimp only [TestOutPost, rsE, rNoneE]; ev_dsimp; exact ⟨rfl, fun _ h => by cases h⟩))
      · intro _
        apply cspecE2E_caseOptV_max
        · exact especE2E_eFind_mem (min nFuel S.N_send_tot) 120000 rfl
            (P := fun e => e ∈ (ρ.get (liftVar stV)).2.2.2.2.1)
            (by dsimp only [stSess]; ev_dsimp; exact fun _ h => h)
            fun _ _ => especE2E_sidEqE hS rfl rfl
        · intro _
          apply cspecE2E_caseOptV_zero_left
          · exact especE2E_eFind_mem (min nFuel S.N_recv_tot) 120000 rfl
              (P := fun r => r ∈ (ρ.get (liftVar stV)).2.2.2.2.2.1)
              (by dsimp only [stResp]; ev_dsimp; exact fun _ h => h)
              fun _ _ => especE2E_sidEqE hS rfl rfl
          · intro _; exact cspecE2E_ret (especE2E_opFree rfl (by
              dsimp only [TestOutPost, rsE, rNoneE]; ev_dsimp; exact ⟨rfl, fun _ h => by cases h⟩))
          · intro r hr
            exact cspecE2E_ret (especE2E_pair (especE2E_rDrKey_ite _ _ _ rfl rfl rfl)
              (especE2E_setRespE_spk _ _ rfl
                (especE2E_mapMarkResp hS (min nFuel S.N_recv_tot) (.succ (.succ stV)) (.succ .zero)))
              fun _ _ h1 h2 => ⟨(by ev_dsimp at h2; exact h2),
                fun dk hdk => Or.inr ⟨r, hr r rfl, by ev_dsimp at h1; exact h1 dk hdk⟩⟩)
        · intro e he
          exact cspecE2E_ret (especE2E_pair (especE2E_rDrKey_ite _ _ _ rfl rfl rfl)
            (especE2E_setSessE_spk _ _ rfl
              (especE2E_mapMarkSess hS (min nFuel S.N_send_tot) (.succ (.succ stV)) (.succ .zero)))
            fun _ _ h1 h2 => ⟨(by ev_dsimp at h2; exact h2),
              fun dk hdk => Or.inl ⟨e, he e rfl, by ev_dsimp at h1; exact h1 dk hdk⟩⟩)
  · omega

private theorem cspecE2E_testBFuel (hS : SetupFits32 S) (nFuel : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : E2EExpr ℓ MP Γ (ESidT S))
    (hsid : OpFreeExpr (liftE2EExpr (Pt := Pt) sidE) = true) :
    CSpecE2E ℓ w MP hWin qcs
      (testBFuel (H0 ℓ MP) nFuel stV sidE) ρ (fun _ => True)
      (360000 * min nFuel S.N_send_tot + 360000 * min nFuel S.N_recv_tot) :=
  cspecE2E_leT (cspecE2E_testBFuel_post hS nFuel stV sidE hsid) le_rfl

end BranchPriv

theorem cspec_pqxdhTestStepC {S : Setup} (hS : SetupFits32 S) (q : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_st : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) stE) = true)
    (hwk_st : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) stE) ρ = 0)
    (hqf_sid : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) sidE) = true)
    (hwk_sid : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) sidE) ρ = 0)
    (hSpkSk : ∀ b ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.1, b.2.1.length ≤ 32)
    (hSessDr : ∀ ie ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hRespDr : ∀ re ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.1 ∧
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.2.1) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (liftSessionComp (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepC (Pt := Pt)
            ℓ S MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q stE sidE)))
      ρ
      (fun out =>
        (∀ dk, out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) →
          DrKeyShort (ℓ := ℓ) (Pt := Pt) dk) ∧
        (∀ b ∈ out.2.2.2.1, b.2.1.length ≤ 32))
      (800000 * q + 10000) := by
  change CSpecE2E ℓ w MP hWin qcs
    (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepC (Pt := Pt)
      ℓ S MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q stE sidE) ρ _ _
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepC,
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepG]
  have hSendLe : min q S.N_send_tot ≤ q := Nat.min_le_left _ _
  have hRecvLe : min q S.N_recv_tot ≤ q := Nat.min_le_left _ _
  refine cspecE2E_mono
    (cspecE2E_bind
      (Qa := fun p0 => p0 = ((liftE2EExpr (Pt := Pt) stE).eval ρ, (liftE2EExpr (Pt := Pt) sidE).eval ρ))
      (Bk := 800000 * q + 10000)
      (cspecE2E_ret (espec_qFree (B := 0) _ ρ
        (by change (qFree _ (liftE2EExpr (Pt := Pt) stE) && qFree _ (liftE2EExpr (Pt := Pt) sidE)) = true
            rw [hqf_st, hqf_sid]; rfl) rfl
        (by change exprWork _ (liftE2EExpr (Pt := Pt) stE) ρ + exprWork _ (liftE2EExpr (Pt := Pt) sidE) ρ ≤ 0
            omega)))
      fun p0 hp0 => ?_)
    (fun _ hy => hy) (by omega)
  subst hp0
  refine cspecE2E_mono
    (cspecE2E_bind (Qa := fun st0 => st0 = (liftE2EExpr (Pt := Pt) stE).eval ρ)
      (Bk := 800000 * q + 10000)
      (cspecE2E_ret (especE2E_opFree rfl (by dsimp only [liftE2EExpr, Expr.eval, env_get_zero]; rfl)))
      fun st0 hst0 => ?_)
    (fun _ hy => hy) (by omega)
  subst hst0
  exact cspecE2E_mono
    (cspecE2E_testBFuel_post hS q .zero (.snd (.var (.succ .zero))) rfl)
    (fun out ⟨hSpkEq, hDk⟩ => ⟨fun dk h => by
      rcases hDk dk h with ⟨ie, hie, rfl | rfl⟩ | ⟨re, hre, rfl | rfl⟩
      · exact (hSessDr ie hie).1
      · exact (hSessDr ie hie).2
      · exact (hRespDr re hre).1
      · exact (hRespDr re hre).2,
      fun b hb => hSpkSk b (hSpkEq ▸ hb)⟩)
    (by omega)

private theorem cspecE2E_ro1KeyRealB {S : Setup} (hPq : PqxdhCodecOK MP hWin qcs) (L : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (secE : E2EExpr ℓ MP Γ
      (EPB 192))
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (hsec : OpFreeExpr (liftE2EExpr (Pt := Pt) secE) = true)
    (hsecL : 9 * ((liftE2EExpr (Pt := Pt) secE).eval ρ).length ≤ L) :
    CSpecE2E ℓ w MP hWin qcs
      (ro1KeyRealB (H0 ℓ MP) stV secE) ρ (fun _ => True)
      (98 * L + 39000000) := by
  dsimp only [ro1KeyRealB]
  refine cspecE2E_leT
    (cspecE2E_bindV
      (cspecE2E_callPrim_hkdfDerive96 hPq (L := L) (especE2E_opFree (e := secE) (ρ := ρ) hsec hsecL))
      fun _ _ => retOF0) (by omega)

private theorem cspecE2E_revealBFuel {S : Setup} (hS : SetupFits32 S) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : E2EExpr ℓ MP Γ (ESidT S)) {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (hsid : OpFreeExpr (liftE2EExpr (Pt := Pt) sidE) = true) :
    CSpecE2E ℓ w MP hWin qcs
      (revealBFuel (H0 ℓ MP) nFuel stV sidE) ρ (fun _ => True)
      (240000 * min nFuel S.N_send_tot + 240000 * min nFuel S.N_recv_tot) := by
  dsimp only [revealBFuel]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of (Qa := fun _ => True)
    · exact hsid
    · exact trivial
    · intro _ _
      apply cspecE2E_caseOptV_max
      · exact especE2E_eFind_true (min nFuel S.N_send_tot) 120000 rfl fun _ => especE2E_sidEqE hS rfl rfl
      · intro _
        apply cspecE2E_caseOptV_zero_left
        · exact especE2E_eFind_true (min nFuel S.N_recv_tot) 120000 rfl fun _ => especE2E_sidEqE hS rfl rfl
        · exact fun _ => retOF0
        · intro _ _
          apply cspecE2E_ite_of_zero_left; · rfl
          · exact retOF0
          exact cspecE2E_ret (especE2E_pairT ofT (especE2E_eLet (especE2E_pairT ofT
            (especE2E_eMap (min nFuel S.N_recv_tot) (Qf := fun _ => True) (Bf := 120000) ofT
              fun _ _ _ _ => especE2E_leT (especE2E_iteT (especE2E_sidEqE hS rfl rfl) ofT ofT) (by omega)))
            fun _ _ => ofT))
      · intro _ _
        apply cspecE2E_ite_of_zero_left; · rfl
        · exact retOF0
        exact cspecE2E_ret (especE2E_pairT ofT (especE2E_eLet (especE2E_pairT ofT
          (especE2E_eMap (min nFuel S.N_send_tot) (Qf := fun _ => True) (Bf := 120000) ofT
            fun _ _ _ _ => especE2E_leT (especE2E_iteT (especE2E_sidEqE hS rfl rfl) ofT ofT) (by omega)))
          fun _ _ => ofT))
  · omega

private theorem cspecE2E_registerB {S : Setup} (hPq : PqxdhCodecOK MP hWin qcs) (L : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (skE : E2EExpr ℓ MP Γ (EPB 32)) {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (hsk : OpFreeExpr (liftE2EExpr (Pt := Pt) skE) = true)
    (hskL : 9 * ((liftE2EExpr (Pt := Pt) skE).eval ρ).length ≤ L) :
    CSpecE2E ℓ w MP hWin qcs
      (registerB (H0 ℓ MP) stV skE) ρ (fun _ => True) (12 * L + 38000000) := by
  dsimp only [registerB, H0, mkStepAPqxdhHooks]
  apply cspecE2E_leT
  · apply cspecE2E_letV_of (Qa := fun (sk0 : SignalPqxdh.Bytes) => 9 * sk0.length ≤ L)
    · exact hsk
    · exact hskL
    · intro _ hsk0
      apply cspecE2E_ite_zero_left
      · exact especE2E_not_impFalse (especE2E_lenEq32 (L := L) rfl hsk0)
      · exact fun _ => retOF0
      · intro hb
        apply cspecE2E_bindV
        · exact cspecE2E_callPrim_x25519Base hPq (especE2E_opFree rfl (hb rfl).le)
        · exact fun _ _ => retOF0
  · omega

private theorem cspecE2E_revealSpkBFuel_post {S : Setup} (hS : SetupFits32 S) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : E2EExpr ℓ MP Γ (EFinT S.N_id)) (jE : E2EExpr ℓ MP Γ (EFinT S.N_recv))
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true)
    (hj : OpFreeExpr (liftE2EExpr (Pt := Pt) jE) = true) :
    CSpecE2E ℓ w MP hWin qcs
      (revealSpkBFuel (H0 ℓ MP) nFuel stV uE jE) ρ
      (fun out =>
        ∀ sk, out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) →
          ∃ b ∈ (ρ.get (liftVar stV)).2.2.1, b.2.1 = sk)
      20000 := by
  dsimp only [revealSpkBFuel, finValE]
  set st0 := ρ.get (liftVar stV)
  apply cspecE2E_le
  · apply cspecE2E_letV
    · exact especE2E_pairT (especE2E_finVal hS.1 (especE2E_opFree_true hu))
        (especE2E_finVal hS.2.1 (especE2E_opFree_true hj))
    · intro _ _
      apply cspecE2E_caseOptV_zero_left
      · exact especE2E_eFind_mem (min nFuel S.N_spk_tot) 0 rfl (P := fun b => b ∈ st0.2.2.1)
          (fun _ h => h) fun _ _ => ofT
      · intro _; exact cspecE2E_ret (especE2E_opFree rfl fun _ h => by cases h)
      · intro bFound hbFound
        exact cspecE2E_ret (especE2E_opFree rfl fun _ hsk => by
          refine ⟨bFound, hbFound bFound rfl, ?_⟩
          dsimp only [rsE, rSpkSkE, beSpkSk, liftE2EExpr, Expr.eval, env_get_zero] at hsk
          repeat injection hsk with hsk)
  · omega

private theorem cspecE2E_revealSpkBFuel {S : Setup} (hS : SetupFits32 S) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : E2EExpr ℓ MP Γ (EFinT S.N_id))
    (jE : E2EExpr ℓ MP Γ (EFinT S.N_recv))
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true)
    (hj : OpFreeExpr (liftE2EExpr (Pt := Pt) jE) = true) :
    CSpecE2E ℓ w MP hWin qcs
      (revealSpkBFuel (H0 ℓ MP) nFuel stV uE jE) ρ
      (fun _ => True) 20000 :=
  cspecE2E_leT (cspecE2E_revealSpkBFuel_post hS nFuel stV uE jE hu hj) le_rfl

theorem cspec_pqxdhRevealSpkStepC {S : Setup} (hS : SetupFits32 S) (q : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_st : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) stE) = true)
    (hwk_st : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) stE) ρ = 0)
    (hqf_u : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) uE) = true)
    (hwk_u : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) uE) ρ = 0)
    (hqf_j : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) jE) = true)
    (hwk_j : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) jE) ρ = 0)
    (hSpkSk : ∀ b ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.1, b.2.1.length ≤ 32) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (liftSessionComp (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepC (Pt := Pt)
            ℓ S MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q stE uE jE)))
      ρ
      (fun out =>
        ∀ sk, out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) →
          sk.length ≤ 32)
      30000 := by
  change CSpecE2E ℓ w MP hWin qcs
    (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepC (Pt := Pt)
      ℓ S MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q stE uE jE) ρ _ _
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepC,
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepG]
  refine cspecE2E_mono
    (cspecE2E_bind
      (Qa := fun p0 => p0 = ((liftE2EExpr (Pt := Pt) stE).eval ρ,
        ((liftE2EExpr (Pt := Pt) uE).eval ρ, (liftE2EExpr (Pt := Pt) jE).eval ρ)))
      (Bk := 30000)
      (cspecE2E_ret (espec_qFree (B := 0) _ ρ
        (by change (qFree _ (liftE2EExpr (Pt := Pt) stE) &&
              (qFree _ (liftE2EExpr (Pt := Pt) uE) && qFree _ (liftE2EExpr (Pt := Pt) jE))) = true
            rw [hqf_st, hqf_u, hqf_j]; rfl) rfl
        (by change exprWork _ (liftE2EExpr (Pt := Pt) stE) ρ +
              (exprWork _ (liftE2EExpr (Pt := Pt) uE) ρ + exprWork _ (liftE2EExpr (Pt := Pt) jE) ρ) ≤ 0
            omega)))
      fun p0 hp0 => cspecE2E_bind (Qa := fun st0 => st0 = (liftE2EExpr (Pt := Pt) stE).eval ρ)
        (Bk := 30000)
        (cspecE2E_ret (especE2E_opFree rfl (by dsimp only [liftE2EExpr, Expr.eval, env_get_zero]; rw [hp0]; rfl)))
        fun st0 hst0 => by
          subst hp0; subst hst0
          exact cspecE2E_mono
            (cspecE2E_revealSpkBFuel_post hS q .zero
              (.fst (.snd (.var (.succ .zero)))) (.snd (.snd (.var (.succ .zero)))) rfl rfl)
            (fun out h sk hsk => by
              obtain ⟨b, hb, rfl⟩ := h sk hsk
              exact hSpkSk b hb)
            (by omega))
    (fun _ hy => hy) (by omega)

private theorem cspecE2E_initiateOpkBFuel {S : Setup} (hS : SetupFits32 S)
    (hPq : PqxdhCodecOK MP hWin qcs) (nFuel L : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : E2EExpr ℓ MP Γ (EFinT S.N_id))
    (iE : E2EExpr ℓ MP Γ (EFinT S.N_send_opk))
    (bndE : E2EExpr ℓ MP Γ EBundleT)
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true)
    (hi : OpFreeExpr (liftE2EExpr (Pt := Pt) iE) = true)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true)
    (hbIk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).1.length ≤ 32)
    (hbSpk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.1.length ≤ 32)
    (hbOpk : ∀ o ∈ ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.1, o.2.length ≤ 32)
    (hbWire : 9 * ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.1.length +
      9 * ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.2.2.1.length +
      9 * ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.2.2.2.length ≤ L) :
    CSpecE2E ℓ w MP hWin qcs
      (initiateOpkBFuel
        (H0 ℓ MP) nFuel stV uE iE bndE) ρ (fun _ => True)
      (6517500 * min nFuel S.N_id + 2610500 * min nFuel S.N_spk_tot +
        2607000 * min nFuel S.N_opk_tot + 120000 * min nFuel S.N_send_tot +
        10430000 * min nFuel S.N_recv_tot + 3910500 * nFuel + 306 * L + 400000000) := by
  dsimp only [initiateOpkBFuel]
  refine cspecE2E_leT
    (cspecE2E_ite
      (especE2E_opFree_true (by
        dsimp only [isNoneE, bndOpkB, eCaseOpt, OpFreeExpr, liftE2EExpr]
        rw [hbnd]; rfl))
      (fun _ => retOF_le)
      (fun _ => cspecE2E_initiateCFuel hS hPq nFuel L stV (.inl (.pair uE iE)) uE bndE
        hstInv (by dsimp only [OpFreeExpr, liftE2EExpr]; rw [hu, hi]; rfl)
        hu hbnd hbIk hbSpk hbOpk hbWire)) (by omega)

private theorem cspecE2E_initiateNoOpkBFuel {S : Setup} (hS : SetupFits32 S)
    (hPq : PqxdhCodecOK MP hWin qcs) (nFuel L : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : E2EExpr ℓ MP Γ (EFinT S.N_id))
    (iE : E2EExpr ℓ MP Γ (EFinT S.N_send_no_opk))
    (bndE : E2EExpr ℓ MP Γ EBundleT)
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true)
    (hi : OpFreeExpr (liftE2EExpr (Pt := Pt) iE) = true)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true)
    (hbIk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).1.length ≤ 32)
    (hbSpk : ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.1.length ≤ 32)
    (hbOpk : ∀ o ∈ ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.1, o.2.length ≤ 32)
    (hbWire : 9 * ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.1.length +
      9 * ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.2.2.1.length +
      9 * ((liftE2EExpr (Pt := Pt) bndE).eval ρ).2.2.2.2.2.2.2.length ≤ L) :
    CSpecE2E ℓ w MP hWin qcs
      (initiateNoOpkBFuel
        (H0 ℓ MP) nFuel stV uE iE bndE) ρ (fun _ => True)
      (6517500 * min nFuel S.N_id + 2610500 * min nFuel S.N_spk_tot +
        2607000 * min nFuel S.N_opk_tot + 120000 * min nFuel S.N_send_tot +
        10430000 * min nFuel S.N_recv_tot + 3910500 * nFuel + 306 * L + 400000000) := by
  dsimp only [initiateNoOpkBFuel]
  refine cspecE2E_leT
    (cspecE2E_ite
      (especE2E_opFree_true (by
        dsimp only [isSomeE, bndOpkB, eCaseOpt, OpFreeExpr, liftE2EExpr]
        rw [hbnd]; rfl))
      (fun _ => retOF_le)
      (fun _ => cspecE2E_initiateCFuel hS hPq nFuel L stV (.inr (.inl (.pair uE iE))) uE bndE
        hstInv (by dsimp only [OpFreeExpr, liftE2EExpr]; rw [hu, hi]; rfl)
        hu hbnd hbIk hbSpk hbOpk hbWire)) (by omega)

end BranchSpecs

/-! ## §4. Static `.cost` Lower Bounds on `((redsHalted ...).prefixRed k).handlePre` & `handlePost` -/

section StaticCostLB

variable {ℓ : ℕ} {S : Setup} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

private theorem lb_initIk_loc (nPrins : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (dsE : E2EExpr ℓ MP Γ (e2eMirrorBaseTy S ℓ)) (bndE : E2EExpr ℓ MP Γ EBundleT) :
    151 * nPrins ≤ (bhDrvInitiateIkOkE nPrins dsE bndE).cost := by
  have hp32 : (32 : ℕ+).val = 32 := rfl
  simp only [bhDrvInitiateIkOkE, mbPrins, bndIkB, eLet, eAny, v, Ext.wk, Expr.cost, cost_e2ePureOp,
    CryptoVerification.E2E.Costed.E2EPureOp.cost, cost_e2eCryptoOp,
    CryptoVerification.E2E.Costed.E2ECryptoOp.cost, hp32, Nat.reduceAdd]
  omega

private theorem lb_kiOk_loc (nPrins qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr ℓ MP Γ (e2eDrvStateTy S ℓ)) (kqE : E2EExpr ℓ MP Γ (EKiQT S)) :
    151 * nPrins ≤ (kiQueryOkE nPrins qStart σE kqE).cost := by
  cost_lb_walk unfold [kiQueryOkE, bhDrvKiQueryOkE]
    [lb_initIk_loc (ℓ := ℓ) (S := S) (MP := MP) nPrins _ _]

private theorem lb_findHonestCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (ps : E2EExpr ℓ MP Γ (.list (.prod .nat e2ePrincipalEntryTy))) (ik : E2EExpr ℓ MP Γ (EPB 32)) :
    72 * min nFuel S.N_id ≤ (findHonestCFuel (S := S) (H0 ℓ MP) nFuel ps ik).cost := by
  dsimp only [findHonestCFuel, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_isAdvRegC (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (adv : E2EExpr ℓ MP Γ (.list (.prod (EPB 32) (EPB 32)))) (pk : E2EExpr ℓ MP Γ (EPB 32)) :
    72 * nAdv ≤ (isAdvRegC (H0 ℓ MP) nAdv adv pk).cost := by
  dsimp only [isAdvRegC, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_isGameSpkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (bs : E2EExpr ℓ MP Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (pk : E2EExpr ℓ MP Γ (EPB 32)) :
    72 * min nFuel S.N_spk_tot ≤ (isGameSpkCFuel (S := S) (H0 ℓ MP) nFuel bs pk).cost := by
  dsimp only [isGameSpkCFuel, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_isGameOpkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (os : E2EExpr ℓ MP Γ (.list (.prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy)))
    (pk : E2EExpr ℓ MP Γ (EPB 32)) :
    72 * min nFuel S.N_opk_tot ≤ (isGameOpkCFuel (S := S) (H0 ℓ MP) nFuel os pk).cost := by
  dsimp only [isGameOpkCFuel, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_koskBundleOkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)) (bnd : E2EExpr ℓ MP Γ EBundleT) :
    72 * min nFuel S.N_id + 72 * min nFuel S.N_spk_tot +
      72 * min nFuel S.N_opk_tot + 216 * nFuel ≤
      (koskBundleOkCFuel (S := S) (H0 ℓ MP) nFuel st bnd).cost := by
  dsimp only [koskBundleOkCFuel, findHonestCFuel, isAdvRegC, isGameSpkCFuel, isGameOpkCFuel,
    H0, mkStepAPqxdhHooks]
  cost_lb_walk

private theorem lb_koskSenderOkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)) (ik : E2EExpr ℓ MP Γ (EPB 32)) :
    72 * min nFuel S.N_id + 72 * nFuel ≤
      (koskSenderOkCFuel (S := S) (H0 ℓ MP) nFuel st ik).cost := by
  dsimp only [koskSenderOkCFuel, findHonestCFuel, isAdvRegC, H0, mkStepAPqxdhHooks]
  cost_lb_walk

private theorem lb_checkProvCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)) (bnd : E2EExpr ℓ MP Γ EBundleT) :
    72 * min nFuel S.N_id + 3208 * min nFuel S.N_spk_tot + 72 * min nFuel S.N_opk_tot ≤
      (checkProvCFuel (S := S) (H0 ℓ MP) nFuel st bnd).cost := by
  dsimp only [checkProvCFuel, findHonestCFuel, H0, mkStepAPqxdhHooks]
  cost_lb_walk

private theorem lb_partnerC {Γ : List (Ty (e2eSig ℓ))}
    (s : E2EExpr ℓ MP Γ (e2eInitiatorEntryTy ℓ S)) (r : E2EExpr ℓ MP Γ (e2eRespEntryTy ℓ S)) :
    6200 ≤ (partnerC (H0 ℓ MP) s r).cost := by
  dsimp only [partnerC, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_partnerRandKeyCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (rs : E2EExpr ℓ MP Γ (.list (e2eRespEntryTy ℓ S)))
    (s : E2EExpr ℓ MP Γ (e2eInitiatorEntryTy ℓ S)) :
    6200 * min nFuel S.N_recv_tot ≤ (partnerRandKeyCFuel (H0 ℓ MP) nFuel rs s).cost := by
  dsimp only [partnerRandKeyCFuel, partnerC, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_recordRespCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)) (r : E2EExpr ℓ MP Γ (e2eRespEntryTy ℓ S)) :
    6200 * min nFuel S.N_send_tot ≤ (recordRespCFuel (H0 ℓ MP) nFuel st r).cost := by
  dsimp only [recordRespCFuel, partnerC, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_initiateOpkBFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : E2EExpr ℓ MP Γ (EFinT S.N_id))
    (i : E2EExpr ℓ MP Γ (EFinT S.N_send_opk)) (bnd : E2EExpr ℓ MP Γ EBundleT) :
    360 * min nFuel S.N_id + 3280 * min nFuel S.N_spk_tot +
      144 * min nFuel S.N_opk_tot + 6200 * min nFuel S.N_recv_tot + 216 * nFuel ≤
      (initiateOpkBFuel (H0 ℓ MP) nFuel st u i bnd).cost := by
  dsimp only [initiateOpkBFuel, initiateCFuel, resolveSigPkCFuel, honestPeerCFuel, findHonestCFuel]
  cost_lb_walk [lb_koskBundleOkCFuel (S := S) (MP := MP) nFuel _ _,
    lb_checkProvCFuel (S := S) (MP := MP) nFuel _ _,
    lb_partnerRandKeyCFuel (S := S) (MP := MP) nFuel _ _]

private theorem lb_acceptOpkBFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (k : E2EExpr ℓ MP Γ (EFinT S.N_id))
    (j : E2EExpr ℓ MP Γ (EFinT S.N_recv)) (o : E2EExpr ℓ MP Γ (EFinT S.N_opk))
    (hdr : E2EExpr ℓ MP Γ EHdrT) :
    144 * min nFuel S.N_id + 6200 * min nFuel S.N_send_tot + 72 * nFuel ≤
      (acceptOpkBFuel (H0 ℓ MP) nFuel st k j o hdr).cost := by
  dsimp only [acceptOpkBFuel, findHonestCFuel]
  cost_lb_walk [lb_koskSenderOkCFuel (S := S) (MP := MP) nFuel _ _,
    lb_recordRespCFuel (S := S) (MP := MP) nFuel _ _]

private theorem lb_kiStepBodyClamped_init (qStart : ℕ) (b_on : QueryBudget) :
    367 * b_on.q_total + 360 * min b_on.q_total S.N_id +
      3280 * min b_on.q_total S.N_spk_tot + 144 * min b_on.q_total S.N_opk_tot +
      6200 * min b_on.q_total S.N_recv_tot ≤
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) qStart b_on).cost := by
  cost_lb_walk unfold [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC,
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC,
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedG,
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG]
    [lb_kiOk_loc (ℓ := ℓ) (S := S) (MP := MP) b_on.q_total
      (min qStart (min b_on.q_total S.N_send_tot)) (.fst .v0) (.snd .v0),
     lb_initiateOpkBFuel (ℓ := ℓ) (S := S) (MP := MP) b_on.q_total _ _ _ _]

private theorem lb_kiStepBodyClamped_acc (qStart : ℕ) (b_on : QueryBudget) :
    223 * b_on.q_total + 144 * min b_on.q_total S.N_id +
      6200 * min b_on.q_total S.N_send_tot ≤
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) qStart b_on).cost := by
  cost_lb_walk unfold [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC,
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC,
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedG,
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG]
    [lb_kiOk_loc (ℓ := ℓ) (S := S) (MP := MP) b_on.q_total
      (min qStart (min b_on.q_total S.N_send_tot)) (.fst .v0) (.snd .v0),
     lb_acceptOpkBFuel (ℓ := ℓ) (S := S) (MP := MP) b_on.q_total _ _ _ _ _]

private theorem kiStepBodyClamped_le_redsHalted_min_cost (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) qStart (onlineClampedBudget b)).cost ≤
      min
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePost.cost := by
  have h0 : (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
      (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) qStart (onlineClampedBudget b)).cost ≤
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) qStart (onlineClampedBudget b)).cost := le_rfl
  cost_lb_walk unfold [redsHalted,
    Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted,
    Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixHandlePreHalted,
    Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixHandlePostHalted,
    prefixKiStepHaltedC, prefixSubprogramsHalted,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC]

end StaticCostLB

/-! ## §5. Dispatcher Bound & Main Theorem `dynX_prefixKiStepHaltedC_le` -/

section MainTheorem

private theorem kiCond_le_tot (q_tot nInst M_cost nIO : ℕ)
    (hInst : nInst ≤ q_tot) (hLB : 223 * q_tot ≤ M_cost) (hnIO : 2 ^ 23 ≤ nIO) :
    1307000 * q_tot + 76000 * nInst + 1305000 ≤ 22000 * M_cost + 480 * (nIO + 1) := by
  omega

private abbrev kiDispB (q qStart N_send_tot M_cost nIO : ℕ) : ℕ :=
  22000 * M_cost + 480 * (nIO + 1) - (1307000 * q + 76000 * min qStart (min q N_send_tot) + 1305000)

private theorem ki_disp_const_le (c q qStart N_send_tot M_cost nIO : ℕ)
    (hc : c ≤ 200000000) (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB2 : 223 * q ≤ M_cost) :
    c ≤ kiDispB q qStart N_send_tot M_cost nIO := by
  unfold kiDispB
  have h1 : min qStart (min q N_send_tot) ≤ q :=
    le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  omega

private theorem ki_disp_wire_le (a c q qStart N_send_tot M_cost nIO : ℕ)
    (ha : a ≤ 98) (hc : c ≤ 39000000) (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB2 : 223 * q ≤ M_cost) :
    a * nIO + c ≤ kiDispB q qStart N_send_tot M_cost nIO := by
  unfold kiDispB
  have h1 : min qStart (min q N_send_tot) ≤ q :=
    le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have h2 : a * nIO ≤ 98 * nIO := Nat.mul_le_mul_right nIO ha
  omega

private theorem ki_disp_test_le (a q qStart N_send_tot N_recv_tot M_cost nIO : ℕ)
    (ha : a ≤ 360000) (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB2 : 223 * q ≤ M_cost) :
    a * min q N_send_tot + a * min q N_recv_tot ≤ kiDispB q qStart N_send_tot M_cost nIO := by
  unfold kiDispB
  have h1 : min qStart (min q N_send_tot) ≤ q :=
    le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have h2 : min q N_send_tot ≤ q := Nat.min_le_left _ _
  have h3 : min q N_recv_tot ≤ q := Nat.min_le_left _ _
  have h4 : a * min q N_send_tot ≤ 360000 * q := Nat.mul_le_mul ha h2
  have h5 : a * min q N_recv_tot ≤ 360000 * q := Nat.mul_le_mul ha h3
  omega

private theorem ki_disp_init_le (S : Setup) (q qStart M_cost nIO : ℕ)
    (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB1 : 367 * q + 360 * min q S.N_id + 3280 * min q S.N_spk_tot +
      144 * min q S.N_opk_tot + 6200 * min q S.N_recv_tot ≤ M_cost) :
    6517500 * min q S.N_id + 2610500 * min q S.N_spk_tot +
      2607000 * min q S.N_opk_tot + 120000 * min q S.N_send_tot +
      10430000 * min q S.N_recv_tot + 3910500 * q + 306 * nIO + 400000000 ≤
      kiDispB q qStart S.N_send_tot M_cost nIO := by
  unfold kiDispB
  have h1 : min qStart (min q S.N_send_tot) ≤ q :=
    le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have h2 : min q S.N_id ≤ q := Nat.min_le_left _ _
  have h3 : min q S.N_spk_tot ≤ q := Nat.min_le_left _ _
  have h4 : min q S.N_opk_tot ≤ q := Nat.min_le_left _ _
  have h5 : min q S.N_send_tot ≤ q := Nat.min_le_left _ _
  omega

private theorem ki_disp_acc_opk_le (S : Setup) (q qStart M_cost nIO : ℕ)
    (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB2 : 223 * q + 144 * min q S.N_id + 6200 * min q S.N_send_tot ≤ M_cost) :
    2612000 * min q S.N_id + 20000 * min q S.N_spk_tot +
      135000 * min q S.N_opk_tot + 10430000 * min q S.N_send_tot +
      20000 * min q S.N_recv_tot + 1303500 * q + 134 * nIO + 285000000 ≤
      kiDispB q qStart S.N_send_tot M_cost nIO := by
  unfold kiDispB
  have h1 : min qStart (min q S.N_send_tot) ≤ q :=
    le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have h2 : min q S.N_spk_tot ≤ q := Nat.min_le_left _ _
  have h3 : min q S.N_opk_tot ≤ q := Nat.min_le_left _ _
  have h4 : min q S.N_recv_tot ≤ q := Nat.min_le_left _ _
  omega

private theorem ki_disp_acc_noopk_le (S : Setup) (q qStart M_cost nIO : ℕ)
    (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB2 : 223 * q + 144 * min q S.N_id + 6200 * min q S.N_send_tot ≤ M_cost) :
    2612000 * min q S.N_id + 20000 * min q S.N_spk_tot +
      45000 * min q S.N_no_opk_tot + 10430000 * min q S.N_send_tot +
      20000 * min q S.N_recv_tot + 1303500 * q + 134 * nIO + 285000000 ≤
      kiDispB q qStart S.N_send_tot M_cost nIO := by
  unfold kiDispB
  have h1 : min qStart (min q S.N_send_tot) ≤ q :=
    le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have h2 : min q S.N_spk_tot ≤ q := Nat.min_le_left _ _
  have h3 : min q S.N_no_opk_tot ≤ q := Nat.min_le_left _ _
  have h4 : min q S.N_recv_tot ≤ q := Nat.min_le_left _ _
  omega

private theorem keyIndQenc_eq_initOpk {S : Setup} {ℓ : ℕ} {Pt : Type}
    (kq : KeyIndQuery S) {x}
    (hq : keyIndQenc (ℓ := ℓ) (Pt := Pt) kq = .inr (.inr (.inr (.inr (.inl x))))) :
    ∃ u i bnd, kq = .initiateOPK u i bnd ∧ x = (u, (i, bundleV (ℓ := ℓ) (Pt := Pt) bnd)) := by
  cases kq <;> dsimp only [keyIndQenc] at hq <;> cases hq
  exact ⟨_, _, _, rfl, rfl⟩

private theorem keyIndQenc_eq_initNoOpk {S : Setup} {ℓ : ℕ} {Pt : Type}
    (kq : KeyIndQuery S) {x}
    (hq : keyIndQenc (ℓ := ℓ) (Pt := Pt) kq = .inr (.inr (.inr (.inr (.inr (.inl x)))))) :
    ∃ u i bnd, kq = .initiateNoOPK u i bnd ∧ x = (u, (i, bundleV (ℓ := ℓ) (Pt := Pt) bnd)) := by
  cases kq <;> dsimp only [keyIndQenc] at hq <;> cases hq
  exact ⟨_, _, _, rfl, rfl⟩

private theorem keyIndQenc_eq_accOpk {S : Setup} {ℓ : ℕ} {Pt : Type}
    (kq : KeyIndQuery S) {x}
    (hq : keyIndQenc (ℓ := ℓ) (Pt := Pt) kq = .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) :
    ∃ k0 j0 o0 hdr, kq = .acceptOPK k0 j0 o0 hdr ∧
      x = (k0, (j0, (o0, hdrV (ℓ := ℓ) (Pt := Pt) hdr))) := by
  cases kq <;> dsimp only [keyIndQenc] at hq <;> cases hq
  exact ⟨_, _, _, _, rfl, rfl⟩

private theorem keyIndQenc_eq_accNoOpk {S : Setup} {ℓ : ℕ} {Pt : Type}
    (kq : KeyIndQuery S) {x}
    (hq : keyIndQenc (ℓ := ℓ) (Pt := Pt) kq =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) :
    ∃ k0 j0 l0 hdr, kq = .acceptNoOPK k0 j0 l0 hdr ∧
      x = (k0, (j0, (l0, hdrV (ℓ := ℓ) (Pt := Pt) hdr))) := by
  cases kq <;> dsimp only [keyIndQenc] at hq <;> cases hq
  exact ⟨_, _, _, _, rfl, rfl⟩

private theorem keyIndQenc_eq_ro {S : Setup} {ℓ : ℕ} {Pt : Type}
    (kq : KeyIndQuery S) {x}
    (hq : keyIndQenc (ℓ := ℓ) (Pt := Pt) kq =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) :
    kq = .roQuery x := by
  cases kq <;> dsimp only [keyIndQenc] at hq <;> cases hq
  rfl

private theorem keyIndQenc_eq_reg {S : Setup} {ℓ : ℕ} {Pt : Type}
    (kq : KeyIndQuery S) {x}
    (hq : keyIndQenc (ℓ := ℓ) (Pt := Pt) kq =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))))))) :
    kq = .registerKey x := by
  cases kq <;> dsimp only [keyIndQenc] at hq <;> cases hq
  rfl

private theorem cspecE2E_caseSum_var_zero
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
    {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    {Γ : List (Ty (e2eSig ℓ))} {t₁ t₂ t : Ty (e2eSig ℓ)}
    {l : E2EComp ℓ MP (t₁ :: .sum t₁ t₂ :: Γ) t}
    {r : E2EComp ℓ MP (t₂ :: .sum t₁ t₂ :: Γ) t}
    {v0 : (liftTy (Pt := Pt) (.sum t₁ t₂)).denote}
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {Q : (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (hl : ∀ x, v0 = .inl x → CSpecE2E ℓ w MP hWin qcs l (.cons x (.cons v0 ρ)) Q B)
    (hr : ∀ y, v0 = .inr y → CSpecE2E ℓ w MP hWin qcs r (.cons y (.cons v0 ρ)) Q B) :
    CSpecE2E ℓ w MP hWin qcs (.caseSum (.var .zero) l r) (.cons v0 ρ) Q B := by
  unfold CSpecE2E
  refine WSpec.mono
    (cspec_caseSum (Qe := fun z => z = v0) (Be := 0) (B := B)
      (espec_opFree _ _ rfl rfl)
      (fun x hx => hl x hx.symm)
      (fun y hy => hr y hy.symm))
    (fun y hy => hy) (Nat.zero_add B).le

private theorem cspecE2E_caseSum_root
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
    {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    {Γ₀ : List (Ty (e2eSig ℓ))} {sT t₁ t₂ t : Ty (e2eSig ℓ)}
    {l : E2EComp ℓ MP
      (t₁ :: sT :: .prod sT (.sum t₁ t₂) :: Γ₀) t}
    {r : E2EComp ℓ MP
      (t₂ :: sT :: .prod sT (.sum t₁ t₂) :: Γ₀) t}
    {st0 : (liftTy (Pt := Pt) sT).denote}
    {qv : (liftTy (Pt := Pt) (.sum t₁ t₂)).denote}
    {ρ₀ : Env (liftCtx (Pt := Pt) Γ₀)}
    {Q : (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (hl : ∀ x, qv = .inl x →
      CSpecE2E ℓ w MP hWin qcs l (.cons x (.cons st0 (.cons (st0, qv) ρ₀))) Q B)
    (hr : ∀ y, qv = .inr y →
      CSpecE2E ℓ w MP hWin qcs r (.cons y (.cons st0 (.cons (st0, qv) ρ₀))) Q B) :
    CSpecE2E ℓ w MP hWin qcs (.caseSum (.snd (.var (.succ .zero))) l r)
      (.cons st0 (.cons (st0, qv) ρ₀)) Q B := by
  unfold CSpecE2E
  refine WSpec.mono
    (cspec_caseSum (Qe := fun z => z = qv) (Be := 0) (B := B)
      (espec_opFree _ _ rfl rfl)
      (fun x hx => hl x hx.symm)
      (fun y hy => hr y hy.symm))
    (fun y hy => hy) (Nat.zero_add B).le

private theorem cspecE2E_pqxdh1KeyRealBodyClampedG_of_lb
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {S : Setup} {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
    {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    (hS : SetupFits32 S) (hPq : PqxdhCodecOK MP hWin qcs)
    (b_on : QueryBudget) (qStart M_cost nIO : ℕ) (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB1 : 367 * b_on.q_total + 360 * min b_on.q_total S.N_id +
      3280 * min b_on.q_total S.N_spk_tot + 144 * min b_on.q_total S.N_opk_tot +
      6200 * min b_on.q_total S.N_recv_tot ≤ M_cost)
    (hLB2 : 223 * b_on.q_total + 144 * min b_on.q_total S.N_id +
      6200 * min b_on.q_total S.N_send_tot ≤ M_cost)
    {Γ₀ : List (Ty (e2eSig ℓ))}
    (st0 : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote)
    (kq : KeyIndQuery S)
    (ρ₀ : Env (liftCtx (Pt := Pt) Γ₀))
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) st0)
    (ht : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq))) :
    CSpecE2E ℓ w MP hWin qcs
      (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG
        (H0 ℓ MP) b_on.q_total .zero (.snd (.var (.succ .zero))))
      (.cons st0 (.cons (st0, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) ρ₀))
      (fun _ => True)
      (kiDispB b_on.q_total qStart S.N_send_tot M_cost nIO) := by
  let q := b_on.q_total
  have hLBq : 223 * q ≤ M_cost :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hLB2)
  have hBInit := ki_disp_init_le S q qStart M_cost nIO hnIO23 hLB1
  have hBAcc1 := ki_disp_acc_opk_le S q qStart M_cost nIO hnIO23 hLB2
  have hBAcc2 := ki_disp_acc_noopk_le S q qStart M_cost nIO hnIO23 hLB2
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG]
  refine cspecE2E_caseSum_root (fun x1 _ => ?_) (fun r1 hr1 => ?_)
  · exact cspecE2E_le (cspecE2E_initPrin1KeyBFuel hS hPq q _ _ rfl)
      (ki_disp_const_le 40000000 q qStart S.N_send_tot M_cost nIO (by decide) hnIO23 hLBq)
  refine cspecE2E_caseSum_var_zero (fun x2 _ => ?_) (fun r2 hr2 => ?_)
  · exact cspecE2E_le (cspecE2E_corruptBFuel hS q _ _ rfl)
      (ki_disp_const_le 10000 q qStart S.N_send_tot M_cost nIO (by decide) hnIO23 hLBq)
  refine cspecE2E_caseSum_var_zero (fun x3 _ => ?_) (fun r3 hr3 => ?_)
  · exact cspecE2E_le (cspecE2E_genSpkBFuel hS hPq q _ _ _ hstInv rfl rfl)
      (ki_disp_const_le 200000000 q qStart S.N_send_tot M_cost nIO (by decide) hnIO23 hLBq)
  refine cspecE2E_caseSum_var_zero (fun x4 _ => ?_) (fun r4 hr4 => ?_)
  · exact cspecE2E_le (cspecE2E_genOpkBFuel hS hPq q _ _ _ _ rfl rfl rfl)
      (ki_disp_const_le 40000000 q qStart S.N_send_tot M_cost nIO (by decide) hnIO23 hLBq)
  refine cspecE2E_caseSum_var_zero (fun x5 h5 => ?_) (fun r5 hr5 => ?_)
  · obtain ⟨u, i, bnd, hkq, hx5⟩ := keyIndQenc_eq_initOpk kq
      (by rw [hr1, hr2, hr3, hr4, h5])
    subst hx5
    have hb32' : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl (.initiateOPK u i bnd))) :=
      hkq ▸ hb32
    have ht' : (BitCodec.encode (.inl (.inl (.initiateOPK u i bnd)) : (BhG S ℓ).Domain)).length ≤
        nIO := hkq ▸ ht
    obtain ⟨hbIk, hbSpk, hbOpk⟩ := (bundle32OkProp_initiateOPK_iff u i bnd).1 hb32'
    have hWire : 9 * bnd.spkSig.length + 9 * bnd.pqspkB.length + 9 * bnd.pqspkSig.length ≤ nIO :=
      (wire_initiateOPK_bundle_len_le u i bnd).trans ht'
    exact cspecE2E_le
      (cspecE2E_initiateOpkBFuel hS hPq q nIO _ _ _ _ hstInv rfl rfl rfl
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, bundleV]; exact hbIk.le)
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, bundleV]; exact hbSpk.le)
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, bundleV]; exact fun ⟨oid, opkB⟩ ho => (hbOpk oid opkB ho).le)
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, bundleV]; exact hWire))
      hBInit
  refine cspecE2E_caseSum_var_zero (fun x6 h6 => ?_) (fun r6 hr6 => ?_)
  · obtain ⟨u, i, bnd, hkq, hx6⟩ := keyIndQenc_eq_initNoOpk kq
      (by rw [hr1, hr2, hr3, hr4, hr5, h6])
    subst hx6
    have hb32' : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl (.initiateNoOPK u i bnd))) :=
      hkq ▸ hb32
    have ht' : (BitCodec.encode (.inl (.inl (.initiateNoOPK u i bnd)) : (BhG S ℓ).Domain)).length ≤
        nIO := hkq ▸ ht
    obtain ⟨hbIk, hbSpk, hbOpk⟩ := (bundle32OkProp_initiateNoOPK_iff u i bnd).1 hb32'
    have hWire : 9 * bnd.spkSig.length + 9 * bnd.pqspkB.length + 9 * bnd.pqspkSig.length ≤ nIO :=
      (wire_initiateNoOPK_bundle_len_le u i bnd).trans ht'
    exact cspecE2E_le
      (cspecE2E_initiateNoOpkBFuel hS hPq q nIO _ _ _ _ hstInv rfl rfl rfl
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, bundleV]; exact hbIk.le)
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, bundleV]; exact hbSpk.le)
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, bundleV]; exact fun ⟨oid, opkB⟩ ho => (hbOpk oid opkB ho).le)
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, bundleV]; exact hWire))
      hBInit
  refine cspecE2E_caseSum_var_zero (fun x7 h7 => ?_) (fun r7 hr7 => ?_)
  · obtain ⟨k0, j0, o0, hdr, hkq, hx7⟩ := keyIndQenc_eq_accOpk kq
      (by rw [hr1, hr2, hr3, hr4, hr5, hr6, h7])
    subst hx7
    have ht' : (BitCodec.encode (.inl (.inl (.acceptOPK k0 j0 o0 hdr)) : (BhG S ℓ).Domain)).length ≤
        nIO := hkq ▸ ht
    have hWire : 9 * hdr.ikAPk.length + 9 * hdr.ekAPk.length + 9 * hdr.kemCt.length ≤ nIO :=
      (wire_acceptOPK_hdr_len_le k0 j0 o0 hdr).trans ht'
    exact cspecE2E_le
      (cspecE2E_acceptOpkBFuel hS hPq q nIO _ _ _ _ _ hstInv rfl rfl rfl rfl
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, hdrV]; exact hWire))
      hBAcc1
  refine cspecE2E_caseSum_var_zero (fun x8 h8 => ?_) (fun r8 hr8 => ?_)
  · obtain ⟨k0, j0, l0, hdr, hkq, hx8⟩ := keyIndQenc_eq_accNoOpk kq
      (by rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, h8])
    subst hx8
    have ht' :
        (BitCodec.encode (.inl (.inl (.acceptNoOPK k0 j0 l0 hdr)) : (BhG S ℓ).Domain)).length ≤
          nIO := hkq ▸ ht
    have hWire : 9 * hdr.ikAPk.length + 9 * hdr.ekAPk.length + 9 * hdr.kemCt.length ≤ nIO :=
      (wire_acceptNoOPK_hdr_len_le k0 j0 l0 hdr).trans ht'
    exact cspecE2E_le
      (cspecE2E_acceptNoOpkBFuel hS hPq q nIO _ _ _ _ _ hstInv rfl rfl rfl rfl
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, hdrV]; exact hWire))
      hBAcc2
  refine cspecE2E_caseSum_var_zero (fun x9 _ => ?_) (fun r9 hr9 => ?_)
  · exact cspecE2E_le (cspecE2E_testBFuel hS q _ _ rfl)
      (ki_disp_test_le 360000 q qStart S.N_send_tot S.N_recv_tot M_cost nIO (by decide) hnIO23 hLBq)
  refine cspecE2E_caseSum_var_zero (fun x10 h10 => ?_) (fun r10 hr10 => ?_)
  · have hkq := keyIndQenc_eq_ro kq
      (by rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, h10])
    have ht' : (BitCodec.encode (.inl (.inl (.roQuery x10)) : (BhG S ℓ).Domain)).length ≤ nIO :=
      hkq ▸ ht
    have hWire : 9 * x10.length ≤ nIO := (wire_roQuery_len_le x10).trans ht'
    exact cspecE2E_le
      (cspecE2E_ro1KeyRealB hPq nIO _ _ rfl
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, env_get_zero]; exact hWire))
      (ki_disp_wire_le 98 39000000 q qStart S.N_send_tot M_cost nIO (by decide) (by decide)
        hnIO23 hLBq)
  refine cspecE2E_caseSum_var_zero (fun _ _ => ?_) (fun r11 hr11 => ?_)
  · exact retOF_le
  refine cspecE2E_caseSum_var_zero (fun _ _ => ?_) (fun r12 hr12 => ?_)
  · exact cspecE2E_le (cspecE2E_revealBFuel hS q _ _ rfl)
      (ki_disp_test_le 240000 q qStart S.N_send_tot S.N_recv_tot M_cost nIO (by decide) hnIO23 hLBq)
  refine cspecE2E_caseSum_var_zero (fun x13 h13 => ?_) (fun _ _ => ?_)
  · have hkq := keyIndQenc_eq_reg kq
      (by rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, h13])
    have ht' : (BitCodec.encode (.inl (.inl (.registerKey x13)) : (BhG S ℓ).Domain)).length ≤
        nIO := hkq ▸ ht
    have hWire : 9 * x13.length ≤ nIO := (wire_registerKey_len_le x13).trans ht'
    exact cspecE2E_le
      (cspecE2E_registerB hPq nIO _ _ rfl
        (by dsimp only [liftE2EExpr, liftCtx, liftVar, Expr.eval, Env.get, env_get_zero]; exact hWire))
      (ki_disp_wire_le 12 38000000 q qStart S.N_send_tot M_cost nIO (by decide) (by decide)
        hnIO23 hLBq)
  · exact cspecE2E_le (cspecE2E_revealSpkBFuel hS q _ _ _ rfl rfl)
      (ki_disp_const_le 20000 q qStart S.N_send_tot M_cost nIO (by decide) hnIO23 hLBq)

private theorem cspecE2E_bind_drvSt_pair
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
    {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    {t1 t2 t3 t4 t5 sT t7 qT outT : Ty (e2eSig ℓ)}
    {body : E2EComp ℓ MP
      (sT :: .prod sT qT :: [.prod (.prod t1 (.prod t2 (.prod t3 (.prod t4 (.prod t5 (.prod sT t7)))))) qT])
      outT}
    (σv : (liftTy (Pt := Pt)
      (.prod t1 (.prod t2 (.prod t3 (.prod t4 (.prod t5 (.prod sT t7))))))).denote)
    (qv : (liftTy (Pt := Pt) qT).denote)
    {B : ℕ}
    (hb : CSpecE2E ℓ w MP hWin qcs body
      (.cons σv.2.2.2.2.2.1 (.cons (σv.2.2.2.2.2.1, qv) (.cons (σv, qv) .nil)))
      (fun _ => True) B) :
    CSpecE2E ℓ w MP hWin qcs
      (.bind (.ret (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.fst .v0))))))) (.snd .v0)))
        (.bind (.ret (.fst (.var .zero))) body))
      (.cons (σv, qv) .nil)
      (fun _ => True) B := by
  unfold CSpecE2E at hb ⊢
  dsimp only [liftSessionComp, reSampC]
  refine WSpec.mono
    (cspec_bind (Q := fun _ => True) (Bc := 0) (Bk := B)
      (cspec_ret (espec_opFree _ _ rfl
        (Q := fun p => p = (σv.2.2.2.2.2.1, qv)) rfl))
      fun pq hpq => ?_)
    (fun _ _ => trivial) (Nat.zero_add B).le
  subst hpq
  refine WSpec.mono
    (cspec_bind (Q := fun _ => True) (Bc := 0) (Bk := B)
      (cspec_ret (espec_opFree _ _ rfl
        (Q := fun st0 => st0 = σv.2.2.2.2.2.1) rfl))
      fun st0 hst0 => ?_)
    (fun _ _ => trivial) (Nat.zero_add B).le
  subst hst0
  exact hb

private theorem cspecE2E_pqxdh1KeyRealStepClampedC_of_lb
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {S : Setup} {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
    {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    (hS : SetupFits32 S) (hPq : PqxdhCodecOK MP hWin qcs)
    (b_on : QueryBudget) (qStart M_cost nIO : ℕ) (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB1 : 367 * b_on.q_total + 360 * min b_on.q_total S.N_id +
      3280 * min b_on.q_total S.N_spk_tot + 144 * min b_on.q_total S.N_opk_tot +
      6200 * min b_on.q_total S.N_recv_tot ≤ M_cost)
    (hLB2 : 223 * b_on.q_total + 144 * min b_on.q_total S.N_id +
      6200 * min b_on.q_total S.N_send_tot ≤ M_cost)
    (σv : (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)).denote)
    (kq : KeyIndQuery S)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) σv.2.2.2.2.2.1)
    (ht : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq))) :
    CSpecE2E ℓ w MP hWin qcs
      (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S
        MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) b_on.q_total
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt (.fst .v0)) (.snd .v0))
      (Env.cons (σv, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil :
        Env (liftCtx (Pt := Pt)
          [.prod (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)
            (EKiQT S)]))
      (fun _ => True)
      (22000 * M_cost + 480 * (nIO + 1) -
        (1307000 * b_on.q_total + 76000 * min qStart (min b_on.q_total S.N_send_tot) +
          1305000)) :=
  cspecE2E_bind_drvSt_pair
    (t1 := Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy S ℓ)
    (t2 := .list (EFinT S.N_id))
    (t3 := .prod (.list (.prod (EFinT S.N_id) (EFinT S.N_recv)))
      (.list (.prod (EFinT S.N_id) (.prod (EFinT S.N_recv) (EFinT S.N_opk)))))
    (t4 := .list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ))
    (t5 := .list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ))
    (sT := e2eKeyIndStateTy ℓ S)
    (t7 := .prod .bool .bool)
    (qT := EKiQT S)
    (outT := .prod EKiRT (e2eKeyIndStateTy ℓ S))
    (body := Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG
      (H0 ℓ MP) b_on.q_total .zero (.snd (.var (.succ .zero))))
    σv (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)
    (cspecE2E_pqxdh1KeyRealBodyClampedG_of_lb hS hPq b_on qStart M_cost nIO hnIO23
      hLB1 hLB2
      (Γ₀ := [.prod (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)
        (EKiQT S)])
      σv.2.2.2.2.2.1 kq
      (Env.cons (σv, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil)
      hstInv ht hb32)

private theorem OpFreeExpr_lift_sumLeft {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)}
    (e : E2EExpr ℓ MP Γ (.sum α β)) :
    OpFreeExpr (liftE2EExpr (Pt := Pt) (sumLeft? e)) =
      OpFreeExpr (liftE2EExpr (Pt := Pt) e) := by
  simp only [sumLeft?, liftE2EExpr, OpFreeExpr, Expr.v0, Bool.and_true]

private theorem OpFreeExpr_lift_sumRight {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)}
    (e : E2EExpr ℓ MP Γ (.sum α β)) :
    OpFreeExpr (liftE2EExpr (Pt := Pt) (sumRight? e)) =
      OpFreeExpr (liftE2EExpr (Pt := Pt) e) := by
  simp only [sumRight?, liftE2EExpr, OpFreeExpr, Expr.v0, Bool.and_true]

private theorem OpFreeExpr_lift_optSumLeft {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)}
    (e : E2EExpr ℓ MP Γ (.opt (.sum α β))) :
    OpFreeExpr (liftE2EExpr (Pt := Pt) (optSumLeft? e)) =
      OpFreeExpr (liftE2EExpr (Pt := Pt) e) := by
  simp only [optSumLeft?, liftE2EExpr, OpFreeExpr, Expr.v0, Bool.and_true]

private theorem OpFreeExpr_lift_optSumRight {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)}
    (e : E2EExpr ℓ MP Γ (.opt (.sum α β))) :
    OpFreeExpr (liftE2EExpr (Pt := Pt) (optSumRight? e)) =
      OpFreeExpr (liftE2EExpr (Pt := Pt) e) := by
  simp only [optSumRight?, liftE2EExpr, OpFreeExpr, Expr.v0, Bool.and_true]

private theorem OpFreeExpr_lift_optZipE {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)}
    (a : E2EExpr ℓ MP Γ (.opt α))
    (b : E2EExpr ℓ MP Γ (.opt β)) :
    OpFreeExpr (liftE2EExpr (Pt := Pt) (optZipE a b)) =
      (OpFreeExpr (liftE2EExpr (Pt := Pt) a) && OpFreeExpr (liftE2EExpr (Pt := Pt) b)) := by
  simp only [optZipE, eLet, eCaseOpt, v, liftE2EExpr, OpFreeExpr, Bool.and_true]

private theorem OpFreeExpr_lift_bhBaseMirrorE {ℓ : ℕ} {S : Setup} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (dsE : E2EExpr ℓ MP Γ
      (e2eMirrorBaseTy S ℓ))
    (kqE : E2EExpr ℓ MP Γ
      (EKiQT S))
    (krE : E2EExpr ℓ MP Γ
      EKiRT) :
    OpFreeExpr (liftE2EExpr (Pt := Pt)
      (bhBaseMirrorE dsE kqE krE)) =
      (OpFreeExpr (liftE2EExpr (Pt := Pt) dsE) &&
        (OpFreeExpr (liftE2EExpr (Pt := Pt) kqE) && OpFreeExpr (liftE2EExpr (Pt := Pt) krE))) := by
  simp only [bhBaseMirrorE, kqInitSend?, kqAsInitPrin?, kqAsGenSPK?, kqAsGenOPK?, kqAsInitiateOPK?,
    kqAsInitiateNoOPK?, kqR1, kqR2, kqR3, kqR4, kqR5, krAsInitPrinResp?, krAsPkResp?,
    krAsBundleResp?, krAsHdrResp?, krR1, krR2, krR3, krR4, krR5, OpFreeExpr_lift_optZipE,
    OpFreeExpr_lift_optSumLeft, OpFreeExpr_lift_optSumRight, OpFreeExpr_lift_sumLeft,
    OpFreeExpr_lift_sumRight, optMapE, mbPrins, mbBundles, mbOpks, mbSends, bndSpkB, bndPqB, eLet,
    eCaseOpt, v, liftE2EExpr, OpFreeExpr, Bool.and_true]

private theorem OpFreeExpr_kiStep_ret {ℓ : ℕ} {S : Setup} {Pt : Type} {MP : ModelPrimArgs ℓ Pt} :
    OpFreeExpr (liftE2EExpr (Pt := Pt)
      (Expr.pair (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Γ := [.prod EKiRT
          (e2eKeyIndStateTy ℓ S),
          .prod (e2eDrvStateTy S ℓ)
            (EKiQT S)])
        (.fst .v0)
        (bhE2EMirrorE
          (Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetStE
            (.fst (.var (.succ .zero))) (.snd .v0))
          (.snd (.var (.succ .zero))) (.fst .v0)))) = true := by
  simp only [bhE2EMirrorE, Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetStE, kqAsCorruptIK?,
    kqAsRevealSpkSk?, kqAsAcceptOPK?, kqR1, kqR2, kqR3, kqR4, kqR5, kqR6, kqR7, kqR8, kqR9, kqR10,
    kqR11, kqR12, krAsCorrResp?, krAsSpkSkResp?, krAsAcceptFreshResp?, krAsDrKeyResp?, krR1, krR2,
    krR3, krR4, krR5, krR6, krR7, krR8, krR9,
    OpFreeExpr_lift_bhBaseMirrorE, OpFreeExpr_lift_optZipE, OpFreeExpr_lift_optSumLeft,
    OpFreeExpr_lift_optSumRight, OpFreeExpr_lift_sumRight, drvBase, drvCorrPrins, drvRevSpks,
    drvConsumedOpks, orE, isSomeE, eLet, eCaseOpt, v, Expr.v0, liftE2EExpr, OpFreeExpr,
    Bool.and_self]

private theorem cspec_kiStepLift1_shell {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    {capS : ℕ} (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (B_tot : ℕ)
    (body : E2EComp ℓ MP
      [.prod (e2eDrvStateTy S ℓ)
        (EKiQT S)]
      (.prod EKiRT
        (e2eDrvStateTy S ℓ)))
    (s1 : (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt).denote)
    (kq : KeyIndQuery S)
    {Γ1 : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ1
      (liftTy (Pt := Pt) (.prod (e2eDrvStateTy S ℓ)
        (EKiQT S))))
    (ρ1 : Env Γ1)
    (harg : OpFreeExpr argE = true)
    (hargV : argE.eval ρ1 = (s1, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq))
    (hBody : CSpecE2E ℓ w MP hWin qcs body
      (Env.cons (s1, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil :
        Env (liftCtx (Pt := Pt)
          [.prod (e2eDrvStateTy S ℓ)
            (EKiQT S)]))
      (fun _ => True) B_tot) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp argE body))
      ρ1 (fun _ => True) B_tot := by
  refine WSpec.mono
    (cspec_lift1Comp (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
      argE body ρ1
      (Qa := fun x => x = (s1, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq))
      (Q := fun _ => True) (Ba := 0) (Bb := B_tot)
      (espec_opFree argE ρ1 harg hargV)
      fun x hx => ?_)
    (fun _ _ => trivial) (Nat.zero_add B_tot).le
  subst hx
  exact cspecE2E_elim hBody

private theorem cspecE2E_kiStepBodyClampedC_of_lb {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {S : Setup} {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {capS : ℕ} {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    (hS : SetupFits32 S) (hPq : PqxdhCodecOK MP hWin qcs)
    (b_on : QueryBudget) (qStart M_cost nIO : ℕ) (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB1 : 367 * b_on.q_total + 360 * min b_on.q_total S.N_id +
      3280 * min b_on.q_total S.N_spk_tot + 144 * min b_on.q_total S.N_opk_tot +
      6200 * min b_on.q_total S.N_recv_tot ≤ M_cost)
    (hLB2 : 223 * b_on.q_total + 144 * min b_on.q_total S.N_id +
      6200 * min b_on.q_total S.N_send_tot ≤ M_cost)
    (s1 : (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt).denote)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) s1.2.2.2.2.2.1)
    (hmb : ∀ e ∈ s1.1.1, e.2.length ≤ 32)
    (kq : KeyIndQuery S)
    (ht : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq))) :
    CSpecE2E ℓ w MP hWin qcs
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
        (Pt := Pt) qStart b_on)
      (Env.cons (s1, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil :
        Env (liftCtx (Pt := Pt)
          [.prod (e2eDrvStateTy S ℓ)
            (EKiQT S)]))
      (fun _ => True)
      (22000 * M_cost + 480 * (nIO + 1)) := by
  have hLB_q : 223 * b_on.q_total ≤ M_cost :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hLB2)
  have hnInst_le : min qStart (min b_on.q_total S.N_send_tot) ≤ b_on.q_total :=
    le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have hCondLe : 1307000 * b_on.q_total +
      76000 * min qStart (min b_on.q_total S.N_send_tot) + 1305000 ≤
      22000 * M_cost + 480 * (nIO + 1) :=
    kiCond_le_tot b_on.q_total (min qStart (min b_on.q_total S.N_send_tot))
      M_cost nIO hnInst_le hLB_q hnIO23
  have hStep := cspecE2E_pqxdh1KeyRealStepClampedC_of_lb hS hPq b_on qStart M_cost nIO hnIO23
    hLB1 hLB2 s1 kq hstInv ht hb32
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC]
  exact cspecE2E_ite_sub
    (especE2E_kiQueryOkE hS hPq b_on.q_total
      (min qStart (min b_on.q_total S.N_send_tot)) s1 kq hmb hb32)
    hCondLe
    (fun _ =>
      cspecE2E_le
        (cspecE2E_bind (Q := fun _ => True) hStep
          fun _ _ => cspecE2E_ret (especE2E_opFree_true
            (OpFreeExpr_kiStep_ret (S := S) (Pt := Pt) (MP := MP))))
        (Nat.add_zero _).le)
    (fun _ =>
      retOF_le)

private noncomputable def kiStepShellWithSubs0 {Pt : Type}
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (vS : Var Γ (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)))
    (vQ : Var Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (body : E2EComp ℓ MP
      [.prod (e2eDrvStateTy S ℓ)
        (EKiQT S)]
      (.prod EKiRT
        (e2eDrvStateTy S ℓ))) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ
      (.prod (e2eTargetGameCodec S ℓ Pt).R
        (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT qStart))) :=
  .bind (.ret (.pair (.var vS) (.var vQ)))
    (.bind
      (Comp.bind
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp
          (.pair (.fst (.fst .v0)) (.snd .v0))
          body)
        (Comp.ret
          (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (I := e2eSessionTargetIface ℓ Pt)
          (t := .prod (e2eTargetGameCodec S ℓ Pt).R
            (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt))
          (.pair (.inl (.inl (.fst .v0))) (.snd .v0))))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v1))))))

private theorem prefixKiStepHaltedC_eq_shell {Pt : Type}
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (b_on : QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (vS : Var Γ (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)))
    (vQ : Var Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)) :
    prefixKiStepHaltedC
      (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart)
      b_on (.var vS) (.var vQ) =
    kiStepShellWithSubs0 S ℓ MP qStart vS vQ
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC (Pt := Pt) qStart b_on) :=
  rfl

private theorem cspec_e2eR_ret {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {capS : ℕ} {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {ρ : Env Γ} {Q : t.denote → Prop} {B : ℕ}
    (he : ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      e ρ Q B) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) (.ret e)) ρ Q B :=
  cspec_ret he

private theorem cspec_e2eR_bind_zero_left {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {capS : ℕ} {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t₁}
    {k : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (t₁ :: Γ) t₂}
    {ρ : Env Γ} {Qa : t₁.denote → Prop} {Q : t₂.denote → Prop} {B : ℕ}
    (hc : CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c) ρ Qa 0)
    (hk : ∀ x, Qa x → CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) k) (.cons x ρ) Q B) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) (.bind c k)) ρ Q B :=
  WSpec.mono (cspec_bind hc hk) (fun _ h => h) (Nat.zero_add B).le

private theorem cspec_e2eR_bind_zero_right {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {capS : ℕ} {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t₁}
    {k : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (t₁ :: Γ) t₂}
    {ρ : Env Γ} {Qa : t₁.denote → Prop} {Q : t₂.denote → Prop} {B : ℕ}
    (hc : CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c) ρ Qa B)
    (hk : ∀ x, Qa x → CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) k) (.cons x ρ) Q 0) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) (.bind c k)) ρ Q B :=
  cspec_bind hc hk

private theorem cspec_kiStepShellWithSubs0 {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    {capS : ℕ} (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (qStart B_tot : ℕ)
    (body : E2EComp ℓ MP
      [.prod (e2eDrvStateTy S ℓ)
        (EKiQT S)]
      (.prod EKiRT
        (e2eDrvStateTy S ℓ)))
    (s : (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)).denote)
    (kq : KeyIndQuery S)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (vS : Var Γ (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)))
    (vQ : Var Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (hρS : ρ.get vS = s) (hρQ : ρ.get vQ = keyIndQenc kq)
    (hBody : CSpecE2E ℓ w MP hWin qcs body
      (Env.cons (s.1, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil :
        Env (liftCtx (Pt := Pt)
          [.prod (e2eDrvStateTy S ℓ)
            (EKiQT S)]))
      (fun _ => True) B_tot) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (kiStepShellWithSubs0 S ℓ MP qStart vS vQ body))
      ρ (fun _ => True) B_tot := by
  dsimp only [kiStepShellWithSubs0]
  refine cspec_e2eR_bind_zero_left hWin
    (Qa := fun p => p = (s, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq))
    (cspec_e2eR_ret hWin (espec_opFree (.pair (.var vS) (.var vQ)) ρ rfl
      (by dsimp only [Expr.eval]; rw [hρS, hρQ])))
    fun p hp => ?_
  refine cspec_e2eR_bind_zero_right hWin (Qa := fun _ => True) ?_
    (fun _ _ => cspec_e2eR_ret hWin (espec_opFree _ _ rfl trivial))
  refine cspec_e2eR_bind_zero_right hWin (Qa := fun _ => True) ?_
    (fun _ _ => cspec_e2eR_ret hWin (espec_opFree _ _ rfl trivial))
  exact cspec_kiStepLift1_shell S ℓ MP w hWin qcs B_tot body
    s.1 kq (.pair (.fst (.fst .v0)) (.snd .v0)) (.cons p ρ) rfl
    (by rw [hp]; rfl)
    hBody

private theorem cspec_prefixKiStepHaltedC_var_le_qcs {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    {capS : ℕ} (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hPq : PqxdhCodecOK MP hWin qcs)
    (b : QueryBudget) (qStart M_cost : ℕ)
    (hM0 : (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) qStart (onlineClampedBudget b)).cost ≤ M_cost)
    (s : (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s)
    (kq : KeyIndQuery S)
    (ht : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (vS : Var Γ (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)))
    (vQ : Var Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (hρS : ρ.get vS = s) (hρQ : ρ.get vQ = keyIndQenc kq) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (prefixKiStepHaltedC
          (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart)
          (onlineClampedBudget b) (.var vS) (.var vQ))) ρ
      (fun _ => True)
      (22000 * M_cost + 480 * (sessionIOBound ℓ qep n + 1)) := by
  let b_on := onlineClampedBudget b
  let nIO := sessionIOBound ℓ qep n
  let B_tot := 22000 * M_cost + 480 * (nIO + 1)
  have hBody := cspecE2E_kiStepBodyClampedC_of_lb hS hPq b_on qStart M_cost nIO
    (sessionIOBound_ge_pow23 ℓ qep n)
    (le_trans (lb_kiStepBodyClamped_init (S := S) (MP := MP) qStart b_on) hM0)
    (le_trans (lb_kiStepBodyClamped_acc (S := S) (MP := MP) qStart b_on) hM0)
    s.1 (kiStInv_of_trackAInv hs) hs.2.mbPrins_short kq ht hb32
  have hShell := cspec_kiStepShellWithSubs0 S ℓ MP w hWin qcs qStart B_tot
    (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC (Pt := Pt) qStart b_on)
    s kq vS vQ ρ hρS hρQ hBody
  have hEq :
      CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
          (prefixKiStepHaltedC
            (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart)
            b_on (.var vS) (.var vQ))) ρ (fun _ => True) B_tot =
      CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
          (kiStepShellWithSubs0 S ℓ MP qStart vS vQ
            (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC (Pt := Pt) qStart b_on)))
        ρ (fun _ => True) B_tot :=
    congrArg
      (fun c => CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c) ρ (fun _ => True) B_tot)
      (prefixKiStepHaltedC_eq_shell S ℓ MP b_on qStart vS vQ)
  exact hEq.mpr hShell

private theorem cspec_prefixKiStepHaltedC_var_le_of_lb {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart M_cost : ℕ)
    (hM0 : (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) qStart (onlineClampedBudget b)).cost ≤ M_cost)
    (s : (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s)
    (kq : KeyIndQuery S)
    (ht : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (vS : Var Γ (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)))
    (vQ : Var Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (hρS : ρ.get vS = s) (hρQ : ρ.get vQ = keyIndQenc kq) :
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let nIO := sessionIOBound ℓ qep n
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (prefixKiStepHaltedC subs0 (onlineClampedBudget b) (.var vS) (.var vQ))) ρ
      (fun _ => True)
      (22000 * M_cost + 480 * (nIO + 1)) :=
  cspec_prefixKiStepHaltedC_var_le_qcs S ℓ MP qep w n hS hWin
    (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
    (pqxdhCodecOK_inst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
    b qStart M_cost hM0 s hs kq ht hb32 vS vQ ρ hρS hρQ

/-- Context-polymorphic `CSpec` bound on `prefixKiStepHaltedC subs0 (onlineClampedBudget b)
(.var vS) (.var vQ)`. -/
theorem cspec_prefixKiStepHaltedC_var_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s)
    (kq : KeyIndQuery S)
    (ht : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (vS : Var Γ (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)))
    (vQ : Var Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (hρS : ρ.get vS = s) (hρQ : ρ.get vQ = keyIndQenc kq) :
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let nIO := sessionIOBound ℓ qep n
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (prefixKiStepHaltedC subs0 (onlineClampedBudget b) (.var vS) (.var vQ))) ρ
      (fun _ => True)
      (22000 * min
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePost.cost +
      480 * (nIO + 1)) :=
  cspec_prefixKiStepHaltedC_var_le_of_lb S ℓ MP qep w n hS hWin hLaw hPtW hP hSpqr b qStart
    (min
      ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePre.cost
      ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePost.cost)
    (kiStepBodyClamped_le_redsHalted_min_cost S ℓ MP qep b qStart qDR qInst k)
    s hs kq ht hb32 vS vQ ρ hρS hρQ

/-- Context-polymorphic `dynX` bound on `prefixKiStepHaltedC subs0 (onlineClampedBudget b)
(.var vS) (.var vQ)`. -/
theorem dynX_prefixKiStepHaltedC_var_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s)
    (kq : KeyIndQuery S)
    (ht : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (vS : Var Γ (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)))
    (vQ : Var Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (hρS : ρ.get vS = s) (hρQ : ρ.get vQ = keyIndQenc kq) :
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let nIO := sessionIOBound ℓ qep n
    dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
          (prefixKiStepHaltedC subs0 (onlineClampedBudget b) (.var vS) (.var vQ)))) ρ ≤
      22000 * min
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePost.cost +
      480 * (nIO + 1) :=
  (cspec_prefixKiStepHaltedC_var_le S ℓ MP qep w n hS hWin hLaw hPtW hP hSpqr
    b qStart qDR qInst k s hs kq ht hb32 vS vQ ρ hρS hρQ).2

/-- **Guarded `dynX` bound (`cXH = 22000`, wire slope `480`) on shared `prefixKiStepHaltedC`**
at the shared call-site context `Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S), drvHaltedTy subs0,
(e2eTargetGameCodec S ℓ Pt).Q]` of `prefixHandlePreHalted:492` and `prefixHandlePostHalted:519`. -/
theorem dynX_prefixKiStepHaltedC_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart)).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s)
    (kq : KeyIndQuery S)
    (ht : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)))
    (ρ : Env [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
      .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
      drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
        MP.sp.decT MP.sp.encT qStart),
      (e2eTargetGameCodec S ℓ Pt).Q])
    (hρS : ρ.get (.succ (.succ .zero)) = s)
    (hρQ : ρ.get .zero = keyIndQenc kq) :
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let nIO := sessionIOBound ℓ qep n
    dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
          (prefixKiStepHaltedC subs0 (onlineClampedBudget b) .v2 .v0))) ρ ≤
      22000 * min
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePost.cost +
      480 * (nIO + 1) :=
  dynX_prefixKiStepHaltedC_var_le S ℓ MP qep w n hS hWin hLaw hPtW hP hSpqr
    b qStart qDR qInst k s hs kq ht hb32 (.succ (.succ .zero)) .zero ρ hρS hρQ

end MainTheorem

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXKi
