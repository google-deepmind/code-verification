/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds -- proof-setup: allow-public-import exported bucket defs
public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters -- proof-setup: allow-public-import exported adapters
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts -- proof-setup: allow-public-import exported ckaSrcSig
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK -- proof-setup: allow-public-import exported GsOK
public import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK -- proof-setup: allow-public-import RecvHooksSOK and RecvOpSOK
public import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK -- proof-setup: allow-public-import SendHooksSOK
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap -- proof-setup: allow-public-import prngChalAnsA_opCap and sessOpByteCap
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv -- proof-setup: allow-public-import exported op certs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.NatFieldsFit

/-!
# `PRNG` Hook, `init`, `finish`, and `ConfigEC` `SessOK` Certificates (`OuterDFPrngHooksSOK`)

**Not trusted.** Shared `SessOK` certificate layer for **`#55` (`SESS-ODF-5`, `B_prng`)** and
**`#58` (`SESS-ODF-8`, `B_prng_u`)**, parametric over `Ans`, `Wd`, `(xI, xS, xF)`, and individual
op/query/sampler budgets.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaHdrTy ckaPsTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (prngIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (admissibleLastLeakGuesses boolEq healedByE isSomeE leN ltOptE maxN orE
  partyEnc senderOfE validGuessE)
open CryptoGames.SM.Engine (HooksC Policy authOutE cAuthOKE cGsEpoch cGsInitE cGsTL cGsTy cGsWin
  cRecTy esAbort esG esH esMk esTy mkPartiesE modeCfgEC optNatLit realPartyE vpId vpMk vpRoot
  vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoGames.SM.Construction (Mode abortedPartiesE bucketParPaperAuthCfgEC fsTableEntryTy
  healEpoch hooksPRNGBucketParPaperC hooksPRNGBucketSplitPaperC hooksPRNGC
  initPRNGBucketHybridEStateC initPRNGEStateC isHonestHdrPRNGBucketE lookupPRNGBucketFC
  postLeakBucketE prngBucketCommitC prngBucketEsTy prngBucketFsRecvC prngBucketFsSendC
  prngBucketHsCache prngBucketHsCorrRoot prngBucketHsEmptyE prngBucketHsFTbl prngBucketHsLc
  prngBucketHsSetCache prngBucketHsSetCorrRoot prngBucketHsSetFTblAt prngBucketHsSetLc
  prngBucketHsTy prngBucketRedEsTy prngBucketRevealC prngBucketRevealForgedHdrC
  prngBucketRevealMainC prngBucketRevealSplitC prngBucketStartRecvC prngBucketStartRecvMainC
  prngBucketStartRecvSplitC prngBucketStartSendC prngCommitC prngEsTy prngFsRecvC prngFsSendC
  prngHsTy prngProcessCorrC prngRevealC prngStartRecvC prngStartSendC prngVpTy
  redPRNGAuthDFPaperBucketSplitProg redPRNGAuthDFPaperBucketSplitProgGen
  redPRNGAuthDFShiftedDir2PaperProg redPRNGAuthDFShiftedPaperGenProg
  redPRNGAuthDFShiftedPaperProg resolveCorrRootE rootPRNGBucketHybridC rootPRNGC tableLookupE
  validGuessBucketParPaperE)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (Fig8DFG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif BV256 Comp CostedReduction Env Expr IdKey Iface Ops PRNGTag PlainT
  PtT Sig Ty UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig ckaStT fig8CtOfV
  fig8CtV fig8SmCodecDF fsRecvStT fsSendStT lctOfV lctT lctV lpubOfV lpubT lpubV prngTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_sum_inl
  encode_sum_inr)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux guardRed_pos mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr
  compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaOpMacro
  compilePrngDFAtomic fSortCKA fig8CkaOpsShallow fig8SrcRDFT prngPureAuxBundle prngSampMacro)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyPrngDFShallowProg
  dummyPrngStage2AtomicProg redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_option_none_len
  encode_option_some_len encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navCode_length_le)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl prngCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst prefixedFlatSer
  prefixedFlatSer_bits prefixedFlatSer_time_le prngChalPrefix prngChalSer prngChalSer_bits_inr
  prngDom_tyFlat regQ_ge13)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (sessOK_callQueryVar)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (prng_gsuppFiniteAll sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch fig8DFRMatch_inl_none)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (prngSessQueryCode_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8CtOfV_fig8CtV lpubOfV_lpubV prngToQ
  prngWireBij)
open Computational.Proofs.WordRAM.Session.KitDFSimBridge (DFSimPkg.of_kitTripleEx)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFQueryFit sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal
  ckaDFCompilePureAuxRed_finish_sessOK ckaDFCompilePureAuxRed_handle_sessOK
  ckaDFCompilePureAuxRed_init_sessOK encode_lctOfV_len_eq encode_lpubOfV_len_eq
  fig8AdaptRDF_match_and_outBound fig8SplitIn_sessOK_sessDynKit idKey_valFitsW sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (aEnc_bv256_len ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  clampDFRed_dfSimPkg dummyFig8SmDFRed_dfSimPkg layK_sLayPt_eq sLayPtK
  valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK authOutE_sessOK
  gsOK_init)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvHooksSOK RecvOpSOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (SendHooksSOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_query liftReE_bool
  liftReE_caseOpt liftReE_fst liftReE_ite liftReE_letE liftReE_nat liftReE_nil liftReE_none
  liftReE_pair liftReE_snd liftReE_some liftReE_tconst liftReE_tget liftReE_tset liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimAnsOk PrimQueryBnd
  ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok defaultEExpr_ok eqEExpr_ok
  eqMExpr_ok eqPtExpr_ok fits_const_le fits_mono fsInitRecvExpr_ok fsInitSendExpr_ok
  fsRecv_n_slope_exact fsSendExpr_ok lamIExpr_ok optBytesLen prngInitExpr_ok prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (fitsBytesHead_of_ramWidthOK primAnsOk_prng_opCap primQueryBnd_of_sessDynKit_opCap primQueryBnd_prng_opCap prngChalBnd_of_opCap sessOpByteCap sessOpByteCap_eq shiftedBfsRecvOpCap shiftedBfsSendOpCap shiftedFsRecvPre shiftedFsRecvPost shiftedFsSendPre shiftedFsSendPost shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv (ckaOpMacro_fsReceive_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (prngSampMacro_bv256_ok pureAux_bind
  pureAux_caseOptC pureAux_caseSumC pureAux_iteC pureAux_of_noOps pureAux_op pureAux_query
  pureAux_ret pureAux_sample)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_B_prng_redOps v1SessionRedsHaltedClamped_B_prng_u_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf outerDFQinOf_hQin)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXF outerDFXI outerDFXS
  outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap prngChalAnsA_opCap
  prngSessQueryCode_opCap prng_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

local notation:25 h:25 " <~ " hB:26 => SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB
local notation:25 h:25 " <~T " hB:26 => SessOK.conseq h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB

private theorem bv256_fitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (x : BitVec 256) :
    Fits w (aEnc ℓ Pt .bv256 x).length := by
  rw [aEnc_bv256_len]
  exact lt_of_lt_of_le (by norm_num : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)

private theorem pt_fitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (p : Pt) :
    Fits w (aEnc ℓ Pt .pt p).length :=
  lt_of_le_of_lt (hPt p) (lt_of_lt_of_le (by norm_num : 768 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw))

/-! ## §1. `PRNGTag` Codomain `ValFitsW` / `Sat` and Tight Query/Sampler Certificates -/

section PrngQueryCerts

variable {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

omit [DecidableEq Pt] [Zero Pt] in

/-- Source `Iface` of `compilePrngDFAtomic` (reducible abbreviation). -/
@[expose, reducible] def prngSrcIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

omit [DecidableEq Pt] [Zero Pt] in
/-- Every `PRNGTag` codomain is `.opt BV256` or `.opt (.prod BV256 BV256)` — unconditionally
fitting `w` once `64 ≤ w` (zero `Pt` assumption!). -/
theorem prng_cod_valFitsW (hw : 64 ≤ w) (g : PRNGTag) (y : ((prngTargetIface ℓ Pt).cod g).denote) :
    ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod g) y := by
  cases g with
  | process | challPrng | corr =>
    cases y with | none => trivial | some v => exact bv256_fitsW hw v
  | challPrf =>
    cases y with | none => trivial | some pq => exact ⟨bv256_fitsW hw pq.1, bv256_fitsW hw pq.2⟩

/-- Map a source `CryptoGames.PRFPRNG.PRNGTag` to the corresponding target `ReductionDsl.PRNGTag`. -/
@[expose] def toTargetPRNGTag : CryptoGames.PRFPRNG.PRNGTag → PRNGTag
  | .process => .process | .challPrng => .challPrng | .challPrf => .challPrf | .corr => .corr

/-- Unwrapped `(prngPureAuxBundle …).queryMacro g` `SessOK` certificate, ready to pass directly
into `OuterDFPureAuxSOK.pureAux_query`. -/
theorem prngMacroQuery_ok {hw0 : 0 < w} (hw64 : 64 ≤ w)
    {A : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : CryptoGames.PRFPRNG.PRNGTag) {Bq : ℕ} (hWq : ∀ x, Wd.q (.inr (.inr (toTargetPRNGTag g))) x ≤ Bq) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g))
      (fun _ _ => True) Bq := by
  have hAux (gt : PRNGTag) (hW : ∀ x, Wd.q (.inr (.inr gt)) x ≤ Bq) :
      SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
        (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
          (Γ := [(prngTargetIface ℓ Pt).dom gt, .prod IdKey IdKey]) (.query gt (.var .zero)))
        (fun _ _ => True) Bq :=
    (liftReC_query (hw0 := hw0) (I := prngTargetIface ℓ Pt) (Γ := [(prngTargetIface ℓ Pt).dom gt, .prod IdKey IdKey]) gt
      (liftReE_var (hw0 := hw0) (fun _ => True) .zero) (Bq := Bq) (fun _ x _ _ _ => hW x)
      (fun _ _ y _ _ _ _ => ⟨prng_cod_valFitsW (ℓ := ℓ) (Pt := Pt) hw64 gt y, trivial⟩)) <~T (Nat.zero_add _).le
  cases g <;> exact hAux _ hWq

end PrngQueryCerts

/-! ## §2. `PrngOpCerts` (16-op `ckaOpMacro` Bundle) + `prngOpCerts_of_ops` -/

section PrngOpBundle

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}

local notation "fsS_den" => Ty.denote (fsSendStT (ℓ := ℓ) (Pt := Pt))
local notation "fsR_den" => Ty.denote (fsRecvStT (ℓ := ℓ) (Pt := Pt))
local notation "lpub_den" => Ty.denote (lpubT (ℓ := ℓ) (Pt := Pt))
local notation "lct_den" => Ty.denote (lctT (ℓ := ℓ) (Pt := Pt))
local notation "OpSOK" idOf:arg B0:arg op:arg P:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
    (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 op)) Q B
local notation "AuxOp" idOf:arg B0:arg op:arg Q:arg B:arg =>
  OpSOK idOf B0 op (fun ρ => envHd (envTl ρ) = (idOf Party.A, idOf Party.B)) Q B

/-- Complete 16-op `ckaOpMacro` `SessOK` certificate bundle at `prngTargetIface ℓ Pt` for `#55`
(`B_prng`) and `#58` (`B_prng_u`). -/
structure PrngOpCerts (idOf : Party → IdentityKey) (B0 B : ℕ)
    (SsInitPost : fsS_den → Prop) (RsInitPost : fsR_den → Prop)
    (FsSendPre : (fsS_den × (ℕ × Option Pt) × (lpub_den × Plain ℓ)) → Prop)
    (FsSendPost : (fsS_den × (ℕ × Option Pt) × (lpub_den × Plain ℓ)) → (fsS_den × lct_den) → Prop)
    (FsRecvPre : (fsR_den × (ℕ × Option Pt) × lct_den) → Prop)
    (FsRecvPost : (fsR_den × (ℕ × Option Pt) × lct_den) → Option (fsR_den × ℕ × (lpub_den × Plain ℓ)) → Prop)
    (EqMPre : ((lpub_den × Plain ℓ) × (lpub_den × Plain ℓ)) → Prop)
    (EqEPre : (lct_den × lct_den) → Prop)
    (DefaultEPost : lct_den → Prop)
    (BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BeqI BeqM BeqE BlamI BdefaultE : ℕ) : Prop where
  ckaInitA : AuxOp idOf B0 .ckaInitA (fun _ _ => True) BinitA
  ckaInitB : AuxOp idOf B0 .ckaInitB (fun _ _ => True) BinitB
  ckaSend : AuxOp idOf B0 .ckaSend (fun _ _ => True) BckaSend
  ckaReceive : AuxOp idOf B0 .ckaReceive (fun _ _ => True) BckaRecv
  prngInit : AuxOp idOf B0 .prngInit (fun _ _ => True) BprngInit
  prngUp : AuxOp idOf B0 .prngUp (fun _ _ => True) BprngUp
  fsInitSender : AuxOp idOf B0 .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS
  fsInitReceiver : AuxOp idOf B0 .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR
  fsSend : OpSOK idOf B0 .fsSend (fun ρ => FsSendPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun ρ y => FsSendPost (envHd ρ) y) BfsSend
  fsReceive : OpSOK idOf B0 (.fsReceive B) (fun ρ => FsRecvPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun ρ y => FsRecvPost (envHd ρ) y) BfsRecv
  eqT : AuxOp idOf B0 .eqT (fun _ _ => True) BeqT
  eqI : AuxOp idOf B0 .eqI (fun _ _ => True) BeqI
  eqM : OpSOK idOf B0 .eqM (fun ρ => EqMPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun _ _ => True) BeqM
  eqE : OpSOK idOf B0 .eqE (fun ρ => EqEPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun _ _ => True) BeqE
  lamI : AuxOp idOf B0 .lamI (fun _ _ => True) BlamI
  defaultE : AuxOp idOf B0 .defaultE (fun _ e => DefaultEPost e) BdefaultE

/-- Concrete constructor populating all 16 fields of `PrngOpCerts` directly from
`OuterDFPrngOps` + `OuterDFPrngOpsRecv.ckaOpMacro_fsReceive_ok`. -/
theorem prngOpCerts_of_ops (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (idOf : Party → IdentityKey) (qb : PrimQueryBnd C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 Wd)
    {capEnc capRaw pqB addrB serB mBM hBM mBE hBE B0 B BfsSend BfsRecv : ℕ}
    (pa : PrimAnsOk C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 A capEnc capRaw)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeadSend : FitsBytesHead w ℓ (max (capEnc + pqB + addrB) capRaw))
    (hHeadRecv : FitsBytesHead w ℓ (2 * serB + 80)) (hHeadEqM : FitsBytesHead w ℓ (2 * hBM))
    (hHeadEqE : FitsBytesHead w ℓ (2 * hBE))
    {SsInitPost : fsS_den → Prop} {RsInitPost : fsR_den → Prop}
    {FsSendPre : (fsS_den × (ℕ × Option Pt) × (lpub_den × Plain ℓ)) → Prop}
    {FsSendPost : (fsS_den × (ℕ × Option Pt) × (lpub_den × Plain ℓ)) → (fsS_den × lct_den) → Prop}
    {FsRecvPre : (fsR_den × (ℕ × Option Pt) × lct_den) → Prop}
    {FsRecvPost : (fsR_den × (ℕ × Option Pt) × lct_den) → Option (fsR_den × ℕ × (lpub_den × Plain ℓ)) → Prop}
    {EqMPre : ((lpub_den × Plain ℓ) × (lpub_den × Plain ℓ)) → Prop}
    {EqEPre : (lct_den × lct_den) → Prop} {DefaultEPost : lct_den → Prop}
    (hSsInit : ∀ ss : fsS_den, ss.2 = 0 → SsInitPost ss)
    (hRsInit : ∀ rs : fsR_den, rs.2.1 = 0 ∧ rs.2.2 = [] → RsInitPost rs)
    (hDefE : ∀ e : lct_den, e.1 = 0 ∧ e.2.1.1 = [] → DefaultEPost e)
    (hSendPre : ∀ x, FsSendPre x →
      x.1.2 + 1 < 2 ^ 60 ∧ x.2.2.1.2.1.length ≤ pqB ∧ optBytesLen x.2.2.1.2.2.2 ≤ addrB)
    (hSendPost : ∀ x res, FsSendPre x → res.1.2 = x.1.2 + 1 → res.2.1 = x.1.2 + 1 → res.2.2.1.1.length ≤ capRaw →
      FsSendPost x res)
    (hSendBnd : (2 * qb.qHmac1 + 20000) + (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
        (qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase) +
        1377 * (6 * (capRaw / 32)) + 260000) ≤ BfsSend)
    (hRecvPre : ∀ x, FsRecvPre x → x.2.2.2.1.1.length ≤ serB ∧ x.2.2.1 < 2 ^ 60 ∧ x.1.2.1 < 2 ^ 60 ∧
        ∀ p ∈ x.1.2.2, p.1 < 2 ^ 60)
    (hRecvPost : ∀ x rs' idx' pub m, FsRecvPre x → rs'.2.1 < 2 ^ 60 → (∀ p ∈ rs'.2.2, p.1 < 2 ^ 60) →
      rs'.2.2.length ≤ min B0 x.1.2.2.length + maxForwardJumps →
      idx' ≤ B → idx' < 2 ^ 60 →
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8 →
      FsRecvPost x (some (rs', (idx', (pub, m)))))
    (hRecvNone : ∀ x, FsRecvPre x → FsRecvPost x none)
    (hRecvBnd : 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) +
      (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
      25001 * (2 * qb.qHmac1 + 20000) +
      qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 510000 ≤ BfsRecv)
    (hEqMPre : ∀ x, EqMPre x → min x.1.1.2.1.length x.2.1.2.1.length +
        min (optBytesLen x.1.1.2.2.2) (optBytesLen x.2.1.2.2.2) ≤ mBM ∧
      x.1.1.2.1.length ≤ hBM ∧ x.2.1.2.1.length ≤ hBM ∧
      optBytesLen x.1.1.2.2.2 ≤ hBM ∧ optBytesLen x.2.1.2.2.2 ≤ hBM)
    (hEqEPre : ∀ x, EqEPre x → min x.1.2.1.1.length x.2.2.1.1.length ≤ mBE ∧
      x.1.2.1.1.length ≤ hBE ∧ x.2.2.1.1.length ≤ hBE) :
    PrngOpCerts (A := A) (Wd := Wd) idOf B0 B SsInitPost RsInitPost FsSendPre FsSendPost
      FsRecvPre FsRecvPost EqMPre EqEPre DefaultEPost
      (qb.qPtBase + qb.qPtDh) 0 (max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh))
      (max qb.qPtBase qb.qPtDh) 0 (qb.qExtractPrf + qb.qRootExpand) 0 0 BfsSend BfsRecv qb.qPtEq qb.qPtEq
      (1377 * (3 * (ℓ / 32)) + 1377 * (mBM / w) + 230000) (1377 * (mBE / w) + 120000) qb.qPtLam 65000 where
  ckaInitA := ckaInitAExpr_ok hw hPt qb _
  ckaInitB := ckaInitBExpr_ok _
  ckaSend := ckaSendExpr_ok hw hPt qb _
  ckaReceive := ckaRecvExpr_ok hw hPt qb _
  prngInit := prngInitExpr_ok _
  prngUp := prngUpExpr_ok hw qb _
  fsInitSender := (fsInitSendExpr_ok hw _).conseq (fun _ h => h) (fun _ _ _ h => hSsInit _ h) le_rfl
  fsInitReceiver := (fsInitRecvExpr_ok hw _).conseq (fun _ h => h) (fun _ _ _ h => hRsInit _ h) le_rfl
  fsSend := (fsSendExpr_ok hw qb pa (fun _ h => (hSendPre _ h.1).1) (fun _ h => (hSendPre _ h.1).2) hHeadSend).conseq
    (fun _ h => h) (fun _ res hp hres => hSendPost _ res hp.1 hres.1 hres.2.1 hres.2.2) hSendBnd
  fsReceive := ckaOpMacro_fsReceive_ok hw idOf qb B0 B serB BfsRecv hB0 hB hHeadRecv hRecvPre hRecvPost hRecvNone hRecvBnd
  eqT := eqPtExpr_ok qb _
  eqI := eqPtExpr_ok qb _
  eqM := eqMExpr_ok hw qb (fun ρ h => hEqMPre (envHd ρ) h.1) hHeadEqM
  eqE := eqEExpr_ok hw qb (fun ρ h => hEqEPre (envHd ρ) h.1) hHeadEqE
  lamI := lamIExpr_ok hw hPt qb _
  defaultE := (defaultEExpr_ok hw qb _).conseq (fun _ h => h) (fun _ _ _ h => hDefE _ h) le_rfl

end PrngOpBundle

/-! ## §3. `#55` (`B_prng`) Hooks, `initPRNGEStateC`, `modeCfgEC`, and `authOutE` Finish -/

section ShiftedPrngHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}

local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "lRC" => liftReC C K Dh encPt encT decT lam
local notation "lRE0" e:arg => lRE (prngTargetIface ℓ Pt) hw0 e
local notation "lRC0" c:arg => lRC (prngTargetIface ℓ Pt) hw0 c
local notation "SrcS" => ckaSrcSig ℓ Pt
local notation "SrcOO" idOf:arg B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "SrcII" => prngSrcIface ℓ Pt
local notation "PrngM" idOf:arg B0:arg => prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "pCtx" Γ:arg => mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "pTy" t:arg => Ty.denote (mapTy (fSortCKA ℓ Pt) t)
local notation "fsS_den" => Ty.denote (fsSendStT (ℓ := ℓ) (Pt := Pt))
local notation "fsR_den" => Ty.denote (fsRecvStT (ℓ := ℓ) (Pt := Pt))
local notation "lpub_den" => Ty.denote (lpubT (ℓ := ℓ) (Pt := Pt))
local notation "lct_den" => Ty.denote (lctT (ℓ := ℓ) (Pt := Pt))
local notation "pVpT" => (@prngVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "pPsT" => (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "pHdrT" => (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "pHsT" => (@prngHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "prngBHsT" => (@prngBucketHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "pRecT" => (cRecTy (KC := BitVec 256) (Γ := CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (CCoins := BitVec 256) (T := Pt) (I := Pt) (KR := BitVec 256) (RSt := BitVec 256) (K := BitVec 256)
  (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
  (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32))
local notation "pFsEntT" => (fsTableEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "pureAux_opP" =>
  pureAux_op (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "pureAux_sampleP" =>
  pureAux_sample (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "pureAux_queryP" =>
  pureAux_query (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "pureAux_bindP" =>
  pureAux_bind (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "pureAux_iteCP" =>
  pureAux_iteC (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "pureAux_caseOptCP" =>
  pureAux_caseOptC (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "pureAux_retP" =>
  pureAux_ret (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "SOK_E" idOf:arg B0:arg P:arg e:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (lRE0 (compilePureAuxExpr (PrngM idOf B0) e)) Q B
local notation "SOK_C" idOf:arg B0:arg P:arg c:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (lRC0 (compilePureAuxComp (PrngM idOf B0) c)) Q B
local notation "OpSOK" idOf:arg B0:arg op:arg P:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (lRE0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 op)) Q B
local notation "AuxOp" idOf:arg B0:arg op:arg Q:arg B:arg =>
  OpSOK idOf B0 op (fun ρ => envHd (envTl ρ) = (idOf Party.A, idOf Party.B)) Q B

/-- Virtual-party representation invariant on `(mapTy (fSortCKA ℓ Pt) prngVpTy).denote`,
tracking `SsOK` on `vS`, `RsOK` on `vR`, `vR k = none` above `tcur`, and `tcur ≤ epCap`. -/
structure PrngVpShape (SsOK : fsS_den → Prop) (RsOK : ℕ → fsR_den → Prop) (epCap : ℕ) (vp : pTy pVpT) : Prop where
  vs_ok : ∀ ss, vp.2.2.1 = some ss → SsOK ss
  vr_ok : ∀ k rs, vp.2.2.2.1 k = some rs → RsOK k rs
  vr_above : ∀ k > vp.2.2.2.2.2.2, vp.2.2.2.1 k = none
  tcur_le : vp.2.2.2.2.2.2 ≤ epCap

/-- Revealed `ps : psTy` vs `vp : prngVpTy`: identical `id` and `(vS, vR, γ, curCkaMsg, tcur)` tail. -/
@[expose] def psSameShapeAsPrngVp (ps : pTy pPsT) (vp : pTy pVpT) : Prop :=
  ps.1 = vp.1 ∧ ps.2.2 = vp.2.2

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- `ValFitsW` for mapped `prngHsTy` (unconditional once `64 ≤ w` and `hPt ≤ 768`!). -/
theorem prngHs_valFitsW (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (h : pTy pHsT) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) pHsT) h := by
  intro ep _
  cases h ep with
  | none => trivial
  | some val =>
    rcases val with ⟨tCached, σ?, kVal⟩
    exact ⟨pt_fitsW hw hPt tCached, by cases σ? with | none => trivial | some σ => exact bv256_fitsW hw σ,
      bv256_fitsW hw kVal⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- `ValFitsW` for mapped `prngVpTy` from `PrngVpShape`. -/
theorem prngVp_valFitsW (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {SsOK : fsS_den → Prop} {RsOK : ℕ → fsR_den → Prop} {epCap : ℕ} (hEp : Fits w epCap)
    (hSsF : ∀ ss, SsOK ss → Fits w ss.2)
    (hRsF : ∀ k rs, RsOK k rs → Fits w rs.2.1 ∧ Fits w rs.2.2.length ∧ ∀ e ∈ rs.2.2, Fits w e.1)
    (vp : pTy pVpT) (hvp : PrngVpShape SsOK RsOK epCap vp) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) pVpT) vp := by
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, lt_of_le_of_lt hvp.tcur_le hEp⟩
  · cases vp.2.1 with | none => trivial | some σ => exact bv256_fitsW hw σ
  · cases hvs : vp.2.2.1 with | none => trivial | some ss => exact ⟨bv256_fitsW hw ss.1, hSsF ss (hvp.vs_ok ss hvs)⟩
  · intro k _
    cases hvr : vp.2.2.2.1 k with
    | none => trivial
    | some rs =>
      obtain ⟨hri, hlen, hmem⟩ := hRsF k rs (hvp.vr_ok k rs hvr)
      exact ⟨bv256_fitsW hw rs.1, hri, hlen, fun e he => ⟨hmem e he, bv256_fitsW hw e.2⟩⟩
  · cases vp.2.2.2.2.1 with | inl p => exact pt_fitsW hw hPt p | inr x => exact bv256_fitsW hw x
  · cases vp.2.2.2.2.2.1 with | none => trivial | some p => exact pt_fitsW hw hPt p

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Context projection of `auxVar` shifts cleanly across `envTl`. -/
@[simp] theorem get_auxVar_cons {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt))
    (auxT : Ty (atomicSig ℓ Pt)) {Γ : List (Ty S₁)} {t : Ty S₁} (ρ : Env (mapCtx f auxT (t :: Γ))) :
    ρ.get (auxVar f auxT (t :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by cases ρ; rfl

private theorem sessOK_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0) Γ t}
    {Q : Env Γ → t.denote → Prop} {B₁ B₂ : ℕ} (h : SessOK w (aEnc ℓ Pt) A Wd P c Q B₁) (hle : B₁ ≤ B₂) :
    SessOK w (aEnc ℓ Pt) A Wd P c Q B₂ := h <~ hle

private theorem prngNoOps {Γ : List (Ty SrcS)} {t : Ty SrcS} (idOf : Party → IdentityKey) (B0 : ℕ)
    {P : Env (pCtx Γ) → Prop} (e : Expr (SrcOO idOf B0) Γ t) {Q : Env (pCtx Γ) → pTy t → Prop}
    (hno : ExprOps (fun _ => False) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (PrngM idOf B0) e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr (PrngM idOf B0) e).eval ρ)) :
    SOK_E idOf B0 P e Q 0 :=
  pureAux_of_noOps (I := prngTargetIface ℓ Pt) (hw0 := hw0) (PrngM idOf B0) e hno hfit hpost

private theorem prngRet {Γ : List (Ty SrcS)} {t : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {P : Env (pCtx Γ) → Prop} {e : Expr (SrcOO idOf B0) Γ t} {Q : Env (pCtx Γ) → pTy t → Prop} {B : ℕ}
    (he : SOK_E idOf B0 P e Q B) : SOK_C idOf B0 P (.ret e) Q B := he

private theorem prngPure {Γ : List (Ty SrcS)} {t : Ty SrcS} (idOf : Party → IdentityKey) (B0 : ℕ)
    {P : Env (pCtx Γ) → Prop} (e : Expr (SrcOO idOf B0) Γ t)
    (hno : ExprOps (fun _ => False) e := by simp [vpRoot, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (PrngM idOf B0) e) ρ := by
      intro _ _ _; simp [vpRoot, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]) :
    SOK_E idOf B0 P e (fun _ _ => True) 0 := prngNoOps idOf B0 e hno hfit (fun _ _ _ => trivial)

private theorem prngUnit {Γ : List (Ty SrcS)} (idOf : Party → IdentityKey) (B0 : ℕ)
    {P : Env (pCtx Γ) → Prop} : SOK_E idOf B0 P .unit (fun _ _ => True) 0 :=
  prngNoOps idOf B0 .unit trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)

private theorem prngRetPure {Γ : List (Ty SrcS)} {t : Ty SrcS} (idOf : Party → IdentityKey) (B0 : ℕ)
    {P : Env (pCtx Γ) → Prop} (e : Expr (SrcOO idOf B0) Γ t) {B : ℕ}
    (hno : ExprOps (fun _ => False) e := by simp [vpRoot, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (PrngM idOf B0) e) ρ := by
      intro _ _ _; simp [vpRoot, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]) :
    SOK_C idOf B0 P (.ret e) (fun _ _ => True) B :=
  (prngRet (prngPure idOf B0 e hno hfit)) <~ (Nat.zero_le B)

private theorem prngRetNone {Γ : List (Ty SrcS)} {t : Ty SrcS} (idOf : Party → IdentityKey) (B0 : ℕ)
    {P : Env (pCtx Γ) → Prop} {B : ℕ} :
    SOK_C idOf B0 P (.ret (.none : Expr (SrcOO idOf B0) Γ (.opt t))) (fun _ _ => True) B :=
  (prngRet (prngNoOps idOf B0 .none trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))) <~ (Nat.zero_le B)

private theorem prngBool {Γ : List (Ty SrcS)} (idOf : Party → IdentityKey) (B0 : ℕ)
    {P : Env (pCtx Γ) → Prop} (b : Bool) : SOK_E idOf B0 P (.bool b) (fun _ y => y = b) 0 :=
  prngNoOps idOf B0 (.bool b) trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)

private theorem prngNat {Γ : List (Ty SrcS)} (idOf : Party → IdentityKey) (B0 : ℕ)
    {P : Env (pCtx Γ) → Prop} (k : ℕ) (hk : Fits w k) : SOK_E idOf B0 P (.nat k) (fun _ y => y = k) 0 :=
  prngNoOps idOf B0 (.nat k) trivial (fun _ _ _ => hk) (fun _ _ _ => rfl)

private theorem prngNone {Γ : List (Ty SrcS)} {t : Ty SrcS} (idOf : Party → IdentityKey) (B0 : ℕ)
    {P : Env (pCtx Γ) → Prop} :
    SOK_E idOf B0 P (.none : Expr (SrcOO idOf B0) Γ (.opt t)) (fun _ y => y = none) 0 :=
  prngNoOps idOf B0 .none trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)

private theorem prngTconstNone {Γ : List (Ty SrcS)} {t : Ty SrcS} (idOf : Party → IdentityKey) (B0 : ℕ)
    {P : Env (pCtx Γ) → Prop} :
    SOK_E idOf B0 P (.tconst .none : Expr (SrcOO idOf B0) Γ (.tbl (.opt t))) (fun _ y => y = fun _ => none) 0 :=
  prngNoOps idOf B0 (.tconst .none) trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)

private theorem prngPair {Γ : List (Ty SrcS)} {t₁ t₂ : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {P : Env (pCtx Γ) → Prop} {a : Expr (SrcOO idOf B0) Γ t₁} {b : Expr (SrcOO idOf B0) Γ t₂}
    {Qa : Env (pCtx Γ) → pTy t₁ → Prop} {Qb : Env (pCtx Γ) → pTy t₂ → Prop} {Ba Bb : ℕ}
    (ha : SOK_E idOf B0 P a Qa Ba) (hb : SOK_E idOf B0 P b Qb Bb) :
    SOK_E idOf B0 P (.pair a b) (fun ρ (y : pTy t₁ × pTy t₂) => Qa ρ y.1 ∧ Qb ρ y.2) (Ba + Bb) := liftReE_pair ha hb

private theorem prngFst {Γ : List (Ty SrcS)} {t₁ t₂ : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {P : Env (pCtx Γ) → Prop} {a : Expr (SrcOO idOf B0) Γ (.prod t₁ t₂)}
    {Q : Env (pCtx Γ) → (pTy t₁ × pTy t₂) → Prop} {B : ℕ} (ha : SOK_E idOf B0 P a Q B) :
    SOK_E idOf B0 P (.fst a) (fun ρ y => ∃ p, Q ρ p ∧ y = p.1) B := liftReE_fst ha

private theorem prngSnd {Γ : List (Ty SrcS)} {t₁ t₂ : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {P : Env (pCtx Γ) → Prop} {a : Expr (SrcOO idOf B0) Γ (.prod t₁ t₂)}
    {Q : Env (pCtx Γ) → (pTy t₁ × pTy t₂) → Prop} {B : ℕ} (ha : SOK_E idOf B0 P a Q B) :
    SOK_E idOf B0 P (.snd a) (fun ρ y => ∃ p, Q ρ p ∧ y = p.2) B := liftReE_snd ha

private theorem prngSome {Γ : List (Ty SrcS)} {t : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {P : Env (pCtx Γ) → Prop} {a : Expr (SrcOO idOf B0) Γ t} {Q : Env (pCtx Γ) → pTy t → Prop} {B : ℕ}
    (ha : SOK_E idOf B0 P a Q B) :
    SOK_E idOf B0 P (.some a) (fun ρ y => ∃ v, Q ρ v ∧ y = some v) B := liftReE_some ha

private theorem prngTset {Γ : List (Ty SrcS)} {t : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {P : Env (pCtx Γ) → Prop} {m : Expr (SrcOO idOf B0) Γ (.tbl t)} {i : Expr (SrcOO idOf B0) Γ .nat}
    {a : Expr (SrcOO idOf B0) Γ t} {Qm : Env (pCtx Γ) → (ℕ → pTy t) → Prop} {Qi : Env (pCtx Γ) → ℕ → Prop}
    {Qa : Env (pCtx Γ) → pTy t → Prop} {Bm Bi Ba : ℕ}
    (hm : SOK_E idOf B0 P m Qm Bm) (hi : SOK_E idOf B0 P i Qi Bi) (ha : SOK_E idOf B0 P a Qa Ba) :
    SOK_E idOf B0 P (.tset m i a) (fun ρ tbl' => ∃ tbl idx val, Qm ρ tbl ∧ Qi ρ idx ∧ Qa ρ val ∧
      tbl' = Function.update tbl idx val) (Bm + (Bi + Ba)) := liftReE_tset hm hi ha

private theorem pureAux_var_eq {Γ : List (Ty SrcS)} {t : Ty SrcS} (idOf : Party → IdentityKey) (B0 : ℕ)
    (P : Env (pCtx Γ) → Prop) (v : Var Γ t) :
    SOK_E idOf B0 P (.var v) (fun ρ y => y = (compilePureAuxExpr (PrngM idOf B0) (.var v)).eval ρ) 0 :=
  prngNoOps idOf B0 (P := P) (.var v) trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)

private theorem prngBind {Γ : List (Ty SrcS)} {t₁ : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {P : Env (pCtx Γ) → Prop} {c : Comp (SrcOO idOf B0) SrcII Γ t₁} {Qc : Env (pCtx Γ) → pTy t₁ → Prop} {Bc : ℕ}
    (hc : SOK_C idOf B0 P c Qc Bc) {t₂ : Ty SrcS} {k : Comp (SrcOO idOf B0) SrcII (t₁ :: Γ) t₂}
    {Q : Env (pCtx Γ) → pTy t₂ → Prop} {Bk : ℕ}
    (hk : SOK_C idOf B0 (fun ρ' => P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) k (fun ρ' y => Q (envTl ρ') y) Bk) :
    SOK_C idOf B0 P (.bind c k) Q (Bc + Bk) := pureAux_bindP (PrngM idOf B0) hc hk

private abbrev AuxEq (idOf : Party → IdentityKey) (Γ : List (Ty SrcS)) : Env (pCtx Γ) → Prop :=
  fun ρ => ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)

private theorem prngOpAux {Γ : List (Ty SrcS)} (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp)
    {a : Expr (SrcOO idOf B0) Γ ((SrcOO idOf B0).dom o)}
    {Qa : Env (pCtx Γ) → pTy ((SrcOO idOf B0).dom o) → Prop}
    {Qm : Env [mapTy (fSortCKA ℓ Pt) ((SrcOO idOf B0).dom o), .prod IdKey IdKey] → pTy ((SrcOO idOf B0).cod o) → Prop}
    {Ba Bm : ℕ} (ha : SOK_E idOf B0 (AuxEq idOf Γ) a Qa Ba) (hm : AuxOp idOf B0 o Qm Bm) :
    SOK_E idOf B0 (AuxEq idOf Γ) (.op o a)
      (fun ρ y => ∃ x, Qa ρ x ∧ Qm (.cons x (.cons (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) .nil)) y)
      (Ba + Bm) :=
  pureAux_opP (PrngM idOf B0) o ha (fun _ _ hp _ => hp) hm

private theorem prngOpAuxT {Γ : List (Ty SrcS)} (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp)
    {a : Expr (SrcOO idOf B0) Γ ((SrcOO idOf B0).dom o)}
    {Qa : Env (pCtx Γ) → pTy ((SrcOO idOf B0).dom o) → Prop}
    {Qm : Env [mapTy (fSortCKA ℓ Pt) ((SrcOO idOf B0).dom o), .prod IdKey IdKey] → pTy ((SrcOO idOf B0).cod o) → Prop}
    {Ba Bm : ℕ} (ha : SOK_E idOf B0 (AuxEq idOf Γ) a Qa Ba) (hm : AuxOp idOf B0 o Qm Bm) :
    SOK_E idOf B0 (AuxEq idOf Γ) (.op o a) (fun _ _ => True) (Ba + Bm) :=
  (prngOpAux idOf B0 o ha hm).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

private theorem prngBindAux {Γ : List (Ty SrcS)} {t₁ : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {c : Comp (SrcOO idOf B0) SrcII Γ t₁} {Qc : Env (pCtx Γ) → pTy t₁ → Prop} {Bc : ℕ}
    (hc : SOK_C idOf B0 (AuxEq idOf Γ) c Qc Bc) {P : Env (pCtx Γ) → Prop} {t₂ : Ty SrcS}
    {k : Comp (SrcOO idOf B0) SrcII (t₁ :: Γ) t₂} {Q : Env (pCtx Γ) → pTy t₂ → Prop} {Bk : ℕ}
    (hAux : ∀ ρ, P ρ → AuxEq idOf Γ ρ)
    (hk : SOK_C idOf B0 (fun ρ' => P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) k (fun ρ' y => Q (envTl ρ') y) Bk) :
    SOK_C idOf B0 P (.bind c k) Q (Bc + Bk) :=
  pureAux_bindP (PrngM idOf B0) (hc.conseq hAux (fun _ _ _ h => h) le_rfl) hk

private theorem prngIte0 {Γ : List (Ty SrcS)} {t : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {P : Env (pCtx Γ) → Prop} {b : Expr (SrcOO idOf B0) Γ .bool} {c₁ c₂ : Comp (SrcOO idOf B0) SrcII Γ t}
    {Q : Env (pCtx Γ) → pTy t → Prop} {Bbody : ℕ}
    (hb : SOK_E idOf B0 P b (fun _ _ => True) 0)
    (h₁ : SOK_C idOf B0 (fun ρ => P ρ ∧ True) c₁ Q Bbody)
    (h₂ : SOK_C idOf B0 (fun ρ => P ρ ∧ True) c₂ Q Bbody) :
    SOK_C idOf B0 P (.ite b c₁ c₂) Q Bbody :=
  (pureAux_iteCP (PrngM idOf B0) (Q := Q) (Bbody := Bbody) hb h₁ h₂) <~ (Nat.zero_add _).le

private theorem prngCaseOpt0 {Γ : List (Ty SrcS)} {a t : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {P : Env (pCtx Γ) → Prop} {e : Expr (SrcOO idOf B0) Γ (.opt a)} {cn : Comp (SrcOO idOf B0) SrcII Γ t}
    {cs : Comp (SrcOO idOf B0) SrcII (a :: Γ) t} {Q : Env (pCtx Γ) → pTy t → Prop} {Bbody : ℕ}
    (he : SOK_E idOf B0 P e (fun _ _ => True) 0)
    (hn : SOK_C idOf B0 (fun ρ => P ρ ∧ True) cn Q Bbody)
    (hs : SOK_C idOf B0 (fun ρ' => P (envTl ρ') ∧ True) cs (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOK_C idOf B0 P (.caseOpt e cn cs) Q Bbody :=
  (pureAux_caseOptCP (PrngM idOf B0) (Q := Q) (Bbody := Bbody) he (fun _ _ _ _ => trivial) hn hs) <~ (Nat.zero_add _).le

private theorem prngQuery {Γ : List (Ty SrcS)} {idOf : Party → IdentityKey} {B0 : ℕ}
    (hw64 : 64 ≤ w) (g : CryptoGames.PRFPRNG.PRNGTag) {P : Env (pCtx Γ) → Prop}
    {argE : Expr (SrcOO idOf B0) Γ ((SrcII).dom g)} {Barg Bq : ℕ}
    (harg : SOK_E idOf B0 P argE (fun _ _ => True) Barg)
    (hWq : ∀ x, Wd.q (.inr (.inr (toTargetPRNGTag g))) x ≤ Bq) :
    SOK_C idOf B0 P (.query g argE) (fun _ _ => True) (Barg + Bq) :=
  (pureAux_queryP (PrngM idOf B0) g harg (fun _ _ _ _ => trivial)
    (prngMacroQuery_ok hw64 idOf B0 _ g hWq)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

private theorem prngBindOpt {Γ : List (Ty SrcS)} {a t : Ty SrcS} {idOf : Party → IdentityKey} {B0 : ℕ}
    {P : Env (pCtx Γ) → Prop} {c : Comp (SrcOO idOf B0) SrcII Γ (.opt a)}
    {cn : Comp (SrcOO idOf B0) SrcII (.opt a :: Γ) t} {cs : Comp (SrcOO idOf B0) SrcII (a :: .opt a :: Γ) t}
    {Q : Env (pCtx Γ) → pTy t → Prop} {Bc Bbody B : ℕ}
    (hc : SOK_C idOf B0 P c (fun _ _ => True) Bc)
    (hn : SOK_C idOf B0 (fun ρ => (P (envTl ρ) ∧ True) ∧ True) cn (fun ρ y => Q (envTl ρ) y) Bbody)
    (hs : SOK_C idOf B0 (fun ρ' => (P (envTl (envTl ρ')) ∧ True) ∧ True) cs
      (fun ρ' y => Q (envTl (envTl ρ')) y) Bbody)
    (hB : Bc + Bbody ≤ B := by omega) :
    SOK_C idOf B0 P (.bind c (.caseOpt .v0 cn cs)) Q B :=
  (prngBind hc (prngCaseOpt0 (pureAux_var_eq idOf B0 _ .zero <~T le_rfl)
    (hn.conseq (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) le_rfl) hs)) <~ hB

private theorem prngHonestCache_sessOK {Γ : List (Ty SrcS)} (idOf : Party → IdentityKey) (B0 : ℕ)
    {P : Env (pCtx Γ) → Prop} {tblE : Expr (SrcOO idOf B0) Γ (.tbl (.opt (.prod (.base .t) (.prod (.opt (.base .sig)) (.base .k)))))}
    {tE : Expr (SrcOO idOf B0) Γ .nat} {tnE : Expr (SrcOO idOf B0) (.prod (.base .t) (.prod (.opt (.base .sig)) (.base .k)) :: Γ) (.base .t)}
    {BeqT : ℕ} (hAux : ∀ ρ, P ρ → AuxEq idOf Γ ρ)
    (htbl : SOK_E idOf B0 P (.tget tblE tE) (fun _ _ => True) 0)
    (htn : SOK_E idOf B0 (AuxEq idOf (.prod (.base .t) (.prod (.opt (.base .sig)) (.base .k)) :: Γ)) tnE (fun _ _ => True) 0)
    (hEqT : AuxOp idOf B0 .eqT (fun _ _ => True) BeqT) :
    SOK_E idOf B0 P (Expr.caseOpt (.tget tblE tE) .none
      (.ite (Expr.op (O := SrcOO idOf B0) CKAOp.eqT (.pair (.fst .v0) tnE)) (.some (.snd .v0)) .none))
      (fun _ _ => True) BeqT := by
  refine (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := BeqT) htbl
    (fun _ _ _ _ => trivial) ((prngPure idOf B0 .none) <~T (Nat.zero_le _)) ?_) <~T (Nat.zero_add _).le
  have hEqCall := prngOpAux idOf B0 CKAOp.eqT (prngPair (prngPure idOf B0 (.fst .v0)) htn) hEqT
  exact (liftReE_ite hEqCall ((prngPure idOf B0 (.some (.snd .v0))) <~T le_rfl)
    ((prngPure idOf B0 .none) <~T le_rfl)).conseq
    (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1) (fun _ _ _ _ => trivial) (by omega)

/-- **`prngProcessCorrC` `SessOK` certificate**: charges `Bik + BqProc + BqCorr`. -/
theorem prngProcessCorrC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 : ℕ) {Γ : List (Ty SrcS)}
    {P : Env (pCtx Γ) → Prop} {ikOptE : Expr (SrcOO idOf B0) Γ (.opt (.base .i))} {Bik BqProc BqCorr : ℕ}
    (hik : SOK_E idOf B0 P ikOptE (fun _ _ => True) Bik)
    (hWProc : ∀ x, Wd.q (.inr (.inr PRNGTag.process)) x ≤ BqProc)
    (hWCorr : ∀ x, Wd.q (.inr (.inr PRNGTag.corr)) x ≤ BqCorr) :
    SOK_C idOf B0 P (prngProcessCorrC ikOptE) (fun _ _ => True) (Bik + BqProc + BqCorr) := by
  let retIn : Ty SrcS := .prod (.opt (.base .sig)) (.base .k)
  let retT : Ty SrcS := .opt retIn
  let G1 : List (Ty SrcS) := (.base .k : Ty SrcS) :: .opt (.base .k) :: Γ
  dsimp only [prngProcessCorrC]
  refine prngBindOpt (Γ := Γ) (t := retT) (Bbody := BqCorr) (B := Bik + BqProc + BqCorr) (prngQuery hw64 .process hik hWProc) ?_ ?_ (by omega)
  · exact prngRetNone (Γ := .opt (.base .k) :: Γ) (t := retIn) idOf B0
  · refine prngBindOpt (Γ := G1) (t := retT) (Bbody := 0) (B := BqCorr) (prngQuery hw64 .corr (prngUnit (Γ := G1) idOf B0) hWCorr) ?_ ?_ (by omega)
    · exact prngRetNone (Γ := .opt (.base .sig) :: G1) (t := retIn) idOf B0
    · exact prngRetPure (Γ := (.base .sig : Ty SrcS) :: .opt (.base .sig) :: G1) (t := retT) idOf B0 (.some (.pair (.some .v0) .v2))

/-- **`rootPRNGC` `SessOK` certificate**: takes the tight `max` across the 5 epoch regimes. -/
theorem rootPRNGC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 : ℕ) (mo : Mode)
    (htStar : Fits w mo.tStar) (htH : Fits w mo.tH) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {tE : Expr (SrcOO idOf B0) Γ .nat} {ikE : Expr (SrcOO idOf B0) Γ (.base .i)}
    {σvE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))}
    {Bt Bik Bσ BprngUp BqProc BqChallPrng BqChallPrf BqCorr : ℕ}
    (ht : SOK_E idOf B0 P tE (fun _ _ => True) Bt) (hik : SOK_E idOf B0 P ikE (fun _ _ => True) Bik)
    (hσ : SOK_E idOf B0 P σvE (fun _ _ => True) Bσ)
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPrngUp : AuxOp idOf B0 .prngUp (fun _ _ => True) BprngUp)
    (hWProc : ∀ x, Wd.q (.inr (.inr PRNGTag.process)) x ≤ BqProc)
    (hWChPrng : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrng)) x ≤ BqChallPrng)
    (hWChPrf : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrf)) x ≤ BqChallPrf)
    (hWCorr : ∀ x, Wd.q (.inr (.inr PRNGTag.corr)) x ≤ BqCorr) :
    SOK_C idOf B0 P (rootPRNGC mo tE ikE σvE) (fun _ _ => True)
      ((Bt + Bik + Bσ) + max (2 * BprngUp) (max (max (BqChallPrng + BqCorr) BqChallPrf) (BqProc + BqCorr))) := by
  let Bmax := max (2 * BprngUp) (max (max (BqChallPrng + BqCorr) BqChallPrf) (BqProc + BqCorr))
  let S3 : Ty SrcS := .prod .nat (.prod (.base .i) (.opt (.base .sig)))
  let G0 : List (Ty SrcS) := S3 :: Γ
  let retIn : Ty SrcS := .prod (.opt (.base .sig)) (.base .k)
  let retT : Ty SrcS := .opt retIn
  dsimp only [rootPRNGC]
  refine sessOK_le (by
    apply prngBind (prngRet (prngPair ht (prngPair hik hσ)))
    refine prngIte0 (Bbody := Bmax)
      (prngPure idOf B0 (.lt (.nat mo.tStar) (.fst .v0)) (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htStar])) ?_ ?_
    · refine prngCaseOpt0 (Bbody := Bmax) (prngPure idOf B0 (.snd (.snd .v0))) (prngRetNone (Γ := G0) (t := retIn) idOf B0) ?_
      have hUp := prngOpAux (Γ := .base .sig :: G0) idOf B0 CKAOp.prngUp (prngPure idOf B0 (.pair .v0 (.fst (.snd .v1)))) hPrngUp
      exact (prngRet (prngSome (prngPair (prngSome (prngFst hUp)) (prngSnd hUp)))).conseq
        (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1) (fun _ _ _ _ => trivial) (by dsimp only [Bmax]; omega)
    · refine prngIte0 (Bbody := Bmax)
        (prngPure idOf B0 (.eqN (.fst .v0) (.nat mo.tStar)) (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htStar])) ?_ ?_
      · refine prngIte0 (Bbody := Bmax)
          (prngPure idOf B0 (.and (.bool mo.tL.isSome) (.eqN (.fst .v0) (.nat mo.tH)))
            (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htH])) ?_ ?_
        · let G1 : List (Ty SrcS) := (.base .k : Ty SrcS) :: .opt (.base .k) :: G0
          refine prngBindOpt (Γ := G0) (t := retT) (Bbody := BqCorr) (B := Bmax) (prngQuery hw64 .challPrng (prngPure (Γ := G0) idOf B0 .none) hWChPrng) ?_ ?_ (by dsimp only [Bmax]; omega)
          · exact prngRetNone (Γ := .opt (.base .k) :: G0) (t := retIn) idOf B0
          · refine prngBindOpt (Γ := G1) (t := retT) (Bbody := 0) (B := BqCorr) (prngQuery hw64 .corr (prngUnit (Γ := G1) idOf B0) hWCorr) ?_ ?_ (by omega)
            · exact prngRetNone (Γ := .opt (.base .sig) :: G1) (t := retIn) idOf B0
            · exact prngRetPure (Γ := (.base .sig : Ty SrcS) :: .opt (.base .sig) :: G1) (t := retT) idOf B0 (.some (.pair (.some .v0) .v2))
        · let SkT : Ty SrcS := .prod (.base .sig) (.base .k)
          refine prngBindOpt (Γ := G0) (t := retT) (Bbody := 0) (B := Bmax) (prngQuery hw64 .challPrf (prngPure (Γ := G0) idOf B0 (.fst (.snd .v0))) hWChPrf) ?_ ?_ (by dsimp only [Bmax]; omega)
          · exact prngRetNone (Γ := .opt SkT :: G0) (t := retIn) idOf B0
          · exact prngRetPure (Γ := SkT :: .opt SkT :: G0) (t := retT) idOf B0 (.some (.pair (.some (.fst .v0)) (.snd .v0)))
      · refine prngIte0 (Bbody := Bmax)
          (prngPure idOf B0 (.and (.bool mo.tL.isSome) (.eqN (.fst .v0) (.nat mo.tH)))
            (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htH])) ?_ ?_
        · refine prngBindOpt (Γ := G0) (t := retT) (Bbody := 0) (B := Bmax) (prngQuery hw64 .process (prngPure (Γ := G0) idOf B0 .none) hWProc) ?_ ?_ (by dsimp only [Bmax]; omega)
          · exact prngRetNone (Γ := .opt (.base .k) :: G0) (t := retIn) idOf B0
          · exact prngRetPure (Γ := (.base .k : Ty SrcS) :: .opt (.base .k) :: G0) (t := retT) idOf B0 (.some (.pair .none .v0))
        · refine prngIte0 (Bbody := Bmax)
            (prngPure idOf B0 (.and (.bool mo.tL.isSome) (.lt (.fst .v0) (.nat mo.tH)))
              (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htH])) ?_ ?_
          · exact sessOK_le (prngProcessCorrC_sessOK hw64 idOf B0 (prngPure (Γ := G0) idOf B0 (.some (.fst (.snd .v0)))) hWProc hWCorr) (by dsimp only [Bmax]; omega)
          · refine prngBindOpt (Γ := G0) (t := retT) (Bbody := 0) (B := Bmax) (prngQuery hw64 .process (prngPure (Γ := G0) idOf B0 (.some (.fst (.snd .v0)))) hWProc) ?_ ?_ (by dsimp only [Bmax]; omega)
            · exact prngRetNone (Γ := .opt (.base .k) :: G0) (t := retIn) idOf B0
            · exact prngRetPure (Γ := (.base .k : Ty SrcS) :: .opt (.base .k) :: G0) (t := retT) idOf B0 (.some (.pair .none .v0))) (by omega)

/-- Shared helper: `abortedPartiesE γAE γBE` produces a pair of `PrngVpShape` virtual parties. -/
theorem abortedPartiesE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ)
    {SsOK : fsS_den → Prop} {RsOK : ℕ → fsR_den → Prop} (epCap : ℕ) {Γ : List (Ty SrcS)}
    {P : Env (pCtx Γ) → Prop} {γAE γBE : Expr (SrcOO idOf B0) Γ (.base .γ)} {BγA BγB : ℕ}
    (hγA : SOK_E idOf B0 P γAE (fun _ _ => True) BγA) (hγB : SOK_E idOf B0 P γBE (fun _ _ => True) BγB) :
    SOK_E idOf B0 P (abortedPartiesE γAE γBE)
      (fun _ (p : pTy pVpT × pTy pVpT) => PrngVpShape SsOK RsOK epCap p.1 ∧ PrngVpShape SsOK RsOK epCap p.2)
      (BγA + BγB) := by
  have mk : ∀ (p : Party) {γE : Expr (SrcOO idOf B0) Γ (.base .γ)} {Bγ : ℕ},
      SOK_E idOf B0 P γE (fun _ _ => True) Bγ →
      SOK_E idOf B0 P (vpMk (.bool (partyEnc p)) .none .none (.tconst .none) γE .none (.nat 0))
        (fun _ vp => PrngVpShape SsOK RsOK epCap vp) Bγ := fun p {_ _} hγ =>
    (prngPair (prngBool idOf B0 (partyEnc p)) (prngPair (prngNone (t := .base .sig) idOf B0) (prngPair (prngNone (t := .base .ss) idOf B0)
      (prngPair (prngTconstNone (t := .base .rs) idOf B0) (prngPair hγ (prngPair (prngNone (t := .base .i) idOf B0)
        (prngNat idOf B0 0 (Nat.two_pow_pos w)))))))).conseq (fun _ h => h)
      (fun _ vp _ ⟨_, _, hvs, hvr, _, _, htc⟩ =>
        { vs_ok := fun _ h => by rw [hvs] at h; cases h
          vr_ok := fun k _ hk => by have hn : vp.2.2.2.1 k = none := congrFun hvr k; rw [hn] at hk; cases hk
          vr_above := fun k _ => congrFun hvr k
          tcur_le := by rw [htc]; exact Nat.zero_le _ }) (by omega)
  exact prngPair (mk .A hγA) (mk .B hγB)

/-- Shared helper: `mkPartiesE γAE γBE σE ssE rsE` produces a pair of `PrngVpShape` parties. -/
theorem mkPartiesE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ)
    {SsInitPost : fsS_den → Prop} {RsInitPost : fsR_den → Prop}
    {SsOK : fsS_den → Prop} {RsOK : ℕ → fsR_den → Prop} (epCap : ℕ)
    (hSs : ∀ ss, SsInitPost ss → SsOK ss) (hRs : ∀ rs, RsInitPost rs → RsOK 0 rs)
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {γAE γBE : Expr (SrcOO idOf B0) Γ (.base .γ)}
    {σE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))} {ssE : Expr (SrcOO idOf B0) Γ (.base .ss)}
    {rsE : Expr (SrcOO idOf B0) Γ (.base .rs)} {BγA BγB Bσ Bss Brs : ℕ}
    (hγA : SOK_E idOf B0 P γAE (fun _ _ => True) BγA) (hγB : SOK_E idOf B0 P γBE (fun _ _ => True) BγB)
    (hσ : SOK_E idOf B0 P σE (fun _ _ => True) Bσ) (hss : SOK_E idOf B0 P ssE (fun _ ss => SsInitPost ss) Bss)
    (hrs : SOK_E idOf B0 P rsE (fun _ rs => RsInitPost rs) Brs) :
    SOK_E idOf B0 P (mkPartiesE γAE γBE σE ssE rsE)
      (fun _ (p : pTy pVpT × pTy pVpT) => PrngVpShape SsOK RsOK epCap p.1 ∧ PrngVpShape SsOK RsOK epCap p.2)
      (BγA + BγB + Bσ + Bss + Brs) := by
  have h0fit : Fits w 0 := Nat.two_pow_pos w
  dsimp only [mkPartiesE]
  refine (liftReE_letE (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    (prngPair hγA (prngPair hγB (prngPair hσ (prngPair hss hrs))))
    (prngNoOps idOf B0 (Γ := .prod (.base .γ) (.prod (.base .γ) (.prod (.opt (.base .sig)) (.prod (.base .ss) (.base .rs)))) :: Γ)
      (P := fun ρ' => P (envTl ρ') ∧ (True ∧ True ∧ True ∧ SsInitPost (envHd ρ').2.2.2.1 ∧ RsInitPost (envHd ρ').2.2.2.2))
      (Q := fun _ (p : pTy pVpT × pTy pVpT) => PrngVpShape SsOK RsOK epCap p.1 ∧ PrngVpShape SsOK RsOK epCap p.2)
      (.pair (vpMk (.bool (partyEnc .A)) (.fst (.snd (.snd .v0))) .none
          (.tset (.tconst .none) (.nat 0) (.some (.snd (.snd (.snd (.snd .v0)))))) (.fst .v0) .none (.nat 0))
        (vpMk (.bool (partyEnc .B)) (.fst (.snd (.snd .v0)))
          (.some (.fst (.snd (.snd (.snd .v0))))) (.tconst .none) (.fst (.snd .v0)) .none (.nat 0)))
      (by simp [vpMk, ExprOps, Expr.v0])
      (fun _ _ _ => by simp [vpMk, compilePureAuxExpr, exprFitsW, Expr.v0, h0fit])
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨⟨γA0, γB0, σ0, ss0, rs0⟩, _⟩; rcases hp with ⟨_, _, _, _, hss0, hrs0⟩
        dsimp only [vpMk, compilePureAuxExpr, Expr.eval, Expr.v0, ReductionDsl.MacroLift.mapVarAux, Env.get_cons_zero]
        exact ⟨{ vs_ok := fun _ h => nomatch h
                 vr_ok := fun k rs hk => by
                   dsimp only [Function.update] at hk
                   by_cases hk0 : k = 0 <;> simp [hk0] at hk
                   subst hk0; cases hk; exact hRs rs0 hrs0
                 vr_above := fun k hk => by dsimp only; simp [Nat.ne_of_gt (show k > 0 from hk)]
                 tcur_le := Nat.zero_le _ },
               { vs_ok := fun ss h => by cases Option.some.inj h; exact hSs ss0 hss0
                 vr_ok := fun _ _ h => nomatch h
                 vr_above := fun _ _ => rfl
                 tcur_le := Nat.zero_le _ }⟩))) <~ (by omega)

/-- Shared helper: `cGsInitE vAE vBE bE` satisfies `GsOK` at `used = 0`. -/
theorem cGsInitE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ)
    {SsOK : fsS_den → Prop} {RsOK : ℕ → fsR_den → Prop} {RecOK : pTy pRecT → Prop}
    (epCap idxCap maxAccCap : ℕ) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {vAE vBE : Expr (SrcOO idOf B0) Γ pVpT} {bE : Expr (SrcOO idOf B0) Γ .bool} {BvA BvB Bb : ℕ}
    (hvA : SOK_E idOf B0 P vAE (fun _ vp => PrngVpShape SsOK RsOK epCap vp) BvA)
    (hvB : SOK_E idOf B0 P vBE (fun _ vp => PrngVpShape SsOK RsOK epCap vp) BvB)
    (hb : SOK_E idOf B0 P bE (fun _ _ => True) Bb) :
    SOK_E idOf B0 P (cGsInitE vAE vBE bE)
      (fun _ g => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 (PrngVpShape SsOK RsOK epCap) RecOK g)
      (BvA + BvB + Bb) := by
  have h0fit : Fits w 0 := Nat.two_pow_pos w
  dsimp only [cGsInitE, CryptoGames.SM.Engine.cGsMk]
  refine (prngPair (prngPair hvA hvB) (prngPair hb (prngNoOps idOf B0 _
      (Q := fun _ t => t = ((false : Bool), ((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ)), (none : Option ℕ),
        ([] : List (pTy pRecT)), ([] : List (Bool × ℕ × ℕ)),
        ((fun (_ : ℕ) (_ : ℕ) => false), (fun (_ : ℕ) (_ : ℕ) => false)),
        ((fun (_ : ℕ) => (0 : ℕ)), (fun (_ : ℕ) => (0 : ℕ))), ([] : List ℕ), ([] : List (Bool × ℕ))))
      (by simp [ExprOps]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, h0fit])
      (fun _ _ _ => by simp [compilePureAuxExpr, Expr.eval])))).conseq
    (fun _ h => h) (fun _ g _ ⟨⟨hA, hB⟩, _, ht⟩ => by
      have hge : g = ((g.1.1, g.1.2), g.2.1, false, (0, 0), (0, 0), none, [], [],
        (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], []) := Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ht)
      rw [hge]; exact gsOK_init g.1.1 g.1.2 g.2.1 hA hB) (by omega)

private theorem initPrngArms_none {Γ : List (Ty SrcS)} {t0 : Ty SrcS} (idOf : Party → IdentityKey) (B0 : ℕ)
    {SsOK : fsS_den → Prop} {RsOK : ℕ → fsR_den → Prop} {RecOK : pTy pRecT → Prop}
    (epCap idxCap maxAccCap : ℕ) {BinitA BinitB : ℕ}
    (hInitA : AuxOp idOf B0 .ckaInitA (fun _ _ => True) BinitA)
    (hInitB : AuxOp idOf B0 .ckaInitB (fun _ _ => True) BinitB) :
    let G := t0 :: .base .kc :: .bool :: Γ
    SOK_E idOf B0 (AuxEq idOf G)
      (cGsInitE (vpT := pVpT) (.fst (abortedPartiesE (Expr.op (O := SrcOO idOf B0) CKAOp.ckaInitA .v1) (Expr.op (O := SrcOO idOf B0) CKAOp.ckaInitB .v1)))
        (.snd (abortedPartiesE (Expr.op (O := SrcOO idOf B0) CKAOp.ckaInitA .v1) (Expr.op (O := SrcOO idOf B0) CKAOp.ckaInitB .v1))) .v2)
      (fun _ g => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 (PrngVpShape SsOK RsOK epCap) RecOK g)
      ((BinitA + BinitB) + (BinitA + BinitB) + 0) := by
  intro G
  have hAb := abortedPartiesE_sessOK idOf B0 (SsOK := SsOK) (RsOK := RsOK) epCap
    ((prngOpAux (Γ := G) idOf B0 .ckaInitA (prngPure idOf B0 .v1) hInitA) <~T (Nat.zero_add _).le)
    ((prngOpAux (Γ := G) idOf B0 .ckaInitB (prngPure idOf B0 .v1) hInitB) <~T (Nat.zero_add _).le)
  exact cGsInitE_sessOK idOf B0 (RecOK := RecOK) epCap idxCap maxAccCap
    ((prngFst hAb).conseq (fun _ h => h) (fun _ _ _ ⟨_, hp, hq⟩ => hq ▸ hp.1) le_rfl)
    ((prngSnd hAb).conseq (fun _ h => h) (fun _ _ _ ⟨_, hp, hq⟩ => hq ▸ hp.2) le_rfl) (prngPure idOf B0 .v2)

private theorem initPrngArms_some {Γ : List (Ty SrcS)} {t0 : Ty SrcS} (idOf : Party → IdentityKey) (B0 : ℕ)
    {SsInitPost : fsS_den → Prop} {RsInitPost : fsR_den → Prop}
    {SsOK : fsS_den → Prop} {RsOK : ℕ → fsR_den → Prop} {RecOK : pTy pRecT → Prop}
    (epCap idxCap maxAccCap : ℕ) (hSs : ∀ ss, SsInitPost ss → SsOK ss) (hRs : ∀ rs, RsInitPost rs → RsOK 0 rs)
    {BinitA BinitB BfsInitS BfsInitR : ℕ}
    (hInitA : AuxOp idOf B0 .ckaInitA (fun _ _ => True) BinitA)
    (hInitB : AuxOp idOf B0 .ckaInitB (fun _ _ => True) BinitB)
    (hFsInitS : AuxOp idOf B0 .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    (hFsInitR : AuxOp idOf B0 .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR) :
    let G := (.prod (.opt (.base .sig)) (.base .k) : Ty SrcS) :: t0 :: .base .kc :: .bool :: Γ
    SOK_E idOf B0 (AuxEq idOf G)
      (cGsInitE (vpT := pVpT)
        (.fst (mkPartiesE (Expr.op (O := SrcOO idOf B0) CKAOp.ckaInitA .v2) (Expr.op (O := SrcOO idOf B0) CKAOp.ckaInitB .v2) (.fst .v0)
          (Expr.op (O := SrcOO idOf B0) CKAOp.fsInitSender (.snd .v0)) (Expr.op (O := SrcOO idOf B0) CKAOp.fsInitReceiver (.snd .v0))))
        (.snd (mkPartiesE (Expr.op (O := SrcOO idOf B0) CKAOp.ckaInitA .v2) (Expr.op (O := SrcOO idOf B0) CKAOp.ckaInitB .v2) (.fst .v0)
          (Expr.op (O := SrcOO idOf B0) CKAOp.fsInitSender (.snd .v0)) (Expr.op (O := SrcOO idOf B0) CKAOp.fsInitReceiver (.snd .v0)))) .v3)
      (fun _ g => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 (PrngVpShape SsOK RsOK epCap) RecOK g)
      (((0 + BinitA) + (0 + BinitB) + 0 + (0 + BfsInitS) + (0 + BfsInitR)) +
        ((0 + BinitA) + (0 + BinitB) + 0 + (0 + BfsInitS) + (0 + BfsInitR)) + 0) := by
  intro G
  have hMk := mkPartiesE_sessOK idOf B0 epCap hSs hRs
    ((prngOpAux (Γ := G) idOf B0 .ckaInitA (prngPure idOf B0 .v2) hInitA) <~T le_rfl)
    ((prngOpAux (Γ := G) idOf B0 .ckaInitB (prngPure idOf B0 .v2) hInitB) <~T le_rfl)
    (prngPure idOf B0 (.fst .v0))
    ((prngOpAux (Γ := G) idOf B0 .fsInitSender (prngPure idOf B0 (.snd .v0)) hFsInitS).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl)
    ((prngOpAux (Γ := G) idOf B0 .fsInitReceiver (prngPure idOf B0 (.snd .v0)) hFsInitR).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl)
  exact cGsInitE_sessOK idOf B0 (RecOK := RecOK) epCap idxCap maxAccCap
    ((prngFst hMk).conseq (fun _ h => h) (fun _ _ _ ⟨_, hp, hq⟩ => hq ▸ hp.1) le_rfl)
    ((prngSnd hMk).conseq (fun _ h => h) (fun _ _ _ ⟨_, hp, hq⟩ => hq ▸ hp.2) le_rfl) (prngPure idOf B0 .v3)

/-- **`initPRNGEStateC` `SessOK` certificate**: initializes `es : prngEsTy` satisfying
`GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 (PrngVpShape SsOK RsOK epCap) RecOK es.1`. -/
theorem initPRNGEStateC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 : ℕ) (mo : Mode)
    (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {SsInitPost : fsS_den → Prop} {RsInitPost : fsR_den → Prop}
    {SsOK : fsS_den → Prop} {RsOK : ℕ → fsR_den → Prop} {RecOK : pTy pRecT → Prop}
    (epCap idxCap maxAccCap : ℕ) (hSs : ∀ ss, SsInitPost ss → SsOK ss) (hRs : ∀ rs, RsInitPost rs → RsOK 0 rs)
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {bE : Expr (SrcOO idOf B0) Γ .bool}
    {Bb BsBv256 BlamI BinitA BinitB BprngUp BfsInitS BfsInitR BqProc BqChallPrng BqChallPrf BqCorr : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hb : SOK_E idOf B0 P bE (fun _ _ => True) Bb)
    (hWSamp : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hLamI : AuxOp idOf B0 .lamI (fun _ _ => True) BlamI)
    (hInitA : AuxOp idOf B0 .ckaInitA (fun _ _ => True) BinitA)
    (hInitB : AuxOp idOf B0 .ckaInitB (fun _ _ => True) BinitB)
    (hPrngUp : AuxOp idOf B0 .prngUp (fun _ _ => True) BprngUp)
    (hFsInitS : AuxOp idOf B0 .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    (hFsInitR : AuxOp idOf B0 .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR)
    (hWProc : ∀ x, Wd.q (.inr (.inr PRNGTag.process)) x ≤ BqProc)
    (hWChPrng : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrng)) x ≤ BqChallPrng)
    (hWChPrf : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrf)) x ≤ BqChallPrf)
    (hWCorr : ∀ x, Wd.q (.inr (.inr PRNGTag.corr)) x ≤ BqCorr) :
    let Broot := max (2 * BprngUp) (max (max (BqChallPrng + BqCorr) BqChallPrf) (BqProc + BqCorr))
    SOK_C idOf B0 P (initPRNGEStateC mo bE)
      (fun _ es => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 (PrngVpShape SsOK RsOK epCap) RecOK es.1)
      (Bb + BsBv256 + BlamI + Broot + 2 * (BinitA + BinitB + BfsInitS + BfsInitR)) := by
  intro Broot; dsimp only [initPRNGEStateC, esMk]
  refine sessOK_le (by
    apply prngBind (prngRet hb)
    apply prngBind (pureAux_sampleP (PrngM idOf B0) CKASamp.kc (prngPure (Γ := .bool :: Γ) idOf B0 .unit)
      (fun _ _ _ _ => trivial) (prngSampMacro_bv256_ok _ hWSamp (bv256_fitsW hw64) .kc (.inr (.inl rfl))))
    apply prngBindAux
      (rootPRNGC_sessOK hw64 idOf B0 mo htStar htH
        ((prngNat (Γ := .base .kc :: .bool :: Γ) idOf B0 0 (Nat.two_pow_pos w)) <~T le_rfl)
        ((prngOpAux (Γ := .base .kc :: .bool :: Γ) idOf B0 CKAOp.lamI (prngPure idOf B0 .unit) hLamI) <~T le_rfl)
        (prngPure idOf B0 .none) (fun _ hp => hp) hPrngUp hWProc hWChPrng hWChPrf hWCorr)
      (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1)
    refine pureAux_caseOptCP (PrngM idOf B0) (pureAux_var_eq idOf B0 _ .zero) (fun _ _ _ _ => trivial)
      (Bbody := 2 * (BinitA + BinitB + BfsInitS + BfsInitR)) ?_ ?_
    · exact (prngRet (prngPair (initPrngArms_none idOf B0 (RecOK := RecOK) epCap idxCap maxAccCap hInitA hInitB)
        (prngPure idOf B0 (.pair (.tconst .none) (.bool true))))).conseq
        (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1) (fun _ _ _ h => h.1) (by omega)
    · exact (prngRet (prngPair (initPrngArms_some idOf B0 (RecOK := RecOK) epCap idxCap maxAccCap hSs hRs hInitA hInitB hFsInitS hFsInitR)
        (prngPure idOf B0 (.pair (.tconst .none) (.bool false))))).conseq
        (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1) (fun _ _ _ h => h.1) (by omega)
  ) (by omega)

/-- **`prngStartSendC` `SessOK` certificate**: returns `SsInitPost ss` on any `some` result. -/
theorem prngStartSendC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 : ℕ) (mo : Mode)
    (htStar : Fits w mo.tStar) (htH : Fits w mo.tH) {SsInitPost : fsS_den → Prop}
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {hE : Expr (SrcOO idOf B0) Γ pHsT}
    {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy pVpT)} {pE : Expr (SrcOO idOf B0) Γ .bool}
    {tE : Expr (SrcOO idOf B0) Γ .nat} {γE : Expr (SrcOO idOf B0) Γ (.base .γ)}
    {σvE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))} {rE : Expr (SrcOO idOf B0) Γ (.opt (.base .ccoins))}
    {Bh Bt Bγ Bσ Br BsBv256 BckaSend BprngUp BfsInitS BqProc BqChallPrng BqChallPrf BqCorr : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOK_E idOf B0 P hE (fun _ _ => True) Bh) (ht : SOK_E idOf B0 P tE (fun _ _ => True) Bt)
    (hγ : SOK_E idOf B0 P γE (fun _ _ => True) Bγ) (hσ : SOK_E idOf B0 P σvE (fun _ _ => True) Bσ)
    (hr : SOK_E idOf B0 P rE (fun _ _ => True) Br)
    (hWSamp : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hCkaSend : AuxOp idOf B0 .ckaSend (fun _ _ => True) BckaSend)
    (hPrngUp : AuxOp idOf B0 .prngUp (fun _ _ => True) BprngUp)
    (hFsInitS : AuxOp idOf B0 .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    (hWProc : ∀ x, Wd.q (.inr (.inr PRNGTag.process)) x ≤ BqProc)
    (hWChPrng : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrng)) x ≤ BqChallPrng)
    (hWChPrf : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrf)) x ≤ BqChallPrf)
    (hWCorr : ∀ x, Wd.q (.inr (.inr PRNGTag.corr)) x ≤ BqCorr) :
    let Broot := max (2 * BprngUp) (max (max (BqChallPrng + BqCorr) BqChallPrf) (BqProc + BqCorr))
    SOK_C idOf B0 P (prngStartSendC mo hE ctxE pE tE γE σvE rE)
      (fun _ (y : Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Pt × Option (BitVec 256) × fsS_den) × pTy pHsT) =>
        ∀ res, y.1 = some res → SsInitPost res.2.2.2)
      ((Bh + Bt + Bγ + Bσ + Br) + BsBv256 + 4 * BckaSend + Broot + BfsInitS) := by
  intro Broot; dsimp only [prngStartSendC]
  refine sessOK_le (by
    apply prngBind (prngRet (prngPair hh (prngPair ht (prngPair hγ (prngPair hσ hr)))))
    apply prngBind (pureAux_caseOptCP (PrngM idOf B0) (prngPure idOf B0 (.snd (.snd (.snd (.snd .v0)))))
      (fun _ _ _ _ => trivial) (Bbody := BsBv256)
      ((pureAux_sampleP (PrngM idOf B0) CKASamp.ccoins (prngPure idOf B0 .unit) (fun _ _ _ _ => trivial)
        (prngSampMacro_bv256_ok _ hWSamp (bv256_fitsW hw64) .ccoins (.inr (.inr (.inl rfl))))) <~T (by omega))
      ((prngRet (prngPure idOf B0 .v0)) <~T (Nat.zero_le _)))
    let S5 : Ty SrcS := Ty.prod pHsT (.prod .nat (.prod (.base .γ) (.prod (.opt (.base .sig)) (.opt (.base .ccoins)))))
    have hSend1 := (prngOpAux (Γ := .base .ccoins :: S5 :: Γ) idOf B0 .ckaSend
      (prngPure idOf B0 (.pair (.fst (.snd (.snd .v1))) .v0)) hCkaSend) <~T le_rfl
    apply prngBindAux (rootPRNGC_sessOK hw64 idOf B0 mo htStar htH (prngPure idOf B0 (.fst (.snd .v1)))
        ((prngSnd (prngSnd hSend1)) <~T le_rfl) (prngPure idOf B0 (.fst (.snd (.snd (.snd .v1)))))
        (fun _ hp => hp) hPrngUp hWProc hWChPrng hWChPrf hWCorr)
      (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1)
    refine pureAux_caseOptCP (PrngM idOf B0) (pureAux_var_eq idOf B0 _ .zero) (fun _ _ _ _ => trivial)
      (Bbody := 3 * BckaSend + BfsInitS)
      ((prngRet (prngPair (prngNone idOf B0) (prngPure idOf B0 (.fst .v2)))).conseq (fun _ h => h)
        (fun _ _ _ hy _ hres => by rw [hy.1] at hres; cases hres) (Nat.zero_le _)) ?_
    let Stp : Ty SrcS := Ty.prod (.opt (.base .sig)) (.base .k)
    have hSend2 := (prngOpAux (Γ := Stp :: .opt Stp :: .base .ccoins :: S5 :: Γ) idOf B0 .ckaSend
      (prngPure idOf B0 (.pair (.fst (.snd (.snd .v3))) .v2)) hCkaSend) <~T le_rfl
    have hFS := (prngOpAux (Γ := Stp :: .opt Stp :: .base .ccoins :: S5 :: Γ) idOf B0 .fsInitSender
      (prngPure idOf B0 (.snd .v0)) hFsInitS).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
    exact (prngRet (prngPair (prngSome (prngPair (prngFst hSend2) (prngPair (prngFst (prngSnd hSend2))
        (prngPair (prngPure idOf B0 (.fst .v0)) hFS))))
      (prngTset (prngPure idOf B0 (.fst .v3)) (prngPure idOf B0 (.fst (.snd .v3)))
        (prngSome (prngPair (prngFst (prngSnd hSend2)) (prngPair (prngPure idOf B0 (.fst .v0)) (prngPure idOf B0 (.snd .v0)))))))).conseq
      (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1)
      (fun _ _ _ ⟨⟨_, ⟨_, _, _, hss⟩, hl⟩, _⟩ _ hres => by rw [hl] at hres; cases Option.some.inj hres; exact hss) (by omega)
  ) (by omega)

/-- **`prngStartRecvC` `SessOK` certificate**: returns `RsInitPost rs` on any `some (some …)` result. -/
theorem prngStartRecvC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 : ℕ) (mo : Mode)
    (htStar : Fits w mo.tStar) {RsInitPost : fsR_den → Prop} {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ pHsT} {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy pVpT)}
    {pE : Expr (SrcOO idOf B0) Γ .bool} {tE : Expr (SrcOO idOf B0) Γ .nat}
    {γE : Expr (SrcOO idOf B0) Γ (.base .γ)} {σvE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))}
    {tnE : Expr (SrcOO idOf B0) Γ (.base .t)} {Bh Bt Bγ Btn BeqT BckaRecv BqChallPrf BfsInitR : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOK_E idOf B0 P hE (fun _ _ => True) Bh) (ht : SOK_E idOf B0 P tE (fun _ _ => True) Bt)
    (hγ : SOK_E idOf B0 P γE (fun _ _ => True) Bγ) (htn : SOK_E idOf B0 P tnE (fun _ _ => True) Btn)
    (hEqT : AuxOp idOf B0 .eqT (fun _ _ => True) BeqT)
    (hCkaRecv : AuxOp idOf B0 .ckaReceive (fun _ _ => True) BckaRecv)
    (hFsInitR : AuxOp idOf B0 .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR)
    (hWChPrf : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrf)) x ≤ BqChallPrf) :
    SOK_C idOf B0 P (prngStartRecvC mo hE ctxE pE tE γE σvE tnE)
      (fun _ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) × fsR_den)) × pTy pHsT) =>
        ∀ res, y.1 = some (some res) → RsInitPost res.2.2)
      ((Bh + Bt + Bγ + Btn) + BeqT + 2 * BckaRecv + BqChallPrf + BfsInitR) := by
  dsimp only [prngStartRecvC]
  refine sessOK_le (by
    let S4 : Ty SrcS := Ty.prod pHsT (.prod .nat (.prod (.base .γ) (.base .t)))
    let CEnt : Ty SrcS := Ty.prod (.opt (.base .sig)) (.base .k)
    apply prngBind (prngRet (prngPair hh (prngPair ht (prngPair hγ htn))))
    have hHonest := prngHonestCache_sessOK (Γ := S4 :: Γ) idOf B0
      (P := fun ρ' => P (envTl ρ') ∧ (True ∧ (True ∧ (True ∧ True))))
      (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1)
      (prngPure idOf B0 (.tget (.fst .v0) (.fst (.snd .v0)))) (prngPure idOf B0 (.snd (.snd (.snd .v1)))) hEqT
    refine pureAux_caseOptCP (PrngM idOf B0) (Bbody := 2 * BckaRecv + BqChallPrf + BfsInitR) hHonest (fun _ _ _ _ => trivial) ?_ ?_
    · refine prngIte0 (Bbody := 2 * BckaRecv + BqChallPrf + BfsInitR)
        (prngPure idOf B0 (.and (.bool mo.auth) (.eqN (.fst (.snd .v0)) (.nat mo.tStar)))
          (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htStar])) ?_ ?_
      · refine sessOK_le (by
          have hRecv1 := (prngOpAux (Γ := S4 :: Γ) idOf B0 .ckaReceive
            (prngPure idOf B0 (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))) hCkaRecv) <~T le_rfl
          apply prngBindAux (pureAux_queryP (PrngM idOf B0) .challPrf (prngSnd hRecv1)
              (fun _ _ _ _ => trivial) (prngMacroQuery_ok hw64 idOf B0 _ .challPrf hWChPrf))
            (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1)
          refine pureAux_caseOptCP (PrngM idOf B0) (pureAux_var_eq idOf B0 _ .zero) (fun _ _ _ _ => trivial)
            (Bbody := BckaRecv + BfsInitR)
            ((prngRet (prngPair (prngNone idOf B0) (prngPure idOf B0 (.fst .v1)))).conseq (fun _ h => h)
              (fun _ _ _ hy _ hres => by rw [hy.1] at hres; cases hres) (Nat.zero_le _)) ?_
          let SkT : Ty SrcS := Ty.prod (.base .sig) (.base .k)
          have hRecv2 := (prngOpAux (Γ := SkT :: .opt SkT :: S4 :: Γ) idOf B0 .ckaReceive
            (prngPure idOf B0 (.pair (.fst (.snd (.snd .v2))) (.snd (.snd (.snd .v2))))) hCkaRecv) <~T le_rfl
          have hFR := (prngOpAux (Γ := SkT :: .opt SkT :: S4 :: Γ) idOf B0 .fsInitReceiver
            (prngPure idOf B0 (.snd .v0)) hFsInitR).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
          exact (prngRet (prngPair (prngSome (prngSome (prngPair (prngFst hRecv2)
            (prngPair (prngPure idOf B0 (.some (.fst .v0))) hFR)))) (prngPure idOf B0 (.fst .v2)))).conseq
            (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1.1)
            (fun _ _ _ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, rfl⟩, hl⟩, _⟩ _ hres => by rw [hl] at hres; cases Option.some.inj (Option.some.inj hres); exact hrs) (by omega)
        ) (by omega)
      · exact (prngRet (prngPair (prngSome (prngNone idOf B0)) (prngPure idOf B0 (.fst .v0)))).conseq
          (fun _ h => h) (fun _ _ _ ⟨⟨_, hv, hl⟩, _⟩ _ hres => by rw [hl, hv] at hres; cases hres) (Nat.zero_le _)
    · have hRecv3 := (prngOpAux (Γ := CEnt :: S4 :: Γ) idOf B0 .ckaReceive
        (prngPure idOf B0 (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1))))) hCkaRecv) <~T le_rfl
      have hFR := (prngOpAux (Γ := CEnt :: S4 :: Γ) idOf B0 .fsInitReceiver
        (prngPure idOf B0 (.snd .v0)) hFsInitR).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
      exact (prngRet (prngPair (prngSome (prngSome (prngPair (prngFst hRecv3)
        (prngPair (prngPure idOf B0 (.fst .v0)) hFR)))) (prngPure idOf B0 (.fst .v1)))).conseq
        (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1)
        (fun _ _ _ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, rfl⟩, hl⟩, _⟩ _ hres => by rw [hl] at hres; cases Option.some.inj (Option.some.inj hres); exact hrs) (by omega)
  ) (by omega)

/-- **`prngFsSendC` `SessOK` certificate** (polymorphic in hook state `hsT`). -/
theorem prngFsSendGen_sessOK (idOf : Party → IdentityKey) (B0 : ℕ)
    {FsSendPre : (fsS_den × (ℕ × Option Pt) × (lpub_den × Plain ℓ)) → Prop}
    {FsSendPost : (fsS_den × (ℕ × Option Pt) × (lpub_den × Plain ℓ)) → (fsS_den × lct_den) → Prop}
    {hsT : Ty SrcS} {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ hsT} {ssE : Expr (SrcOO idOf B0) Γ (.base .ss)}
    {hdrE : Expr (SrcOO idOf B0) Γ pHdrT} {mE : Expr (SrcOO idOf B0) Γ (.base .msg)}
    {Qh : Env (pCtx Γ) → pTy hsT → Prop} {Qss : Env (pCtx Γ) → fsS_den → Prop}
    {Qhdr : Env (pCtx Γ) → (ℕ × Option Pt) → Prop} {Qm : Env (pCtx Γ) → (lpub_den × Plain ℓ) → Prop}
    {Bh Bss Bhdr Bm BfsSend : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOK_E idOf B0 P hE Qh Bh) (hss : SOK_E idOf B0 P ssE Qss Bss)
    (hhdr : SOK_E idOf B0 P hdrE Qhdr Bhdr) (hm : SOK_E idOf B0 P mE Qm Bm)
    (hPre : ∀ ρ ss hdr m, P ρ → Qss ρ ss → Qhdr ρ hdr → Qm ρ m → FsSendPre (ss, hdr, m))
    (hFsSend : OpSOK idOf B0 .fsSend (fun ρ => FsSendPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (fun ρ y => FsSendPost (envHd ρ) y) BfsSend) :
    SOK_C idOf B0 P (.ret (.pair (.some (Expr.op (O := SrcOO idOf B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))) hE) :
        Comp (SrcOO idOf B0) SrcII Γ (.prod (.opt (.prod (.base .ss) (.base .ct))) hsT))
      (fun ρ (y : Option (fsS_den × lct_den) × pTy hsT) =>
        (∀ res, y.1 = some res → ∃ ss hdr m, Qss ρ ss ∧ Qhdr ρ hdr ∧ Qm ρ m ∧ FsSendPost (ss, hdr, m) res) ∧ Qh ρ y.2)
      ((Bh + Bss + Bhdr + Bm) + BfsSend) :=
  (prngRet (prngPair (prngSome (pureAux_opP (PrngM idOf B0) CKAOp.fsSend (prngPair hss (prngPair hhdr hm))
      (fun ρ x hp hx => ⟨hPre ρ x.1 x.2.1 x.2.2 hp hx.1 hx.2.1 hx.2.2, hAux ρ hp⟩) hFsSend)) hh)).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨_, ⟨x, hx, hpost⟩, hl⟩, hh'⟩ =>
      ⟨fun _ hres => by rw [hl] at hres; cases Option.some.inj hres; exact ⟨x.1, x.2.1, x.2.2, hx.1, hx.2.1, hx.2.2, hpost⟩, hh'⟩) (by omega)

/-- **`prngFsRecvC` `SessOK` certificate** (polymorphic in hook state `hsT`). -/
theorem prngFsRecvGen_sessOK (idOf : Party → IdentityKey) (B0 B : ℕ)
    {FsRecvPre : (fsR_den × (ℕ × Option Pt) × lct_den) → Prop}
    {FsRecvPost : (fsR_den × (ℕ × Option Pt) × lct_den) → Option (fsR_den × ℕ × (lpub_den × Plain ℓ)) → Prop}
    {hsT : Ty SrcS} {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ hsT} {rsE : Expr (SrcOO idOf B0) Γ (.base .rs)}
    {hdrE : Expr (SrcOO idOf B0) Γ pHdrT} {eE : Expr (SrcOO idOf B0) Γ (.base .ct)}
    {Qh : Env (pCtx Γ) → pTy hsT → Prop} {Qrs : Env (pCtx Γ) → fsR_den → Prop}
    {Qhdr : Env (pCtx Γ) → (ℕ × Option Pt) → Prop} {Qe : Env (pCtx Γ) → lct_den → Prop}
    {Bh Brs Bhdr Be BfsRecv : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOK_E idOf B0 P hE Qh Bh) (hrs : SOK_E idOf B0 P rsE Qrs Brs)
    (hhdr : SOK_E idOf B0 P hdrE Qhdr Bhdr) (he : SOK_E idOf B0 P eE Qe Be)
    (hPre : ∀ ρ rs hdr ct, P ρ → Qrs ρ rs → Qhdr ρ hdr → Qe ρ ct → FsRecvPre (rs, hdr, ct))
    (hFsRecv : OpSOK idOf B0 (.fsReceive B) (fun ρ => FsRecvPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (fun ρ y => FsRecvPost (envHd ρ) y) BfsRecv) :
    SOK_C idOf B0 P (.ret (.pair (.some (Expr.op (O := SrcOO idOf B0) (CKAOp.fsReceive B) (.pair rsE (.pair hdrE eE)))) hE) :
        Comp (SrcOO idOf B0) SrcII Γ (.prod (.opt (.opt (.prod (.base .rs) (.prod .nat (.base .msg))))) hsT))
      (fun ρ (y : Option (Option (fsR_den × ℕ × (lpub_den × Plain ℓ))) × pTy hsT) =>
        (∀ res, y.1 = some res → ∃ rs hdr ct, Qrs ρ rs ∧ Qhdr ρ hdr ∧ Qe ρ ct ∧ FsRecvPost (rs, hdr, ct) res) ∧ Qh ρ y.2)
      ((Bh + Brs + Bhdr + Be) + BfsRecv) :=
  (prngRet (prngPair (prngSome (pureAux_opP (PrngM idOf B0) (CKAOp.fsReceive B) (prngPair hrs (prngPair hhdr he))
      (fun ρ x hp hx => ⟨hPre ρ x.1 x.2.1 x.2.2 hp hx.1 hx.2.1 hx.2.2, hAux ρ hp⟩) hFsRecv)) hh)).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨_, ⟨x, hx, hpost⟩, hl⟩, hh'⟩ =>
      ⟨fun _ hres => by rw [hl] at hres; cases Option.some.inj hres; exact ⟨x.1, x.2.1, x.2.2, hx.1, hx.2.1, hx.2.2, hpost⟩, hh'⟩) (by omega)

/-- **`prngCommitC` `SessOK` certificate** (polymorphic in `hsT`, `0` extra work!). -/
theorem prngCommitGen_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) {hsT : Ty SrcS} {Γ : List (Ty SrcS)}
    {P : Env (pCtx Γ) → Prop} {hE : Expr (SrcOO idOf B0) Γ hsT} {newE : Expr (SrcOO idOf B0) Γ pVpT}
    {Qh : Env (pCtx Γ) → pTy hsT → Prop} {Qnew : Env (pCtx Γ) → pTy pVpT → Prop} {Bh Bnew : ℕ}
    (hh : SOK_E idOf B0 P hE Qh Bh) (hnew : SOK_E idOf B0 P newE Qnew Bnew) :
    SOK_C idOf B0 P (.ret (.pair (.some newE) hE) : Comp (SrcOO idOf B0) SrcII Γ (.prod (.opt pVpT) hsT))
      (fun ρ (y : Option (pTy pVpT) × pTy hsT) => (∀ v, y.1 = some v → Qnew ρ v) ∧ Qh ρ y.2) (Bh + Bnew) :=
  (prngRet (prngPair (prngSome hnew) hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨v0, hv0, hl⟩, hh'⟩ => ⟨fun _ hv => by rw [hl] at hv; cases Option.some.inj hv; exact hv0, hh'⟩) (by omega)

/-- **`prngRevealC` `SessOK` certificate**: **`0` queries, `0` ops**, returning `psSameShapeAsPrngVp ps vp0`! -/
theorem prngRevealC_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ pHsT} {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy pVpT)}
    {pE : Expr (SrcOO idOf B0) Γ .bool} {vpE : Expr (SrcOO idOf B0) Γ pVpT}
    {Qh : Env (pCtx Γ) → pTy pHsT → Prop} {Qvp : Env (pCtx Γ) → pTy pVpT → Prop} {Bh Bvp : ℕ}
    (hh : SOK_E idOf B0 P hE Qh Bh) (hvp : SOK_E idOf B0 P vpE Qvp Bvp) :
    SOK_C idOf B0 P (prngRevealC hE ctxE pE vpE)
      (fun ρ (y : Option (pTy pPsT) × pTy pHsT) =>
        (∀ ps, y.1 = some ps → ∃ vp0, Qvp ρ vp0 ∧ psSameShapeAsPrngVp ps vp0) ∧ Qh ρ y.2) (Bh + Bvp) := by
  dsimp only [prngRevealC];
  refine sessOK_le (by
    apply prngBind (prngRet (prngPair hh hvp))
    refine pureAux_caseOptCP (PrngM idOf B0) (Bbody := 0) (prngPure idOf B0 (vpRoot (.snd .v0))) (fun _ _ _ _ => trivial) ?_ ?_
    · exact prngRet (prngNoOps idOf B0 (Γ := .prod pHsT pVpT :: Γ) (.pair .none (.fst .v0))
        (by simp [ExprOps, Expr.v0]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
        (fun ρ hp _ => by rcases ρ with _ | ⟨⟨h0, vp0⟩, r⟩; exact ⟨fun _ hps => (nomatch hps), hp.1.2.1⟩))
    · exact prngRet (prngNoOps idOf B0 (Γ := .base .sig :: .prod pHsT pVpT :: Γ)
        (.pair (.some (realPartyE (.snd .v1) (vpΓ (.snd .v1)) .v0 (vpVS (.snd .v1)) (vpVR (.snd .v1)))) (.fst .v1))
        (by simp [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, ExprOps, Expr.v0, Expr.v1])
        (fun _ _ _ => by simp [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1])
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨σ, _ | ⟨⟨h0, vp0⟩, r⟩⟩
          dsimp only [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr, Expr.eval,
            Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
          exact ⟨fun ps hps => ⟨vp0, hp.1.2.2, by cases Option.some.inj hps; exact ⟨rfl, rfl⟩⟩, hp.1.2.1⟩))
  ) (by omega)

/-- **`modeCfgEC` `injectFullE` `SessOK` certificate** (`0` extra work). -/
theorem modeCfgEC_injectFullE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) (mo : Mode) (htStar : Fits w mo.tStar)
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {e : Expr (SrcOO idOf B0) Γ .nat} {Be : ℕ}
    (he : SOK_E idOf B0 P e (fun _ _ => True) Be) :
    SOK_E idOf B0 P ((modeCfgEC (SrcOO idOf B0) mo).injectFullE e) (fun _ _ => True) Be := by
  dsimp only [modeCfgEC]; cases mo.auth
  · exact (prngBool idOf B0 false) <~T (Nat.zero_le _)
  · exact (OuterDFPrngLiftE.liftReE_eqN he (prngNat idOf B0 mo.tStar htStar)) <~T (by omega)

/-- **`modeCfgEC` `challOKE` `SessOK` certificate** (`0` extra work). -/
theorem modeCfgEC_challOKE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) (mo : Mode) (htStar : Fits w mo.tStar)
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {e : Expr (SrcOO idOf B0) Γ .nat} {Be : ℕ}
    (he : SOK_E idOf B0 P e (fun _ _ => True) Be) :
    SOK_E idOf B0 P ((modeCfgEC (SrcOO idOf B0) mo).challOKE e) (fun _ _ => True) Be := by
  dsimp only [modeCfgEC]; cases mo.auth
  · exact (OuterDFPrngLiftE.liftReE_eqN he (prngNat idOf B0 mo.tStar htStar)) <~T (by omega)
  · exact (prngBool idOf B0 false) <~T (Nat.zero_le _)

/-- **`redPRNGAuthDFShiftedPaperGenProg.finish` `SessOK` certificate**: **`0` dynamic work!** -/
theorem redPRNGShifted_finish_sessOK
    (idOf : Party → IdentityKey) (B0 L B Δcka qep maxSkip l tStar : ℕ) (authH : Bool)
    (h2 : Fits w 2) (hL : Fits w L) (htStar : Fits w tStar)
    (hsum : Fits w (2 + Δcka) ∧ Fits w ((l - 1) + (2 + Δcka))) :
    SOK_C idOf B0 (fun _ => True) (redPRNGAuthDFShiftedPaperGenProg (ckaInitA := _) (ckaInitB := _)
      (ckaSend := _) (ckaReceive := _) (prngInit := _) (prngUp := _) (fsInitSender := _) (fsInitReceiver := _)
      (fsSend := _) (fsReceive := _) (eqT := _) (eqI := _) (eqM := _) (eqE := _) (lam := _) (defaultE := _)
      (sampKR := _) (sampKC := _) (sampCCoins := _) (sampI := _) (sampK := _) L B Δcka qep maxSkip l tStar authH).finish
      (fun _ _ => True) 0 :=
  prngRet (authOutE_sessOK (w := w) (enc := aEnc ℓ Pt) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    (PrngM idOf B0) (vpT := pVpT) (hsT := pHsT) (Γ := [prngEsTy, .bool]) L (2 + Δcka)
    (⟨true, some (l - 1), tStar⟩ : Mode).policy .v0 (fun _ => True) h2 hL htStar
    (fun _ hx => by cases Option.some.inj hx; exact ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hsum.2, hsum.1, hsum.2⟩)
    (by simp [ExprOps, Expr.v0]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0]))

/-! ### §4. `#58` (`B_prng_u`) Bucket Hooks, `initPRNGBucketHybridEStateC`, `ConfigEC`, & Finish -/

structure BucketHsOK (epCap fCap : ℕ) (h : pTy prngBHsT) : Prop where
  ftbl_len : ∀ ep, (h.2.1 ep).length ≤ fCap
  cr_le : ∀ eC σ, h.2.2.1 = some (eC, σ) → eC ≤ epCap
  lc_le : ∀ eL, h.2.2.2 = some eL → eL ≤ epCap

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem BucketHsOK.mono {epCap epCap' fCap fCap' : ℕ} {h : pTy prngBHsT}
    (hh : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap h) (hep : epCap ≤ epCap') (hf : fCap ≤ fCap') :
    BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap' fCap' h :=
  ⟨fun ep => (hh.ftbl_len ep).trans hf, fun eC σ hcr => (hh.cr_le eC σ hcr).trans hep,
   fun eL hlc => (hh.lc_le eL hlc).trans hep⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem BucketHsOK.empty (epCap : ℕ) : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap 0 ((fun _ => none), ((fun _ => []), (none, none))) :=
  ⟨(fun _ => le_rfl), (fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem BucketHsOK.setCache {epCap fCap : ℕ} {h : pTy prngBHsT} (c' : pTy pHsT)
    (hh : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap h) : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap (c', h.2) :=
  ⟨hh.ftbl_len, hh.cr_le, hh.lc_le⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem BucketHsOK.setFTblCons {epCap fCap : ℕ} {h : pTy prngBHsT} (t0 : ℕ) (entry : Pt × BitVec 256)
    (hh : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap h) :
    BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap (fCap + 1) (h.1, ((fun ep => if ep = t0 then entry :: h.2.1 t0 else h.2.1 ep), (h.2.2.1, h.2.2.2))) :=
  ⟨fun ep => by by_cases he : ep = t0 <;> simp only [he, ↓reduceIte, List.length_cons]
                · exact Nat.succ_le_succ (hh.ftbl_len t0)
                · exact (hh.ftbl_len ep).trans (Nat.le_succ _), hh.cr_le, hh.lc_le⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem BucketHsOK.setCorrRoot {epCap fCap : ℕ} {h : pTy prngBHsT} {e : ℕ} (σ : BitVec 256) (he : e ≤ epCap)
    (hh : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap h) :
    BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap (h.1, (h.2.1, (some (e, σ), h.2.2.2))) :=
  ⟨hh.ftbl_len, fun _ _ hcr => by cases Option.some.inj hcr; exact he, hh.lc_le⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem BucketHsOK.setLc {epCap fCap : ℕ} {h : pTy prngBHsT} {e : ℕ} (he : e ≤ epCap)
    (hh : BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap h) :
    BucketHsOK (ℓ := ℓ) (Pt := Pt) epCap fCap (h.1, (h.2.1, (h.2.2.1, some e))) :=
  ⟨hh.ftbl_len, hh.cr_le, fun _ hlc => by cases Option.some.inj hlc; exact he⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- `ValFitsW` for mapped `prngBucketHsTy` from `BucketHsOK epCap fCap`. -/
theorem bucketHs_valFitsW (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {epCap fCap : ℕ} (hEp : Fits w epCap) (hFCap : Fits w fCap) (h : pTy prngBHsT) (hh : BucketHsOK epCap fCap h) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) prngBHsT) h := by
  refine ⟨prngHs_valFitsW hw hPt h.1, fun ep _ => ⟨lt_of_le_of_lt (hh.ftbl_len ep) hFCap,
      fun e _ => ⟨pt_fitsW hw hPt e.1, bv256_fitsW hw e.2⟩⟩, ?_, ?_⟩
  · cases hcr : h.2.2.1 with | none => trivial | some p => exact ⟨lt_of_le_of_lt (hh.cr_le p.1 p.2 hcr) hEp, bv256_fitsW hw p.2⟩
  · cases hlc : h.2.2.2 with | none => trivial | some eL => exact lt_of_le_of_lt (hh.lc_le eL hlc) hEp

private theorem exprFitsW_compile_optNatLit (idOf : Party → IdentityKey) (B0 : ℕ) (tL : Option ℕ)
    (htL : ∀ x, tL = some x → Fits w x) {Γ : List (Ty SrcS)} (ρ : Env (pCtx Γ)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (PrngM idOf B0) (optNatLit tL)) ρ := by
  cases tL with | none => trivial | some x => exact htL x rfl

private theorem exprFitsW_postLeakBucketE (idOf : Party → IdentityKey) (B0 : ℕ) (tL : Option ℕ)
    (htL : ∀ x, tL = some x → Fits w x) {vpT : Ty SrcS} {Γ : List (Ty SrcS)}
    (ctxE : Expr (SrcOO idOf B0) Γ (cGsTy vpT)) (ρ : Env (pCtx Γ))
    (hctx : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (PrngM idOf B0) ctxE) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (PrngM idOf B0) (postLeakBucketE tL ctxE)) ρ := by
  refine ⟨hctx, ?_⟩
  cases ((compilePureAuxExpr (PrngM idOf B0) (CryptoGames.SM.Engine.cGsTL ctxE)).eval ρ) with
  | none => trivial
  | some _ => exact OuterDFEnginePureSOK.exprFitsW_ltOptE (exprFitsW_compile_optNatLit idOf B0 tL htL _) trivial

/-- **`postLeakBucketE` `SessOK` certificate** (`0` extra work beyond `ctxE`). -/
theorem postLeakBucketE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) (tL : Option ℕ)
    (htL : ∀ x, tL = some x → Fits w x) {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy vpT)} {Bctx : ℕ} (hctx : SOK_E idOf B0 P ctxE (fun _ _ => True) Bctx) :
    SOK_E idOf B0 P (postLeakBucketE tL ctxE) (fun _ _ => True) Bctx := by
  dsimp only [postLeakBucketE, CryptoGames.SM.Engine.cGsTL]
  refine (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0)
    (prngFst (prngSnd (prngSnd (prngSnd (prngSnd (prngSnd hctx)))))) (fun _ _ _ _ => trivial)
    ((prngBool idOf B0 false) <~T le_rfl)
    (prngNoOps idOf B0 (Γ := .nat :: Γ) (ltOptE (optNatLit tL) .v0)
      (by cases tL <;> simp [ltOptE, optNatLit, ExprOps, Expr.v0, Expr.v1])
      (fun _ _ _ => OuterDFEnginePureSOK.exprFitsW_ltOptE (exprFitsW_compile_optNatLit idOf B0 tL htL _) trivial)
      (fun _ _ _ => trivial))) <~T (by omega)

/-- **`validGuessBucketParPaperE` `SessOK` certificate** (`≤ 2 * Bt`, `0` when `Bt = 0`). -/
theorem validGuessBucketParPaperE_sessOK (idOf : Party → IdentityKey) (B0 Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (h2 : Fits w 2) (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {tE : Expr (SrcOO idOf B0) Γ .nat} {Bt : ℕ}
    (ht : SOK_E idOf B0 P tE (fun _ _ => True) Bt) :
    SOK_E idOf B0 P (validGuessBucketParPaperE Δbucket tL par tE) (fun _ _ => True) (2 * Bt) := by
  have h1 : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 2) h2
  dsimp only [validGuessBucketParPaperE, validGuessE, healedByE, CryptoGames.SM.senderOfE]
  have hOpt : SOK_E idOf B0 P (optNatLit (Γ' := Γ) tL) (fun _ y => y = tL) 0 :=
    prngNoOps idOf B0 (optNatLit tL) (by cases tL <;> simp [optNatLit, ExprOps])
      (fun _ _ _ => exprFitsW_compile_optNatLit idOf B0 tL (fun x hx => (htL x hx).1) _)
      (fun _ _ _ => by cases tL <;> rfl)
  have hVG : SOK_E idOf B0 P (.letE (.pair (optNatLit tL) tE) (.caseOpt (.fst .v0) (.bool true)
      (.not (.lt (.snd .v1) (.add .v0 (.nat Δbucket)))))) (fun _ _ => True) Bt :=
    (liftReE_letE (Qb := fun _ _ => True) (Bb := 0) (prngPair hOpt ht)
      (prngNoOps idOf B0 (Γ := .prod (.opt .nat) .nat :: Γ)
        (P := fun ρ' => P (envTl ρ') ∧ ((envHd ρ').1 = tL ∧ True))
        (.caseOpt (.fst .v0) (.bool true) (.not (.lt (.snd .v1) (.add .v0 (.nat Δbucket)))))
        (by simp [ExprOps, Expr.v0, Expr.v1])
        (fun ρ' hp _ => by
          rcases ρ' with _ | ⟨⟨o0, n0⟩, r⟩; have ho : o0 = tL := hp.2.1; subst ho
          cases h : o0 with
          | none => simp [compilePureAuxExpr, exprFitsW, Expr.eval, Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux]
          | some x =>
            have ⟨_, hΔ, hsum⟩ := htL x h
            simp [compilePureAuxExpr, exprFitsW, Expr.eval, Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux, hΔ, hsum])
        (fun _ _ _ => trivial))) <~T (by omega)
  have hSender : SOK_E idOf B0 P (.not (.eqN (.modK 2 tE) (.nat 1))) (fun _ _ => True) Bt :=
    (OuterDFPrngLiftE.liftReE_not (OuterDFPrngLiftE.liftReE_eqN (OuterDFPrngLiftE.liftReE_modK 2 h2 ht) (prngNat idOf B0 1 h1))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  exact (OuterDFPrngLiftE.liftReE_and hVG
    (liftReE_ite (Bbody := Bt) (prngBool idOf B0 par) hSender
      ((OuterDFPrngLiftE.liftReE_not hSender).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem ite_both {α : Sort _} {P : α → Prop} (c : Prop) [dc : Decidable c] {a b : α}
    (ha : P a) (hb : P b) : P (if c then a else b) := by cases dc with | isTrue _ => exact ha | isFalse _ => exact hb

/-- **`resolveCorrRootE` `SessOK` certificate** (`0` extra work). -/
theorem resolveCorrRootE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ prngBHsT} {epE : Expr (SrcOO idOf B0) Γ .nat}
    {σvE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))} {Bh Bep Bσ : ℕ}
    (hh : SOK_E idOf B0 P hE (fun _ _ => True) Bh) (hep : SOK_E idOf B0 P epE (fun _ _ => True) Bep)
    (hσ : SOK_E idOf B0 P σvE (fun _ _ => True) Bσ) :
    SOK_E idOf B0 P (resolveCorrRootE hE epE σvE) (fun _ _ => True) (Bh + Bep + Bσ) := by
  dsimp only [resolveCorrRootE, prngBucketHsCorrRoot]
  refine (liftReE_letE (Qb := fun _ _ => True) (Bb := 0) (prngPair hh (prngPair hep hσ))
    (prngPure (Γ := .prod prngBHsT (.prod .nat (.opt (.base .sig))) :: Γ) idOf B0 _
      (hno := by simp [ExprOps, Expr.v0, Expr.v1])
      (hfit := fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨⟨_, _, cr0, _⟩, ep0, σv0⟩, r⟩
        cases σv0 <;> cases cr0 <;> simp [compilePureAuxExpr, exprFitsW, Expr.eval, Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux]
        exact ite_both (P := fun x => x) _ trivial trivial))) <~ (by omega)

/-- **`tableLookupE` `SessOK` certificate**: bounded `foldrB L` over `fsTableEntryTy`. -/
theorem tableLookupE_sessOK (idOf : Party → IdentityKey) (B0 L : ℕ) (hL : Fits w L) {Γ : List (Ty SrcS)}
    {P : Env (pCtx Γ) → Prop} {tblE : Expr (SrcOO idOf B0) Γ (.list pFsEntT)}
    {ikE : Expr (SrcOO idOf B0) Γ (.base .i)} {Btbl Bik BeqI : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (htbl : SOK_E idOf B0 P tblE (fun _ _ => True) Btbl) (hik : SOK_E idOf B0 P ikE (fun _ _ => True) Bik)
    (hEqI : AuxOp idOf B0 .eqI (fun _ _ => True) BeqI) :
    SOK_E idOf B0 P (tableLookupE L tblE ikE) (fun _ _ => True) ((Btbl + Bik) + L * BeqI) := by
  dsimp only [tableLookupE];
  refine sessOK_le (by
    refine liftReE_letE (Qb := fun _ _ => True) (Bb := (0 + 0) + L * BeqI) (prngPair htbl hik) ?_
    change SOK_E idOf B0 _ (.foldrB L (.fst .v0) (.none : Expr (SrcOO idOf B0) _ (.opt (.base .k)))
        (.ite (Expr.op (O := SrcOO idOf B0) CKAOp.eqI (.pair (.snd .v2) (.fst .v0))) (.some (.snd .v0)) .v1)) _ _
    refine (OuterDFPureAuxSOK.liftReE_foldrB L (ElemOK := fun _ _ => True) (Inv := fun _ _ _ => True) (Bf := BeqI)
      hL (fun _ hj => lt_of_le_of_lt hj hL)
      ((prngPure (Γ := .prod (.list pFsEntT) (.base .i) :: Γ) idOf B0 (.fst .v0)).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
      (prngPure idOf B0 .none) (fun _ _ => ?_)) <~T (by omega)
    let Gf := pFsEntT :: .opt (.base .k) :: .prod (.list pFsEntT) (.base .i) :: Γ
    have hEqCall := pureAux_opP (PrngM idOf B0) CKAOp.eqI
      (prngPure (Γ := Gf) (P := fun ρ' => (P (envTl (envTl (envTl ρ'))) ∧ (True ∧ True)) ∧ True ∧ True) idOf B0 (.pair (.snd .v2) (.fst .v0)))
      (fun ρ' _ hp _ => by simp +zetaDelta only [get_auxVar_cons]; exact hAux _ hp.1.1) hEqI
    exact (liftReE_ite (Bbody := 0) hEqCall
      (prngPure (Γ := Gf) idOf B0 (.some (.snd .v0)))
      (prngPure (Γ := Gf) idOf B0 .v1)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  ) (by omega)

/-- **`lookupPRNGBucketFC` `SessOK` certificate**: advances `BucketHsOK epCap fCap` to `BucketHsOK epCap (fCap + 1)`. -/
theorem lookupPRNGBucketFC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 L epCap fCap : ℕ)
    (hL : Fits w L) (hf1 : Fits w (fCap + 1)) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ prngBHsT} {tE : Expr (SrcOO idOf B0) Γ .nat}
    {ikE : Expr (SrcOO idOf B0) Γ (.base .i)} {Bh Bt Bik BeqI BsBv256 : ℕ}
    (hh : SOK_E idOf B0 P hE (fun _ h => BucketHsOK epCap fCap h) Bh)
    (ht : SOK_E idOf B0 P tE (fun _ _ => True) Bt) (hik : SOK_E idOf B0 P ikE (fun _ _ => True) Bik)
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hEqI : AuxOp idOf B0 .eqI (fun _ _ => True) BeqI)
    (hWSamp : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256) :
    SOK_C idOf B0 P (lookupPRNGBucketFC L hE tE ikE) (fun _ y => BucketHsOK epCap (fCap + 1) y.2)
      ((Bh + Bt + Bik) + L * BeqI + BsBv256) := by
  dsimp only [lookupPRNGBucketFC];
  refine sessOK_le (by
    apply prngBind (prngRet (prngPair hh (prngPair ht hik)))
    have hLook := tableLookupE_sessOK idOf B0 L hL (Γ := .prod prngBHsT (.prod .nat (.base .i)) :: Γ)
      (P := fun ρ' => P (envTl ρ') ∧ (BucketHsOK epCap fCap (envHd ρ').1 ∧ (True ∧ True)))
      (fun ρ' hp => by simp only [get_auxVar_cons]; exact hAux _ hp.1)
      (prngPure idOf B0 (.tget (prngBucketHsFTbl (.fst .v0)) (.fst (.snd .v0)))
        (hno := by simp [prngBucketHsFTbl, ExprOps, Expr.v0])
        (hfit := fun _ _ _ => by simp [prngBucketHsFTbl, compilePureAuxExpr, exprFitsW, Expr.v0]))
      (prngPure idOf B0 (.snd (.snd .v0))) hEqI
    refine pureAux_caseOptCP (PrngM idOf B0) hLook (fun _ _ _ _ => trivial) (Bbody := BsBv256) ?_ ?_
    · refine sessOK_le (by
        apply prngBind (pureAux_sampleP (PrngM idOf B0) CKASamp.k (prngPure idOf B0 .unit)
          (fun _ _ _ _ => trivial) (prngSampMacro_bv256_ok _ hWSamp (bv256_fitsW hw64) .k (.inr (.inr (.inr rfl)))))
        exact prngRet (prngNoOps idOf B0 (Γ := .base .k :: .prod prngBHsT (.prod .nat (.base .i)) :: Γ)
          (.pair .v0 (prngBucketHsSetFTblAt (.fst .v1) (.fst (.snd .v1))
            (.cons (.pair (.snd (.snd .v1)) .v0) (.tget (prngBucketHsFTbl (.fst .v1)) (.fst (.snd .v1))))))
          (by simp [prngBucketHsSetFTblAt, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, prngBucketHsLc, ExprOps, Expr.v0, Expr.v1])
          (fun ρ' hp _ => by
            rcases ρ' with _ | ⟨kNew, _ | ⟨⟨h0, t0, ik0⟩, r⟩⟩
            have hfl : Fits w ((h0.2.1 t0).length + 1) := lt_of_le_of_lt (Nat.succ_le_succ (hp.1.1.2.1.ftbl_len t0)) hf1
            simp [prngBucketHsSetFTblAt, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, prngBucketHsLc,
              compilePureAuxExpr, exprFitsW, Expr.eval, Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux,
              Env.get_cons_zero, Env.get_cons_succ, hfl])
          (fun ρ' hp _ => by
            rcases ρ' with _ | ⟨kNew, _ | ⟨⟨h0, t0, ik0⟩, r⟩⟩
            exact BucketHsOK.setFTblCons t0 (ik0, kNew) hp.1.1.2.1))
      ) (by omega)
    · exact (prngRet (prngNoOps idOf B0 (Γ := .base .k :: .prod prngBHsT (.prod .nat (.base .i)) :: Γ) (.pair .v0 (.fst .v1))
        (by simp [ExprOps, Expr.v0, Expr.v1]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1])
        (fun ρ' hp _ => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact hp.1.2.1.mono le_rfl (Nat.le_succ _)))) <~ (Nat.zero_le _)
  ) (by omega)

private theorem bHs_ret0 {Γ₀ : List (Ty SrcS)} {idOf : Party → IdentityKey} {B0 epCap fCap B : ℕ} {t : Ty SrcS}
    {P₀ : Env (pCtx Γ₀) → Prop} (e : Expr (SrcOO idOf B0) Γ₀ (.prod t prngBHsT))
    (hno : ExprOps (fun _ => False) e := by simp [ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4])
    (hfit : ∀ ρ, P₀ ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (PrngM idOf B0) e) ρ := by
      intro _ _ _; simp [compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4])
    (hpost : ∀ ρ, P₀ ρ → BucketHsOK epCap fCap ((compilePureAuxExpr (PrngM idOf B0) e).eval ρ).2) :
    SOK_C idOf B0 P₀ (.ret e) (fun _ (y : pTy t × pTy prngBHsT) => BucketHsOK epCap fCap y.2) B :=
  (prngRet (prngNoOps idOf B0 e hno hfit (fun ρ hp _ => hpost ρ hp))) <~ (Nat.zero_le B)

set_option maxHeartbeats 800000 in
/-- **`rootPRNGBucketHybridC` `SessOK` certificate**: advances `BucketHsOK epCap fCap` to
`BucketHsOK epCap (fCap + 1)` whenever `t0 ≤ epCap + 1`. -/
theorem rootPRNGBucketHybridC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 L Δbucket epCap fCap : ℕ)
    (tL : Option ℕ) (par : Bool) (t : ℕ) (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1)) (ht : Fits w t)
    (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {hE : Expr (SrcOO idOf B0) Γ prngBHsT}
    {tE : Expr (SrcOO idOf B0) Γ .nat} {plE : Expr (SrcOO idOf B0) Γ .bool}
    {ikE : Expr (SrcOO idOf B0) Γ (.base .i)} {σvE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))}
    {Bh Bt Bpl Bik Bσ BprngUp BeqI BsBv256 BqProc BqChallPrng BqChallPrf BqCorr : ℕ}
    (hh : SOK_E idOf B0 P hE (fun _ h => BucketHsOK epCap fCap h) Bh)
    (htE : SOK_E idOf B0 P tE (fun _ t0 => t0 ≤ epCap + 1) Bt)
    (hpl : SOK_E idOf B0 P plE (fun _ _ => True) Bpl) (hik : SOK_E idOf B0 P ikE (fun _ _ => True) Bik)
    (hσ : SOK_E idOf B0 P σvE (fun _ _ => True) Bσ)
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hPrngUp : AuxOp idOf B0 .prngUp (fun _ _ => True) BprngUp)
    (hEqI : AuxOp idOf B0 .eqI (fun _ _ => True) BeqI)
    (hWSamp : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWProc : ∀ x, Wd.q (.inr (.inr PRNGTag.process)) x ≤ BqProc)
    (hWChPrng : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrng)) x ≤ BqChallPrng)
    (hWChPrf : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrf)) x ≤ BqChallPrf)
    (hWCorr : ∀ x, Wd.q (.inr (.inr PRNGTag.corr)) x ≤ BqCorr) :
    let Bmax := max (BqCorr + 2 * BprngUp)
      (max (max (BqChallPrng + BqCorr) BqChallPrf) (BqProc + max BqCorr (L * BeqI + BsBv256)))
    SOK_C idOf B0 P (rootPRNGBucketHybridC L Δbucket tL par t hE tE plE ikE σvE)
      (fun _ y => BucketHsOK epCap (fCap + 1) y.2) ((Bh + Bt + Bpl + Bik + Bσ) + Bmax) := by
  intro Bmax
  have h1 : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 2) h2
  let S5 : Ty SrcS := Ty.prod prngBHsT (.prod .nat (.prod .bool (.prod (.base .i) (.opt (.base .sig)))))
  let Qout : Env (pCtx (S5 :: Γ)) → pTy (Ty.prod (.opt (.prod (.opt (.base .sig)) (.base .k))) prngBHsT : Ty SrcS) → Prop :=
    fun _ y => BucketHsOK epCap (fCap + 1) y.2
  have hUpRet : ∀ {P' : Env (pCtx ((.base .sig : Ty SrcS) :: S5 :: Γ)) → Prop},
      (∀ ρ, P' ρ → AuxEq idOf ((.base .sig : Ty SrcS) :: S5 :: Γ) ρ) →
      (∀ ρ, P' ρ → BucketHsOK epCap fCap (envHd (envTl ρ)).1) →
      SOK_C idOf B0 P' (.ret (.pair (.some (.pair (.some (.fst (Expr.op (O := SrcOO idOf B0) CKAOp.prngUp (.pair .v0 (.fst (.snd (.snd (.snd .v1))))))))
        (.snd (Expr.op (O := SrcOO idOf B0) CKAOp.prngUp (.pair .v0 (.fst (.snd (.snd (.snd .v1))))))))) (.fst .v1)))
        (fun ρ' y => Qout (envTl ρ') y) Bmax := fun hA hB => by
    have hUp := prngOpAux (Γ := (.base .sig : Ty SrcS) :: S5 :: Γ) idOf B0 .prngUp
      (prngPure idOf B0 (.pair .v0 (.fst (.snd (.snd (.snd .v1)))))
        (hno := by simp [ExprOps, Expr.v0, Expr.v1])
        (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1])) hPrngUp
    have hH0 : SOK_E idOf B0 (AuxEq idOf ((.base .sig : Ty SrcS) :: S5 :: Γ)) (.fst .v1) (fun ρ' y => y = (envHd (envTl ρ')).1) 0 :=
      prngNoOps idOf B0 (.fst .v1) (by simp [ExprOps, Expr.v1])
        (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
    exact (prngRet (prngPair (prngSome (prngPair (prngSome (prngFst hUp)) (prngSnd hUp))) hH0)).conseq
      hA (fun ρ _ hp hy => by dsimp only [Qout]; rw [hy.2]; exact (hB ρ hp).mono le_rfl (Nat.le_succ _)) (by dsimp only [Bmax]; omega)
  dsimp only [rootPRNGBucketHybridC];
  refine sessOK_le (by
    apply prngBind (prngRet (prngPair hh (prngPair htE (prngPair hpl (prngPair hik hσ)))))
    have hRes : ∀ {P₀ : Env (pCtx (S5 :: Γ)) → Prop},
        SOK_E idOf B0 P₀ (resolveCorrRootE (.fst .v0) (.sub (.fst (.snd .v0)) (.nat 1)) (.snd (.snd (.snd (.snd .v0)))))
          (fun _ _ => True) 0 :=
      (resolveCorrRootE_sessOK idOf B0 (prngPure idOf B0 (.fst .v0))
        (prngPure idOf B0 (.sub (.fst (.snd .v0)) (.nat 1)) (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, h1]))
        (prngPure idOf B0 (.snd (.snd (.snd (.snd .v0)))))) <~T le_rfl
    refine prngIte0 (Q := Qout) (Bbody := Bmax) ?_ ?_ ?_
    · exact prngPure idOf B0 (.lt (.nat t) (.fst (.snd .v0))) (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, ht])
    · refine prngCaseOpt0 (Q := Qout) (Bbody := Bmax) hRes
        (bHs_ret0 (.pair .none (.fst .v0)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨⟨h0, _⟩, _⟩; exact hp.1.1.2.1.mono le_rfl (Nat.le_succ _)))
        (hUpRet (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1) (fun _ hp => hp.1.1.2.1))
    · refine prngIte0 (Q := Qout) (Bbody := Bmax)
        (prngPure idOf B0 (orE (.fst (.snd (.snd .v0))) (isSomeE (prngBucketHsCorrRoot (.fst .v0))))
          (hno := by simp [orE, isSomeE, prngBucketHsCorrRoot, ExprOps, Expr.v0])
          (hfit := fun _ _ _ => by
            dsimp only [orE, isSomeE, prngBucketHsCorrRoot, compilePureAuxExpr, exprFitsW, Expr.v0]
            exact ⟨trivial, by split; { exact trivial }; { exact ⟨trivial, by split <;> exact trivial⟩ }⟩)) ?_ ?_
      · refine prngCaseOpt0 (Q := Qout) (Bbody := Bmax) hRes ?_
          (hUpRet (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1) (fun _ hp => hp.1.1.1.2.1))
        refine prngBindOpt (Q := Qout) (Bbody := 2 * BprngUp) (B := Bmax) (prngQuery hw64 .corr (prngUnit idOf B0) hWCorr) ?_ ?_ (by dsimp only [Bmax]; omega)
        · exact bHs_ret0 (.pair .none (.fst .v1)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hp.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
        · let Gc := (.base .sig : Ty SrcS) :: .opt (.base .sig) :: S5 :: Γ
          have hUp := prngOpAux (Γ := Gc) idOf B0 .prngUp
            (prngPure idOf B0 (.pair .v0 (.fst (.snd (.snd (.snd .v2)))))
              (hno := by simp [ExprOps, Expr.v0, Expr.v2])
              (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v2])) hPrngUp
          have hH1 : SOK_E idOf B0 (AuxEq idOf Gc) (prngBucketHsSetCorrRoot (.fst .v2) (.some (.pair (.sub (.fst (.snd .v2)) (.nat 1)) .v0)))
              (fun ρ' y => let s5 := envHd (envTl (envTl ρ')); y = (s5.1.1, (s5.1.2.1, (some (s5.2.1 - 1, envHd ρ'), s5.1.2.2.2)))) 0 :=
            prngNoOps idOf B0 _ (by simp [prngBucketHsSetCorrRoot, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsLc, ExprOps, Expr.v0, Expr.v2])
              (fun _ _ _ => by simp [prngBucketHsSetCorrRoot, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsLc, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v2, h1])
              (fun ρ' _ _ => by rcases ρ' with _ | ⟨σOut, _ | ⟨_, _ | ⟨⟨h0, t0, _⟩, _⟩⟩⟩; rfl)
          exact (prngRet (prngPair (prngSome (prngPair (prngSome (prngFst hUp)) (prngSnd hUp))) hH1)).conseq
            (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1.1.1)
            (fun ρ _ hp hy => by
              rcases ρ with _ | ⟨σOut, _ | ⟨_, _ | ⟨⟨h0, t0, _⟩, _⟩⟩⟩
              have ht0 : (t0 : ℕ) ≤ epCap + 1 := hp.1.1.1.1.1.2.2.1
              dsimp only [Qout]; rw [hy.2]
              exact (BucketHsOK.setCorrRoot σOut (Nat.sub_le_of_le_add ht0) hp.1.1.1.1.1.2.1).mono le_rfl (Nat.le_succ _)) (by omega)
      · refine prngIte0 (Q := Qout) (Bbody := Bmax)
          (prngPure idOf B0 (.eqN (.fst (.snd .v0)) (.nat t)) (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, ht])) ?_ ?_
        · refine prngIte0 (Q := Qout) (Bbody := Bmax)
            (prngPure idOf B0 (.and (.bool tL.isSome) (.eqN (.fst (.snd .v0)) (.nat (healEpoch tL))))
              (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htH])) ?_ ?_
          · refine prngBindOpt (Q := Qout) (Bbody := BqCorr) (B := Bmax) (prngQuery hw64 .challPrng (prngPure idOf B0 .none) hWChPrng) ?_ ?_ (by dsimp only [Bmax]; omega)
            · exact bHs_ret0 (.pair .none (.fst .v1)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hp.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
            · let GCh : List (Ty SrcS) := (.base .k : Ty SrcS) :: .opt (.base .k) :: S5 :: Γ
              refine prngBindOpt (Γ := GCh) (Q := fun ρ' y => Qout (envTl (envTl ρ')) y) (Bbody := 0) (B := BqCorr) (prngQuery hw64 .corr (prngUnit (Γ := GCh) idOf B0) hWCorr) ?_ ?_ (by omega)
              · exact bHs_ret0 (.pair .none (.fst .v3)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩⟩⟩; exact hp.1.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
              · exact bHs_ret0 (.pair (.some (.pair (.some .v0) .v2)) (.fst .v4)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩⟩⟩⟩; exact hp.1.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
          · refine prngIte0 (Q := Qout) (Bbody := Bmax)
              (sessOK_le (validGuessBucketParPaperE_sessOK idOf B0 Δbucket tL par h2 htL (Bt := 0) (prngPure idOf B0 (.fst (.snd .v0)))) (by omega)) ?_ ?_
            · refine prngBindOpt (Q := Qout) (Bbody := 0) (B := Bmax) (prngQuery hw64 .challPrf (prngPure idOf B0 (.fst (.snd (.snd (.snd .v0))))) hWChPrf) ?_ ?_ (by dsimp only [Bmax]; omega)
              · exact bHs_ret0 (.pair .none (.fst .v1)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hp.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
              · exact bHs_ret0 (.pair (.some (.pair (.some (.fst .v0)) (.snd .v0))) (.fst .v2)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩⟩; exact hp.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
            · exact sessOK_le (prngBind (prngProcessCorrC_sessOK hw64 idOf B0 (Bik := 0) (prngPure idOf B0 (.some (.fst (.snd (.snd (.snd .v0)))))) hWProc hWCorr)
                (bHs_ret0 (.pair .v0 (.fst .v1)) (B := 0) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hp.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _)))) (by dsimp only [Bmax]; omega)
        · refine prngIte0 (Q := Qout) (Bbody := Bmax)
            (prngPure idOf B0 (.not (.lt (.fst (.snd .v0)) (.nat (healEpoch tL))))
              (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htH])) ?_ ?_
          · refine prngIte0 (Q := Qout) (Bbody := Bmax)
              (prngPure idOf B0 (.and (.bool tL.isSome) (.eqN (.fst (.snd .v0)) (.nat (healEpoch tL))))
                (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htH])) ?_ ?_
            · refine prngBindOpt (Q := Qout) (Bbody := BsBv256) (B := Bmax) (prngQuery hw64 .process (prngPure idOf B0 .none) hWProc) ?_ ?_ (by dsimp only [Bmax]; omega)
              · exact bHs_ret0 (.pair .none (.fst .v1)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hp.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
              · let GP : List (Ty SrcS) := (.base .k : Ty SrcS) :: .opt (.base .k) :: S5 :: Γ
                refine sessOK_le (B₁ := 0 + BsBv256 + 0) ?_ (by omega)
                apply prngBind (Γ := GP) (Q := fun ρ' y => Qout (envTl (envTl ρ')) y) (pureAux_sampleP (PrngM idOf B0) CKASamp.k (prngUnit (Γ := GP) idOf B0) (fun _ _ _ _ => trivial)
                    (prngSampMacro_bv256_ok _ hWSamp (bv256_fitsW hw64) .k (.inr (.inr (.inr rfl)))))
                exact bHs_ret0 (.pair (.some (.pair .none .v0)) (.fst .v3)) (B := 0) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩⟩⟩; exact hp.1.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
            · refine prngIte0 (Q := Qout) (Bbody := Bmax)
                (sessOK_le (validGuessBucketParPaperE_sessOK idOf B0 Δbucket tL par h2 htL (Bt := 0) (prngPure idOf B0 (.fst (.snd .v0)))) (by omega)) ?_ ?_
              · refine prngBindOpt (Q := Qout) (Bbody := L * BeqI + BsBv256) (B := Bmax) (prngQuery hw64 .process (prngPure idOf B0 (.some (.fst (.snd (.snd (.snd .v0)))))) hWProc) ?_ ?_ (by dsimp only [Bmax]; omega)
                · exact bHs_ret0 (.pair .none (.fst .v1)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hp.1.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
                · let GLook : List (Ty SrcS) := (.base .k : Ty SrcS) :: .opt (.base .k) :: S5 :: Γ
                  have hH0 : SOK_E idOf B0 (fun ρ : Env (pCtx GLook) => BucketHsOK epCap fCap (envHd (envTl (envTl ρ))).1 ∧ AuxEq idOf GLook ρ)
                      (.fst .v2) (fun _ h => BucketHsOK epCap fCap h) 0 :=
                    prngNoOps idOf B0 (.fst .v2) (by simp [ExprOps, Expr.v2])
                      (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v2]) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp.1)
                  exact sessOK_le (prngBind ((lookupPRNGBucketFC_sessOK hw64 idOf B0 L epCap fCap hL hf1 hH0
                      (prngPure idOf B0 (.fst (.snd .v2))) (prngPure idOf B0 (.fst (.snd (.snd (.snd .v2)))))
                      (fun _ hp => hp.2) hEqI hWSamp).conseq
                      (fun ρ hp => ⟨hp.1.1.1.1.1.1.1.1.2.1, by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1.1.1.1.1.1⟩)
                      (fun _ _ _ h => h) le_rfl)
                    (bHs_ret0 (.pair (.some (.pair .none (.fst .v0))) (.snd .v0)) (B := 0) (hpost := fun ρ hp => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hp.2))) (by omega)
              · refine prngBindOpt (Q := Qout) (Bbody := 0) (B := Bmax) (prngQuery hw64 .process (prngPure idOf B0 (.some (.fst (.snd (.snd (.snd .v0)))))) hWProc) ?_ ?_ (by dsimp only [Bmax]; omega)
                · exact bHs_ret0 (.pair .none (.fst .v1)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hp.1.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
                · exact bHs_ret0 (.pair (.some (.pair .none .v0)) (.fst .v2)) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩⟩; exact hp.1.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _))
          · exact sessOK_le (prngBind (prngProcessCorrC_sessOK hw64 idOf B0 (Bik := 0) (prngPure idOf B0 (.some (.fst (.snd (.snd (.snd .v0)))))) hWProc hWCorr)
              (bHs_ret0 (.pair .v0 (.fst .v1)) (B := 0) (hpost := fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hp.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _)))) (by dsimp only [Bmax]; omega)
  ) (by omega)

/-- **`initPRNGBucketHybridEStateC` `SessOK` certificate**. -/
theorem initPRNGBucketHybridEStateC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 L Δbucket : ℕ)
    (tL : Option ℕ) (par : Bool) (t : ℕ) (h2 : Fits w 2) (hL : Fits w L) (ht : Fits w t)
    (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {SsInitPost : fsS_den → Prop} {RsInitPost : fsR_den → Prop}
    {SsOK : fsS_den → Prop} {RsOK : ℕ → fsR_den → Prop} {RecOK : pTy pRecT → Prop}
    (epCap idxCap maxAccCap : ℕ) (hSs : ∀ ss, SsInitPost ss → SsOK ss) (hRs : ∀ rs, RsInitPost rs → RsOK 0 rs)
    {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop} {bE : Expr (SrcOO idOf B0) Γ .bool}
    {Bb BsBv256 BlamI BinitA BinitB BprngUp BeqI BfsInitS BfsInitR BqProc BqChallPrng BqChallPrf BqCorr : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hb : SOK_E idOf B0 P bE (fun _ _ => True) Bb)
    (hWSamp : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hLamI : AuxOp idOf B0 .lamI (fun _ _ => True) BlamI)
    (hInitA : AuxOp idOf B0 .ckaInitA (fun _ _ => True) BinitA)
    (hInitB : AuxOp idOf B0 .ckaInitB (fun _ _ => True) BinitB)
    (hPrngUp : AuxOp idOf B0 .prngUp (fun _ _ => True) BprngUp)
    (hEqI : AuxOp idOf B0 .eqI (fun _ _ => True) BeqI)
    (hFsInitS : AuxOp idOf B0 .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    (hFsInitR : AuxOp idOf B0 .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR)
    (hWProc : ∀ x, Wd.q (.inr (.inr PRNGTag.process)) x ≤ BqProc)
    (hWChPrng : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrng)) x ≤ BqChallPrng)
    (hWChPrf : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrf)) x ≤ BqChallPrf)
    (hWCorr : ∀ x, Wd.q (.inr (.inr PRNGTag.corr)) x ≤ BqCorr) :
    let Broot := max (BqCorr + 2 * BprngUp)
      (max (max (BqChallPrng + BqCorr) BqChallPrf) (BqProc + max BqCorr (L * BeqI + BsBv256)))
    SOK_C idOf B0 P (initPRNGBucketHybridEStateC L Δbucket tL par t bE)
      (fun _ es => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 (PrngVpShape SsOK RsOK epCap) RecOK es.1 ∧
        BucketHsOK epCap 1 es.2.1)
      (Bb + BsBv256 + BlamI + Broot + 2 * (BinitA + BinitB + BfsInitS + BfsInitR)) := by
  intro Broot; dsimp only [initPRNGBucketHybridEStateC, esMk]
  refine sessOK_le (by
    apply prngBind (prngRet hb)
    apply prngBind (pureAux_sampleP (PrngM idOf B0) CKASamp.kc (prngPure (Γ := .bool :: Γ) idOf B0 .unit)
      (fun _ _ _ _ => trivial) (prngSampMacro_bv256_ok _ hWSamp (bv256_fitsW hw64) .kc (.inr (.inl rfl))))
    let GK := (.base .kc : Ty SrcS) :: .bool :: Γ
    have hEmpty : SOK_E idOf B0 (AuxEq idOf GK) prngBucketHsEmptyE (fun _ h => BucketHsOK epCap 0 h) 0 :=
      prngNoOps idOf B0 prngBucketHsEmptyE (by simp [prngBucketHsEmptyE, ExprOps])
        (fun _ _ _ => by simp [prngBucketHsEmptyE, compilePureAuxExpr, exprFitsW]) (fun _ _ _ => BucketHsOK.empty epCap)
    apply prngBindAux (rootPRNGBucketHybridC_sessOK hw64 idOf B0 L Δbucket epCap 0 tL par t h2 hL
        (lt_of_le_of_lt (by decide : 1 ≤ 2) h2) ht htH htL hEmpty
        ((prngNat (Γ := GK) idOf B0 0 (Nat.two_pow_pos w)).conseq (fun _ h => h) (fun _ _ _ h => by subst h; exact Nat.zero_le _) le_rfl)
        (prngPure idOf B0 (.bool false))
        ((prngOpAux (Γ := GK) idOf B0 .lamI (prngPure idOf B0 .unit) hLamI) <~T le_rfl)
        (prngPure idOf B0 .none) (fun _ hp => hp) hPrngUp hEqI hWSamp hWProc hWChPrng hWChPrf hWCorr)
      (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1)
    let Stp : Ty SrcS := Ty.prod (.opt (.base .sig)) (.base .k)
    let ROut : Ty SrcS := Ty.prod (.opt Stp) prngBHsT
    refine pureAux_caseOptCP (PrngM idOf B0) (a := Stp) (prngPure (Γ := ROut :: GK) idOf B0 (.fst .v0))
      (fun _ _ _ _ => trivial) (Bbody := 2 * (BinitA + BinitB + BfsInitS + BfsInitR)) ?_ ?_
    · have hH1 : SOK_E idOf B0 (AuxEq idOf (ROut :: GK)) (.snd .v0) (fun ρ' y => y = (envHd ρ').2) 0 :=
        prngNoOps idOf B0 (.snd .v0) (by simp [ExprOps, Expr.v0])
          (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl)
      exact (prngRet (prngPair (initPrngArms_none idOf B0 (RecOK := RecOK) epCap idxCap maxAccCap hInitA hInitB)
        (prngPair hH1 (prngPure idOf B0 (.bool true))))).conseq
        (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1)
        (fun _ _ hp hes => ⟨hes.1, hes.2.1 ▸ hp.1.2⟩) (by omega)
    · have hH1 : SOK_E idOf B0 (AuxEq idOf (Stp :: ROut :: GK)) (.snd .v1) (fun ρ' y => y = (envHd (envTl ρ')).2) 0 :=
        prngNoOps idOf B0 (.snd .v1) (by simp [ExprOps, Expr.v1])
          (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
      exact (prngRet (prngPair (initPrngArms_some idOf B0 (RecOK := RecOK) epCap idxCap maxAccCap hSs hRs hInitA hInitB hFsInitS hFsInitR)
        (prngPair hH1 (prngPure idOf B0 (.bool false))))).conseq
        (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1)
        (fun _ _ hp hes => ⟨hes.1, hes.2.1 ▸ hp.1.2⟩) (by omega)
  ) (by omega)

-- Needed because prngBucketStartSendC unfolds 5 nested epoch/leakage branches with PureAux envs.
set_option maxHeartbeats 800000 in
/-- **`prngBucketStartSendC` `SessOK` certificate**. -/
theorem prngBucketStartSendC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 L Δbucket epCap fCap : ℕ)
    (tL : Option ℕ) (par : Bool) (t : ℕ) (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1)) (ht : Fits w t)
    (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {SsInitPost : fsS_den → Prop} {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ prngBHsT} {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy pVpT)}
    {pE : Expr (SrcOO idOf B0) Γ .bool} {tE : Expr (SrcOO idOf B0) Γ .nat}
    {γE : Expr (SrcOO idOf B0) Γ (.base .γ)} {σvE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))}
    {rE : Expr (SrcOO idOf B0) Γ (.opt (.base .ccoins))}
    {Bh Bctx Bt Bγ Bσ Br BsBv256 BckaSend BprngUp BeqI BfsInitS BqProc BqChallPrng BqChallPrf BqCorr : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOK_E idOf B0 P hE (fun _ h => BucketHsOK epCap fCap h) Bh)
    (hctx : SOK_E idOf B0 P ctxE (fun _ _ => True) Bctx) (htE : SOK_E idOf B0 P tE (fun _ t0 => t0 ≤ epCap + 1) Bt)
    (hγ : SOK_E idOf B0 P γE (fun _ _ => True) Bγ) (hσ : SOK_E idOf B0 P σvE (fun _ _ => True) Bσ)
    (hr : SOK_E idOf B0 P rE (fun _ _ => True) Br)
    (hWSamp : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hCkaSend : AuxOp idOf B0 .ckaSend (fun _ _ => True) BckaSend)
    (hPrngUp : AuxOp idOf B0 .prngUp (fun _ _ => True) BprngUp)
    (hEqI : AuxOp idOf B0 .eqI (fun _ _ => True) BeqI)
    (hFsInitS : AuxOp idOf B0 .fsInitSender (fun _ ss => SsInitPost ss) BfsInitS)
    (hWProc : ∀ x, Wd.q (.inr (.inr PRNGTag.process)) x ≤ BqProc)
    (hWChPrng : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrng)) x ≤ BqChallPrng)
    (hWChPrf : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrf)) x ≤ BqChallPrf)
    (hWCorr : ∀ x, Wd.q (.inr (.inr PRNGTag.corr)) x ≤ BqCorr) :
    let Broot := max (BqCorr + 2 * BprngUp)
      (max (max (BqChallPrng + BqCorr) BqChallPrf) (BqProc + max BqCorr (L * BeqI + BsBv256)))
    SOK_C idOf B0 P (prngBucketStartSendC L Δbucket tL par t hE ctxE pE tE γE σvE rE)
      (fun _ (y : Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Pt × Option (BitVec 256) × fsS_den) × pTy prngBHsT) =>
        (∀ res, y.1 = some res → SsInitPost res.2.2.2) ∧ BucketHsOK epCap (fCap + 1) y.2)
      ((Bh + Bctx + Bt + Bγ + Bσ + Br) + BsBv256 + 4 * BckaSend + Broot + BfsInitS) := by
  intro Broot
  have h1 : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 2) h2
  let S6 : Ty SrcS := .prod prngBHsT (.prod (cGsTy pVpT) (.prod .nat (.prod (.base .γ) (.prod (.opt (.base .sig)) (.opt (.base .ccoins))))))
  dsimp only [prngBucketStartSendC];
  refine sessOK_le (by
    apply prngBind (prngRet (prngPair hh (prngPair hctx (prngPair htE (prngPair hγ (prngPair hσ hr))))))
    apply prngBind (pureAux_caseOptCP (PrngM idOf B0) (prngPure (Γ := S6 :: Γ) idOf B0 (.snd (.snd (.snd (.snd (.snd .v0))))))
      (fun _ _ _ _ => trivial) (Bbody := BsBv256)
      ((pureAux_sampleP (PrngM idOf B0) CKASamp.ccoins (prngPure idOf B0 .unit) (fun _ _ _ _ => trivial)
        (prngSampMacro_bv256_ok _ hWSamp (bv256_fitsW hw64) .ccoins (.inr (.inr (.inl rfl))))) <~T (by omega))
      ((prngRet (prngPure idOf B0 .v0)) <~T (Nat.zero_le _)))
    let GC := (.base .ccoins : Ty SrcS) :: S6 :: Γ
    let P_GC : Env (pCtx GC) → Prop := fun ρ => BucketHsOK epCap fCap (envHd (envTl ρ)).1 ∧ (envHd (envTl ρ)).2.2.1 ≤ epCap + 1 ∧ AuxEq idOf GC ρ
    have hPl0 : SOK_E idOf B0 P_GC (postLeakBucketE tL (.fst (.snd .v1))) (fun _ _ => True) 0 :=
      postLeakBucketE_sessOK idOf B0 tL (fun x hx => (htL x hx).1) (prngPure idOf B0 (.fst (.snd .v1)))
    have hLc : SOK_E idOf B0 P_GC (.ite (.and (.and (postLeakBucketE tL (.fst (.snd .v1))) (.not (isSomeE (prngBucketHsLc (.fst .v1)))))
          (.lt (.nat (healEpoch tL)) (.fst (.snd (.snd .v1)))))
        (prngBucketHsSetLc (.fst .v1) (.some (.sub (.fst (.snd (.snd .v1))) (.nat 1)))) (.fst .v1))
        (fun _ h => BucketHsOK epCap fCap h) 0 := by
      refine (liftReE_ite (prngPure (Γ := GC) (P := P_GC) idOf B0 _
          (hno := by cases tL <;> simp [postLeakBucketE, CryptoGames.SM.Engine.cGsTL, ltOptE, optNatLit, isSomeE, prngBucketHsLc, ExprOps, Expr.v0, Expr.v1])
          (hfit := fun ρ _ _ => by
            refine ⟨⟨exprFitsW_postLeakBucketE idOf B0 tL (fun x hx => (htL x hx).1) (.fst (.snd .v1)) ρ trivial, ?_⟩, htH, trivial⟩
            dsimp only [isSomeE, prngBucketHsLc, compilePureAuxExpr, exprFitsW, Expr.v1]; refine ⟨trivial, ?_⟩; split <;> exact trivial))
        (prngNoOps idOf B0 _ (by simp [prngBucketHsSetLc, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, ExprOps, Expr.v1])
          (fun _ _ _ => by simp [prngBucketHsSetLc, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, compilePureAuxExpr, exprFitsW, Expr.v1, h1])
          (fun ρ hp _ => by
            rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, t0, _⟩, _⟩⟩
            dsimp only [prngBucketHsSetLc, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot,
              compilePureAuxExpr, Expr.eval, Expr.v1, ReductionDsl.MacroLift.mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
            exact BucketHsOK.setLc (Nat.sub_le_of_le_add hp.2.1) hp.1))
        (prngNoOps idOf B0 (.fst .v1) (by simp [ExprOps, Expr.v1])
          (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1]) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp.1))) <~ (by omega)
    have hT0 : SOK_E idOf B0 P_GC (.fst (.snd (.snd .v1))) (fun _ t0 => t0 ≤ epCap + 1) 0 :=
      prngNoOps idOf B0 (.fst (.snd (.snd .v1))) (by simp [ExprOps, Expr.v1])
        (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1]) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩; exact hp.2.1)
    have hSend1 := (prngOpAux (Γ := GC) idOf B0 .ckaSend (prngPure idOf B0 (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)) hCkaSend).conseq
      (P' := P_GC) (fun _ hp => hp.2.2) (fun _ _ _ _ => trivial) le_rfl
    apply prngBind ((rootPRNGBucketHybridC_sessOK hw64 idOf B0 L Δbucket epCap fCap tL par t h2 hL hf1 ht htH htL hLc hT0 hPl0
        ((prngSnd (prngSnd hSend1)) <~T le_rfl) (prngPure idOf B0 (.fst (.snd (.snd (.snd (.snd .v1))))))
        (fun _ hp => hp.2.2) hPrngUp hEqI hWSamp hWProc hWChPrng hWChPrf hWCorr).conseq
      (fun ρ hp => ⟨hp.1.2.1, hp.1.2.2.2.1, by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1⟩)
      (fun _ _ _ h => h) le_rfl)
    let Stp : Ty SrcS := .prod (.opt (.base .sig)) (.base .k)
    let ROut : Ty SrcS := .prod (.opt Stp) prngBHsT
    refine pureAux_caseOptCP (PrngM idOf B0) (a := Stp) (prngPure (Γ := ROut :: GC) idOf B0 (.fst .v0))
      (fun _ _ _ _ => trivial) (Bbody := 3 * BckaSend + BfsInitS)
      ((prngRet (prngNoOps idOf B0 (Γ := ROut :: GC) (.pair .none (.snd .v0)) (by simp [ExprOps, Expr.v0])
        (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
        (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨fun _ hres => (nomatch hres), hp.1.2⟩))) <~ (Nat.zero_le _)) ?_
    let GS := Stp :: ROut :: GC
    have hSend2 := (prngOpAux (Γ := GS) idOf B0 .ckaSend (prngPure idOf B0 (.pair (.fst (.snd (.snd (.snd .v3)))) .v2)) hCkaSend) <~T le_rfl
    have hFS := (prngOpAux (Γ := GS) idOf B0 .fsInitSender (prngPure idOf B0 (.snd .v0)) hFsInitS).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
    have hTail : SOK_E idOf B0 (AuxEq idOf GS) (.snd (.snd .v1)) (fun ρ' y => y = (envHd (envTl ρ')).2.2) 0 :=
      prngNoOps idOf B0 (.snd (.snd .v1)) (by simp [ExprOps, Expr.v1])
        (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
    exact (prngRet (prngPair
        (prngSome (prngPair (prngFst hSend2) (prngPair (prngFst (prngSnd hSend2)) (prngPair (prngPure idOf B0 (.fst .v0)) hFS))))
        (prngPair (prngTset (prngPure (Γ := GS) idOf B0 (prngBucketHsCache (.snd .v1))
            (hno := by simp [prngBucketHsCache, ExprOps, Expr.v1]) (hfit := fun _ _ _ => by simp [prngBucketHsCache, compilePureAuxExpr, exprFitsW, Expr.v1]))
          (prngPure idOf B0 (.fst (.snd (.snd .v3))))
          (prngSome (prngPair (prngFst (prngSnd hSend2)) (prngPair (prngPure idOf B0 (.fst .v0)) (prngPure idOf B0 (.snd .v0)))))) hTail))).conseq
      (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1)
      (fun ρ y hp hy => ⟨fun _ hres => by rcases hy.1 with ⟨_, ⟨_, _, _, hss⟩, hl⟩; rw [hl] at hres; cases Option.some.inj hres; exact hss,
        by have hy2 : y.2 = (y.2.1, (envHd (envTl ρ)).2.2) := Prod.ext rfl hy.2.2; rw [hy2]; exact BucketHsOK.setCache y.2.1 hp.1.2⟩) (by omega)
  ) (by omega)

private theorem bRecvRetSome {Γ : List (Ty SrcS)} {idOf : Party → IdentityKey} {B0 : ℕ}
    {RsInitPost : fsR_den → Prop} {P : Env (pCtx Γ) → Prop}
    {Qγ : Env (pCtx Γ) → pTy (Ty.base .γ : Ty SrcS) → Prop}
    {Qσ : Env (pCtx Γ) → pTy (Ty.opt (.base .sig) : Ty SrcS) → Prop}
    {Qhs : Env (pCtx Γ) → pTy prngBHsT → Prop}
    {γE : Expr (SrcOO idOf B0) Γ (.base .γ)} {σE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))}
    {rsE : Expr (SrcOO idOf B0) Γ (.base .rs)} {hE : Expr (SrcOO idOf B0) Γ prngBHsT}
    {Bγ Bσ Brs Bh : ℕ}
    (hγ : SOK_E idOf B0 P γE Qγ Bγ) (hσ : SOK_E idOf B0 P σE Qσ Bσ)
    (hrs : SOK_E idOf B0 P rsE (fun _ rs => RsInitPost rs) Brs) (hh : SOK_E idOf B0 P hE Qhs Bh) :
    SOK_C idOf B0 P (.ret (.pair (.some (.some (.pair γE (.pair σE rsE)))) hE))
      (fun ρ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) × fsR_den)) × pTy prngBHsT) =>
        (∀ res, y.1 = some (some res) → RsInitPost res.2.2) ∧ Qhs ρ y.2) (Bγ + (Bσ + Brs) + Bh) :=
  (prngRet (prngPair (prngSome (prngSome (prngPair hγ (prngPair hσ hrs)))) hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨_, ⟨_, ⟨_, _, hrs'⟩, rfl⟩, hl⟩, hh'⟩ =>
      ⟨fun _ hres => by rw [hl] at hres; cases Option.some.inj (Option.some.inj hres); exact hrs', hh'⟩) le_rfl

/-- **`prngBucketStartRecvMainC` `SessOK` certificate**. -/
theorem prngBucketStartRecvMainC_sessOK (idOf : Party → IdentityKey) (B0 Δbucket qep epCap fCap : ℕ)
    (tL : Option ℕ) (par : Bool) (h2 : Fits w 2) (hqep1 : Fits w (qep + 1)) (htH : Fits w (healEpoch tL))
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {RsInitPost : fsR_den → Prop} {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ prngBHsT} {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy pVpT)}
    {pE : Expr (SrcOO idOf B0) Γ .bool} {tE : Expr (SrcOO idOf B0) Γ .nat}
    {γE : Expr (SrcOO idOf B0) Γ (.base .γ)} {σvE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))}
    {tnE : Expr (SrcOO idOf B0) Γ (.base .t)} {Bh Bt Bγ Btn BeqT BckaRecv BfsInitR : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOK_E idOf B0 P hE (fun _ h => BucketHsOK epCap fCap h) Bh)
    (htE : SOK_E idOf B0 P tE (fun _ _ => True) Bt) (hγ : SOK_E idOf B0 P γE (fun _ _ => True) Bγ)
    (htn : SOK_E idOf B0 P tnE (fun _ _ => True) Btn)
    (hEqT : AuxOp idOf B0 .eqT (fun _ _ => True) BeqT)
    (hCkaRecv : AuxOp idOf B0 .ckaReceive (fun _ _ => True) BckaRecv)
    (hFsInitR : AuxOp idOf B0 .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR) :
    SOK_C idOf B0 P (prngBucketStartRecvMainC Δbucket qep tL par hE ctxE pE tE γE σvE tnE)
      (fun _ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) × fsR_den)) × pTy prngBHsT) =>
        (∀ res, y.1 = some (some res) → RsInitPost res.2.2) ∧ BucketHsOK epCap fCap y.2)
      ((Bh + Bt + Bγ + Btn) + BeqT + BckaRecv + BfsInitR) := by
  let S4 : Ty SrcS := .prod prngBHsT (.prod .nat (.prod (.base .γ) (.base .t)))
  let CEnt : Ty SrcS := .prod (.opt (.base .sig)) (.base .k)
  dsimp only [prngBucketStartRecvMainC];
  refine sessOK_le (by
    apply prngBind (prngRet (prngPair hh (prngPair htE (prngPair hγ htn))))
    have hHonest := prngHonestCache_sessOK (Γ := S4 :: Γ) idOf B0
      (P := fun ρ' => P (envTl ρ') ∧ (BucketHsOK epCap fCap (envHd ρ').1 ∧ (True ∧ (True ∧ True))))
      (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1)
      (prngPure idOf B0 (.tget (prngBucketHsCache (.fst .v0)) (.fst (.snd .v0)))
        (hno := by simp [prngBucketHsCache, ExprOps, Expr.v0]) (hfit := fun _ _ _ => by simp [prngBucketHsCache, compilePureAuxExpr, exprFitsW, Expr.v0]))
      (prngPure idOf B0 (.snd (.snd (.snd .v1)))) hEqT
    refine pureAux_caseOptCP (PrngM idOf B0) (Bbody := BckaRecv + BfsInitR) hHonest (fun _ _ _ _ => trivial) ?_ ?_
    · refine (prngIte0 (Bbody := 0)
        ((OuterDFPrngLiftE.liftReE_and (OuterDFPrngLiftE.liftReE_and
            (prngPure (Γ := S4 :: Γ) idOf B0 (.not (.lt (.nat (qep + 1)) (.fst (.snd .v0)))) (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, hqep1]))
            (validGuessBucketParPaperE_sessOK idOf B0 Δbucket tL par h2 htL (prngPure idOf B0 (.fst (.snd .v0)))))
          (prngPure idOf B0 (.and (.bool tL.isSome) (.eqN (.fst (.snd .v0)) (.nat (healEpoch tL))))
            (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htH]))) <~T (by omega))
        (prngRet (prngNoOps idOf B0 (.pair .none (.fst .v0)) (by simp [ExprOps, Expr.v0])
          (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
          (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨fun _ hres => (nomatch hres), hp.1.1.2.1⟩)))
        (prngRet (prngNoOps idOf B0 (.pair (.some .none) (.fst .v0)) (by simp [ExprOps, Expr.v0])
          (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
          (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨fun _ hres => (nomatch hres), hp.1.1.2.1⟩)))) <~ (Nat.zero_le _)
    · let GS := CEnt :: S4 :: Γ
      have hRecv := prngOpAuxT (Γ := GS) (Ba := 0) idOf B0 .ckaReceive (prngPure idOf B0 (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1))))) hCkaRecv
      have hFR := (prngOpAux (Γ := GS) (Ba := 0) idOf B0 .fsInitReceiver (prngPure idOf B0 (.snd .v0)) hFsInitR).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
      have hH0 : SOK_E idOf B0 (AuxEq idOf GS) (.fst .v1) (fun ρ' y => y = (envHd (envTl ρ')).1) 0 :=
        prngNoOps idOf B0 (.fst .v1) (by simp [ExprOps, Expr.v1])
          (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
      exact (bRecvRetSome (prngFst hRecv)
          (resolveCorrRootE_sessOK idOf B0 (Bh := 0) (Bep := 0) (Bσ := 0) (prngPure idOf B0 (.fst .v1)) (prngPure idOf B0 (.fst (.snd .v1))) (prngPure idOf B0 (.fst .v0)))
          hFR hH0).conseq
        (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1)
        (fun _ _ hp hy => ⟨hy.1, hy.2 ▸ hp.1.2.1⟩) (by omega)
  ) (by omega)

-- Needed because prngBucketStartRecvC unfolds cache, post-leak, challenge, and lazy-table branches.
set_option maxHeartbeats 800000 in
/-- **`prngBucketStartRecvC` `SessOK` certificate**. -/
theorem prngBucketStartRecvC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 L Δbucket qep epCap fCap : ℕ)
    (tL : Option ℕ) (par : Bool) (t : ℕ) (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1)) (hqep1 : Fits w (qep + 1))
    (ht : Fits w t) (htH : Fits w (healEpoch tL))
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {RsInitPost : fsR_den → Prop} {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ prngBHsT} {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy pVpT)}
    {pE : Expr (SrcOO idOf B0) Γ .bool} {tE : Expr (SrcOO idOf B0) Γ .nat}
    {γE : Expr (SrcOO idOf B0) Γ (.base .γ)} {σvE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))}
    {tnE : Expr (SrcOO idOf B0) Γ (.base .t)}
    {Bh Bctx Bt Bγ Bσ Btn BeqT BeqI BckaRecv BprngUp BsBv256 BqChallPrf BfsInitR : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOK_E idOf B0 P hE (fun _ h => BucketHsOK epCap fCap h) Bh)
    (hctx : SOK_E idOf B0 P ctxE (fun _ _ => True) Bctx) (htE : SOK_E idOf B0 P tE (fun _ _ => True) Bt)
    (hγ : SOK_E idOf B0 P γE (fun _ _ => True) Bγ) (hσ : SOK_E idOf B0 P σvE (fun _ _ => True) Bσ)
    (htn : SOK_E idOf B0 P tnE (fun _ _ => True) Btn)
    (hEqT : AuxOp idOf B0 .eqT (fun _ _ => True) BeqT) (hEqI : AuxOp idOf B0 .eqI (fun _ _ => True) BeqI)
    (hCkaRecv : AuxOp idOf B0 .ckaReceive (fun _ _ => True) BckaRecv)
    (hPrngUp : AuxOp idOf B0 .prngUp (fun _ _ => True) BprngUp)
    (hFsInitR : AuxOp idOf B0 .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR)
    (hWSamp : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWChPrf : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrf)) x ≤ BqChallPrf) :
    let Bsub := max (2 * BprngUp) (max BqChallPrf (L * BeqI + BsBv256))
    SOK_C idOf B0 P (prngBucketStartRecvC L Δbucket qep tL par t hE ctxE pE tE γE σvE tnE)
      (fun _ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) × fsR_den)) × pTy prngBHsT) =>
        (∀ res, y.1 = some (some res) → RsInitPost res.2.2) ∧ BucketHsOK epCap (fCap + 1) y.2)
      ((Bh + Bctx + Bt + Bγ + Bσ + Btn) + BeqT + 3 * BckaRecv + Bsub + BfsInitR) := by
  intro Bsub
  have h1 : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 2) h2
  let S6 : Ty SrcS := .prod prngBHsT (.prod (cGsTy pVpT) (.prod .nat (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .t)))))
  let CEnt : Ty SrcS := .prod (.opt (.base .sig)) (.base .k)
  let Bbody := 3 * BckaRecv + Bsub + BfsInitR
  let Qout : Env (pCtx (S6 :: Γ)) → pTy (Ty.prod (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .rs))))) prngBHsT : Ty SrcS) → Prop :=
    fun _ y => (∀ res, y.1 = some (some res) → RsInitPost res.2.2) ∧ BucketHsOK epCap (fCap + 1) y.2
  have hNoneRet : ∀ {Γ₀ : List (Ty SrcS)} {P₀ : Env (pCtx Γ₀) → Prop}
      (e : Expr (SrcOO idOf B0) Γ₀ (.prod (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .rs))))) prngBHsT)),
      ExprOps (fun _ => False) e →
      (∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (PrngM idOf B0) e) ρ) →
      (∀ ρ, P₀ ρ → (∀ res, ((compilePureAuxExpr (PrngM idOf B0) e).eval ρ).1 = some (some res) → RsInitPost res.2.2) ∧
        BucketHsOK epCap (fCap + 1) ((compilePureAuxExpr (PrngM idOf B0) e).eval ρ).2) →
      SOK_C idOf B0 P₀ (.ret e) (fun _ y => (∀ res, y.1 = some (some res) → RsInitPost res.2.2) ∧ BucketHsOK epCap (fCap + 1) y.2) 0 :=
    fun e hno hfit hpost => prngRet (prngNoOps idOf B0 e hno (fun ρ _ hρ => hfit ρ hρ) (fun ρ hp _ => hpost ρ hp))
  dsimp only [prngBucketStartRecvC];
  refine sessOK_le (by
    apply prngBind (prngRet (prngPair hh (prngPair hctx (prngPair htE (prngPair hγ (prngPair hσ htn))))))
    have hHonest := prngHonestCache_sessOK (Γ := S6 :: Γ) idOf B0
      (P := fun ρ' => P (envTl ρ') ∧ (BucketHsOK epCap fCap (envHd ρ').1 ∧ (True ∧ (True ∧ (True ∧ (True ∧ True))))))
      (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1)
      (prngPure idOf B0 (.tget (prngBucketHsCache (.fst .v0)) (.fst (.snd (.snd .v0))))
        (hno := by simp [prngBucketHsCache, ExprOps, Expr.v0]) (hfit := fun _ _ _ => by simp [prngBucketHsCache, compilePureAuxExpr, exprFitsW, Expr.v0]))
      (prngPure idOf B0 (.snd (.snd (.snd (.snd (.snd .v1)))))) hEqT
    refine pureAux_caseOptCP (PrngM idOf B0) (Bbody := Bbody) hHonest (fun _ _ _ _ => trivial) ?_ ?_
    · refine prngIte0 (Q := Qout) (Bbody := Bbody) ?_ ?_ ?_
      · exact (OuterDFPrngLiftE.liftReE_and
          (prngPure (Γ := S6 :: Γ) idOf B0 (.not (.lt (.nat (qep + 1)) (.fst (.snd (.snd .v0))))) (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, hqep1]))
          (validGuessBucketParPaperE_sessOK idOf B0 Δbucket tL par h2 htL (Bt := 0) (prngPure idOf B0 (.fst (.snd (.snd .v0)))))).conseq
          (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
      · refine prngIte0 (Q := Qout) (Bbody := Bbody)
          (prngPure idOf B0 (.and (.bool tL.isSome) (.eqN (.fst (.snd (.snd .v0))) (.nat (healEpoch tL))))
            (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htH])) ?_ ?_
        · exact (hNoneRet (.pair .none (.fst .v0)) (by simp [ExprOps, Expr.v0]) (fun _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
            (fun ρ hp => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨(fun _ h => nomatch h), hp.1.1.1.2.1.mono le_rfl (Nat.le_succ _)⟩)) <~ (Nat.zero_le _)
        · have hOrCond : SOK_E idOf B0 (fun _ : Env (pCtx (S6 :: Γ)) => True)
              (orE (postLeakBucketE tL (.fst (.snd .v0))) (orE (isSomeE (prngBucketHsCorrRoot (.fst .v0))) (.lt (.nat t) (.fst (.snd (.snd .v0))))))
              (fun _ _ => True) 0 := by
            dsimp only [orE]
            exact liftReE_ite (postLeakBucketE_sessOK idOf B0 tL (fun x hx => (htL x hx).1) (prngPure idOf B0 (.fst (.snd .v0))))
              (prngPure idOf B0 (.bool true))
              (prngPure idOf B0 (orE (isSomeE (prngBucketHsCorrRoot (.fst .v0))) (.lt (.nat t) (.fst (.snd (.snd .v0)))))
                (hno := by simp [orE, isSomeE, prngBucketHsCorrRoot, ExprOps, Expr.v0])
                (hfit := fun _ _ _ => by
                  dsimp only [orE, isSomeE, prngBucketHsCorrRoot, compilePureAuxExpr, exprFitsW, Expr.v0]
                  exact ⟨⟨trivial, by split <;> exact trivial⟩, by split; { exact trivial }; { exact ⟨ht, trivial⟩ }⟩))
          refine prngIte0 (Q := Qout) (Bbody := Bbody) (hOrCond.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl) ?_ ?_
          · refine prngCaseOpt0 (Q := Qout) (Bbody := Bbody)
              ((resolveCorrRootE_sessOK idOf B0 (prngPure (Γ := S6 :: Γ) idOf B0 (.fst .v0))
                (prngPure idOf B0 (.sub (.fst (.snd (.snd .v0))) (.nat 1)) (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, h1]))
                (prngPure idOf B0 (.fst (.snd (.snd (.snd (.snd .v0))))))) <~T (by omega))
              ((hNoneRet (.pair .none (.fst .v0)) (by simp [ExprOps, Expr.v0]) (fun _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
                (fun ρ hp => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨(fun _ h => nomatch h), hp.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _)⟩)) <~ (Nat.zero_le _)) ?_
            let GSig := (.base .sig : Ty SrcS) :: S6 :: Γ
            have hKK := (prngOpAux (Γ := GSig) idOf B0 .ckaReceive (prngPure idOf B0 (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1))))))) hCkaRecv) <~T le_rfl
            have hP := (prngOpAux (Γ := GSig) idOf B0 .prngUp (prngPair (prngPure idOf B0 .v0) (prngSnd hKK)) hPrngUp) <~T le_rfl
            have hRS := (prngOpAux (Γ := GSig) idOf B0 .fsInitReceiver (prngSnd hP) hFsInitR).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
            have hH0 : SOK_E idOf B0 (AuxEq idOf GSig) (.fst .v1) (fun ρ' y => y = (envHd (envTl ρ')).1) 0 :=
              prngNoOps idOf B0 (.fst .v1) (by simp [ExprOps, Expr.v1]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
            exact (bRecvRetSome (prngFst hKK) (prngSome (prngFst hP)) hRS hH0).conseq
              (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1.1.1)
              (fun _ _ hp hy => ⟨hy.1, hy.2 ▸ hp.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _)⟩) (by dsimp only [Bbody, Bsub]; omega)
          · refine prngIte0 (Q := Qout) (Bbody := Bbody)
              (prngPure idOf B0 (.eqN (.fst (.snd (.snd .v0))) (.nat t)) (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, ht])) ?_ ?_
            · refine sessOK_le (by
                have hKK1 := (prngOpAux (Γ := S6 :: Γ) idOf B0 .ckaReceive (prngPure idOf B0 (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))) hCkaRecv) <~T le_rfl
                apply prngBindAux (pureAux_queryP (PrngM idOf B0) .challPrf (prngSnd hKK1) (fun _ _ _ _ => trivial) (prngMacroQuery_ok hw64 idOf B0 _ .challPrf hWChPrf))
                  (fun ρ hp => by simp only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1.1.1)
                let SkT : Ty SrcS := .prod (.base .sig) (.base .k)
                refine pureAux_caseOptCP (PrngM idOf B0) (pureAux_var_eq idOf B0 _ .zero) (fun _ _ _ _ => trivial) (Bbody := BckaRecv + BfsInitR)
                  ((hNoneRet (.pair .none (.fst .v1)) (by simp [ExprOps, Expr.v1]) (fun _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1])
                    (fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨(fun _ h => nomatch h), hp.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _)⟩)) <~ (Nat.zero_le _)) ?_
                let GSk := SkT :: .opt SkT :: S6 :: Γ
                have hKK2 := (prngOpAux (Γ := GSk) idOf B0 .ckaReceive (prngPure idOf B0 (.pair (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd (.snd .v2))))))) hCkaRecv) <~T le_rfl
                have hFR := (prngOpAux (Γ := GSk) idOf B0 .fsInitReceiver (prngPure idOf B0 (.snd .v0)) hFsInitR).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
                have hH0 : SOK_E idOf B0 (AuxEq idOf GSk) (.fst .v2) (fun ρ' y => y = (envHd (envTl (envTl ρ'))).1) 0 :=
                  prngNoOps idOf B0 (.fst .v2) (by simp [ExprOps, Expr.v2]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v2]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl)
                exact (bRecvRetSome (prngFst hKK2) (prngPure idOf B0 (.some (.fst .v0))) hFR hH0).conseq
                  (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1.1.1.1.1)
                  (fun _ _ hp hy => ⟨hy.1, hy.2 ▸ hp.1.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _)⟩) (by omega)
              ) (by dsimp only [Bbody, Bsub]; omega)
            · refine prngIte0 (Q := Qout) (Bbody := Bbody)
                (prngPure idOf B0 (.not (.lt (.fst (.snd (.snd .v0))) (.nat (healEpoch tL)))) (hfit := fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0, htH])) ?_ ?_
              · refine sessOK_le (by
                  let P6 : Env (pCtx (S6 :: Γ)) → Prop := fun ρ => BucketHsOK epCap fCap (envHd ρ).1 ∧ AuxEq idOf (S6 :: Γ) ρ
                  have hH0 : SOK_E idOf B0 P6 (.fst .v0) (fun _ h => BucketHsOK epCap fCap h) 0 :=
                    prngNoOps idOf B0 (.fst .v0) (by simp [ExprOps, Expr.v0]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0]) (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hp.1)
                  have hKK1 := (prngOpAux (Γ := S6 :: Γ) idOf B0 .ckaReceive (prngPure idOf B0 (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))) hCkaRecv).conseq (P' := P6) (fun _ hp => hp.2) (fun _ _ _ _ => trivial) le_rfl
                  apply prngBind (Bk := BckaRecv + BfsInitR)
                    ((lookupPRNGBucketFC_sessOK hw64 idOf B0 L epCap fCap hL hf1 hH0 (prngPure idOf B0 (.fst (.snd (.snd .v0)))) ((prngSnd hKK1) <~T le_rfl)
                      (fun _ hp => hp.2) hEqI hWSamp).conseq (fun ρ hp => ⟨hp.1.1.1.1.1.1.2.1, by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1.1.1.1⟩) (fun _ _ _ h => h) le_rfl)
                  let GLk : List (Ty SrcS) := .prod (.base .k) prngBHsT :: S6 :: Γ
                  have hKK2 := (prngOpAux (Γ := GLk) idOf B0 .ckaReceive (prngPure idOf B0 (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1))))))) hCkaRecv) <~T le_rfl
                  have hFR := (prngOpAux (Γ := GLk) idOf B0 .fsInitReceiver (prngPure idOf B0 (.fst .v0)) hFsInitR).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
                  have hH1 : SOK_E idOf B0 (AuxEq idOf GLk) (.snd .v0) (fun ρ' y => y = (envHd ρ').2) 0 :=
                    prngNoOps idOf B0 (.snd .v0) (by simp [ExprOps, Expr.v0]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl)
                  exact (bRecvRetSome (prngFst hKK2) (prngPure idOf B0 .none) hFR hH1).conseq
                    (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1.1.1.1.1.1)
                    (fun _ _ hp hy => ⟨hy.1, hy.2 ▸ hp.2⟩) (by omega)
                ) (by dsimp only [Bbody, Bsub]; omega)
              · exact (hNoneRet (.pair (.some .none) (.fst .v0)) (by simp [ExprOps, Expr.v0]) (fun _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
                  (fun ρ hp => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨(fun _ h => nomatch h), hp.1.1.1.1.1.1.2.1.mono le_rfl (Nat.le_succ _)⟩)) <~ (Nat.zero_le _)
      · exact (hNoneRet (.pair (.some .none) (.fst .v0)) (by simp [ExprOps, Expr.v0]) (fun _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
          (fun ρ hp => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨(fun _ h => nomatch h), hp.1.1.2.1.mono le_rfl (Nat.le_succ _)⟩)) <~ (Nat.zero_le _)
    · let GS := CEnt :: S6 :: Γ
      have hRecv := prngOpAuxT (Γ := GS) (Ba := 0) idOf B0 .ckaReceive (prngPure idOf B0 (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1))))))) hCkaRecv
      have hFR := (prngOpAux (Γ := GS) (Ba := 0) idOf B0 .fsInitReceiver (prngPure idOf B0 (.snd .v0)) hFsInitR).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl
      have hH0 : SOK_E idOf B0 (AuxEq idOf GS) (.fst .v1) (fun ρ' y => y = (envHd (envTl ρ')).1) 0 :=
        prngNoOps idOf B0 (.fst .v1) (by simp [ExprOps, Expr.v1]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
      exact (bRecvRetSome (prngFst hRecv)
          (resolveCorrRootE_sessOK idOf B0 (Bh := 0) (Bep := 0) (Bσ := 0) (prngPure idOf B0 (.fst .v1)) (prngPure idOf B0 (.fst (.snd (.snd .v1)))) (prngPure idOf B0 (.fst .v0)))
          hFR hH0).conseq
        (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1)
        (fun _ _ hp hy => ⟨hy.1, hy.2 ▸ hp.1.2.1.mono le_rfl (Nat.le_succ _)⟩) (by dsimp only [Bbody, Bsub]; omega)
  ) (by omega)

/-- **`prngBucketStartRecvSplitC` `SessOK` certificate**: unifies `Main` and `ForgedHdr` (`gMain`). -/
theorem prngBucketStartRecvSplitC_sessOK (hw64 : 64 ≤ w)
    (idOf : Party → IdentityKey) (B0 L Δbucket qep epCap fCap : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1)) (hqep1 : Fits w (qep + 1))
    (ht0 : Fits w t0) (htH : Fits w (healEpoch tL))
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {RsInitPost : fsR_den → Prop} {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ prngBHsT} {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy pVpT)}
    {pE : Expr (SrcOO idOf B0) Γ .bool} {tE : Expr (SrcOO idOf B0) Γ .nat}
    {γE : Expr (SrcOO idOf B0) Γ (.base .γ)} {σvE : Expr (SrcOO idOf B0) Γ (.opt (.base .sig))}
    {tnE : Expr (SrcOO idOf B0) Γ (.base .t)}
    {Bh Bctx Bt Bγ Bσ Btn BeqT BeqI BckaRecv BprngUp BsBv256 BqChallPrf BfsInitR : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOK_E idOf B0 P hE (fun _ h => BucketHsOK epCap fCap h) Bh)
    (hctx : SOK_E idOf B0 P ctxE (fun _ _ => True) Bctx) (htE : SOK_E idOf B0 P tE (fun _ _ => True) Bt)
    (hγ : SOK_E idOf B0 P γE (fun _ _ => True) Bγ) (hσ : SOK_E idOf B0 P σvE (fun _ _ => True) Bσ)
    (htn : SOK_E idOf B0 P tnE (fun _ _ => True) Btn)
    (hEqT : AuxOp idOf B0 .eqT (fun _ _ => True) BeqT) (hEqI : AuxOp idOf B0 .eqI (fun _ _ => True) BeqI)
    (hCkaRecv : AuxOp idOf B0 .ckaReceive (fun _ _ => True) BckaRecv)
    (hPrngUp : AuxOp idOf B0 .prngUp (fun _ _ => True) BprngUp)
    (hFsInitR : AuxOp idOf B0 .fsInitReceiver (fun _ rs => RsInitPost rs) BfsInitR)
    (hWSamp : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWChPrf : ∀ x, Wd.q (.inr (.inr PRNGTag.challPrf)) x ≤ BqChallPrf) :
    let Bsub := max (2 * BprngUp) (max BqChallPrf (L * BeqI + BsBv256))
    SOK_C idOf B0 P (prngBucketStartRecvSplitC L Δbucket qep tL par gMain t0 hE ctxE pE tE γE σvE tnE)
      (fun _ (y : Option (Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256) × fsR_den)) × pTy prngBHsT) =>
        (∀ res, y.1 = some (some res) → RsInitPost res.2.2) ∧ BucketHsOK epCap (fCap + 1) y.2)
      ((Bh + Bctx + Bt + Bγ + Bσ + Btn) + BeqT + 3 * BckaRecv + Bsub + BfsInitR) := by
  intro Bsub; dsimp only [prngBucketStartRecvSplitC]; cases gMain
  · exact prngBucketStartRecvC_sessOK hw64 idOf B0 L Δbucket qep epCap fCap tL par t0 h2 hL hf1 hqep1 ht0 htH htL
      (pE := pE) hAux hh hctx htE hγ hσ htn hEqT hEqI hCkaRecv hPrngUp hFsInitR hWSamp hWChPrf
  · exact (prngBucketStartRecvMainC_sessOK idOf B0 Δbucket qep epCap fCap tL par h2 hqep1 htH htL
      (ctxE := ctxE) (pE := pE) (σvE := σvE) hAux hh htE hγ htn hEqT hCkaRecv hFsInitR).conseq
      (fun _ h => h) (fun _ _ _ hy => ⟨hy.1, hy.2.mono le_rfl (Nat.le_succ _)⟩) (by omega)

-- Needed because prngBucketRevealC unfolds nested resolveCorrRootE and postLeakBucketE branches.
set_option maxHeartbeats 800000 in
/-- **`prngBucketRevealC` `SessOK` certificate**. -/
theorem prngBucketRevealC_sessOK (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (B0 epCap fCap : ℕ) (tL : Option ℕ)
    (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ prngBHsT} {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy pVpT)}
    {pE : Expr (SrcOO idOf B0) Γ .bool} {vpE : Expr (SrcOO idOf B0) Γ pVpT}
    {Qvp : Env (pCtx Γ) → pTy pVpT → Prop} {Bh Bctx Bvp BqCorr : ℕ}
    (hvple : ∀ ρ vp0, Qvp ρ vp0 → vp0.2.2.2.2.2.2 ≤ epCap)
    (hh : SOK_E idOf B0 P hE (fun _ h => BucketHsOK epCap fCap h) Bh)
    (hctx : SOK_E idOf B0 P ctxE (fun _ _ => True) Bctx) (hvp : SOK_E idOf B0 P vpE Qvp Bvp)
    (hWCorr : ∀ x, Wd.q (.inr (.inr PRNGTag.corr)) x ≤ BqCorr) :
    SOK_C idOf B0 P (prngBucketRevealC tL hE ctxE pE vpE)
      (fun ρ (y : Option (pTy pPsT) × pTy prngBHsT) =>
        (∀ ps, y.1 = some ps → ∃ vp0, Qvp ρ vp0 ∧ psSameShapeAsPrngVp ps vp0) ∧ BucketHsOK epCap fCap y.2)
      ((Bh + Bctx + Bvp) + BqCorr) := by
  let S3 : Ty SrcS := .prod prngBHsT (.prod (cGsTy pVpT) pVpT)
  let retT : Ty SrcS := .prod (.opt pPsT) prngBHsT
  let Qout : Env (pCtx (S3 :: Γ)) → pTy retT → Prop :=
    fun ρ y => (∀ ps, y.1 = some ps → ∃ vp0, Qvp (envTl ρ) vp0 ∧ psSameShapeAsPrngVp ps vp0) ∧ BucketHsOK epCap fCap y.2
  dsimp only [prngBucketRevealC];
  refine sessOK_le (by
    apply prngBind (prngRet (prngPair hh (prngPair hctx hvp)))
    have hRes : SOK_E idOf B0 (fun _ : Env (pCtx (S3 :: Γ)) => True)
        (resolveCorrRootE (.fst .v0) (vpTcurNat (.snd (.snd .v0))) (vpRoot (.snd (.snd .v0)))) (fun _ _ => True) 0 :=
      (resolveCorrRootE_sessOK idOf B0 (prngPure (Γ := S3 :: Γ) idOf B0 (.fst .v0))
        (prngPure idOf B0 (vpTcurNat (.snd (.snd .v0))) (hno := by simp [vpTcurNat, ExprOps, Expr.v0])
          (hfit := fun _ _ _ => by simp [vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0]))
        (prngPure idOf B0 (vpRoot (.snd (.snd .v0))))) <~T (by omega)
    refine pureAux_caseOptCP (PrngM idOf B0) (t := retT) (Q := Qout) (Bbody := BqCorr)
      (hRes.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl) (fun _ _ _ _ => trivial) ?_ ?_
    · have hCond : SOK_E idOf B0 (fun _ : Env (pCtx (S3 :: Γ)) => True)
          (.and (.and (.and (.not (postLeakBucketE tL (.fst (.snd .v0)))) (.not (isSomeE (prngBucketHsCorrRoot (.fst .v0)))))
            (.not (.lt (vpTcurNat (.snd (.snd .v0))) (.nat (healEpoch tL)))))
            (.eqN (vpTcurNat (.snd (.snd .v0))) (maxN (.fst (CryptoGames.SM.Engine.cGsEpoch (.fst (.snd .v0))))
                (.snd (CryptoGames.SM.Engine.cGsEpoch (.fst (.snd .v0))))))) (fun _ _ => True) 0 :=
        prngPure idOf B0 _
          (hno := by cases tL <;> simp [postLeakBucketE, CryptoGames.SM.Engine.cGsTL, ltOptE, optNatLit, isSomeE, prngBucketHsCorrRoot, vpTcurNat, maxN, leN, CryptoGames.SM.Engine.cGsEpoch, ExprOps, Expr.v0, Expr.v1])
          (hfit := fun ρ _ _ => by
            refine ⟨⟨⟨exprFitsW_postLeakBucketE idOf B0 tL htL (.fst (.snd .v0)) ρ trivial, ?_⟩, trivial, htH⟩, trivial,
              OuterDFEnginePureSOK.exprFitsW_maxN trivial trivial⟩
            dsimp only [isSomeE, prngBucketHsCorrRoot, compilePureAuxExpr, exprFitsW, Expr.v0]; refine ⟨trivial, ?_⟩; split <;> exact trivial)
      refine prngIte0 (Q := Qout) (Bbody := BqCorr) (hCond.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl) ?_ ?_
      · refine prngBindOpt (Q := Qout) (Bbody := 0) (B := BqCorr) (prngQuery hw64 .corr (prngUnit idOf B0) hWCorr) ?_ ?_ (by omega)
        · exact prngRet (prngNoOps idOf B0 (.pair .none (.fst .v1)) (by simp [ExprOps, Expr.v1])
            (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v1])
            (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨(fun _ h => nomatch h), hp.1.1.1.1.2.1⟩))
        · exact prngRet (prngNoOps idOf B0 (.pair (.some (realPartyE (.snd (.snd .v2)) (vpΓ (.snd (.snd .v2))) .v0 (vpVS (.snd (.snd .v2))) (vpVR (.snd (.snd .v2)))))
              (.ite (.not (isSomeE (prngBucketHsLc (.fst .v2))))
                (prngBucketHsSetLc (prngBucketHsSetCorrRoot (.fst .v2) (.some (.pair (vpTcurNat (.snd (.snd .v2))) .v0))) (.some (vpTcurNat (.snd (.snd .v2)))))
                (prngBucketHsSetCorrRoot (.fst .v2) (.some (.pair (vpTcurNat (.snd (.snd .v2))) .v0)))))
            (by simp [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, isSomeE, prngBucketHsSetLc, prngBucketHsSetCorrRoot, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, prngBucketHsLc, ExprOps, Expr.v0, Expr.v2])
            (fun _ _ _ => by
              refine ⟨by simp [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v2],
                by dsimp only [isSomeE, prngBucketHsLc, compilePureAuxExpr, exprFitsW, Expr.v2]; refine ⟨trivial, ?_⟩; split <;> exact trivial, ?_⟩
              split <;> simp [prngBucketHsSetLc, prngBucketHsSetCorrRoot, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, prngBucketHsLc, vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v2])
            (fun ρ hp _ => by
              rcases ρ with _ | ⟨σOut, _ | ⟨_, _ | ⟨⟨h0, ctx0, vp0⟩, r⟩⟩⟩
              have he := hvple r vp0 hp.1.1.1.1.2.2.2
              have hh1 := BucketHsOK.setCorrRoot σOut he hp.1.1.1.1.2.1
              simp only [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, prngBucketHsSetLc, prngBucketHsSetCorrRoot,
                prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, prngBucketHsLc, compilePureAuxExpr, Expr.eval,
                Expr.v0, Expr.v2, ReductionDsl.MacroLift.mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
              exact ⟨fun ps hps => ⟨vp0, hp.1.1.1.1.2.2.2, by cases Option.some.inj hps; exact ⟨rfl, rfl⟩⟩, ite_both _ (BucketHsOK.setLc he hh1) hh1⟩))
      · exact (prngRet (prngNoOps idOf B0 (.pair .none (.fst .v0)) (by simp [ExprOps, Expr.v0])
          (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
          (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨(fun _ h => nomatch h), hp.1.1.2.1⟩))) <~ (Nat.zero_le _)
    · let GS : List (Ty SrcS) := .base .sig :: S3 :: Γ
      let h1E : Expr (SrcOO idOf B0) GS prngBHsT :=
        .ite (.and (.not (.lt (vpTcurNat (.snd (.snd .v1))) (.nat (healEpoch tL)))) (.not (isSomeE (prngBucketHsCorrRoot (.fst .v1)))))
          (prngBucketHsSetCorrRoot (.fst .v1) (.some (.pair (vpTcurNat (.snd (.snd .v1))) .v0))) (.fst .v1)
      let h2E : Expr (SrcOO idOf B0) GS prngBHsT :=
        .ite (.and (.and (.not (postLeakBucketE tL (.fst (.snd .v1)))) (.not (isSomeE (prngBucketHsLc (.fst .v1)))))
          (.not (.lt (vpTcurNat (.snd (.snd .v1))) (.nat (healEpoch tL)))))
          (prngBucketHsSetLc h1E (.some (vpTcurNat (.snd (.snd .v1))))) h1E
      have hh1No : ExprOps (fun _ => False) h1E := by
        simp [h1E, isSomeE, prngBucketHsSetCorrRoot, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, prngBucketHsLc, vpTcurNat, ExprOps, Expr.v0, Expr.v1]
      exact (prngRet (prngNoOps idOf B0 (Γ := GS)
        (.pair (.some (realPartyE (.snd (.snd .v1)) (vpΓ (.snd (.snd .v1))) .v0 (vpVS (.snd (.snd .v1))) (vpVR (.snd (.snd .v1))))) h2E)
        (by refine ⟨by simp [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, ExprOps, Expr.v0, Expr.v1],
              ⟨⟨by cases tL <;> simp [postLeakBucketE, CryptoGames.SM.Engine.cGsTL, ltOptE, optNatLit, ExprOps, Expr.v0, Expr.v1],
                by simp [isSomeE, prngBucketHsLc, ExprOps, Expr.v1]⟩, by simp [vpTcurNat, ExprOps, Expr.v1]⟩, ?_⟩
            dsimp only [prngBucketHsSetLc, ExprOps]; exact ⟨⟨hh1No, hh1No, hh1No, by simp [vpTcurNat, ExprOps, Expr.v1]⟩, hh1No⟩)
        (fun ρ _ _ => by
          have hh1F : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (PrngM idOf B0) h1E) ρ := by
            refine ⟨⟨⟨trivial, htH⟩, by dsimp only [isSomeE, prngBucketHsCorrRoot, compilePureAuxExpr, exprFitsW, Expr.v1]; refine ⟨trivial, ?_⟩; split <;> exact trivial⟩, ?_⟩
            split <;> simp [prngBucketHsSetCorrRoot, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsLc, vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1]
          refine ⟨by simp [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1],
            ⟨⟨exprFitsW_postLeakBucketE idOf B0 tL htL (.fst (.snd .v1)) ρ trivial,
              by dsimp only [isSomeE, prngBucketHsLc, compilePureAuxExpr, exprFitsW, Expr.v1]; refine ⟨trivial, ?_⟩; split <;> exact trivial⟩, ⟨trivial, htH⟩⟩, ?_⟩
          split
          · exact ⟨hh1F, hh1F, hh1F, trivial⟩
          · exact hh1F)
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨σ, _ | ⟨⟨h0, ctx0, vp0⟩, r⟩⟩
          have he := hvple r vp0 hp.1.2.2.2
          have hv1 : BucketHsOK epCap fCap ((compilePureAuxExpr (PrngM idOf B0) h1E).eval (.cons σ (.cons (h0, ctx0, vp0) r))) := by
            simp only [h1E, prngBucketHsSetCorrRoot, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsLc, vpTcurNat,
              compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
            exact ite_both _ (BucketHsOK.setCorrRoot σ he hp.1.2.1) hp.1.2.1
          refine ⟨fun ps hps => ⟨vp0, hp.1.2.2.2, ?_⟩, ?_⟩
          · dsimp only [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr, Expr.eval,
              Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux, Env.get] at hps
            cases Option.some.inj hps; exact ⟨rfl, rfl⟩
          · dsimp only [h2E, prngBucketHsSetLc, prngBucketHsCache, prngBucketHsFTbl, prngBucketHsCorrRoot, vpTcurNat,
              compilePureAuxExpr, Expr.eval, Expr.v1, ReductionDsl.MacroLift.mapVarAux, Env.get]
            exact ite_both _ (BucketHsOK.setLc he hv1) hv1))) <~ (Nat.zero_le _)
  ) (by omega)

/-- **`prngBucketRevealForgedHdrC` `SessOK` certificate**. -/
theorem prngBucketRevealForgedHdrC_sessOK (idOf : Party → IdentityKey) (B0 epCap fCap : ℕ) (tL : Option ℕ)
    (htH : Fits w (healEpoch tL)) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ prngBHsT} {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy pVpT)}
    {pE : Expr (SrcOO idOf B0) Γ .bool} {vpE : Expr (SrcOO idOf B0) Γ pVpT}
    {Qvp : Env (pCtx Γ) → pTy pVpT → Prop} {Bh Bctx Bvp : ℕ}
    (hh : SOK_E idOf B0 P hE (fun _ h => BucketHsOK epCap fCap h) Bh)
    (hctx : SOK_E idOf B0 P ctxE (fun _ _ => True) Bctx) (hvp : SOK_E idOf B0 P vpE Qvp Bvp) :
    SOK_C idOf B0 P (prngBucketRevealForgedHdrC tL hE ctxE pE vpE)
      (fun ρ (y : Option (pTy pPsT) × pTy prngBHsT) =>
        (∀ ps, y.1 = some ps → ∃ vp0, Qvp ρ vp0 ∧ psSameShapeAsPrngVp ps vp0) ∧ BucketHsOK epCap fCap y.2)
      (Bh + Bctx + Bvp) := by
  let S3 : Ty SrcS := .prod prngBHsT (.prod (cGsTy pVpT) pVpT)
  dsimp only [prngBucketRevealForgedHdrC];
  refine sessOK_le (by
    apply prngBind (prngRet (prngPair hh (prngPair hctx hvp)))
    refine prngIte0 (Bbody := 0) (prngPure (Γ := S3 :: Γ) idOf B0
        (orE (.not (.lt (vpTcurNat (.snd (.snd .v0))) (.nat (healEpoch tL))))
          (.not (.lt (maxN (.fst (CryptoGames.SM.Engine.cGsEpoch (.fst (.snd .v0))))
            (.snd (CryptoGames.SM.Engine.cGsEpoch (.fst (.snd .v0))))) (.nat (healEpoch tL)))))
        (hno := by simp [orE, maxN, leN, vpTcurNat, CryptoGames.SM.Engine.cGsEpoch, ExprOps, Expr.v0])
        (hfit := fun _ _ _ => by
          refine OuterDFEnginePureSOK.exprFitsW_orE ⟨trivial, htH⟩ ?_
          exact ⟨OuterDFEnginePureSOK.exprFitsW_maxN trivial trivial, htH⟩))
      (prngRet (prngNoOps idOf B0 (.pair .none (.fst .v0)) (by simp [ExprOps, Expr.v0])
        (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
        (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨(fun _ h => nomatch h), hp.1.2.1⟩))) ?_
    refine pureAux_caseOptCP (PrngM idOf B0) (Bbody := 0) (prngPure idOf B0 (vpRoot (.snd (.snd .v0)))) (fun _ _ _ _ => trivial)
      (prngRet (prngNoOps idOf B0 (.pair .none (.fst .v0)) (by simp [ExprOps, Expr.v0])
        (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, Expr.v0])
        (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨(fun _ h => nomatch h), hp.1.1.2.1⟩)))
      (prngRet (prngNoOps idOf B0 (.pair (.some (realPartyE (.snd (.snd .v1)) (vpΓ (.snd (.snd .v1))) .v0 (vpVS (.snd (.snd .v1))) (vpVR (.snd (.snd .v1))))) (.fst .v1))
        (by simp [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, ExprOps, Expr.v0, Expr.v1])
        (fun _ _ _ => by simp [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1])
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨σ, _ | ⟨⟨h0, _, vp0⟩, r⟩⟩
          dsimp only [realPartyE, vpMk, vpId, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr, Expr.eval,
            Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
          exact ⟨fun ps hps => ⟨vp0, hp.1.1.2.2.2, by cases Option.some.inj hps; exact ⟨rfl, rfl⟩⟩, hp.1.1.2.1⟩)))
  ) (by omega)

/-- **`prngBucketRevealSplitC` `SessOK` certificate**. -/
theorem prngBucketRevealSplitC_sessOK (hw64 : 64 ≤ w)
    (idOf : Party → IdentityKey) (B0 epCap fCap : ℕ) (tL : Option ℕ) (par gMain : Bool)
    (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x) {Γ : List (Ty SrcS)} {P : Env (pCtx Γ) → Prop}
    {hE : Expr (SrcOO idOf B0) Γ prngBHsT} {ctxE : Expr (SrcOO idOf B0) Γ (cGsTy pVpT)}
    {pE : Expr (SrcOO idOf B0) Γ .bool} {vpE : Expr (SrcOO idOf B0) Γ pVpT}
    {Qvp : Env (pCtx Γ) → pTy pVpT → Prop} {Bh Bctx Bvp BqCorr : ℕ}
    (hvple : ∀ ρ vp0, Qvp ρ vp0 → vp0.2.2.2.2.2.2 ≤ epCap)
    (hh : SOK_E idOf B0 P hE (fun _ h => BucketHsOK epCap fCap h) Bh)
    (hctx : SOK_E idOf B0 P ctxE (fun _ _ => True) Bctx) (hvp : SOK_E idOf B0 P vpE Qvp Bvp)
    (hWCorr : ∀ x, Wd.q (.inr (.inr PRNGTag.corr)) x ≤ BqCorr) :
    SOK_C idOf B0 P (prngBucketRevealSplitC tL par gMain hE ctxE pE vpE)
      (fun ρ (y : Option (pTy pPsT) × pTy prngBHsT) =>
        (∀ ps, y.1 = some ps → ∃ vp0, Qvp ρ vp0 ∧ psSameShapeAsPrngVp ps vp0) ∧ BucketHsOK epCap fCap y.2)
      ((Bh + Bctx + Bvp) + BqCorr) := by
  dsimp only [prngBucketRevealSplitC]; cases gMain
  · exact (prngBucketRevealForgedHdrC_sessOK idOf B0 epCap fCap tL htH (pE := pE) hh hctx hvp) <~ (by omega)
  · exact prngBucketRevealC_sessOK hw64 idOf B0 epCap fCap tL htH htL (pE := pE) hvple hh hctx hvp hWCorr

/-- **`isHonestHdrPRNGBucketE` `SessOK` certificate**: `≤ (Bh + Bhdr) + BeqT`. -/
theorem isHonestHdrPRNGBucketE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) {Γ : List (Ty SrcS)}
    {P : Env (pCtx Γ) → Prop} {hE : Expr (SrcOO idOf B0) Γ prngBHsT} {hdrE : Expr (SrcOO idOf B0) Γ pHdrT}
    {Bh Bhdr BeqT : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOK_E idOf B0 P hE (fun _ _ => True) Bh) (hhdr : SOK_E idOf B0 P hdrE (fun _ _ => True) Bhdr)
    (hEqT : AuxOp idOf B0 .eqT (fun _ _ => True) BeqT) :
    SOK_E idOf B0 P (isHonestHdrPRNGBucketE hE hdrE) (fun _ _ => True) ((Bh + Bhdr) + BeqT) := by
  let SH : Ty SrcS := .prod prngBHsT pHdrT
  let CEnt : Ty SrcS := .prod (.base .t) (.prod (.opt (.base .sig)) (.base .k))
  dsimp only [isHonestHdrPRNGBucketE];
  refine sessOK_le (by
    refine liftReE_letE (Qb := fun _ _ => True) (Bb := BeqT) (prngPair hh hhdr) ?_
    refine (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := BeqT)
      (prngPure (Γ := SH :: Γ) idOf B0 (.snd (.snd .v0))) (fun _ _ _ _ => trivial)
      ((prngBool (Γ := SH :: Γ) idOf B0 false) <~T (Nat.zero_le _)) ?_) <~T (Nat.zero_add _).le
    refine (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := BeqT)
      (prngPure (Γ := .base .t :: SH :: Γ) idOf B0 (.tget (prngBucketHsCache (.fst .v1)) (.fst (.snd .v1)))
        (hno := by simp [prngBucketHsCache, ExprOps, Expr.v1]) (hfit := fun _ _ _ => by simp [prngBucketHsCache, compilePureAuxExpr, exprFitsW, Expr.v1]))
      (fun _ _ _ _ => trivial) ((prngBool (Γ := .base .t :: SH :: Γ) idOf B0 false) <~T (Nat.zero_le _)) ?_) <~T (Nat.zero_add _).le
    exact (prngOpAux (Γ := CEnt :: .base .t :: SH :: Γ) idOf B0 .eqT (prngPure idOf B0 (.pair (.fst .v0) .v1)) hEqT).conseq
      (fun ρ hp => by simp +zetaDelta only [AuxEq, get_auxVar_cons]; exact hAux _ hp.1.1.1) (fun _ _ _ _ => trivial) (by omega)
  ) (by omega)

/-- **`bucketParPaperAuthCfgEC` `injectFullE` `SessOK` certificate** (`≤ 2 * Be`). -/
theorem bucketParPaperAuthCfgEC_injectFullE_sessOK
    (idOf : Party → IdentityKey) (B0 Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (h2 : Fits w 2)
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket)) {Γ : List (Ty SrcS)}
    {P : Env (pCtx Γ) → Prop} {e : Expr (SrcOO idOf B0) Γ .nat} {Be : ℕ}
    (he : SOK_E idOf B0 P e (fun _ _ => True) Be) :
    SOK_E idOf B0 P ((bucketParPaperAuthCfgEC Δbucket tL par : CryptoGames.SM.Engine.ConfigEC (SrcOO idOf B0)).injectFullE e)
      (fun _ _ => True) (2 * Be) :=
  validGuessBucketParPaperE_sessOK idOf B0 Δbucket tL par h2 htL he

/-- **`redPRNGAuthDFPaperBucketSplitProgGen.finish` `SessOK` certificate**: **`0` dynamic work!** -/
theorem redPRNGBucketSplit_finish_sessOK (idOf : Party → IdentityKey) (B0 L B Δcka Δbucket qep maxSkip t0 : ℕ)
    (tL : Option ℕ) (par gMain : Bool) (h2 : Fits w 2) (hL : Fits w L) (ht0 : Fits w t0)
    (htL : ∀ x, tL = some x → Fits w x ∧ Fits w (2 + Δcka) ∧ Fits w (x + (2 + Δcka))) :
    SOK_C idOf B0 (fun _ => True) (redPRNGAuthDFPaperBucketSplitProgGen (ckaInitA := _) (ckaInitB := _)
      (ckaSend := _) (ckaReceive := _) (prngInit := _) (prngUp := _) (fsInitSender := _) (fsInitReceiver := _)
      (fsSend := _) (fsReceive := _) (eqT := _) (eqI := _) (eqM := _) (eqE := _) (lam := _) (defaultE := _)
      (sampKR := _) (sampKC := _) (sampCCoins := _) (sampI := _) (sampK := _)
      L B Δcka Δbucket qep maxSkip tL par gMain t0).finish (fun _ _ => True) 0 := by
  let stT : Ty SrcS := prngBucketRedEsTy
  let pT : Ty SrcS := .prod prngBucketEsTy (.opt .nat)
  dsimp only [redPRNGAuthDFPaperBucketSplitProgGen];
  refine sessOK_le (by
    apply prngBind (prngRet (prngPure (Γ := [stT, .bool]) idOf B0 (.pair (.fst .v0) (.snd .v0))))
    refine pureAux_caseOptCP (PrngM idOf B0) (Bbody := 0) (prngPure (Γ := pT :: [stT, .bool]) idOf B0 (.snd .v0))
      (fun _ _ _ _ => trivial) (prngRet (prngPure idOf B0 (.bool false))) ?_
    refine prngRet (prngNoOps idOf B0 (Γ := .nat :: pT :: [stT, .bool]) _ ?_ ?_ (fun _ _ _ => trivial))
    · exact ⟨⟨⟨trivial, trivial⟩, OuterDFEnginePureSOK.exprOps_false_cAuthOKE L (2 + Δcka)
        (by cases tL <;> simp [optNatLit, ExprOps]) trivial trivial⟩, by cases gMain <;> simp [prngBucketHsLc, esH, ExprOps, Expr.v0, Expr.v1]⟩
    · intro ρ _ _
      refine ⟨⟨⟨trivial, trivial⟩, OuterDFEnginePureSOK.exprFitsW_cAuthOKE (PrngM idOf B0) L (2 + Δcka) h2 hL
          (optNatLit tL) .v0 (esG (.fst .v1)) ρ (exprFitsW_compile_optNatLit idOf B0 tL (fun x hx => (htL x hx).1) ρ)
          trivial trivial fun x hx => ?_⟩, ⟨trivial, ?_⟩⟩
      · cases h : tL with
        | none => simp [optNatLit, compilePureAuxExpr, Expr.eval, h] at hx
        | some y =>
          simp only [optNatLit, compilePureAuxExpr, Expr.eval, h, Option.some.injEq] at hx
          subst hx; exact (htL y h).2
      · cases gMain
        · exact trivial
        · change exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (PrngM idOf B0) (.caseOpt (prngBucketHsLc (esH (.fst .v1))) (.bool true) (.not (.lt .v0 (.nat t0))))) ρ
          refine ⟨trivial, ?_⟩
          cases ((compilePureAuxExpr (PrngM idOf B0) (prngBucketHsLc (esH (.fst .v1)))).eval ρ) with
          | none => exact trivial | some _ => exact ⟨trivial, ht0⟩
  ) (by omega)

end ShiftedPrngHooks

/-! ## §5. `dummyPrngDFShallowProg` `KitSessTriple`, Clamped Reducers, and Regime Witnesses -/

section DummyAndClamped

/-- Complete **`KitSessTriple` for unguarded `dummyPrngDFShallowProg`** (`xI = 560000`, `xS = 0`, `xF = 0`). -/
theorem dummyPrngDFShallowProg_kitSessTriple {ℓ w n q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega))}
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega)) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))) :
    KitSessTriple hw64 hw192 hfin qc
      (compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam 0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
        (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam))
      (fun _ (s : Unit × (IdentityKey × IdentityKey)) => s.2 = (idOf .A, idOf .B))
      (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q 560000 0 0 where
  reachVal _ s _ _ := ⟨trivial, idKey_valFitsW (ℓ := ℓ) (Pt := Pt) hw64 s.2.1, idKey_valFitsW (ℓ := ℓ) (Pt := Pt) hw64 s.2.2⟩
  init := by
    have hw0 : 0 < w := by omega
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam 0 ($ᵗ (BitVec 256))
    let Wk := (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
    have hcore : SessOK w (aEnc ℓ Pt) Ans Wk (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
        (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
          (compilePureAuxComp M (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam).init)) (fun _ _ => True) 0 :=
      pureAux_ret (w := w) (enc := aEnc ℓ Pt) (W := PrngG Pt) (K := K) (decT := decT)
        (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wk) M (Γ := [.unit])
        (pureAux_of_noOps (w := w) (enc := aEnc ℓ Pt) (W := PrngG Pt) (K := K) (decT := decT)
          (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wk) M (Γ := [.unit]) (Q := fun _ _ => True)
          (.pair .unit .unit) (by simp [ExprOps]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
    exact (ckaDFCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      idOf M.opMacro M.sampMacro M.queryMacro (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam)
      (Qout := fun y => y.2.2 = (idOf .A, idOf .B))
      (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw64 hw192 RAMMacros.none idOf hfin qc)
      hcore (fun _ _ => rfl)) <~ (by omega)
  handle := fun _ _ qt _ => by
    have hw0 : 0 < w := by omega
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam 0 ($ᵗ (BitVec 256))
    let R := dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam
    let Wk := (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
    let NoneOut : (fig8SrcRDFT ℓ Pt).denote → Prop := fun r =>
      (∀ ct, r ≠ .inl (.inl (.inl (.inl (.inl (some ct)))))) ∧ (∀ ct, r ≠ .inl (.inl (.inl (.inl (.inr (some ct)))))) ∧
      (∀ rr, r ≠ .inl (.inl (.inl (.inr (some rr))))) ∧ (∀ rr, r ≠ .inl (.inl (.inr (some rr)))) ∧
      (∀ st, r ≠ .inl (.inr (some st))) ∧ (∀ rr, r ≠ .inr (some rr))
    have hcore : SessOK w (aEnc ℓ Pt) Ans Wk (fun ρ => True ∧ envHd (envTl ρ) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt) ∧
          envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
        (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.handle))
        (fun _ (y : (fig8SrcRDFT ℓ Pt).denote × Unit) => NoneOut y.1) 0 := by
      change SessOK w (aEnc ℓ Pt) Ans Wk _ (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.handle)) _ 0
      dsimp only [M, R, dummyPrngDFShallowProg, compilePureAuxComp, compilePureAuxExpr, Expr.v0, Expr.v1,
        ReductionDsl.MacroLift.mapVarAux, ReductionDsl.liftRen]
      iterate 5
        refine OuterDFPrngLiftE.liftReC_caseSum (W := PrngG Pt) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bbody := 0)
          (liftReE_var _ _) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ?_
          (OuterDFPureAuxSOK.liftReE_of_noOps (W := PrngG Pt) _ (by simp [ExprOps]) (fun _ _ _ => by simp [exprFitsW])
            (fun _ _ _ => by simp [NoneOut, Expr.eval]))
      exact OuterDFPureAuxSOK.liftReE_of_noOps (W := PrngG Pt) _ (by simp [ExprOps]) (fun _ _ _ => by simp [exprFitsW])
        (fun _ _ _ => by simp [NoneOut, Expr.eval])
    exact (ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      idOf M.opMacro M.sampMacro M.queryMacro R (Pst := fun _ => True) (q := (fig8SmCodecDF ℓ Pt).qenc qt)
      (Qc := fun _ y => NoneOut y.1)
      (Qout := fun y => y.2.2 = (idOf .A, idOf .B) ∧ (Fig8DFRMatch qt y.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q y.1))
      hcore (fun _ r _ _ hr => ⟨rfl, fig8AdaptRDF_match_and_outBound qt r (fun _ h => (hr.1 _ h).elim)
        (fun _ h => (hr.2.1 _ h).elim) (fun _ h => (hr.2.2.1 _ h).elim) (fun _ h => (hr.2.2.2.1 _ h).elim)
        (fun _ h => (hr.2.2.2.2.1 _ h).elim) (fun _ h => (hr.2.2.2.2.2 _ h).elim)⟩)).conseq
      (fun _ h => ⟨trivial, h.1, h.2⟩) (fun _ _ _ h => h) le_rfl
  fin := fun _ _ => by
    have hw0 : 0 < w := by omega
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam 0 ($ᵗ (BitVec 256))
    let R := dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam
    let Wk := (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
    have hcore : SessOK w (aEnc ℓ Pt) Ans Wk (fun ρ => True ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
        (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.finish)) (fun _ _ => True) 0 :=
      pureAux_ret (w := w) (enc := aEnc ℓ Pt) (W := PrngG Pt) (K := K) (decT := decT)
        (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wk) M (Γ := [.unit, .bool])
        (pureAux_of_noOps (w := w) (enc := aEnc ℓ Pt) (W := PrngG Pt) (K := K) (decT := decT)
          (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wk) M (Γ := [.unit, .bool]) (Q := fun _ _ => True)
          (.bool false) (by simp [ExprOps]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
    exact (ckaDFCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      idOf M.opMacro M.sampMacro M.queryMacro R (Pst := fun _ => True) (Qout := fun _ => True) hcore).conseq
      (fun _ h => ⟨trivial, h⟩) (fun _ _ _ h => h) le_rfl

section ClampedReducers

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "prngReI" hWin:arg => reSampI
  (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
  (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin))
local notation "prngQC" => QueryCode (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
local notation "prngPkg" hWin:arg Ans:arg qc:arg xDI:arg xDS:arg xDF:arg r:arg =>
  DFSimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q Ans qc (outerDFQinOf Pt ℓ w n) q xDI xDS xDF r

omit [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt] in
private theorem prng_hQinVal (hQMax : Fits w (sessQueryMaxF8 ℓ n))
    (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) :=
  let hQ := outerDFQinOf_hQin t ht
  valFitsW_qenc_of_natFieldsFit_and_fits t hQ.1 (lt_of_le_of_lt hQ.2 hQMax)

private noncomputable def dfSimPkg_B_prng_shifted
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hQMax : Fits w (sessQueryMaxF8 ℓ n))
    {Ans : AnsPred (prngReI hWin)} (hfin : GsuppFiniteAll (prngReI hWin) Ans) (qc : prngQC)
    {xDI xDS xDF : ℕ} (tL : Option ℕ) (t : ℕ) (hlt0 : t < qep + 1 + 2)
    (hPaperCore : ∀ qep_c : ℕ, qep_c ≤ q + 4 → t < (qep_c + 1) + 2 →
      ∃ Reach, KitSessTriple hWin.1 hWin.2 hfin qc
        ((v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng tL t)
        Reach (outerDFQinOf Pt ℓ w n)
        (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r) q xDI xDS xDF) :
    prngPkg hWin Ans qc xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng tL t) := by
  have _ := hℓ
  have hqVal := prng_hQinVal (Pt := Pt) hQMax
  have hPaper : ∀ qep_c : ℕ, qep_c ≤ q + 4 → t < (qep_c + 1) + 2 →
      prngPkg hWin Ans qc xDI xDS xDF ((v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng tL t) :=
    fun qep_c hqep hlt => by
      have hOps := v1SessionRedsHaltedClamped_B_prng_redOps (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep_c q tL t
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep,
        v1SessionRedsHaltedRaw_eq] at hOps
      exact DFSimPkg.of_kitTripleEx hWin.1 hWin.2 hfin qc _ hOps hqVal (hPaperCore qep_c hqep hlt)
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq, v1SessionRedsHaltedRaw_eq]
    exact hPaper qep hq hlt0
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    exact clampDFRed_dfSimPkg hWin.1 hWin.2 (q + 4 + 1) _ _ tL t
      (fun hlt => by rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (q + 4) le_rfl hlt)
      ((dummyFig8SmDFRed_dfSimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) n q hfin qc
        (outerDFQinOf Pt ℓ w n) hqVal q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))

/-- **Generic `DFSimPkg` for clamped `B_prng` at `(some (t - 2), t)` (`B_prng2`, `#55`)**. -/
noncomputable def dfSimPkg_B_prng2_of_kitTriple
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hQMax : Fits w (sessQueryMaxF8 ℓ n))
    {Ans : AnsPred (prngReI hWin)} (hfin : GsuppFiniteAll (prngReI hWin) Ans) (qc : prngQC)
    {xDI xDS xDF : ℕ} (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2))
    (hCore : ∀ qep_c : ℕ, qep_c ≤ q + 4 → 2 ≤ t → t < (qep_c + 1) + 2 →
      ∃ Reach, KitSessTriple hWin.1 hWin.2 hfin qc
        (compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
          (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
          (redPRNGAuthDFShiftedDir2PaperProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) (qep_c + 1) maxForwardJumps (t - 1) t))
        Reach (outerDFQinOf Pt ℓ w n) (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
        q xDI xDS xDF) :
    prngPkg hWin Ans qc xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng (some (t - 2)) t) := by
  have ht' := Finset.mem_Ico.1 ht
  exact dfSimPkg_B_prng_shifted C K idA idB Dh encPt encT decT lam hWin hℓ hQMax hfin qc (some (t - 2)) t ht'.2 fun qep_c hqep hlt => by
    have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨ht'.1, rfl⟩
    have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng (some (t - 2)) t =
        compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
          (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
          (redPRNGAuthDFShiftedDir2PaperProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) (qep_c + 1) maxForwardJumps (t - 1) t) := by
      dsimp only [v1SessionRedsPaper, redPRNGAuthDFCasePaperAtomicProg]; split_ifs; unfold compilePrngDFAtomic; exact guardRed_pos hℓ _ _ _ _
    rw [heqR]; exact hCore qep_c hqep ht'.1 hlt

/-- **Generic `DFSimPkg` for clamped `B_prng` at `(some (t - 3), t)` (`B_prng3`, `#55`)**. -/
noncomputable def dfSimPkg_B_prng3_of_kitTriple
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hQMax : Fits w (sessQueryMaxF8 ℓ n))
    {Ans : AnsPred (prngReI hWin)} (hfin : GsuppFiniteAll (prngReI hWin) Ans) (qc : prngQC)
    {xDI xDS xDF : ℕ} (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2))
    (hCore : ∀ qep_c : ℕ, qep_c ≤ q + 4 → 3 ≤ t → t < (qep_c + 1) + 2 →
      ∃ Reach, KitSessTriple hWin.1 hWin.2 hfin qc
        (compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
          (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
          (redPRNGAuthDFShiftedPaperProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps (t - 2) t))
        Reach (outerDFQinOf Pt ℓ w n) (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
        q xDI xDS xDF) :
    prngPkg hWin Ans qc xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng (some (t - 3)) t) := by
  have ht' := Finset.mem_Ico.1 ht
  have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
  exact dfSimPkg_B_prng_shifted C K idA idB Dh encPt encT decT lam hWin hℓ hQMax hfin qc (some (t - 3)) t ht'.2 fun qep_c hqep hlt => by
    have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨ht'.1, rfl⟩
    have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng (some (t - 3)) t =
        compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
          (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
          (redPRNGAuthDFShiftedPaperProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps (t - 2) t) := by
      dsimp only [v1SessionRedsPaper, redPRNGAuthDFCasePaperAtomicProg]; split_ifs; unfold compilePrngDFAtomic; exact guardRed_pos hℓ _ _ _ _
    rw [heqR]; exact hCore qep_c hqep ht'.1 hlt

/-- **Generic `DFSimPkg` for clamped `B_prng_u` at `(tL, par, t)` (`#58`, `SESS-ODF-8`)**. -/
noncomputable def dfSimPkg_B_prng_u_of_kitTriple
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hQMax : Fits w (sessQueryMaxF8 ℓ n))
    {Ans : AnsPred (prngReI hWin)} (hfin : GsuppFiniteAll (prngReI hWin) Ans) (qc : prngQC)
    {xDI xDS xDF : ℕ} (hxDI : 560000 ≤ xDI) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1))
    (par : Bool) (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (hCore : ∀ qep_c : ℕ, qep_c ≤ q + 4 → tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep_c + 1 + 2) → ∀ (gMain : Bool) (t0 : ℕ), t0 ≤ t → healEpoch tL ≤ t0 →
      ∃ Reach, KitSessTriple hWin.1 hWin.2 hfin qc
        (compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
          (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
          (redPRNGAuthDFPaperBucketSplitProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps tL par gMain t0))
        Reach (outerDFQinOf Pt ℓ w n) (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
        q xDI xDS xDF) :
    prngPkg hWin Ans qc xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t) := by
  have hqVal := prng_hQinVal (Pt := Pt) hQMax
  have hPaper : ∀ qep_c : ℕ, qep_c ≤ q + 4 → tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep_c + 1 + 2) →
      prngPkg hWin Ans qc xDI xDS xDF ((v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u tL par t) :=
    fun qep_c hqep htLc htc => by
      have htIco := Finset.mem_Ico.1 htc
      have hOps := v1SessionRedsHaltedClamped_B_prng_u_redOps (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep_c q tL par t
      rw [v1SessionRedsHaltedClamped_eq, clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep,
        v1SessionRedsHaltedRaw_eq] at hOps
      refine DFSimPkg.of_kitTripleEx hWin.1 hWin.2 hfin qc _ hOps hqVal ?_
      by_cases h1 : CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par t = true
      · have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u tL par t =
            compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
              (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
              (redPRNGAuthDFPaperBucketSplitProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps tL par false t) := by
          dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]; simp only [h1, ↓reduceIte]; unfold compilePrngDFAtomic; exact guardRed_pos hℓ _ _ _ _
        rw [heqR]; exact hCore qep_c hqep htLc htc false t le_rfl htIco.1
      · by_cases h2 : (decide (healEpoch tL < t) && CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par (t - 1)) = true
        · have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u tL par t =
              compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
                (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
                (redPRNGAuthDFPaperBucketSplitProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps tL par true (t - 1)) := by
            dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]; simp only [h1, h2, ↓reduceIte]; unfold compilePrngDFAtomic; exact guardRed_pos hℓ _ _ _ _
          rw [heqR]
          have htHlt : healEpoch tL < t := (by simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1)
          exact hCore qep_c hqep htLc htc true (t - 1) (Nat.sub_le _ _) (by omega)
        · have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u tL par t =
              compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam 0 ($ᵗ (BitVec 256)))
                (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
                (dummyPrngDFShallowProg Dh encPt C ℓ encT (idsOf idA idB) lam) := by
            dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]; simp only [h1, h2]; unfold dummyPrngStage2AtomicProg compilePrngDFAtomic; exact guardRed_pos hℓ _ _ _ _
          rw [heqR]
          have hd := dummyPrngDFShallowProg_kitSessTriple (n := n) (q := q) C K (idsOf idA idB) Dh encPt encT decT lam hWin.1 hWin.2 hfin qc
          exact ⟨_, ⟨hd.reachVal, hd.init <~ hxDI, fun k hk qt hqt => (hd.handle k hk qt hqt) <~ (Nat.zero_le _),
            fun k hk => (hd.fin k hk) <~ (Nat.zero_le _)⟩⟩
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq, v1SessionRedsHaltedRaw_eq]
    exact hPaper qep hq htL ht
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (q + 4) le_rfl hc.1 hc.2
    · exact (dummyFig8SmDFRed_dfSimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) n q hfin qc
        (outerDFQinOf Pt ℓ w n) hqVal q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

end ClampedReducers

end DummyAndClamped

/-! ## §6. Concrete `sessOpAnsCap` `PrngOpCerts`, Real PRNG Hook Certificates, & Regime Witnesses -/

section ConcreteOpCapAndWitnesses

private theorem sessOK_withEnvFits {S : Sig} {O : Ops S} {ι : Type} {TSpec : OracleSpec ι}
    {I : Iface S TSpec} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W (fun ρ => P ρ ∧ EnvFitsW w enc ρ) cm Q B) : SessOK w enc A W P cm Q B where
  fits ρ hp hρ := h.fits ρ ⟨hp, hρ⟩ hρ
  post ρ hp hρ := h.post ρ ⟨hp, hρ⟩ hρ
  dyn ρ hp hρ := h.dyn ρ ⟨hp, hρ⟩ hρ

@[expose] def prngPqB (ℓ : ℕ) : ℕ := sessSendMaxF8 ℓ / 9
@[expose] def prngAddrB (ℓ : ℕ) : ℕ := sessSendMaxF8 ℓ / 9

theorem prngPqB_add_addrB_le_sendMaxF8 (ℓ : ℕ) : prngPqB ℓ + prngAddrB ℓ ≤ sessSendMaxF8 ℓ := by
  dsimp only [prngPqB, prngAddrB, sessSendMaxF8]; omega

@[expose] def prngSerB (ℓ n : ℕ) : ℕ := sessQueryMaxF8 ℓ n / 9
@[expose] def prngDefaultEPost {ℓ : ℕ} {Pt : Type} (e : (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  e.1 = 0 ∧ e.2.1.1 = []
@[expose] def prngSendMsgOK (ℓ : ℕ) {Pt : Type} (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  m.1.2.1.length ≤ prngPqB ℓ ∧ optBytesLen m.1.2.2.2 ≤ prngAddrB ℓ
@[expose] def prngSendCtOK (ℓ epCap : ℕ) {Pt : Type} (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  hc.1.1 ≤ epCap + 1 ∧ hc.2.1 < 2 ^ 60 ∧ hc.2.2.1.1.length ≤ sessOpByteCap ℓ
@[expose] def prngRecOK (ℓ epCap : ℕ) {Pt : Type}
    (r : (Bool × ℕ × ℕ) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) ×
      ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) : Prop :=
  prngSendMsgOK ℓ r.2.1 ∧ prngSendCtOK ℓ epCap r.2.2
@[expose] def prngHdrCtOK (ℓ n : ℕ) {Pt : Type} (c : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 ∧ c.2.2.1.1.length ≤ prngSerB ℓ n
@[expose] def prngOutMsgOK (ℓ n : ℕ) {Pt : Type} (_t' idx : ℕ) (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  idx < 2 ^ 60 ∧ m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ prngSerB ℓ n + 8
@[expose] def prngEqMPre (ℓ n : ℕ) {Pt : Type}
    (x : ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) : Prop :=
  min x.1.1.2.1.length x.2.1.2.1.length + min (optBytesLen x.1.1.2.2.2) (optBytesLen x.2.1.2.2.2) ≤ prngPqB ℓ + prngAddrB ℓ ∧
  x.1.1.2.1.length ≤ prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8 ∧
  x.2.1.2.1.length ≤ prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8 ∧
  optBytesLen x.1.1.2.2.2 ≤ prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8 ∧
  optBytesLen x.2.1.2.2.2 ≤ prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8
@[expose] def prngEqEPre (ℓ n : ℕ) {Pt : Type}
    (x : (lctT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  min x.1.2.1.1.length x.2.2.1.1.length ≤ sessOpByteCap ℓ ∧
  x.1.2.1.1.length ≤ sessOpByteCap ℓ + prngSerB ℓ n ∧
  x.2.2.1.1.length ≤ sessOpByteCap ℓ + prngSerB ℓ n

/-! ### Wire extraction from `outerDFQinOf Pt ℓ w n` -/

private theorem lpubV_len_le_of_encode {ℓ Lq : ℕ} {Pt : Type} [BitCodec Pt]
    (pub : LibsignalMsgPublicPart) (h : (BitCodec.encode pub).length ≤ Lq) :
    (lpubV (ℓ := ℓ) (Pt := Pt) pub).2.1.length ≤ Lq / 9 ∧ optBytesLen (lpubV (ℓ := ℓ) (Pt := Pt) pub).2.2.2 ≤ Lq / 9 := by
  have heq := lpubOfV_lpubV (ℓ := ℓ) (Pt := Pt) pub
  rcases hv : lpubV (ℓ := ℓ) (Pt := Pt) pub with ⟨pn, pq, salt, addrs?⟩
  have hlen := encode_lpubOfV_len_eq (ℓ := ℓ) (Pt := Pt) pn pq salt addrs?
  rw [← hv, heq] at hlen; cases addrs? <;> (dsimp only [optBytesLen] at hlen ⊢; omega)

private theorem fig8CtV_len_le_of_encode {ℓ Lq : ℕ} {Pt : Type} [BitCodec Pt]
    (c : Fig8C Pt) (h : (BitCodec.encode c).length ≤ Lq) :
    (fig8CtV (ℓ := ℓ) (Pt := Pt) c).2.2.1.1.length ≤ Lq / 9 := by
  have heq := fig8CtOfV_fig8CtV (ℓ := ℓ) (Pt := Pt) c
  rcases hv : fig8CtV (ℓ := ℓ) (Pt := Pt) c with ⟨⟨ep, t?⟩, i, ⟨body, tag⟩, salt⟩
  have hlen := encode_lctOfV_len_eq (ℓ := ℓ) (Pt := Pt) i body tag salt
  have hc : c = ((ep, t?), lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((body, tag), salt))) := by rw [← heq, hv]; rfl
  rw [hc] at h
  have hp : (BitCodec.encode ((ep, t?), lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((body, tag), salt)))).length =
      (BitCodec.encode (ep, t?)).length + (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((body, tag), salt)))).length := List.length_append
  dsimp only; omega

theorem prngSendMsgOK_of_outerDFQin_tr {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (p : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (hq : outerDFQinOf Pt ℓ w n (.inl (.inl (.inl (.inl (.inl (p, m, r))))))) :
    prngSendMsgOK (Pt := Pt) ℓ (lpubV m.1, m.2) := by
  have hfit : (BitCodec.encode (.inl (.inl (.inl (.inl (.inl (p, m, r))))) : (Fig8DFG Pt ℓ).Domain)).length ≤ sessSendMaxF8 ℓ := hq.2.1
  simp only [encode_sum_inl, encode_prod_length, List.length_cons] at hfit
  exact lpubV_len_le_of_encode m.1 (by omega)

theorem prngSendMsgOK_of_outerDFQin_ch {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (p : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (hq : outerDFQinOf Pt ℓ w n (.inl (.inl (.inl (.inl (.inr (p, m₀, m₁, r))))))) :
    prngSendMsgOK (Pt := Pt) ℓ (lpubV m₀.1, m₀.2) ∧ prngSendMsgOK (Pt := Pt) ℓ (lpubV m₁.1, m₁.2) := by
  have hfit : (BitCodec.encode (.inl (.inl (.inl (.inl (.inr (p, m₀, m₁, r))))) : (Fig8DFG Pt ℓ).Domain)).length ≤ sessSendMaxF8 ℓ := hq.2.1
  simp only [encode_sum_inl, encode_sum_inr, encode_prod_length, List.length_cons] at hfit
  exact ⟨lpubV_len_le_of_encode m₀.1 (by omega), lpubV_len_le_of_encode m₁.1 (by omega)⟩

theorem prngHdrCtOK_of_outerDFQin_dl {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (p : Party) (c : Fig8C Pt)
    (hq : outerDFQinOf Pt ℓ w n (.inl (.inl (.inl (.inr (p, c)))))) :
    prngHdrCtOK ℓ n (fig8CtV (ℓ := ℓ) (Pt := Pt) c) := by
  have hfit : (BitCodec.encode (.inl (.inl (.inl (.inr (p, c)))) : (Fig8DFG Pt ℓ).Domain)).length ≤ sessQueryMaxF8 ℓ n := hq.2.1
  have h60 := hq.2.2; dsimp only [fig8SmCodecDF, natFieldsFit] at h60
  simp only [encode_sum_inl, encode_sum_inr, encode_prod_length, List.length_cons] at hfit
  have hc : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n := by
    simp only [encode_prod_length]; omega
  exact ⟨h60.2.1.1, h60.2.2.1, fig8CtV_len_le_of_encode c hc⟩

theorem prngHdrCtOK_of_outerDFQin_ij {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (p : Party) (c : Fig8C Pt)
    (hq : outerDFQinOf Pt ℓ w n (.inl (.inl (.inr (p, c))))) :
    prngHdrCtOK ℓ n (fig8CtV (ℓ := ℓ) (Pt := Pt) c) := by
  have hfit : (BitCodec.encode (.inl (.inl (.inr (p, c))) : (Fig8DFG Pt ℓ).Domain)).length ≤ sessQueryMaxF8 ℓ n := hq.2.1
  have h60 := hq.2.2; dsimp only [fig8SmCodecDF, natFieldsFit] at h60
  simp only [encode_sum_inl, encode_sum_inr, encode_prod_length, List.length_cons] at hfit
  have hc : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n := by
    simp only [encode_prod_length]; omega
  exact ⟨h60.2.1.1, h60.2.2.1, fig8CtV_len_le_of_encode c hc⟩

theorem prngHdrCtOK_of_outerDFQin_df {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (p : Party) (c₁ c₂ : Fig8C Pt)
    (hq : outerDFQinOf Pt ℓ w n (.inr (p, c₁, c₂))) :
    prngHdrCtOK ℓ n (fig8CtV (ℓ := ℓ) (Pt := Pt) c₁) ∧ prngHdrCtOK ℓ n (fig8CtV (ℓ := ℓ) (Pt := Pt) c₂) := by
  have hfit : (BitCodec.encode (.inr (p, c₁, c₂) : (Fig8DFG Pt ℓ).Domain)).length ≤ sessQueryMaxF8 ℓ n := hq.2.1
  have h60 := hq.2.2; dsimp only [fig8SmCodecDF, natFieldsFit] at h60
  simp only [encode_sum_inr, encode_prod_length, List.length_cons] at hfit
  have hc1 : (BitCodec.encode c₁).length ≤ sessQueryMaxF8 ℓ n := by simp only [encode_prod_length]; omega
  have hc2 : (BitCodec.encode c₂).length ≤ sessQueryMaxF8 ℓ n := by simp only [encode_prod_length]; omega
  exact ⟨⟨h60.2.1.1.1, h60.2.1.2.1, fig8CtV_len_le_of_encode c₁ hc1⟩,
    ⟨h60.2.2.1.1, h60.2.2.2.1, fig8CtV_len_le_of_encode c₂ hc2⟩⟩

/-! ### `prngSkippedSum` & `PrngVpInv` -/

@[expose] def prngSkippedSum {ℓ : ℕ} {Pt : Type} (tc : ℕ)
    (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) : ℕ :=
  ((List.range (tc + 1)).map fun k => match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum

theorem prngSkippedSum_zero_init {ℓ : ℕ} {Pt : Type} {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {rs0 : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} (h0 : vrTbl 0 = some rs0) (hsk : rs0.2.2 = []) :
    prngSkippedSum (ℓ := ℓ) (Pt := Pt) 0 vrTbl = 0 := by
  rcases rs0 with ⟨rck, ri, sk⟩; dsimp only at hsk; subst hsk
  simp only [prngSkippedSum, show List.range 1 = [0] from rfl, List.map, h0, List.sum_cons, List.sum_nil, List.length_nil, Nat.add_zero]

theorem prngSkippedSum_succ_of_none {ℓ : ℕ} {Pt : Type} {tc : ℕ}
    {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} (hnone : vrTbl (tc + 1) = none) :
    prngSkippedSum (ℓ := ℓ) (Pt := Pt) (tc + 1) vrTbl = prngSkippedSum (ℓ := ℓ) (Pt := Pt) tc vrTbl := by
  simp only [prngSkippedSum, List.range_succ, List.map_append, List.sum_append, List.map, hnone, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem prngSkippedSum_step_new {ℓ : ℕ} {Pt : Type} {tc : ℕ}
    {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} (hsk : rs.2.2 = []) :
    prngSkippedSum (ℓ := ℓ) (Pt := Pt) (tc + 1) (fun k => if k = tc + 1 then some rs else vrTbl k) =
      prngSkippedSum (ℓ := ℓ) (Pt := Pt) tc vrTbl := by
  dsimp only [prngSkippedSum]; rw [List.range_succ, List.map_append, List.sum_append]
  rw [List.map_congr_left (g := fun k => match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length) fun k hk => by
    simp only [show k ≠ tc + 1 by rw [List.mem_range] at hk; omega, ↓reduceIte]]
  rcases rs with ⟨rck, ri, sk⟩; dsimp only at hsk; subst hsk
  simp only [List.map, ↓reduceIte, List.sum_cons, List.sum_nil, List.length_nil, Nat.add_zero]

theorem prngSkippedSum_update_le {ℓ : ℕ} {Pt : Type} {tc t0 K : ℕ}
    {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {rs rs' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    (ht0 : vrTbl t0 = some rs) (hgrow : rs'.2.2.length ≤ rs.2.2.length + K) :
    prngSkippedSum (ℓ := ℓ) (Pt := Pt) tc (fun k => if k = t0 then some rs' else vrTbl k) ≤
      prngSkippedSum (ℓ := ℓ) (Pt := Pt) tc vrTbl + K := by
  dsimp only [prngSkippedSum]
  have haux : ∀ ks : List ℕ, ks.Nodup →
      (ks.map fun k => match if k = t0 then some rs' else vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤
      (ks.map fun k => match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum + K := by
    intro ks hnd; induction ks with
    | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_add, Nat.zero_le]
    | cons k tl ih =>
      rw [List.nodup_cons] at hnd; by_cases hkt : k = t0
      · subst hkt
        have htl := List.map_congr_left (l := tl) (f := fun x => match if x = k then some rs' else vrTbl x with | none => 0 | some (_, (_, sk)) => sk.length)
          (g := fun x => match vrTbl x with | none => 0 | some (_, (_, sk)) => sk.length)
          fun x hx => by simp only [show x ≠ k from fun he => hnd.1 (he ▸ hx), ↓reduceIte]
        rcases rs with ⟨_, _, sk⟩; rcases rs' with ⟨_, _, sk'⟩; dsimp only at hgrow
        simp only [List.map_cons, List.sum_cons, ↓reduceIte, ht0, htl]; omega
      · have htl := ih hnd.2; simp only [List.map_cons, List.sum_cons, hkt, ↓reduceIte]; omega
  exact haux (List.range (tc + 1)) List.nodup_range

local notation "vpDen" ℓ:arg Pt:arg =>
  Ty.denote (mapTy (fSortCKA ℓ Pt) (@prngVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))

structure PrngVpInv {ℓ : ℕ} {Pt : Type} [SampleableType Pt] (tcCap sendCap skCap : ℕ) (vp : vpDen ℓ Pt) : Prop where
  vs_le : ∀ ss, vp.2.2.1 = some ss → ss.2 ≤ sendCap
  vr_ok : ∀ k rs, vp.2.2.2.1 k = some rs → rs.2.1 < 2 ^ 60 ∧ rs.2.2.length ≤ skCap ∧ ∀ e ∈ rs.2.2, e.1 < 2 ^ 60
  vr_above : ∀ k > vp.2.2.2.2.2.2, vp.2.2.2.1 k = none
  tcur_le : vp.2.2.2.2.2.2 ≤ tcCap
  sk_le : prngSkippedSum vp.2.2.2.2.2.2 vp.2.2.2.1 ≤ skCap

theorem PrngVpInv.mono {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {tcCap tcCap' sendCap sendCap' skCap skCap' : ℕ}
    {vp : vpDen ℓ Pt} (h : PrngVpInv tcCap sendCap skCap vp)
    (htc : tcCap ≤ tcCap') (hsend : sendCap ≤ sendCap') (hsk : skCap ≤ skCap') :
    PrngVpInv tcCap' sendCap' skCap' vp where
  vs_le ss hss := (h.vs_le ss hss).trans hsend
  vr_ok k rs hrs := let ⟨h1, h2, h3⟩ := h.vr_ok k rs hrs; ⟨h1, h2.trans hsk, h3⟩
  vr_above := h.vr_above
  tcur_le := h.tcur_le.trans htc
  sk_le := h.sk_le.trans hsk

theorem PrngVpInv.toShape {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {tcCap sendCap skCap : ℕ} {vp : vpDen ℓ Pt}
    (h : PrngVpInv tcCap sendCap skCap vp) :
    PrngVpShape (fun ss => ss.2 ≤ sendCap)
      (fun _ rs => rs.2.1 < 2 ^ 60 ∧ rs.2.2.length ≤ skCap ∧ ∀ e ∈ rs.2.2, e.1 < 2 ^ 60) tcCap vp :=
  ⟨h.vs_le, h.vr_ok, h.vr_above, h.tcur_le⟩

private theorem PrngVpInv.stepStartSend {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {tcCap sendCap skCap : ℕ}
    {s0 : vpDen ℓ Pt} (hs0 : PrngVpInv tcCap sendCap skCap s0)
    (γ' : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) (T' : Pt) (σ' : Option (BitVec 256))
    {ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote} (hss : ss.2 = 0) :
    PrngVpInv (tcCap + 1) sendCap skCap (s0.1, σ', some ss, s0.2.2.2.1, γ', some T', s0.2.2.2.2.2.2 + 1) where
  vs_le _ h' := by cases Option.some.inj h'; rw [hss]; exact Nat.zero_le _
  vr_ok := hs0.vr_ok
  vr_above k hk := hs0.vr_above k (Nat.lt_of_succ_lt hk)
  tcur_le := Nat.succ_le_succ hs0.tcur_le
  sk_le := by rw [prngSkippedSum_succ_of_none (hs0.vr_above _ (Nat.lt_succ_self _))]; exact hs0.sk_le

private theorem PrngVpInv.stepFsSend {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {tcCap sendCap skCap : ℕ}
    {s1 : vpDen ℓ Pt} (hs1 : PrngVpInv (tcCap + 1) sendCap skCap s1) {ss v' : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    (hss : s1.2.2.1 = some ss) (hv' : v'.2 = ss.2 + 1) :
    PrngVpInv (tcCap + 1) (sendCap + 1) skCap (s1.1, s1.2.1, some v', s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) where
  vs_le _ h' := by cases Option.some.inj h'; rw [hv']; exact Nat.succ_le_succ (hs1.vs_le ss hss)
  vr_ok := hs1.vr_ok
  vr_above := hs1.vr_above
  tcur_le := hs1.tcur_le
  sk_le := hs1.sk_le

private theorem PrngVpInv.stepStartRecv {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {tcCap sendCap skCap : ℕ}
    {s0 : vpDen ℓ Pt} (hs0 : PrngVpInv tcCap sendCap skCap s0) {ep : ℕ} (hctEq : ep = s0.2.2.2.2.2.2 + 1)
    (γ' : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) (σ' : Option (BitVec 256))
    {rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} (hrs : rs.2.1 = 0 ∧ rs.2.2 = []) :
    PrngVpInv (tcCap + 1) sendCap skCap
      (s0.1, σ', s0.2.2.1, (fun k => if k = ep then some rs else s0.2.2.2.1 k), γ', s0.2.2.2.2.2.1, ep) where
  vs_le := hs0.vs_le
  vr_ok k rs' hk := by
    by_cases hkc : k = ep
    · simp only [hkc, ↓reduceIte] at hk; cases Option.some.inj hk
      exact ⟨by rw [hrs.1]; norm_num, by rw [hrs.2]; exact Nat.zero_le _, fun _ he => by rw [hrs.2] at he; nomatch he⟩
    · simp only [hkc, ↓reduceIte] at hk; exact hs0.vr_ok k rs' hk
  vr_above k hk := by
    have hne : k ≠ ep := Nat.ne_of_gt hk
    change (if k = ep then some rs else s0.2.2.2.1 k) = none
    simp only [hne, ↓reduceIte]; rw [hctEq] at hk; exact hs0.vr_above k (Nat.lt_of_succ_lt hk)
  tcur_le := by rw [hctEq]; exact Nat.succ_le_succ hs0.tcur_le
  sk_le := by rw [hctEq, prngSkippedSum_step_new hrs.2]; exact hs0.sk_le

private theorem PrngVpInv.stepFsRecv {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {tcCap sendCap skCap : ℕ}
    {s1 : vpDen ℓ Pt} (hs1 : PrngVpInv (tcCap + 1) sendCap skCap s1) {ep : ℕ} (hle : ep ≤ s1.2.2.2.2.2.2)
    {rs v' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} (hrs : s1.2.2.2.1 ep = some rs)
    (hv1 : v'.2.1 < 2 ^ 60) (hv2 : ∀ e ∈ v'.2.2, e.1 < 2 ^ 60)
    (hgrow : v'.2.2.length ≤ rs.2.2.length + maxForwardJumps) :
    PrngVpInv (tcCap + 1) sendCap (skCap + maxForwardJumps)
      (s1.1, s1.2.1, s1.2.2.1, (fun k => if k = ep then some v' else s1.2.2.2.1 k), s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) where
  vs_le := hs1.vs_le
  vr_ok k rs' hk := by
    by_cases hkc : k = ep
    · simp only [hkc, ↓reduceIte] at hk; cases Option.some.inj hk
      exact ⟨hv1, hgrow.trans (Nat.add_le_add_right (hs1.vr_ok _ rs hrs).2.1 _), hv2⟩
    · simp only [hkc, ↓reduceIte] at hk; have h0 := hs1.vr_ok k rs' hk; exact ⟨h0.1, h0.2.1.trans (Nat.le_add_right _ _), h0.2.2⟩
  vr_above k hk := by
    have hne : k ≠ ep := Nat.ne_of_gt (Nat.lt_of_le_of_lt hle hk)
    change (if k = ep then some v' else s1.2.2.2.1 k) = none
    simp only [hne, ↓reduceIte]; exact hs1.vr_above k hk
  tcur_le := hs1.tcur_le
  sk_le := (prngSkippedSum_update_le hrs hgrow).trans (Nat.add_le_add_right hs1.sk_le _)

/-! ### Closed `sessOpAnsCap` `PrngOpCerts` & `FitsBytesHead` bridges -/

@[expose] def prngBeqMOpCap (ℓ : ℕ) : ℕ := 302 * ℓ + 5300000
@[expose] def prngBeqEOpCap (ℓ : ℕ) : ℕ := 44 * ℓ + 160000
@[expose] def prngBfsSendOpCap (ℓ : ℕ) : ℕ := shiftedBfsSendOpCap ℓ (prngPqB ℓ) (prngAddrB ℓ)
@[expose] def prngBfsRecvOpCap (ℓ w n : ℕ) : ℕ := shiftedBfsRecvOpCap ℓ w (prngSerB ℓ n)

theorem prngBfsRecvOpCap_le_489n {ℓ w n : ℕ} (hw64 : 64 ≤ w) :
    prngBfsRecvOpCap ℓ w n ≤ 489 * n + 64000 * ℓ + 158100000000 := by
  have hser : 9 * prngSerB ℓ n ≤ 2 * (n + 18 * ℓ + 2 ^ 21) := by
    have hd := Nat.div_mul_le_self (sessQueryMaxF8 ℓ n) 9; dsimp only [prngSerB, sessQueryMaxF8] at hd ⊢; omega
  have hN := fsRecv_n_slope_exact hw64 hser; dsimp only [prngBfsRecvOpCap, shiftedBfsRecvOpCap]; omega

theorem prngOpCerts_opCap {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (B0 B : ℕ) (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeads : FitsBytesHead w ℓ (max (sessOpByteCap ℓ + prngPqB ℓ + prngAddrB ℓ) (sessOpByteCap ℓ)) ∧
      FitsBytesHead w ℓ (2 * prngSerB ℓ n + 80) ∧
      FitsBytesHead w ℓ (2 * (prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8)) ∧
      FitsBytesHead w ℓ (2 * (sessOpByteCap ℓ + prngSerB ℓ n))) :
    PrngOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0)
      (A := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      idOf B0 B shiftedSsInitPost shiftedRsInitPost
      (shiftedFsSendPre (prngPqB ℓ) (prngAddrB ℓ)) (shiftedFsSendPost (sessOpByteCap ℓ))
      (shiftedFsRecvPre (prngSerB ℓ n)) (shiftedFsRecvPost B0 B (prngSerB ℓ n))
      (prngEqMPre ℓ n) (prngEqEPre ℓ n) prngDefaultEPost
      6300000 0 9500000 3200000 0 6350000 0 0 (prngBfsSendOpCap ℓ) (prngBfsRecvOpCap ℓ w n)
      3250000 3250000 (prngBeqMOpCap ℓ) (prngBeqEOpCap ℓ) 3100000 65000 := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let pa := primAnsOk_prng_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  let qb := primQueryBnd_prng_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw0 hw64 hw192 hfin hPt768
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have raw := prngOpCerts_of_ops (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0)
    hw64 hPt768 idOf qb pa hB0 hB hHeads.1 hHeads.2.1 hHeads.2.2.1 hHeads.2.2.2
    (SsInitPost := shiftedSsInitPost) (RsInitPost := shiftedRsInitPost) (DefaultEPost := prngDefaultEPost)
    (FsSendPre := shiftedFsSendPre (prngPqB ℓ) (prngAddrB ℓ)) (FsSendPost := shiftedFsSendPost (sessOpByteCap ℓ))
    (FsRecvPre := shiftedFsRecvPre (prngSerB ℓ n)) (FsRecvPost := shiftedFsRecvPost B0 B (prngSerB ℓ n))
    (EqMPre := prngEqMPre ℓ n) (EqEPre := prngEqEPre ℓ n) (BfsSend := prngBfsSendOpCap ℓ) (BfsRecv := prngBfsRecvOpCap ℓ w n)
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩)
    (by dsimp only [prngBfsSendOpCap, shiftedBfsSendOpCap, qb, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; rw [hbc]; omega)
    (fun _ h => h) (fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => ⟨h1, h2, h3, h4, h5, h6⟩) (fun _ _ => trivial)
    (by dsimp only [prngBfsRecvOpCap, shiftedBfsRecvOpCap, qb, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)
    (fun _ h => h) (fun _ h => h)
  have hdivM : (prngPqB ℓ + prngAddrB ℓ) / w ≤ (prngPqB ℓ + prngAddrB ℓ) / 64 := Nat.div_le_div_left hw64 (by decide)
  have hdivE : sessOpByteCap ℓ / w ≤ sessOpByteCap ℓ / 64 := Nat.div_le_div_left hw64 (by decide)
  exact
    { ckaInitA := raw.ckaInitA <~ (by dsimp only [qb, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)
      ckaInitB := raw.ckaInitB
      ckaSend := raw.ckaSend <~ (by dsimp only [qb, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)
      ckaReceive := raw.ckaReceive <~ (by dsimp only [qb, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)
      prngInit := raw.prngInit
      prngUp := raw.prngUp <~ (by dsimp only [qb, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)
      fsInitSender := raw.fsInitSender
      fsInitReceiver := raw.fsInitReceiver
      fsSend := raw.fsSend
      fsReceive := raw.fsReceive
      eqT := raw.eqT <~ (by dsimp only [qb, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)
      eqI := raw.eqI <~ (by dsimp only [qb, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)
      eqM := raw.eqM <~ (by dsimp only [prngBeqMOpCap, prngPqB, prngAddrB, sessSendMaxF8] at hdivM ⊢; omega)
      eqE := raw.eqE <~ (by rw [hbc] at hdivE ⊢; dsimp only [prngBeqEOpCap]; omega)
      lamI := raw.lamI <~ (by dsimp only [qb, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)
      defaultE := raw.defaultE }

/-! ### Real PRNG Hook Certificates (`hooksPRNGC`, `hooksPRNGBucketParPaperC`, `hooksPRNGBucketSplitPaperC`) -/

@[expose] def prngShiftedBstartSend : ℕ := 51000000
@[expose] def prngShiftedBstartRecv : ℕ := 14000000
@[expose] def prngBucketBstartSend (L : ℕ) : ℕ := 3250000 * L + 55000000
@[expose] def prngBucketBstartRecv (L : ℕ) : ℕ := 3250000 * L + 26000000

theorem prngRecvOpSOK_opCap {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (B0 B epCap maxAccCap : ℕ) (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeads : FitsBytesHead w ℓ (max (sessOpByteCap ℓ + prngPqB ℓ + prngAddrB ℓ) (sessOpByteCap ℓ)) ∧
      FitsBytesHead w ℓ (2 * prngSerB ℓ n + 80) ∧
      FitsBytesHead w ℓ (2 * (prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8)) ∧
      FitsBytesHead w ℓ (2 * (sessOpByteCap ℓ + prngSerB ℓ n))) :
    RecvOpSOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt)
      (A := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) epCap maxAccCap
      (fun aux => aux = (idOf .A, idOf .B)) (prngRecOK ℓ epCap) (prngHdrCtOK ℓ n) (prngOutMsgOK ℓ n)
      (fun _ _ aux => aux = (idOf .A, idOf .B))
      (fun c1 c2 aux => prngEqEPre ℓ n (c1, c2) ∧ aux = (idOf .A, idOf .B))
      (fun m1 m2 aux => prngEqMPre ℓ n (m1, m2) ∧ aux = (idOf .A, idOf .B))
      3250000 (prngBeqEOpCap ℓ) (prngBeqMOpCap ℓ) := by
  have hops := prngOpCerts_opCap (n := n) hw0 hw64 hw192 hPt hfin idOf B0 B hB0 hB hHeads
  exact
    { eqT_rec := fun _ _ _ _ _ haux _ _ _ _ => haux
      eqT_hdr := fun _ _ _ _ _ haux _ _ _ _ => haux
      eqE_rec := fun _ _ _ haux hr hc =>
        ⟨⟨(Nat.min_le_left _ _).trans hr.2.2.2,
          by have := hr.2.2.2; dsimp only [prngEqEPre] at *; omega,
          by have := hc.2.2; dsimp only [prngEqEPre] at *; omega⟩, haux⟩
      eqM_out := fun _ _ m' r _ haux _ _ hm hr =>
        ⟨⟨by have := Nat.min_le_right m'.1.2.1.length r.2.1.1.2.1.length
             have := Nat.min_le_right (optBytesLen m'.1.2.2.2) (optBytesLen r.2.1.1.2.2.2)
             dsimp only [prngEqMPre, prngOutMsgOK, prngRecOK, prngSendMsgOK] at hm hr ⊢; omega,
          by dsimp only [prngEqMPre, prngOutMsgOK, prngRecOK, prngSendMsgOK] at hm hr ⊢; omega,
          by dsimp only [prngEqMPre, prngOutMsgOK, prngRecOK, prngSendMsgOK] at hm hr ⊢; omega,
          by dsimp only [prngEqMPre, prngOutMsgOK, prngRecOK, prngSendMsgOK] at hm hr ⊢; omega,
          by dsimp only [prngEqMPre, prngOutMsgOK, prngRecOK, prngSendMsgOK] at hm hr ⊢; omega⟩, haux⟩
      heqT := hops.eqT
      heqE := hops.eqE
      heqM := hops.eqM }

private theorem prngChalBnd_4200000 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)) (g : PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g).denote) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)).W.q (.inr (.inr g)) x ≤ 4200000 :=
  ((prngChalBnd_of_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (capChal := ckaPrngAnsCap) hw0 hw64 hw192 (sessOpAnsCap ℓ) hfin (fun p => (hPt p).trans (by decide))).ok g x).trans
    (by dsimp only [prngChalBnd_of_opCap, ckaPrngAnsCap]; omega)

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt
local notation "opCapA" => prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
  (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "opCapW" hw0:arg hw64:arg hw192:arg hfin:arg => Computational.Proofs.WordRAM.Session.AtomicT1.DynKit.W
  (sessDynKit hw64 hw192 RAMMacros.none hfin
  (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap))
local notation "OpCapHeads" => FitsBytesHead w ℓ (max (sessOpByteCap ℓ + prngPqB ℓ + prngAddrB ℓ) (sessOpByteCap ℓ)) ∧
  FitsBytesHead w ℓ (2 * prngSerB ℓ n + 80) ∧ FitsBytesHead w ℓ (2 * (prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8)) ∧
  FitsBytesHead w ℓ (2 * (sessOpByteCap ℓ + prngSerB ℓ n))

/-- **Zero-residual `SendHooksSOK` instance** on `hooksPRNGC B mo`. -/
theorem prngSendHooksSOK_opCap
 (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0) opCapA)
 (idOf : Party → IdentityKey) (B0 B : ℕ) (mo : Mode) {tcCap sendCap skCap epCap : ℕ}
 {CtxOK : (mapTy (fSortCKA ℓ Pt) (cGsTy (@prngVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
   (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
   (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))).denote → Prop}
 (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
 (htcEp : tcCap ≤ epCap) (hsend60 : sendCap + 1 < 2 ^ 60) (hHeads : OpCapHeads) :
    SendHooksSOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin)
      (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (hooksPRNGC B mo)
      (fun aux => aux = (idOf .A, idOf .B)) (fun _ => True) CtxOK
      (PrngVpInv tcCap sendCap skCap) (PrngVpInv (tcCap + 1) sendCap skCap) (PrngVpInv (tcCap + 1) (sendCap + 1) skCap)
      (prngSendMsgOK ℓ) (prngSendCtOK ℓ epCap) epCap prngShiftedBstartSend (prngBfsSendOpCap ℓ) 65000 := by
  have hops := prngOpCerts_opCap (n := n) hw0 hw64 hw192 hPt hfin idOf B0 B hB0 hB hHeads
  have hcb := prngChalBnd_4200000 hw0 hw64 hw192 hPt hfin
  let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  exact
    { vpPre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vpMid_post := fun _ hv => hv.mono le_rfl (Nat.le_succ _) le_rfl
      vpPre_tcur := fun _ hv => hv.tcur_le.trans htcEp
      vpMid_tcur := fun _ hv => hv.tcur_le.trans (Nat.succ_le_succ htcEp)
      startSend_ok := by
        intro Γ hE ctxE pE tE γvE σE rE s0E P hNo hPre; apply sessOK_withEnvFits
        exact (prngStartSendC_sessOK hw64 idOf B0 mo htStar htH (ctxE := ctxE) (pE := pE)
          (P := fun ρ => P ρ ∧ EnvFitsW w sEnc ρ) (fun ρ hp => (hPre ρ hp.1 hp.2).1)
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hE hNo.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M tE hNo.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M γvE hNo.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M σE hNo.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M rE hNo.2.2.2.2.2.2 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2) (fun _ _ _ => trivial))
          (BsBv256 := 6) le_rfl hops.ckaSend hops.prngUp hops.fsInitSender
          (hcb .process) (hcb .challPrng) (hcb .challPrf) (hcb .corr)).conseq (fun _ h => h)
          (fun ρ _ hp hy => ⟨trivial, fun γ' T' σ' ss hEq => (hPre ρ hp.1 hp.2).2.2.2.1.stepStartSend γ' T' σ' (hy _ hEq)⟩)
          (by dsimp only [prngShiftedBstartSend]; omega)
      fsSend_ok := by
        intro Γ hE ctxE pE tE ssE hdrE mE pairE s1E P hNo hPre; apply sessOK_withEnvFits
        exact (prngFsSendGen_sessOK idOf B0 (P := fun ρ => P ρ ∧ EnvFitsW w sEnc ρ) (Qh := fun _ _ => True)
          (Qss := fun ρ ss => ss = (compilePureAuxExpr M ssE).eval ρ)
          (Qhdr := fun ρ hdr => hdr = (compilePureAuxExpr M hdrE).eval ρ)
          (Qm := fun ρ m => m = (compilePureAuxExpr M mE).eval ρ) (fun ρ hp => (hPre ρ hp.1 hp.2).1)
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hE hNo.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M ssE hNo.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => rfl))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hdrE hNo.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => rfl))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M mE hNo.2.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => rfl))
          (fun ρ ss _ m hp hss _ hm => by
            have h := hPre ρ hp.1 hp.2; have hmOK := hm ▸ h.2.2.2.2.2.2.2.1
            exact ⟨Nat.lt_of_le_of_lt (Nat.succ_le_succ (h.2.2.2.1.vs_le ss (h.2.2.2.2.1.trans (congrArg some hss.symm)))) hsend60, hmOK.1, hmOK.2⟩)
          hops.fsSend).conseq (fun _ h => h)
          (fun ρ _ hp hy => ⟨trivial, fun v' ct hEq => by
            obtain ⟨_, _, _, rfl, rfl, rfl, hpost⟩ := hy.1 (v', ct) hEq; have h := hPre ρ hp.1 hp.2; have hs1 := h.2.2.2.1
            exact ⟨hs1.stepFsSend h.2.2.2.2.1 hpost.1,
              ⟨hs1.tcur_le.trans (Nat.succ_le_succ htcEp),
               by rw [hpost.2.1]; exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (hs1.vs_le _ h.2.2.2.2.1)) hsend60, hpost.2.2⟩⟩⟩)
          (Nat.zero_add _).le
      defaultE_ok := hops.defaultE.conseq (fun _ h => h)
        (fun _ _ _ hct _ hep _ => ⟨hep, by rw [hct.1]; norm_num, by rw [hct.2]; simp only [List.length_nil, Nat.zero_le]⟩) le_rfl }

/-- **Zero-residual `RecvHooksSOK` instance** on `hooksPRNGC B mo`. -/
theorem prngRecvHooksSOK_opCap
 (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0) opCapA)
 (idOf : Party → IdentityKey) (B0 B : ℕ) (mo : Mode) {tcCap sendCap skCap epCap idxCap maxAccCap used : ℕ}
 (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B) (htStar : Fits w mo.tStar)
 (htc1Ep : tcCap + 1 ≤ epCap) (hBma : B ≤ maxAccCap) (hHeads : OpCapHeads) :
    RecvHooksSOK (I := prngTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := opCapA)
      (Wd := opCapW hw0 hw64 hw192 hfin)
      (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (hooksPRNGC B mo)
      epCap idxCap maxAccCap used (fun aux => aux = (idOf .A, idOf .B))
      (PrngVpInv tcCap sendCap skCap) (PrngVpInv (tcCap + 1) sendCap skCap)
      (PrngVpInv (tcCap + 1) sendCap (skCap + maxForwardJumps)) (fun _ => True)
      (prngRecOK ℓ epCap) (prngHdrCtOK ℓ n) (prngOutMsgOK ℓ n) prngShiftedBstartRecv (prngBfsRecvOpCap ℓ w n) 0 := by
  have hops := prngOpCerts_opCap (n := n) hw0 hw64 hw192 hPt hfin idOf B0 B hB0 hB hHeads
  have hcb := prngChalBnd_4200000 hw0 hw64 hw192 hPt hfin
  exact
    { vp_pre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vp_mid_post := fun _ hv => hv.mono le_rfl le_rfl (Nat.le_add_right _ _)
      tcur_succ_le := fun _ hv => (Nat.succ_le_succ hv.tcur_le).trans htc1Ep
      startRecv_ok := by
        intro Γ' hE ctxE pE tE γE σE tnE P sVal cVal hAux hh _ _ ht hγ _ htn hInv
        exact (prngStartRecvC_sessOK hw64 idOf B0 mo htStar (ctxE := ctxE) (pE := pE) (σvE := σE) hAux
          (hh.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (ht.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (hγ.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (htn.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          hops.eqT hops.ckaReceive hops.fsInitReceiver (hcb .challPrf)).conseq (fun _ h => h)
          (fun ρ _ hp hy => ⟨trivial, fun γ' σ' rs hEq =>
            let ⟨hs0, _, hctEq⟩ := hInv ρ hp; hs0.stepStartRecv hctEq γ' σ' (hy _ hEq)⟩)
          (by dsimp only [prngShiftedBstartRecv]; omega)
      fsRecv_ok := by
        intro Γ' hE _ _ _ vE hdrE ctE _ P s1Val cVal hAux hh _ _ _ hv hhdr hct _ hInv
        exact (prngFsRecvGen_sessOK idOf B0 B hAux hh hv hhdr hct
          (fun ρ rs _ _ hp hrs _ hctv => by
            obtain ⟨hs1, hcOK, _⟩ := hInv ρ hp; obtain ⟨hri, _, hsk⟩ := hs1.vr_ok _ rs hrs; subst hctv
            exact ⟨hcOK.2.2, hcOK.2.1, hri, hsk⟩) hops.fsReceive).conseq (fun _ h => h)
          (fun ρ _ hp hy => ⟨trivial, fun v' idx ⟨pub, plain⟩ hEq => by
            obtain ⟨rs, _, _, hrs, _, rfl, hpost⟩ := hy.1 _ hEq; obtain ⟨hs1, _, hle⟩ := hInv ρ hp
            dsimp only [shiftedFsRecvPost] at hpost
            exact ⟨hpost.2.2.2.1.trans hBma, ⟨hpost.2.2.2.2.1, hpost.2.2.2.2.2⟩,
              hs1.stepFsRecv hle hrs hpost.1 hpost.2.1 (hpost.2.2.1.trans (Nat.add_le_add_right (Nat.min_le_right _ _) _))⟩⟩)
          (Nat.zero_add _).le
      commit_ok := by
        intro Γ' hE _ _ _ newE P _ hh _ _ _ hnew
        exact (prngCommitGen_sessOK idOf B0 hh hnew).conseq (fun _ h => h) (fun _ _ _ hy => ⟨hy.2, hy.1⟩) le_rfl }

end AutoVars

local notation "bhHdrAt" ℓ:arg Pt:arg => ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "bhPsAt" ℓ:arg Pt:arg => ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

structure BucketSendHooksSOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
    (idOf : Party → IdentityKey) (B0 : ℕ)
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (prngSrcIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) prngBucketHsTy)
    (epCap fCap tcCap sendCap skCap BstartSend BfsSend BdefE : ℕ) : Prop where
  startSend_ok : ∀ {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ prngBucketHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy prngVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .sig)))
    (rE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins)))
    (s0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ prngVpTy)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop},
    (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧ ExprOps (fun _ => False) pE ∧
      ExprOps (fun _ => False) tE ∧ ExprOps (fun _ => False) γvE ∧ ExprOps (fun _ => False) σE ∧ ExprOps (fun _ => False) rE) →
    (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B) ∧
      BucketHsOK epCap fCap ((compilePureAuxExpr M hE).eval ρ) ∧
      PrngVpInv tcCap sendCap skCap ((compilePureAuxExpr M s0E).eval ρ) ∧
      (compilePureAuxExpr M tE).eval ρ = ((compilePureAuxExpr M s0E).eval ρ).2.2.2.2.2.2 + 1 ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M hE) ρ ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M ctxE) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M tE) ρ ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M γvE) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M σE) ρ ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M rE) ρ) →
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M (hk.startSend hE ctxE pE tE γvE σE rE)))
      (fun ρ y => BucketHsOK epCap (fCap + 1) y.2 ∧ ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
        let s0 := (compilePureAuxExpr M s0E).eval ρ
        PrngVpInv (tcCap + 1) sendCap skCap (s0.1, σ', some ss, s0.2.2.2.1, γ', some T', s0.2.2.2.2.2.2 + 1)) BstartSend
  fsSend_ok : ∀ {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ prngBucketHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy prngVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ssE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ss))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (bhHdrAt ℓ Pt))
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    (s1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ prngVpTy)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop},
    (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ssE ∧ ExprOps (fun _ => False) hdrE ∧ ExprOps (fun _ => False) mE) →
    (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B) ∧
      BucketHsOK epCap (fCap + 1) ((compilePureAuxExpr M hE).eval ρ) ∧
      PrngVpInv (tcCap + 1) sendCap skCap ((compilePureAuxExpr M s1E).eval ρ) ∧
      ((compilePureAuxExpr M s1E).eval ρ).2.2.1 = some ((compilePureAuxExpr M ssE).eval ρ) ∧
      prngSendMsgOK ℓ ((compilePureAuxExpr M mE).eval ρ) ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M hE) ρ ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M ssE) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M hdrE) ρ ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M mE) ρ) →
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE)))
      (fun ρ y => BucketHsOK epCap (fCap + 1) y.2 ∧ ∀ v' ct, y.1 = some (v', ct) →
        let s1 := (compilePureAuxExpr M s1E).eval ρ
        PrngVpInv (tcCap + 1) (sendCap + 1) skCap (s1.1, s1.2.1, some v', s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) ∧
        prngSendCtOK ℓ epCap ((s1.2.2.2.2.2.2, s1.2.2.2.2.2.1), ct)) BfsSend
  defaultE_ok : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .defaultE))
    (fun _ ct => ∀ ep ≤ epCap + 1, ∀ t?, prngSendCtOK ℓ epCap ((ep, t?), ct)) BdefE

structure BucketRecvHooksSOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
    (idOf : Party → IdentityKey) (B0 : ℕ)
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (prngSrcIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) prngBucketHsTy)
    (epCap maxAccCap fCap tcCap sendCap skCap B_sr B_fr B_cm B_rev : ℕ) : Prop where
  startRecv_ok : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngBucketHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy prngVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .γ))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.opt (.base .sig)))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .t))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    {sVal : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → (mapTy (fSortCKA ℓ Pt) prngVpTy).denote}
    {cVal : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)},
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    (∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M hE)) (fun _ hv => BucketHsOK epCap fCap hv) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M ctxE)) (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M tE)) (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M γE)) (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M σE)) (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M tnE)) (fun _ _ => True) 0 →
    (∀ ρ, P ρ → PrngVpInv tcCap sendCap skCap (sVal ρ) ∧ (cVal ρ).1.1 = (sVal ρ).2.2.2.2.2.2 + 1) →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M (hk.startRecv hE ctxE pE tE γE σE tnE)))
      (fun ρ y => BucketHsOK epCap (fCap + 1) y.2 ∧ ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) →
        PrngVpInv (tcCap + 1) sendCap skCap ((sVal ρ).1, σ', (sVal ρ).2.2.1,
          (fun k => if k = (cVal ρ).1.1 then some rs else (sVal ρ).2.2.2.1 k), γ', (sVal ρ).2.2.2.2.2.1, (cVal ρ).1.1)) B_sr
  fsRecv_ok : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngBucketHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy prngVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
    (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .rs))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (bhHdrAt ℓ Pt))
    (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .ct))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.opt cRecTy))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    {s1Val : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → (mapTy (fSortCKA ℓ Pt) prngVpTy).denote}
    {cVal : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)},
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    (∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M hE)) (fun _ hv => BucketHsOK epCap (fCap + 1) hv) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M vE)) (fun ρ vv => (s1Val ρ).2.2.2.1 (cVal ρ).1.1 = some vv) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M hdrE)) (fun ρ hv => hv = (cVal ρ).1) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M ctE)) (fun ρ cv => cv = (cVal ρ).2) 0 →
    (∀ ρ, P ρ → PrngVpInv (tcCap + 1) sendCap skCap (s1Val ρ) ∧ prngHdrCtOK ℓ n (cVal ρ) ∧ (cVal ρ).1.1 ≤ (s1Val ρ).2.2.2.2.2.2) →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M (hk.fsRecv hE ctxE pE tE vE hdrE ctE recE)))
      (fun ρ y => BucketHsOK epCap (fCap + 1) y.2 ∧ ∀ v' idx mOut, y.1 = some (some (v', idx, mOut)) →
        idx ≤ maxAccCap ∧ prngOutMsgOK ℓ n (cVal ρ).1.1 idx mOut ∧
        PrngVpInv (tcCap + 1) sendCap (skCap + maxForwardJumps) ((s1Val ρ).1, (s1Val ρ).2.1, (s1Val ρ).2.2.1,
          (fun k => if k = (cVal ρ).1.1 then some v' else (s1Val ρ).2.2.2.1 k), (s1Val ρ).2.2.2.2.1, (s1Val ρ).2.2.2.2.2.1, (s1Val ρ).2.2.2.2.2.2)) B_fr
  commit_ok : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngBucketHsTy)
    (s1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy prngVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (oldE newE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngVpTy)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M hE)) (fun _ hv => BucketHsOK epCap (fCap + 1) hv) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M newE)) (fun _ nv => PrngVpInv (tcCap + 1) sendCap (skCap + maxForwardJumps) nv) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M (hk.commit hE s1E pE oldE newE)))
      (fun _ y => BucketHsOK epCap (fCap + 1) y.2 ∧ ∀ new', y.1 = some new' → PrngVpInv (tcCap + 1) sendCap (skCap + maxForwardJumps) new') B_cm
  reveal_ok : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngBucketHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy prngVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngVpTy)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M hE)) (fun _ hv => BucketHsOK epCap fCap hv) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M ctxE)) (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxExpr M vpE)) (fun _ vp0 => PrngVpInv tcCap sendCap skCap vp0) 0 →
    SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M (hk.reveal hE ctxE pE vpE)))
      (fun _ (y : Option (mapTy (fSortCKA ℓ Pt) (bhPsAt ℓ Pt)).denote × (mapTy (fSortCKA ℓ Pt) prngBucketHsTy).denote) =>
        (∀ ps, y.1 = some ps → ∃ vp0, PrngVpInv tcCap sendCap skCap vp0 ∧ psSameShapeAsPrngVp ps vp0) ∧ BucketHsOK epCap fCap y.2) B_rev

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt
local notation "opCapA" => prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
  (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "opCapW" hw0:arg hw64:arg hw192:arg hfin:arg => Computational.Proofs.WordRAM.Session.AtomicT1.DynKit.W
  (sessDynKit hw64 hw192 RAMMacros.none hfin
  (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap))
local notation "OpCapHeads" => FitsBytesHead w ℓ (max (sessOpByteCap ℓ + prngPqB ℓ + prngAddrB ℓ) (sessOpByteCap ℓ)) ∧
  FitsBytesHead w ℓ (2 * prngSerB ℓ n + 80) ∧ FitsBytesHead w ℓ (2 * (prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8)) ∧
  FitsBytesHead w ℓ (2 * (sessOpByteCap ℓ + prngSerB ℓ n))

/-- **Zero-residual `BucketSendHooksSOK` instance** on `hooksPRNGBucketSplitPaperC`. -/
theorem prngBucketSplitSendHooksSOK_opCap
 (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0) opCapA)
 (idOf : Party → IdentityKey) (B0 L B Δbucket qep epCap fCap tcCap sendCap skCap : ℕ)
 (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
 (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1)) (ht0 : Fits w t0) (htH : Fits w (healEpoch tL))
 (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
 (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
 (htcEp : tcCap ≤ epCap) (hsend60 : sendCap + 1 < 2 ^ 60) (hHeads : OpCapHeads) :
    BucketSendHooksSOK (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0)
      (A := opCapA) (Wd := opCapW hw0 hw64 hw192 hfin) idOf B0
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0)
      epCap fCap tcCap sendCap skCap (prngBucketBstartSend L) (prngBfsSendOpCap ℓ) 65000 := by
  have hops := prngOpCerts_opCap (n := n) hw0 hw64 hw192 hPt hfin idOf B0 B hB0 hB hHeads
  have hcb := prngChalBnd_4200000 hw0 hw64 hw192 hPt hfin
  let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  exact
    { startSend_ok := by
        intro Γ hE ctxE pE tE γvE σE rE s0E P hNo hPre _; apply sessOK_withEnvFits
        exact (prngBucketStartSendC_sessOK hw64 idOf B0 L Δbucket epCap fCap tL par t0 h2 hL hf1 ht0 htH htL
          (pE := pE) (P := fun ρ => P ρ ∧ EnvFitsW w sEnc ρ) (fun ρ hp => (hPre ρ hp.1 hp.2).1)
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hE hNo.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.1) (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.1))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M ctxE hNo.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.1) (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M tE hNo.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.1)
            (fun ρ hp _ => by have h := hPre ρ hp.1 hp.2; rw [h.2.2.2.1]; exact Nat.succ_le_succ (h.2.2.1.tcur_le.trans htcEp)))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M γvE hNo.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M σE hNo.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M rE hNo.2.2.2.2.2.2 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2) (fun _ _ _ => trivial))
          (BsBv256 := 6) le_rfl hops.ckaSend hops.prngUp hops.eqI hops.fsInitSender
          (hcb .process) (hcb .challPrng) (hcb .challPrf) (hcb .corr)).conseq (fun _ h => h)
          (fun ρ _ hp hy => ⟨hy.2, fun γ' T' σ' ss hEq => (hPre ρ hp.1 hp.2).2.2.1.stepStartSend γ' T' σ' (hy.1 _ hEq)⟩)
          (by dsimp only [prngBucketBstartSend]; omega)
      fsSend_ok := by
        intro Γ hE ctxE pE tE ssE hdrE mE pairE s1E P hNo hPre _; apply sessOK_withEnvFits
        exact (prngFsSendGen_sessOK idOf B0 (P := fun ρ => P ρ ∧ EnvFitsW w sEnc ρ) (Qh := fun _ h => BucketHsOK epCap (fCap + 1) h)
          (Qss := fun ρ ss => ss = (compilePureAuxExpr M ssE).eval ρ)
          (Qhdr := fun ρ hdr => hdr = (compilePureAuxExpr M hdrE).eval ρ)
          (Qm := fun ρ m => m = (compilePureAuxExpr M mE).eval ρ) (fun ρ hp => (hPre ρ hp.1 hp.2).1)
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hE hNo.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.1) (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.1))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M ssE hNo.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.1) (fun _ _ _ => rfl))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hdrE hNo.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.1) (fun _ _ _ => rfl))
          (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M mE hNo.2.2.2 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2) (fun _ _ _ => rfl))
          (fun ρ ss _ m hp hss _ hm => by
            have h := hPre ρ hp.1 hp.2; have hmOK := hm ▸ h.2.2.2.2.1
            exact ⟨Nat.lt_of_le_of_lt (Nat.succ_le_succ (h.2.2.1.vs_le ss (h.2.2.2.1.trans (congrArg some hss.symm)))) hsend60, hmOK.1, hmOK.2⟩)
          hops.fsSend).conseq (fun _ h => h)
          (fun ρ _ hp hy => ⟨hy.2, fun v' ct hEq => by
            obtain ⟨_, _, _, rfl, rfl, rfl, hpost⟩ := hy.1 (v', ct) hEq; have h := hPre ρ hp.1 hp.2; have hs1 := h.2.2.1
            exact ⟨hs1.stepFsSend h.2.2.2.1 hpost.1,
              ⟨hs1.tcur_le.trans (Nat.succ_le_succ htcEp),
               by rw [hpost.2.1]; exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (hs1.vs_le _ h.2.2.2.1)) hsend60, hpost.2.2⟩⟩⟩)
          (Nat.zero_add _).le
      defaultE_ok := hops.defaultE.conseq (fun _ h => h)
        (fun _ _ _ hct _ hep _ => ⟨hep, by rw [hct.1]; norm_num, by rw [hct.2]; simp only [List.length_nil, Nat.zero_le]⟩) le_rfl }

/-- **Zero-residual `BucketRecvHooksSOK` instance** on `hooksPRNGBucketSplitPaperC`. -/
theorem prngBucketSplitRecvHooksSOK_opCap
 (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0) opCapA)
 (idOf : Party → IdentityKey) (B0 L B Δbucket qep epCap maxAccCap fCap tcCap sendCap skCap : ℕ)
 (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
 (h2 : Fits w 2) (hL : Fits w L) (hf1 : Fits w (fCap + 1)) (hqep1 : Fits w (qep + 1)) (ht0 : Fits w t0)
 (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
 (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
 (htcEp : tcCap ≤ epCap) (hBma : B ≤ maxAccCap) (hHeads : OpCapHeads) :
    BucketRecvHooksSOK (ℓ := ℓ) (w := w) (n := n) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0)
      (A := opCapA) (Wd := opCapW hw0 hw64 hw192 hfin) idOf B0
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0)
      epCap maxAccCap fCap tcCap sendCap skCap (prngBucketBstartRecv L) (prngBfsRecvOpCap ℓ w n) 0 4200000 := by
  have hops := prngOpCerts_opCap (n := n) hw0 hw64 hw192 hPt hfin idOf B0 B hB0 hB hHeads
  have hcb := prngChalBnd_4200000 hw0 hw64 hw192 hPt hfin
  refine
    { startRecv_ok := by
        intro Γ' hE ctxE pE tE γE σE tnE P sVal cVal _ hAux hh hctx ht hγ hσ htn hInv
        exact (prngBucketStartRecvSplitC_sessOK hw64 idOf B0 L Δbucket qep epCap fCap tL par gMain t0 h2 hL hf1 hqep1 ht0 htH htL
          (pE := pE) hAux hh hctx ht hγ hσ htn hops.eqT hops.eqI hops.ckaReceive hops.prngUp hops.fsInitReceiver
          (BsBv256 := 6) le_rfl (hcb .challPrf)).conseq (fun _ h => h)
          (fun ρ _ hp hy => ⟨hy.2, fun γ' σ' rs hEq =>
            let ⟨hs0, hctEq⟩ := hInv ρ hp; hs0.stepStartRecv hctEq γ' σ' (hy.1 _ hEq)⟩)
          (by dsimp only [prngBucketBstartRecv]; omega)
      fsRecv_ok := by
        intro Γ' hE _ _ _ vE hdrE ctE _ P s1Val cVal _ hAux hh hv hhdr hct hInv
        exact (prngFsRecvGen_sessOK idOf B0 B hAux hh hv hhdr hct
          (fun ρ rs _ _ hp hrs _ hctv => by
            obtain ⟨hs1, hcOK, _⟩ := hInv ρ hp; obtain ⟨hri, _, hsk⟩ := hs1.vr_ok _ rs hrs; subst hctv
            exact ⟨hcOK.2.2, hcOK.2.1, hri, hsk⟩) hops.fsReceive).conseq (fun _ h => h)
          (fun ρ _ hp hy => ⟨hy.2, fun v' idx ⟨pub, plain⟩ hEq => by
            obtain ⟨rs, _, _, hrs, _, rfl, hpost⟩ := hy.1 _ hEq; obtain ⟨hs1, _, hle⟩ := hInv ρ hp
            dsimp only [shiftedFsRecvPost] at hpost
            exact ⟨hpost.2.2.2.1.trans hBma, ⟨hpost.2.2.2.2.1, hpost.2.2.2.2.2⟩,
              hs1.stepFsRecv hle hrs hpost.1 hpost.2.1 (hpost.2.2.1.trans (Nat.add_le_add_right (Nat.min_le_right _ _) _))⟩⟩)
          (Nat.zero_add _).le
      commit_ok := by
        intro Γ' hE _ _ _ newE P _ hh hnew
        exact (prngCommitGen_sessOK idOf B0 hh hnew).conseq (fun _ h => h) (fun _ _ _ hy => ⟨hy.2, hy.1⟩) le_rfl
      reveal_ok := by
        intro Γ' hE ctxE pE vpE P _ hh hctx hvp
        exact (prngBucketRevealSplitC_sessOK hw64 idOf B0 epCap fCap tL par gMain htH (fun x hx => (htL x hx).1)
          (pE := pE) (fun _ _ h => h.tcur_le.trans htcEp) hh hctx hvp (hcb .corr)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega) }

end AutoVars

end ConcreteOpCapAndWitnesses

end Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK
