/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported DynSinglePair signatures
public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import WireQDom appears in DynFig8TightExtra and GsuppQDom
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynFig8SingleRed and dynFig8* reductions appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSinglePair appears in exported dynamic transfer signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK  -- proof-setup: allow-public-import CRR, optBytesLen, and fig8CtT/smRrT/fsSendStT/fsRecvStT appear in exported tight arm bridges
public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers  -- proof-setup: allow-public-import CPS and vrCostSum appear in exported tight arm2 bridge
public import Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles  -- proof-setup: allow-public-import re-exports dynSinglePair_red* witnesses
public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SessOK and SiteD appear in exported sentinel WireQDom bridge
public import Computational.Proofs.WordRAM.Session.Fig8ProtoLen  -- proof-setup: allow-public-import optBytesLen appears in exported tight arm1 bridges
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap  -- proof-setup: allow-public-import sessOpByteCap appears in exported tight arm0 bridge
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Dynamic `Fig8` Tight Output & Query-Domain Definitions and Bridges (`Session/Fig8DynTightOutAndQDomDefs`)

**Not trusted.** Shared foundation for `Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDom`
(`#22` Session `s3`), providing:

* `§0` **Public predicates & `DynFig8TightExtra` record** (`sessFig8QPred`, `sessFsQPred`,
  `sessChalQDomWhere`, `DynFig8TightExtra`, `DynFig8TightExtra.mono_in`) together with named
  kernel-checked Regime A (`w = 64, n = 2 ^ 20, ℓ ∈ {64, 999999}`) and Regime B
  (`w = 192, n = 2 ^ 130, ℓ = 999999`, zero `ramWireMax`) satisfiability witnesses.
* `§1` **`WireQDom` & `GsuppQDom` machinery**:
  - `wireQDom_renameM`, `wireQDom_reSampC`,
  - `sentinelSiteD`, `wireQDom_of_dynX_sentinel`, and `SessOK.wireQDom_of_sentinel` (instant
    `WireQDom` extraction from any `SiteD`-parametric `SessOK` certificate),
  - unconditional `sessChalQDomWhere` discharges for `CkaG` (`516`) and `PrngG` (`1024`),
  - `GsuppQDom` combinators (`ret`, `bind`, `ite`, `caseOpt`, `caseSum`, `sample`, `query`,
    `iter`, `findM`, `anyM`, `mapM`, `consumeFirstM`, `foldM`, `renameM`, `conseq`, `of_true_qDom`)
    with zero `exprFitsW` / `EnvFitsW` / `dynX` overhead (`0` `maxRecDepth` raises).
* `§2` **Tight per-arm `fig8AnsCap` bit-length bridges** (`fig8SmRTSer_none_le_ansCap`,
  `fig8TightArm0_of_valFitsW`, `fig8TightArm0_of_lct`, `fig8TightArm1_of_msg40`,
  `fig8TightArm1_of_valFitsW`, `fig8TightArm2_of_valFitsW`).
* `§3` **Static `IdFig8TightExtra`, zero-walk `DynSinglePair.to_dynFig8TightExtra` transfer, and
  concrete `DynSinglePair` witnesses** for `#42–#46` and `#48–#49`.

LEAVES: `#22` (`TCH-2` Session `s3`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (FSAEADScheme Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaHdrCtTy ckaIface ckaOps ckaSMCodec ckaSchemeOps ckaSig)
open CryptoGames.CKA.DDH (State)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (fsaeadHeaderAdIface prngIface prngSMCodec)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (boolEq isSomeE orE otherE pGet posEpoch posIdx posTy sendsInE)
open CryptoGames.SM.Construction (Header Mode bucketAuthCfgEC ckaRevealC fsEsTy hooksCKABucketC
  hooksCKAC hooksCKAUC hooksFSC hooksPRNGC implUniEC privValidUniE redCKAAuthBucketProg
  redCKAPrivProg redCKAPrivUProg redFSPrivUniCoinProg redFSPrivUniProg redPRNGPrivProg)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy authOutE cAcceptE cAfterCorrE cAuthOKE
  cChallContainsE cCompContainsE cCorrAllowedE cEpMgmtE cGsB cGsEpoch cGsIdx cGsSetStP cGsSetWin
  cGsSt cGsTy cGsWin cInTransitE cMustBeCorrectE cRecMsg cRecPos cRecTy cRecordE cSafeChE cSafeInjE
  cTrivialE challEC commitEC corrDoomE corrEC deliverEC esAbort esG esH esMk esSetAbort esSetG
  esSetH esTy hdrEqE implEC injectEC leakDoomE modeCfgEC optNatLit privOutC privValidE transmitEC
  vRecvC vRecvStep1C vSendC vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpTcur vpTcurNat vpTy vpVR
  vpVS vpΓ)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open ReductionDsl (CKATag Comp CostedReduction Env Expr GameCodec IdKey Iface Ops PRNGTag PlainT
  SMTag Sig Ty Var anyML atomicFig8Ops atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface
  consumeFirstML fig8CtT fig8SmCodec fig8SmIface findML foldML fsRecvStOfV fsRecvStT fsSendStOfV
  fsSendStT fsaeadHeaderIface iterM lctOfV lctT liftRen lpubOfV lpubT mapML prngTargetIface
  smRrDec smRrT)

namespace Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  hooksPRNGBucketAuthForgedHdrC hooksPRNGBucketAuthMainC isHonestHdrPRNGBucketE
  prngBucketAuthForgedHdrRevealC prngBucketAuthRevealC redPRNGAuthBucketHybridProg)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_cost_on)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr idKeyLitExpr_eval)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij liftRed)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro ckaPureAuxBundle compileCkaAtomic
  compileFsAtomic compilePrngAtomic fig8CkaOpsShallow fsPureAuxBundle prngPureAuxBundle)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_option_none_len
  encode_option_some_len encode_plain_len encode_prod_len encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff wireQDom_mono
  wireQDom_of_wireCoins wireQDom_pure wireQDom_true)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (foldML_append_single iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW ansGuard gsupp
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le encode_fsRecvStOfV_len_le encode_fsSendStOfV_len_eq encode_lctOfV_len_eq encode_lpubOfV_len_eq encode_nat_len_le_of_lt_pow encode_optRecv_list_len_eq encode_opt_pt_len_le fig8SmRTSer_bits_arm0_some_le_of_lct fig8SmRTSer_bits_arm2_some_eq)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (auxTailRen castOpsComp castOpsExpr
  dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSinglePair auxPull auxPull_get
  sessIdKeyLitExpr sessIdKeyLitExpr_eval)

open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (CPS CRR vrCostSum)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps inlOpsE inlOpsE_eval
  inlOpsRed liftSessBaseRed sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8RMatch_inl_none
  fig8SmRTSer fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2 fig8SmRTSer_bits_inl_none)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaToQ ckaWireBij fig8OfQ prngToQ
  prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8EqualPubChall fig8QueryFit
  fsQueryFit sessQueryMaxF8 sessQueryMaxFs sessSendMaxF8 sessSendMaxFs)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (sessOpByteCap sessOpByteCap_eq)

/-! ## §0. Public Predicates, `DynFig8TightExtra`, & Named Regime A / B Satisfiability Witnesses -/

@[expose] def sessFig8QPred {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) (gq : (Fig8G Pt ℓ).Domain) : Prop :=
  fig8QueryFit ℓ n gq ∧ fig8EqualPubChall gq ∧
    match gq with
    | .inl (.inl (.inr (_, c))) => c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60
    | .inl (.inr (_, c)) => c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60
    | _ => True

@[expose] def sessFsQPred {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) (gq : (FsG Pt ℓ).Domain) : Prop :=
  fsQueryFit ℓ n gq ∧
    match gq with
    | .inl (.inl (.inl (.inl (.inl (h, _))))) => h.1 < 2 ^ 60
    | .inl (.inl (.inl (.inl (.inr (h, _))))) => h.1 < 2 ^ 60
    | .inl (.inr (h, c)) => h.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60
    | .inr (h, c) => h.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60
    | _ => True

@[expose] def sessChalQDomWhere {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (n_out : ℕ)
    (qPredOut : W.Domain → Prop) :
    ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop
  | .inr (.inr g₀), x => (BitCodec.encode (hI.toQ g₀ x)).length ≤ n_out ∧ qPredOut (hI.toQ g₀ x)
  | _, _ => True

structure DynFig8TightExtra {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (qPredIn : (Fig8G Pt ℓ).Domain → Prop)
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) : Prop where
  exists_extra :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R_dyn))
    ∃ ReachExtra : ℕ → R_re.σ.denote → Prop,
      WireQDom J_re Ans (sessChalQDomWhere hI n_out qPredOut)
        (wireEval R_re.init (.cons ((idA, idB), ()) .nil)) ∧
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)),
        ReachExtra q v.2) ∧
      (∀ k < q, ∀ t : (Fig8G Pt ℓ).Domain, fig8QinOf Pt ℓ w n t → qPredIn t →
        ∀ s : R_re.σ.denote, ValFitsW w (aEnc ℓ Pt) R_re.σ s → ReachExtra (k + 1) s →
          WireQDom J_re Ans (sessChalQDomWhere hI n_out qPredOut)
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
          ∀ v ∈ gsupp J_re Ans
              (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
            ValFitsW w (aEnc ℓ Pt) ((fig8SmCodec ℓ Pt).R.prod R_re.σ) v →
            Fig8RMatch t v.1 →
            Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 →
            ReachExtra k v.2 ∧
            ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤
              fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) ∧
      (∀ k ≤ q, ∀ s : R_re.σ.denote, ValFitsW w (aEnc ℓ Pt) R_re.σ s → ReachExtra k s →
        ∀ b : Bool,
          WireQDom J_re Ans (sessChalQDomWhere hI n_out qPredOut)
            (wireEval R_re.finish (.cons s (.cons b .nil))))

theorem DynFig8TightExtra.mono_in {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {hWin : RAMWordWindow w}
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    {qPredIn₁ qPredIn₂ : (Fig8G Pt ℓ).Domain → Prop}
    {n_out : ℕ} {qPredOut : W.Domain → Prop}
    {R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool}
    (h : DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam hI Ans
      qPredIn₁ n_out qPredOut R_dyn)
    (hImp : ∀ t, qPredIn₂ t → qPredIn₁ t) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam hI Ans qPredIn₂
      n_out qPredOut R_dyn := by
  obtain ⟨ReachExtra, hI0, hRI, hH, hF⟩ := h.exists_extra
  exact ⟨⟨ReachExtra, hI0, hRI, fun k hk t hqin hq2 => hH k hk t hqin (hImp t hq2), hF⟩⟩

theorem sessFig8QPred_cr {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) (p : Party) :
    sessFig8QPred (Pt := Pt) ℓ n (.inr p) := by
  refine ⟨?_, trivial, trivial⟩
  dsimp only [fig8QueryFit, sessQueryMaxF8]
  have hlen : (BitCodec.encode (Sum.inr p : (Fig8G Pt ℓ).Domain)).length = 2 := by
    cases p <;> rfl
  rw [hlen]
  omega

theorem sessFsQPred_cs {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) :
    sessFsQPred (Pt := Pt) ℓ n (.inl (.inl (.inl (.inr ())))) := by
  refine ⟨?_, trivial⟩
  dsimp only [fsQueryFit, sessQueryMaxFs]
  have hlen :
      (BitCodec.encode (Sum.inl (.inl (.inl (.inr ()))) : (FsG Pt ℓ).Domain)).length = 4 := rfl
  rw [hlen]
  omega

/-! ## §1. `WireQDom`, Sentinel `SiteD` Extraction, & Zero-`maxRecDepth` `GsuppQDom` Combinators -/

section WireQDomAndGsupp

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem wireQDom_query {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (ρ : Env Γ)
    (hq : Q g (e.eval ρ)) :
    WireQDom I A Q (wireEval (.query g e : Comp O I Γ (I.cod g)) ρ) := by
  change WireQDom I A Q
    (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure)
  simp only [WireQDom, construct_query_bind]
  exact ⟨hq, fun _ _ => trivial⟩

theorem wireQDom_sample {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ) :
    WireQDom I A Q (wireEval (.sample s e : Comp O I Γ (I.smp.sTy s)) ρ) :=
  wireQDom_of_wireCoins I (I.smp.samp s (e.eval ρ))


theorem wireQDom_findML {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ xs : List α, (∀ x ∈ xs, WireQDom I A Q (p x)) → WireQDom I A Q (findML p xs)
  | [], _ => trivial
  | x :: xs, h =>
      (wireQDom_bind_iff I (p x) _).2 ⟨h x List.mem_cons_self, fun b _ => by
        cases b
        · exact wireQDom_findML p xs fun y hy => h y (List.mem_cons_of_mem _ hy)
        · exact trivial⟩

theorem wireQDom_anyML {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ xs : List α, (∀ x ∈ xs, WireQDom I A Q (p x)) → WireQDom I A Q (anyML p xs)
  | [], _ => trivial
  | x :: xs, h =>
      (wireQDom_bind_iff I (p x) _).2 ⟨h x List.mem_cons_self, fun b _ => by
        cases b
        · exact wireQDom_anyML p xs fun y hy => h y (List.mem_cons_of_mem _ hy)
        · exact trivial⟩

theorem wireQDom_mapML {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α β : Type} (f : α → OracleComp (unifSpec + wireSpec I) β) :
    ∀ xs : List α, (∀ x ∈ xs, WireQDom I A Q (f x)) → WireQDom I A Q (mapML f xs)
  | [], _ => trivial
  | x :: xs, h =>
      (wireQDom_bind_iff I (f x) _).2 ⟨h x List.mem_cons_self, fun _ _ =>
        (wireQDom_bind_iff I (mapML f xs) _).2
          ⟨wireQDom_mapML f xs fun y hy => h y (List.mem_cons_of_mem _ hy), fun _ _ => trivial⟩⟩

theorem wireQDom_consumeFirstML {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool) (mk : α → α) :
    ∀ xs : List α, (∀ x ∈ xs, WireQDom I A Q (p x)) → WireQDom I A Q (consumeFirstML p mk xs)
  | [], _ => trivial
  | x :: xs, h =>
      (wireQDom_bind_iff I (p x) _).2 ⟨h x List.mem_cons_self, fun b _ => by
        cases b
        · exact (wireQDom_bind_iff I (consumeFirstML p mk xs) _).2
            ⟨wireQDom_consumeFirstML p mk xs fun y hy => h y (List.mem_cons_of_mem _ hy),
              fun _ _ => trivial⟩
        · exact trivial⟩


/-- Lightweight 2-property certificate (`WireQDom` + `gsupp` postcondition) with **zero**
`exprFitsW`, `EnvFitsW`, or `dynX` obligations (`0` `maxRecDepth` raises on deep state products). -/
@[expose] def GsuppQDom (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {t : Ty S} (P : Env Γ → Prop) (cm : Comp O I Γ t)
    (Post : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → WireQDom I A Q (wireEval cm ρ) ∧ ∀ y ∈ gsupp I A (wireEval cm ρ), Post ρ y

theorem GsuppQDom.conseq {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} {P₁ P₂ : Env Γ → Prop} {cm : Comp O I Γ t}
    {Post₁ Post₂ : Env Γ → t.denote → Prop}
    (h : GsuppQDom A Q₁ P₁ cm Post₁)
    (hP : ∀ ρ, P₂ ρ → P₁ ρ)
    (hQ : ∀ g x, Q₁ g x → Q₂ g x)
    (hPost : ∀ ρ y, P₂ ρ → Post₁ ρ y → Post₂ ρ y) :
    GsuppQDom A Q₂ P₂ cm Post₂ := fun ρ hp =>
  let ⟨hq, hpost⟩ := h ρ (hP ρ hp)
  ⟨wireQDom_mono I hQ hq, fun y hy => hPost ρ y hp (hpost y hy)⟩

theorem GsuppQDom.ret {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Post : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) :
    GsuppQDom A Q P (.ret e) Post := fun ρ hp =>
  ⟨trivial, fun y hy => by cases mem_gsupp_pure hy; exact h ρ hp⟩

theorem GsuppQDom.bind {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {a b : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (hc : GsuppQDom A Q P c Qa)
    (hk : GsuppQDom A Q (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y)) :
    GsuppQDom A Q P (.bind c k) Qb := fun ρ hp => by
  obtain ⟨hqc, hpc⟩ := hc ρ hp
  refine ⟨(wireQDom_bind_iff I (wireEval c ρ) _).2
    ⟨hqc, fun x hx => (hk (.cons x ρ) ⟨hp, hpc x hx⟩).1⟩, fun y hy => ?_⟩
  obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
  exact (hk (.cons x ρ) ⟨hp, hpc x hx⟩).2 y hyk

theorem GsuppQDom.letE {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {a b : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ a} {k : Comp O I (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (he : ∀ ρ, P ρ → Qa ρ (e.eval ρ))
    (hk : GsuppQDom A Q (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y)) :
    GsuppQDom A Q P (.bind (.ret e) k) Qb :=
  GsuppQDom.bind (GsuppQDom.ret he) hk

theorem GsuppQDom.ite {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {Post : Env Γ → t.denote → Prop}
    (hc : GsuppQDom A Q (fun ρ => P ρ ∧ b.eval ρ = true) c Post)
    (hd : GsuppQDom A Q (fun ρ => P ρ ∧ b.eval ρ = false) d Post) :
    GsuppQDom A Q P (.ite b c d) Post := fun ρ hp => by
  dsimp only [wireEval]
  cases hb : b.eval ρ
  · exact hd ρ ⟨hp, hb⟩
  · exact hc ρ ⟨hp, hb⟩

theorem GsuppQDom.caseOpt {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    (he : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x)
    (hn : GsuppQDom A Q (fun ρ => P ρ ∧ e.eval ρ = none) n Post)
    (hs : GsuppQDom A Q (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom A Q P (.caseOpt e n s) Post := fun ρ hp => by
  dsimp only [wireEval]
  cases hx : e.eval ρ with
  | none => exact hn ρ ⟨hp, hx⟩
  | some x => exact hs (.cons x ρ) ⟨hp, he ρ x hp hx⟩

theorem GsuppQDom.caseSum {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Post : Env Γ → t.denote → Prop}
    (he : ∀ ρ, P ρ →
      (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : GsuppQDom A Q (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
      (fun ρ' z => Post (envTl ρ') z))
    (hr : GsuppQDom A Q (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
      (fun ρ' z => Post (envTl ρ') z)) :
    GsuppQDom A Q P (.caseSum e l r) Post := fun ρ hp => by
  dsimp only [wireEval]
  cases hx : e.eval ρ with
  | inl x => exact hl (.cons x ρ) ⟨hp, (he ρ hp).1 x hx⟩
  | inr y => exact hr (.cons y ρ) ⟨hp, (he ρ hp).2 y hx⟩

theorem GsuppQDom.sample {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {P : Env Γ → Prop} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    {Post : Env Γ → (I.smp.sTy s).denote → Prop}
    (h : ∀ ρ y, P ρ → y ∈ support (I.smp.samp s (e.eval ρ)) → Post ρ y) :
    GsuppQDom A Q P (.sample s e) Post := fun ρ hp =>
  ⟨wireQDom_sample s e ρ, fun y hy => h ρ y hp (gsupp_coins_subset A _ hy)⟩

theorem GsuppQDom.query {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {P : Env Γ → Prop} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {Post : Env Γ → (I.cod g).denote → Prop}
    (hq : ∀ ρ, P ρ → Q g (e.eval ρ))
    (ha : ∀ ρ y, P ρ → A g (e.eval ρ) y → Post ρ y) :
    GsuppQDom A Q P (.query g e) Post := fun ρ hp =>
  ⟨wireQDom_query g e ρ (hq ρ hp),
    fun y hy => ha ρ y hp (gsupp_query_inr_subset A g (e.eval ρ) hy)⟩

theorem GsuppQDom.renameM {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ Δ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {c : Comp O I Γ t} {Post : Env Γ → t.denote → Prop} {Post' : Env Δ → t.denote → Prop}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (pull : Env Δ → Env Γ)
    (hpull : ∀ (ρ' : Env Δ) ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (pull ρ').get v)
    (hc : GsuppQDom A Q P c Post)
    (hP : ∀ ρ', P' ρ' → P (pull ρ'))
    (hPost : ∀ ρ' y, P' ρ' → Post (pull ρ') y → Post' ρ' y) :
    GsuppQDom A Q P' (c.renameM ξ) Post' := fun ρ' hp' => by
  rw [wireEval_renameM c ξ (pull ρ') ρ' (hpull ρ')]
  obtain ⟨hq, hpost⟩ := hc (pull ρ') (hP ρ' hp')
  exact ⟨hq, fun y hy => hPost ρ' y hp' (hpost y hy)⟩


end WireQDomAndGsupp

/-! ### Unconditional `sessChalQDomWhere` Discharges for `CkaG` (`516`) & `PrngG` (`1024`) -/

theorem ckaToQ_encode_le_516 (ℓ : ℕ) {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (g : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g).denote) :
    (BitCodec.encode (ckaToQ ℓ Pt g x)).length ≤ 516 := by
  have hpLen : ∀ b : Party, (BitCodec.encode b).length = 1 := by rintro (_ | _) <;> rfl
  cases g with
  | send =>
      dsimp only [ckaToQ]
      rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len, hpLen]
      omega
  | sendBad =>
      dsimp only [ckaToQ]
      rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len,
        encode_prod_len, hpLen, encode_bitvec_len]
      omega
  | chall =>
      dsimp only [ckaToQ]
      rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len, hpLen]
      omega
  | receive =>
      dsimp only [ckaToQ]
      rw [encode_sum_inl_len, encode_sum_inr_len, hpLen]
      omega
  | corr =>
      dsimp only [ckaToQ]
      rw [encode_sum_inr_len, hpLen]
      omega

theorem sessChalQDomWhere_true_of_cka {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt)).dom g).denote) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (ckaWireBij ℓ Pt) 516 (fun _ => True) g x := by
  rcases g with _ | (_ | g₀)
  · exact trivial
  · exact trivial
  · exact ⟨ckaToQ_encode_le_516 ℓ g₀ x, trivial⟩

theorem wireQDom_cka_uncond {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)))
    {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))) α) :
    WireQDom (reSampI
        (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)) Ans
      (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (ckaWireBij ℓ Pt) 516 (fun _ => True)) oa :=
  wireQDom_mono
    (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))
    (fun g x _ => sessChalQDomWhere_true_of_cka g x)
    (wireQDom_true
      (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)) oa)

theorem prngToQ_encode_le_1024 (ℓ : ℕ) {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (g : PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g).denote) :
    (BitCodec.encode (prngToQ ℓ Pt g x)).length ≤ 1024 := by
  cases g with
  | process =>
      dsimp only [prngToQ]
      rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len]
      have hx := encode_opt_pt_len_le hPt x
      omega
  | challPrng =>
      dsimp only [prngToQ]
      rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len]
      have hx := encode_opt_pt_len_le hPt x
      omega
  | challPrf =>
      dsimp only [prngToQ]
      rw [encode_sum_inl_len, encode_sum_inr_len]
      have hx := hPt x
      omega
  | corr =>
      cases x
      dsimp only [prngToQ]
      rw [encode_sum_inr_len, encode_unit_length]
      omega

theorem sessChalQDomWhere_true_of_prng {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt)).dom g).denote) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (prngWireBij ℓ Pt) 1024 (fun _ => True) g x := by
  rcases g with _ | (_ | g₀)
  · exact trivial
  · exact trivial
  · exact ⟨prngToQ_encode_le_1024 ℓ hPt g₀ x, trivial⟩

theorem wireQDom_prng_uncond {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)))
    {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))) α) :
    WireQDom (reSampI
        (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)) Ans
      (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (prngWireBij ℓ Pt) 1024 (fun _ => True)) oa :=
  wireQDom_mono
    (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))
    (fun g x _ => sessChalQDomWhere_true_of_prng hPt g x)
    (wireQDom_true
      (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)) oa)

/-! ## §2. Tight Per-Arm `fig8AnsCap` Bit-Length Bridges -/

theorem fig8AnsCap_ge_pow25 (ℓ q n : ℕ) (g : SMTag) : 2 ^ 25 ≤ fig8AnsCap ℓ q n g := by
  have h25 : (2 ^ 25 : ℕ) = 33554432 := rfl
  have h28 : (2 ^ 28 : ℕ) = 268435456 := rfl
  cases g <;> dsimp only [fig8AnsCap] <;> omega

theorem fig8SmRTSer_inl_none_le_ansCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (w q n : ℕ) (t : (Fig8G Pt ℓ).Domain) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl none)).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8SmRTSer_bits_inl_none]
  have h := fig8AnsCap_ge_pow25 ℓ q n (fig8OfQ ℓ Pt t).1
  simp only [List.length_cons, List.length_nil]
  omega

theorem fig8SmRTSer_inr_inl_none_le_ansCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (w q n : ℕ) (t : (Fig8G Pt ℓ).Domain) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl none))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8SmRTSer_bits_arm1]
  have h1 : (BitCodec.encode (Option.map
      (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
        fun (pv, m) => (lpubOfV pv, m)) none)).length = 1 := rfl
  have h := fig8AnsCap_ge_pow25 ℓ q n (fig8OfQ ℓ Pt t).1
  rw [h1]
  omega

theorem fig8SmRTSer_inr_inr_none_le_ansCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (w q n : ℕ) (t : (Fig8G Pt ℓ).Domain) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr none))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8SmRTSer_bits_arm2]
  have h1 : (BitCodec.encode (Option.map
      (ReductionDsl.fig8StOfV (ℓ := ℓ) (Pt := Pt)) none)).length = 1 := rfl
  have h := fig8AnsCap_ge_pow25 ℓ q n (fig8OfQ ℓ Pt t).1
  rw [h1]
  omega

theorem fig8AnsCap_of_match_arm0 {ℓ q n : ℕ} {Pt : Type} [SampleableType Pt]
    {t : (Fig8G Pt ℓ).Domain} {hc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hm : Fig8RMatch t (.inl (some hc))) :
    fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 = 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
  rcases hm with h | h | h | hm'
  · cases h
  · cases h
  · cases h
  · rcases t with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | _) | _) | _
    · rfl
    · rfl
    · exact False.elim hm'
    · exact False.elim hm'
    · exact False.elim hm'

theorem fig8AnsCap_of_match_arm1 {ℓ q n : ℕ} {Pt : Type} [SampleableType Pt]
    {t : (Fig8G Pt ℓ).Domain}
    {rr : (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote}
    (hm : Fig8RMatch t (.inr (.inl (some rr)))) :
    fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 = 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
  rcases hm with h | h | h | hm'
  · cases h
  · cases h
  · cases h
  · rcases t with (((_ | _) | ⟨_, _⟩) | ⟨_, _⟩) | _
    · exact False.elim hm'
    · exact False.elim hm'
    · rfl
    · rfl
    · exact False.elim hm'

theorem fig8AnsCap_of_match_arm2 {ℓ q n : ℕ} {Pt : Type} [SampleableType Pt]
    {t : (Fig8G Pt ℓ).Domain} {st : CPS ℓ Pt}
    (hm : Fig8RMatch t (.inr (.inr (some st)))) :
    fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 = 2 ^ 28 * (q + 2) := by
  rcases hm with h | h | h | hm'
  · cases h
  · cases h
  · cases h
  · rcases t with (((_ | _) | _) | _) | _
    · exact False.elim hm'
    · exact False.elim hm'
    · exact False.elim hm'
    · exact False.elim hm'
    · rfl

/-- Tight arm 0 (`fig8AnsCap = 48 * ℓ + 2 ^ 25 + 2 ^ 16`) from `|encode (lctOfV lc)| ≤ 48 * ℓ + 2 ^ 25`
(`fsAnsCap .tr`) and `ValFitsW w` (`w ≤ 192`). -/
theorem fig8TightArm0_of_lct {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {t : (Fig8G Pt ℓ).Domain} {hc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hm : Fig8RMatch t (.inl (some hc)))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) hc)
    (hlct : (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) hc.2)).length ≤ 48 * ℓ + 2 ^ 25) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some hc))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8AnsCap_of_match_arm0 hm]
  rcases hc with ⟨⟨ep, t?⟩, lc⟩
  dsimp only at hlct
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hep192 : ep < 2 ^ 192 := lt_of_lt_of_le hvf.1.1 hpow
  have harm0 := fig8SmRTSer_bits_arm0_some_le_of_lct (ℓ := ℓ) w t? hep192 hPt hlct
  have h16 : (2 ^ 16 : ℕ) = 65536 := rfl
  omega

/-- Tight arm 0 (`fig8AnsCap = 48 * ℓ + 2 ^ 25 + 2 ^ 16`) from local `fsSendExpr` byte cap
`ct.length ≤ sessOpByteCap ℓ` and `ValFitsW w` (`w ≤ 192`). -/
theorem fig8TightArm0_of_valFitsW {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {t : (Fig8G Pt ℓ).Domain} {hc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hm : Fig8RMatch t (.inl (some hc)))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) hc)
    (hlen : hc.2.2.1.1.length ≤ sessOpByteCap ℓ) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some hc))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  refine fig8TightArm0_of_lct hw192 hPt hm hvf ?_
  rcases hc with ⟨⟨ep, t?⟩, ⟨idx, ⟨ct, tag⟩, salt⟩⟩
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hidxBits : (BitCodec.encode idx).length ≤ 388 :=
    encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hvf.2.1 hpow)
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  dsimp only at hlen ⊢
  rw [hbc] at hlen
  rw [encode_lctOfV_len_eq]
  have h25 : (2 ^ 25 : ℕ) = 33554432 := rfl
  omega

/-- Tight arm 1 (`fig8AnsCap = 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16`) from the `FsMsg40OK`-style
public-header payload bound `9 * pq.length + 9 * optBytesLen addr? ≤ 2 * n + 40 * ℓ + 2 ^ 25` and
`ValFitsW w` (`w ≤ 192`). -/
theorem fig8TightArm1_of_msg40 {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw192 : w ≤ 192)
    {t : (Fig8G Pt ℓ).Domain} {rr : CRR ℓ Pt}
    (hm : Fig8RMatch t (.inr (.inl (some rr))))
    (hvf : ValFitsW w (aEnc ℓ Pt) (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)) rr)
    (hmsg : ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' →
      9 * m'.1.2.1.length + 9 * optBytesLen m'.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8AnsCap_of_match_arm1 hm]
  have h16 : (2 ^ 16 : ℕ) = 65536 := rfl
  rcases rr with ⟨⟩ | ⟨ep, idx, mo⟩
  · rw [fig8SmRTSer_bits_arm1]
    have hrej : (BitCodec.encode (Option.map
        (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
          fun (pv, m) => (lpubOfV pv, m)) (some (.inl ())))).length = 2 := rfl
    rw [hrej]
    omega
  · have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    have hepBits : (BitCodec.encode ep).length ≤ 388 :=
      encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hvf.1 hpow)
    have hidxBits : (BitCodec.encode idx).length ≤ 388 :=
      encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hvf.2.1 hpow)
    cases mo with
    | none =>
        rw [fig8SmRTSer_bits_arm1]
        change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
    | some m' =>
        rcases m' with ⟨⟨pn, pq, salt, addr?⟩, pl⟩
        have hsum := hmsg ep idx _ _ rfl rfl
        rw [fig8SmRTSer_bits_arm1]
        change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++
            (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (salt, addr?)))) ++
              BitCodec.encode pl))))).length ≤ _
        simp only [List.length_cons, List.length_append]
        rw [encode_lpubOfV_len_eq, encode_plain_len]
        cases addr? with
        | none => dsimp only [optBytesLen] at hsum ⊢; omega
        | some ad => dsimp only [optBytesLen] at hsum ⊢; omega

/-- Tight arm 1 (`fig8AnsCap = 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16`) from local `fsRecvExpr` bound
`pq.length + optBytesLen addr? ≤ sessQueryMaxF8 ℓ n / 9 + 8` and `ValFitsW w` (`w ≤ 192`). -/
theorem fig8TightArm1_of_valFitsW {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw192 : w ≤ 192)
    {t : (Fig8G Pt ℓ).Domain} {rr : CRR ℓ Pt}
    (hm : Fig8RMatch t (.inr (.inl (some rr))))
    (hvf : ValFitsW w (aEnc ℓ Pt) (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)) rr)
    (hmsg : ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' →
      m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  refine fig8TightArm1_of_msg40 hw192 hm hvf fun ep idx mo m' hrr hmo => ?_
  have hs := hmsg ep idx mo m' hrr hmo
  have hwlen : 9 * (sessQueryMaxF8 ℓ n / 9) ≤ 2 * n + 36 * ℓ + 2 ^ 22 :=
    Nat.mul_div_le (sessQueryMaxF8 ℓ n) 9
  have h22 : (2 ^ 22 : ℕ) = 4194304 := rfl
  have h25 : (2 ^ 25 : ℕ) = 33554432 := rfl
  omega

/-- Tight arm 2 (`fig8AnsCap = 2 ^ 28 * (q + 2)`) from `ValFitsW w` (`w ≤ 192`), `tc ≤ q`, and
`vrCostSum ≤ q * maxForwardJumps`. -/
theorem fig8TightArm2_of_valFitsW {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {t : (Fig8G Pt ℓ).Domain} {st : CPS ℓ Pt}
    (hm : Fig8RMatch t (.inr (.inr (some st))))
    (hvf : ValFitsW w (aEnc ℓ Pt)
      (.prod .bool (.prod (.base .bv256) (.prod (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt)))
        (.prod (.tbl (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))))
          (.prod (ckaStT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt (.base .pt)) .nat)))))) st)
    (htc : st.2.2.2.2.2.2 ≤ q)
    (hsk : vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
      st.2.2.2.2.2.2 st.2.2.2.1 ≤ q * maxForwardJumps) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some st)))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8AnsCap_of_match_arm2 hm]
  change Bool × BitVec 256 × Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
    (ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) ×
    (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ at st
  rcases st with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
  have htc' : (tc : ℕ) ≤ q := htc
  have hsk' : vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
      tc vrTbl ≤ q * maxForwardJumps := hsk
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have htcFit : Fits w tc := hvf.2.2.2.2.2.2
  have htcBits : (BitCodec.encode tc).length ≤ 388 :=
    encode_nat_len_le_of_lt_pow (lt_of_lt_of_le htcFit hpow)
  have hvsLen : (BitCodec.encode (vs?.map fsSendStOfV)).length ≤ 645 := by
    cases vs? with
    | none => rw [Option.map_none, encode_option_none_len]; omega
    | some ss =>
        rcases ss with ⟨ck, idx⟩
        have hidxFit : Fits w idx := hvf.2.2.1.2
        have hi := encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hidxFit hpow)
        rw [Option.map_some, encode_option_some_len, encode_fsSendStOfV_len_eq]
        omega
  have hvrTblFit := hvf.2.2.2.1
  have hvrLen : (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map
      (Option.map fsRecvStOfV))).length ≤
      1 + 647 * (tc + 1) +
        645 * vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
          tc vrTbl := by
    rw [encode_optRecv_list_len_eq]
    have haux : ∀ ks : List ℕ, (∀ j ∈ ks, j ≤ tc) →
        (((ks.map vrTbl).map (Option.map fsRecvStOfV)).map
            fun o => 1 + (BitCodec.encode o).length).sum ≤
          647 * ks.length +
            645 * (ks.map fun e => match vrTbl e with
              | none => 0
              | some r => r.2.2.length).sum := by
      intro ks hks
      induction ks with
      | nil => simp
      | cons j tl ih =>
          have htl := ih (fun x hx => hks x (List.mem_cons_of_mem _ hx))
          have hjFit : Fits w j := lt_of_le_of_lt (hks j List.mem_cons_self) htcFit
          have hjVf : ValFitsW w (aEnc ℓ Pt) (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) (vrTbl j) :=
            hvrTblFit j hjFit
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          cases hget : vrTbl j with
          | none =>
              simp only [Option.map_none]
              rw [encode_option_none_len]
              omega
          | some rs =>
              rcases rs with ⟨rck, ri, sk⟩
              rw [hget] at hjVf
              have hri192 : ri < 2 ^ 192 := lt_of_lt_of_le hjVf.2.1 hpow
              have hsk192 : ∀ e ∈ sk, e.1 < 2 ^ 192 := fun e he =>
                lt_of_lt_of_le (hjVf.2.2.2 e he).1 hpow
              have hrec := encode_fsRecvStOfV_len_le (ℓ := ℓ) (Pt := Pt) rck ri sk hri192 hsk192
              simp only [Option.map_some]
              rw [encode_option_some_len]
              omega
    have h := haux (List.range (tc + 1)) (fun j hj => by rw [List.mem_range] at hj; omega)
    have hvceq : ((List.range (tc + 1)).map fun e => match vrTbl e with
        | none => 0
        | some r => r.2.2.length).sum =
      vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) tc vrTbl := by
      unfold vrCostSum
      congr 1; refine List.map_congr_left fun e _ => ?_; cases vrTbl e <;> rfl
    rw [List.length_range, hvceq] at h
    omega
  have hcka : (BitCodec.encode (ckaStOfV γv)).length ≤ 513 :=
    (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num)
  have hcur : (BitCodec.encode cur?).length ≤ 513 := encode_opt_pt_len_le hPt cur?
  have hmf : maxForwardJumps = 25000 := rfl
  rw [hmf] at hsk'
  rw [fig8SmRTSer_bits_arm2_some_eq]
  have h1 : 647 * (tc + 1) ≤ 647 * (q + 1) := Nat.mul_le_mul_left 647 (Nat.add_le_add_right htc' 1)
  have h2 := Nat.mul_le_mul_left 645 hsk'
  have h28 : (2 ^ 28 : ℕ) = 268435456 := rfl
  omega

/-! ## §3. Static `IdFig8TightExtra`, Zero-Walk `DynSinglePair` Transfer, & `DynSinglePair` Witnesses -/

attribute [local irreducible] sessReSampFn

/-- Direct phase-level constructor for `DynFig8TightExtra` on `⟨σ, c_init, hdl, fin⟩` expressed in
terms of `σ` and `liftReC` (so `sessReSampFn` is never unfolded during `reSampR` projection
comparison). -/
theorem dynFig8TightExtra_mk {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (qPredIn : (Fig8G Pt ℓ).Domain → Prop)
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    {σ : Ty (atomicSig ℓ Pt)}
    {c_init : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [dynInTy .unit] (.prod .unit σ)}
    {hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [σ, (fig8SmCodec ℓ Pt).Q] (.prod (fig8SmCodec ℓ Pt).R σ)}
    {fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [σ, .bool] .bool}
    (ReachExtra : ℕ → σ.denote → Prop)
    (hQI : WireQDom
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      Ans (sessChalQDomWhere hI n_out qPredOut)
      (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) c_init)
        (.cons ((idA, idB), ()) .nil)))
    (hRI : ∀ v ∈ gsupp
        (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
        Ans
        (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) c_init)
          (.cons ((idA, idB), ()) .nil)),
      ReachExtra q v.2)
    (hH : ∀ k < q, ∀ t : (Fig8G Pt ℓ).Domain, fig8QinOf Pt ℓ w n t → qPredIn t →
      ∀ s : σ.denote, ValFitsW w (aEnc ℓ Pt) σ s → ReachExtra (k + 1) s →
        WireQDom
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
            (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
          Ans (sessChalQDomWhere hI n_out qPredOut)
          (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) hdl)
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
        ∀ v ∈ gsupp
            (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
            Ans
            (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) hdl)
              (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          ValFitsW w (aEnc ℓ Pt) ((fig8SmCodec ℓ Pt).R.prod σ) v →
          Fig8RMatch t v.1 →
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 →
          ReachExtra k v.2 ∧
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤
            fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)
    (hF : ∀ k ≤ q, ∀ s : σ.denote, ValFitsW w (aEnc ℓ Pt) σ s → ReachExtra k s →
      ∀ b : Bool,
        WireQDom
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
            (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
          Ans (sessChalQDomWhere hI n_out qPredOut)
          (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) fin)
            (.cons s (.cons b .nil)))) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam hI Ans qPredIn
      n_out qPredOut ⟨σ, c_init, hdl, fin⟩ :=
  ⟨⟨ReachExtra, hQI, hRI, hH, hF⟩⟩

/-- Static `.unit`-input counterpart of `DynFig8TightExtra` on `R_id` (phrased directly over
`R_id.σ` and `liftReC` for zero-walk `DynSinglePair` transfer). -/
structure IdFig8TightExtra {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (qPredIn : (Fig8G Pt ℓ).Domain → Prop)
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool) : Prop where
  exists_extra :
    ∃ ReachExtra : ℕ → R_id.σ.denote → Prop,
      WireQDom
        (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
        Ans (sessChalQDomWhere hI n_out qPredOut)
        (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) R_id.init)
          (.cons () .nil)) ∧
      (∀ v ∈ gsupp
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
            (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
          Ans
          (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) R_id.init)
            (.cons () .nil)),
        ReachExtra q v.2) ∧
      (∀ k < q, ∀ t : (Fig8G Pt ℓ).Domain, fig8QinOf Pt ℓ w n t → qPredIn t →
        ∀ s : R_id.σ.denote, ValFitsW w (aEnc ℓ Pt) R_id.σ s → ReachExtra (k + 1) s →
          WireQDom
            (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
            Ans (sessChalQDomWhere hI n_out qPredOut)
            (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) R_id.handle)
              (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
          ∀ v ∈ gsupp
              (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
                (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
              Ans
              (wireEval
                (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) R_id.handle)
                (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
            ValFitsW w (aEnc ℓ Pt) ((fig8SmCodec ℓ Pt).R.prod R_id.σ) v →
            Fig8RMatch t v.1 →
            Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 →
            ReachExtra k v.2 ∧
            ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤
              fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) ∧
      (∀ k ≤ q, ∀ s : R_id.σ.denote, ValFitsW w (aEnc ℓ Pt) R_id.σ s → ReachExtra k s →
        ∀ b : Bool,
          WireQDom
            (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
            Ans (sessChalQDomWhere hI n_out qPredOut)
            (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) R_id.finish)
              (.cons s (.cons b .nil))))

theorem idFig8TightExtra_mk {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (qPredIn : (Fig8G Pt ℓ).Domain → Prop)
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    {σ : Ty (atomicSig ℓ Pt)}
    {c_init : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [.unit] (.prod .unit σ)}
    {hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [σ, (fig8SmCodec ℓ Pt).Q] (.prod (fig8SmCodec ℓ Pt).R σ)}
    {fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [σ, .bool] .bool}
    (ReachExtra : ℕ → σ.denote → Prop)
    (hQI : WireQDom
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      Ans (sessChalQDomWhere hI n_out qPredOut)
      (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) c_init)
        (.cons () .nil)))
    (hRI : ∀ v ∈ gsupp
        (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
        Ans
        (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) c_init)
          (.cons () .nil)),
      ReachExtra q v.2)
    (hH : ∀ k < q, ∀ t : (Fig8G Pt ℓ).Domain, fig8QinOf Pt ℓ w n t → qPredIn t →
      ∀ s : σ.denote, ValFitsW w (aEnc ℓ Pt) σ s → ReachExtra (k + 1) s →
        WireQDom
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
            (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
          Ans (sessChalQDomWhere hI n_out qPredOut)
          (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) hdl)
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
        ∀ v ∈ gsupp
            (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
            Ans
            (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) hdl)
              (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          ValFitsW w (aEnc ℓ Pt) ((fig8SmCodec ℓ Pt).R.prod σ) v →
          Fig8RMatch t v.1 →
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 →
          ReachExtra k v.2 ∧
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤
            fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)
    (hF : ∀ k ≤ q, ∀ s : σ.denote, ValFitsW w (aEnc ℓ Pt) σ s → ReachExtra k s →
      ∀ b : Bool,
        WireQDom
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
            (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
          Ans (sessChalQDomWhere hI n_out qPredOut)
          (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) fin)
            (.cons s (.cons b .nil)))) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn
      n_out qPredOut ⟨σ, c_init, hdl, fin⟩ :=
  ⟨⟨ReachExtra, hQI, hRI, hH, hF⟩⟩

section IdTightExtraHelpers

abbrev SReI (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) :=
  reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)

theorem IdFig8TightExtra.of_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {hWin : RAMWordWindow w}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I}
    {Ans : AnsPred (SReI ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))}
    {qPredIn : (Fig8G Pt ℓ).Domain → Prop}
    {n_out : ℕ} {qPredOut : W.Domain → Prop}
    {R₁ R₂ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hEq : R₁ = R₂)
    (h : IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn n_out
      qPredOut R₂) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn n_out
      qPredOut R₁ :=
  hEq ▸ h

theorem DynFig8TightExtra.of_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {hWin : RAMWordWindow w}
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I}
    {Ans : AnsPred (SReI ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))}
    {qPredIn : (Fig8G Pt ℓ).Domain → Prop}
    {n_out : ℕ} {qPredOut : W.Domain → Prop}
    {R₁ R₂ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool}
    (hEq : R₁ = R₂)
    (h : DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam hI Ans
      qPredIn n_out qPredOut R₂) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam hI Ans
      qPredIn n_out qPredOut R₁ :=
  hEq ▸ h

private theorem wireEval_liftReC_ret {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.LiftQFree (W := W)
      C K Dh encPt encT decT lam e)
    (ρ : Env Γ) :
    wireEval (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) ρ =
      (pure (e.eval ρ) : OracleComp (unifSpec + wireSpec
        (SReI ℓ Pt W C K Dh encPt encT decT lam I w hw0)) t.denote) := by
  rw [Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.liftReC_ret_of_qFree
    C K Dh encPt encT decT lam I hw0 e hq]
  dsimp only [wireEval]
  rw [Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.liftReX_eval]

theorem IdFig8TightExtra.of_dummyRed_inlNone {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (SReI ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
    (qPredIn : (Fig8G Pt ℓ).Domain → Prop)
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (outB : Bool) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn n_out
      qPredOut
      (dummyRed (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := withAtomicSmp I)
        (G := Fig8G Pt ℓ) (C := fig8SmCodec ℓ Pt) (rIn := .unit) (aIn := .unit) (aOut := .bool)
        (out := .bool) .unit (.inl .none) (.bool outB)) := by
  have hDummyEq :
      dummyRed (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := withAtomicSmp I)
        (G := Fig8G Pt ℓ) (C := fig8SmCodec ℓ Pt) (rIn := .unit) (aIn := .unit) (aOut := .bool)
        (out := .bool) .unit (.inl .none) (.bool outB) =
      ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool outB)⟩ := rfl
  have hInitEq := wireEval_liftReC_ret C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
    (.pair .unit .unit : Expr _ [.unit] (.prod .unit .unit)) rfl (.cons () .nil)
  refine IdFig8TightExtra.of_eq hDummyEq
    (idFig8TightExtra_mk hWin C K Dh encPt encT decT lam hI Ans qPredIn n_out qPredOut
      (fun _ _ => True) (hInitEq ▸ trivial) (fun _ _ => trivial) ?_ ?_)
  · intro _ _ t _ _ s _ _
    have hHdlEq := wireEval_liftReC_ret C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
      (.pair (.inl .none) .unit :
        Expr _ [.unit, (fig8SmCodec ℓ Pt).Q] (.prod (fig8SmCodec ℓ Pt).R .unit))
      rfl (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
    refine ⟨hHdlEq ▸ trivial, fun v hv _ _ _ => ⟨trivial, ?_⟩⟩
    have hv' : v ∈ gsupp _ Ans (pure (Sum.inl none, ())) := hHdlEq ▸ hv
    rw [mem_gsupp_pure hv']
    exact fig8SmRTSer_inl_none_le_ansCap w q n t
  · intro _ _ s _ _ b
    have hFinEq := wireEval_liftReC_ret C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
      (.bool outB : Expr _ [.unit, .bool] .bool) rfl (.cons s (.cons b .nil))
    exact hFinEq ▸ trivial

attribute [local irreducible] WireQDom gsupp

theorem IdFig8TightExtra.of_dummyFig8SmRed {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (SReI ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
    (qPredIn : (Fig8G Pt ℓ).Domain → Prop)
    (n_out : ℕ) (qPredOut : W.Domain → Prop) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn n_out
      qPredOut (dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I)) :=
  IdFig8TightExtra.of_dummyRed_inlNone hWin C K Dh encPt encT decT lam hI Ans qPredIn n_out
    qPredOut false

theorem IdFig8TightExtra.guardRed {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {hWin : RAMWordWindow w}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I}
    {Ans : AnsPred (SReI ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))}
    {qPredIn : (Fig8G Pt ℓ).Domain → Prop}
    {n_out : ℕ} {qPredOut : W.Domain → Prop}
    (P : Prop) [Decidable P]
    (outB : Bool)
    {R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hR : P → IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn
      n_out qPredOut R) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn n_out
      qPredOut (guardRed P R .unit (.inl .none) (.bool outB)) := by
  unfold Computational.Proofs.ReductionDsl.MacroLift.guardRed
  split_ifs with hP
  · exact hR hP
  · exact IdFig8TightExtra.of_dummyRed_inlNone hWin C K Dh encPt encT decT lam hI Ans qPredIn
      n_out qPredOut outB

/-- **Zero-walk `DynSinglePair → DynFig8TightExtra` transfer**: lifts any static
`IdFig8TightExtra` certificate on `R_id` directly to `dynFig8SingleRed R_def` at `((idA, idB), ())`. -/
theorem DynSinglePair.to_dynFig8TightExtra {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {hWin : RAMWordWindow w}
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I}
    {Ans : AnsPred (SReI ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))}
    {qPredIn : (Fig8G Pt ℓ).Domain → Prop}
    {n_out : ℕ} {qPredOut : W.Domain → Prop}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id)
    (hId : IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn
      n_out qPredOut R_id) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam hI Ans qPredIn
      n_out qPredOut (dynFig8SingleRed R_def) := by
  have hw0 := pos_of_ramWordWindow hWin
  cases hp with
  | splitTail σ tail hdl fin =>
      obtain ⟨ReachExtra, hQI, hRI, hH, hF⟩ := hId.exists_extra
      have hDynEq :
          dynFig8SingleRed
            ⟨σ, .bind (.ret (.pair .unit
              (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)
                (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)))) tail, hdl, fin⟩ =
          ⟨σ, .bind (.ret (.pair .unit (.fst .v0)))
            (.bind (.ret .unit) (tail.renameM (auxTailRen (c := dynInTy .unit)))), hdl, fin⟩ := rfl
      have hRenEq := liftReC_renameM C K Dh encPt encT decT lam I hw0 (auxTailRen (c := dynInTy .unit)) tail
      have hcDynRe : liftReC C K Dh encPt encT decT lam I hw0
          (.bind (.ret (.pair .unit (.fst .v0)))
            (.bind (.ret .unit) (tail.renameM (auxTailRen (c := dynInTy .unit))))) =
          .bind (.ret (.pair .unit (.fst .v0)))
            (.bind (.ret .unit)
              ((liftReC C K Dh encPt encT decT lam I hw0 tail).renameM (auxTailRen (c := dynInTy .unit)))) :=
        congrArg (fun k => Comp.bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit) k)) hRenEq
      have hcIdRe : liftReC C K Dh encPt encT decT lam I hw0
          (.bind (.ret (.pair .unit
            (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
              (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail) =
          .bind (.ret (.pair .unit
            (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
              (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB))))
            (liftReC C K Dh encPt encT decT lam I hw0 tail) := rfl
      have heA := sessIdKeyLitExpr_eval ℓ (Pt := Pt) C K Dh encPt encT decT lam idA (.cons () .nil)
      have heB := sessIdKeyLitExpr_eval ℓ (Pt := Pt) C K Dh encPt encT decT lam idB (.cons () .nil)
      have hWireInit : wireEval
          (liftReC C K Dh encPt encT decT lam I hw0
            (.bind (.ret (.pair .unit (.fst .v0)))
              (.bind (.ret .unit) (tail.renameM (auxTailRen (c := dynInTy .unit))))))
          (.cons ((idA, idB), ()) .nil) =
          wireEval
            (liftReC C K Dh encPt encT decT lam I hw0
              (.bind (.ret (.pair .unit
                (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
                  (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail))
            (.cons () .nil) := by
        rw [hcDynRe, hcIdRe]
        simp only [wireEval, Expr.eval, Expr.v0, heA, heB, pure_bind]
        exact wireEval_renameM (liftReC C K Dh encPt encT decT lam I hw0 tail)
          (auxTailRen (c := dynInTy .unit))
          (.cons ((), (idA, idB)) (.cons () .nil))
          (.cons () (.cons ((), (idA, idB)) (.cons ((idA, idB), ()) .nil))) (auxPull_get _)
      exact DynFig8TightExtra.of_eq hDynEq
        (dynFig8TightExtra_mk hWin C K idA idB Dh encPt encT decT lam hI Ans qPredIn n_out qPredOut
          ReachExtra (hWireInit.symm ▸ hQI) (fun v hv => hRI v (hWireInit ▸ hv)) hH hF)
  | dummyRet hdl fin _ _ =>
      obtain ⟨ReachExtra, hQI, hRI, hH, hF⟩ := hId.exists_extra
      have hDynEq :
          dynFig8SingleRed ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩ =
          ⟨.unit, .bind (.ret (.snd .v0)) (.ret (.pair .unit .unit)), hdl, fin⟩ := rfl
      have hWireInit : wireEval
          (liftReC C K Dh encPt encT decT lam I hw0
            (.bind (.ret (.snd .v0)) (.ret (.pair .unit .unit)) :
              Comp _ _ [dynInTy .unit] (.prod .unit .unit)))
          (.cons ((idA, idB), ()) .nil) =
          wireEval
            (liftReC C K Dh encPt encT decT lam I hw0
              (.ret (.pair .unit .unit) : Comp _ _ [.unit] (.prod .unit .unit)))
            (.cons () .nil) := by
        change wireEval (.bind (.ret (.snd .v0)) (.ret (.pair .unit .unit)) :
            Comp _ _ [dynInTy .unit] (.prod .unit .unit)) (.cons ((idA, idB), ()) .nil) =
          wireEval (.ret (.pair .unit .unit) : Comp _ _ [.unit] (.prod .unit .unit)) (.cons () .nil)
        dsimp only [wireEval, Expr.eval, Expr.v0]
        rw [pure_bind]
      exact DynFig8TightExtra.of_eq hDynEq
        (dynFig8TightExtra_mk hWin C K idA idB Dh encPt encT decT lam hI Ans qPredIn n_out qPredOut
          ReachExtra (hWireInit.symm ▸ hQI) (fun v hv => hRI v (hWireInit ▸ hv)) hH hF)

end IdTightExtraHelpers

/-! ### Self-Contained `DynSinglePair` Witnesses for `#42–#46` & `#48–#49` -/

section DynSinglePairs

abbrev dynSinglePair_redCKAAuth :=
  @Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles.dynSinglePair_redCKAAuth
abbrev dynSinglePair_redCKAPriv :=
  @Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles.dynSinglePair_redCKAPriv
abbrev dynSinglePair_redCKAPrivU :=
  @Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles.dynSinglePair_redCKAPrivU
abbrev dynSinglePair_redPRNGAuth :=
  @Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles.dynSinglePair_redPRNGAuth
abbrev dynSinglePair_redPRNGPriv :=
  @Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles.dynSinglePair_redPRNGPriv
abbrev dynSinglePair_redFSPriv :=
  @Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles.dynSinglePair_redFSPriv
abbrev dynSinglePair_redFSPrivCoin :=
  @Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles.dynSinglePair_redFSPrivCoin

end DynSinglePairs

end Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs
