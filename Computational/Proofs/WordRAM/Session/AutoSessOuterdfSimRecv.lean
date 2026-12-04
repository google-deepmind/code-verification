/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub  -- proof-setup: allow-public-import findRevHonestIdxE, b64Take48ToB32E, listNthOptB, kemTrackDeliverAtomicE, and kemOnDeliverPostAtomicE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux  -- proof-setup: allow-public-import PolyPrimQuerySuite and shared SessOK combinators
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit  -- proof-setup: allow-public-import kemTrackT appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto  -- proof-setup: allow-public-import injOKAtomicE and isZeroPtOptAtomicE appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept  -- proof-setup: allow-public-import fsReceiveAtomicE, fig8ReceiveAtomicE, keptRecvAtomicE, and sentEvalAtomicE appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost  -- proof-setup: allow-public-import ghostChainT, keptT, and simFullT appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State  -- proof-setup: allow-public-import findChainIdxE, getChainDE, and mAcceptE appear in exported signatures
import Computational.Proofs.ReductionDsl.CostAlg.Work
public import Computational.Proofs.ReductionDsl.Fig8Atomic  -- proof-setup: allow-public-import aeadDecExpr and fsRecvExpr appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift
import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
public import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift  -- proof-setup: allow-public-import optPtBitsLe, ptEncTag, pureOpSite, and symTag appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ProtoLen  -- proof-setup: allow-public-import optBytesLen appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReE appears in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Target-Polymorphic Receive, Crypto/Kept, & Braid Delivery Witness `SessOK` Engine (`AutoSessOuterdfSimRecv`)

**Not trusted.** Shared target-polymorphic `{ιW} {W} {I}` `SessOK` certificates for ghost-chain,
mirror, crypto/curve, `fsReceiveAtomicE`, `fig8ReceiveAtomicE`, `keptRecvAtomicE`, `keptEvalAtomicE`,
`sentEvalAtomicE`, and SPQR braid delivery witness ASTs shared by `#51` (`simFig8`) and `#52`
(`simDeliverForge`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.SM (boolEq healedByE maxAccGet maxAccSet maxN minN orE otherE pGet pSet posEpoch
  posEq posIdx posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes toU8 vecU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits natToBits)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPtEncOp AtomicPureOp AtomicSort
  AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Comp Env Expr IdKey Iface Ops PK PlainT PtT Sig
  Ty U32 U64 U8 Var atomicCurveCheckOps atomicFig8Ops atomicGroupOps atomicPtEncOps atomicPureOps
  atomicSessionOps atomicSig atomicSymOps bits ckaStT fig8CtT fig8HdrT fig8StT findML fsRecvStT
  fsSendStT lctT liftRen lpubT recvResultDec recvResultT signalParsedT toLEBytes wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renExpr sessCurveOp
  sessGroupOp sessSpqrKemOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (b64Take48ToB32E
  findRevHonestIdxE kemOnDeliverPostAtomicE kemTrackDeliverAtomicE listNthOptB)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemCoinsT kemSentEntryT kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (injOKAtomicE isZeroPtOptAtomicE
  kDecOutT lctSaltEqAtomicE lctSaltEqOfLctAtomicE toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (defaultMcAtomicE eqFig8CAtomicE
  f8Cur f8Gamma f8Id f8Mk f8Root f8Tcur f8VR f8VS fig8ReceiveAtomicE fsReceiveAtomicE
  keptEvalAtomicE keptRecvAtomicE opGroup opPure optPtEqAtomicE sameWireFig8AtomicE sanAtAtomicE
  sanGammaAtomicE sanRSAtomicE senderToFreshVrAtomicE sentEvalAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (anyChainKeyNoneE eLet eMapOpt
  eraseFirstNatC eval_sOpPure findChainIdxE getChainDE ghostAcceptC ghostRejectsE liftFig8Expr
  listGetDConstE listSetAtConstE mAcceptE mB mChall mChallContainsE mComp mCompContainsE mCorrs
  mDeleteE mEpoch mIdx mInTransitE mInWinE mLeaks mMaxAcc mMk mSafeInjE mTL mTrans mTrivialE mWin
  modifyChainAcceptC pushChainE runFig8WithIds sOpCurve sOpGrp sOpPure sOpSpqr scBase scKept scMk
  scSent scSnaps srecCt srecPos ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssStopped ssUnackA
  takeListE unconsB)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_length_mul loopX)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr chainGenExpr ckaRecvExpr fsRecvExpr
  opPtEncPk optBytesEqExpr pkLitExpr prngUpExpr toLEBytes8_length unitsPowExpr)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (fig8Tbl fsTbl grpTbl ptEncTbl sessTbl sessTblL
  symTbl)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (defaultMcPlain_poly_sessOK encode_opt_recvResult_len_le idKeyAtomLitE_sessOK lctSaltEqAtomicE_poly_sessOK lctSaltEqOfLctAtomicE_poly_sessOK listGetDConstE_sessOK listSetAtConstE_sessOK runFig8WithIds_poly_sessOK toWireAtomicE_wire_sessOK unconsB_sessOK unconsOpt)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (PolyPrimQuerySuite bytesEq_siteD1600_le exprWork_pureOp_step liftSessReC_caseOpt_sessOK liftSessReC_ite_sessOK liftSessReE_and_sessOK liftSessReE_anyB_sessOK liftSessReE_caseSum_sessOK liftSessReE_curveOp_poly_sessOK liftSessReE_findB_sessOK liftSessReE_grpOp_poly_sessOK liftSessReE_inl_sessOK liftSessReE_inr_sessOK liftSessReE_ite_u_sessOK liftSessReE_not_sessOK liftSessReE_orE_sessOK liftSessReE_ptEnc_poly_sessOK liftSessReE_pureOp_sessOK liftSessReE_spqrOp_poly_sessOK liftSessReE_symOp_poly_sessOK liftSessReE_tset_sessOK exprFitsW_of_noGrowE exprWork_of_noOpE len_le_of_sat_bytes32 natCap_mono noGrowE noGrow_sessOK noOpE noOp_fits_sessOK qFree_of_noOpE polyPrimWeightBound_opCap polyTagHmacBits sat_bv256 sat_bytes32_of_len_le sat_idKey sat_optPt sat_pk sat_plain sat_pt768 sat_simBaseShpAmb_of_simBaseShp sat_simBaseShp_succ_of_simBaseShpAmb sat_simFullShpAmb_of_simFullShp sat_simFullShp_succ_of_simFullShpAmb sat_u32 sat_u64 sessOK_of_envFitsW simBaseShpAmb simFullShpAmb simMirShp_mono wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (encode_nat_length_eq)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (sessOK_by_env)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReE_and liftReE_caseOpt liftReE_findB
  liftReE_foldrB liftReE_fst liftReE_ite liftReE_ite_u liftReE_letE liftReE_none liftReE_of_qFree
  liftReE_op_atomicPure liftReE_op_sym liftReE_pair liftReE_snd liftReE_some liftReE_take
  liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bits_le_of_fits chainGenExpr_sessOK
  ckaRecvExpr_sessOK fits_opIo_small fits_u32OfNat_ioW grpTag lPubOfExpr_sessOK liftReE_appAux
  optPtBitsLe prngUpExpr_sessOK ptEncTag pureOpSite srkExpr_sessOK symTag unitsPowExpr_sessOK
  valFitsW_bv128 valFitsW_bv256 valFitsW_bytes_of_le valFitsW_opt_plain valFitsW_pk valFitsW_plain
  valFitsW_u32 valFitsW_u64 valFitsW_u8)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsE isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE liftReE_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest RawSnapsWF honestBytesShp
  honestFig8CtShp keptShp listCap natCap outerPrimCap primAnsShp simBaseShp simFullShp simMirShp
  skCap spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (dfReachShp_mono kemTrackReachShp
  liftSessReE_caseOpt_sessOK liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK
  liftSessReE_pair_sessOK liftSessReE_snd_sessOK liftSessReE_some_sessOK pureOp_siteD1600_le
  sat_primAnsShp_of_isFixedShpTy sessOpAnsCapLocal sessOpOfBaseTagLocal)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseSum_qFree liftSessReC_foldM_qFree liftSessReC_iter_qFree liftSessReC_renameM
  liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. Pure Ghost-Chain & Mirror Receive Helpers -/


section PureChainAndMirrorHelpers

abbrev ghostChainShp (nc : ℕ) {ℓ : ℕ} {Pt : Type} : Shp (ghostChainT ℓ Pt) := ((2, 256), (nc, (nc, (2000, nc))))

/-- `SessOK` for `eraseFirstNatC (withAtomicSmp I) M xs target` (`dynX ≤ Bxs + Btgt`). -/
theorem eraseFirstNatC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (M nc : ℕ) (hM : Fits w (M + 1)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {xs : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list .nat)}
    {target : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat} {Bxs Btgt : ℕ}
    (hxs : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) xs)
      (fun _ l => Sat (aEnc ℓ Pt) (.list .nat) (M, nc) l) Bxs)
    (htgt : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) target)
      (fun _ _ => True) Btgt) :
    SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReC C K Dh encPt encT decT lam I (by omega) (eraseFirstNatC (withAtomicSmp I) M xs target))
      (fun _ l' => Sat (aEnc ℓ Pt) (.list .nat) (M, nc) l')
      (Bxs + Btgt) := by
  let hw0 : 0 < w := by omega
  have hMfit : Fits w M := fits_mono (by omega) hM
  dsimp only [eraseFirstNatC]
  rw [liftSessReC_bind, liftSessReC_bind]
  have hpair := liftSessReE_pair_sessOK hxs htgt
  let t0 := Ty.prod (S := atomicSig ℓ Pt) (.list .nat) .nat
  let P0 : Env (t0 :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ Sat (aEnc ℓ Pt) (.list .nat) (M, nc) (envHd ρ₀).1 ∧ True
  let step1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.nat :: .prod (.list .nat) .bool :: t0 :: Γ) (.prod (.list .nat) .bool) :=
    .ite (.snd .v1) (.pair (.cons .v0 (.fst .v1)) (.bool true))
      (.ite (.eqN .v0 (.snd .v2)) (.pair (.fst .v1) (.bool true)) (.pair (.cons .v0 (.fst .v1)) (.bool false)))
  have hfold1 : SessOK w (aEnc ℓ Pt) A WD P0 (liftSessReC C K Dh encPt encT decT lam I hw0
        (.foldM M (.fst .v0) (.pair .nil (.bool false)) (.ret step1E)))
      (fun _ r1 => Sat (aEnc ℓ Pt) (.list .nat) (M, nc) r1.1) 0 := by
    rw [liftSessReC_foldM_qFree C K Dh encPt encT decT lam I hw0 M _ _ _ rfl rfl]
    rw [show liftSessReC C K Dh encPt encT decT lam I hw0 (.ret step1E) = .ret step1E from
      liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 step1E rfl]
    refine (SessOK.foldM M (.fst .v0) (.pair .nil (.bool false)) (.ret step1E) (fun _ x => x ≤ nc)
      (fun _ j acc => acc.1.length ≤ j ∧ ∀ y ∈ acc.1, y ≤ nc)
      (Bl := 0) (Bz := 0) (Bf := 0) hMfit
      (fun ρ₀ hp₀ _ => by
        rcases ρ₀ with (_ | ⟨p0, _⟩)
        exact ⟨trivial, le_rfl, fun x hx => hp₀.2.1.2 x (List.mem_of_mem_take hx)⟩)
      (fun _ _ _ => ⟨⟨trivial, trivial⟩, le_rfl, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩)
      (fun j hj => SessOK.ret A WD
        (fun ρ' hp' _ => by
          rcases ρ' with (_ | ⟨(x : ℕ), _ | ⟨⟨(ac : List ℕ), (d : Bool)⟩, _ | ⟨(p0 : List ℕ × ℕ), _⟩⟩⟩)
          have hacL : ac.length ≤ j := hp'.2.2.1
          have hfitCons : Fits w (ac.length + 1) := fits_mono (by omega) hM
          dsimp only [step1E, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
            Env.get_cons_zero, Env.get_cons_succ]
          refine ⟨trivial, ?_⟩
          cases d
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨trivial, trivial⟩, ?_⟩
            by_cases hEq : x = p0.2
            · simp [hEq]
            · simp [hEq, hfitCons]
          · simp only [↓reduceIte]
            exact ⟨⟨trivial, trivial, hfitCons⟩, trivial⟩)
        (fun ρ' hp' _ => by
          rcases ρ' with (_ | ⟨x, _ | ⟨⟨ac, d⟩, _ | ⟨p0, _⟩⟩⟩)
          have hx : x ≤ nc := hp'.2.1
          have hacL : ac.length ≤ j := hp'.2.2.1
          have hacEl : ∀ y ∈ ac, y ≤ nc := hp'.2.2.2
          dsimp only [step1E, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]
          cases d
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hEq : x = p0.2
            · simp only [hEq, decide_true, ↓reduceIte]
              exact ⟨by omega, hacEl⟩
            · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by dsimp only [List.length_cons]; omega, fun y hy => ?_⟩
              rcases List.mem_cons.mp hy with rfl | hy
              · exact hx
              · exact hacEl y hy
          · simp only [↓reduceIte]
            refine ⟨by dsimp only [List.length_cons]; omega, fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hx
            · exact hacEl y hy)
        (fun ρ' _ _ => le_of_eq (exprWork_of_noOpE WD.f step1E rfl ρ')))).conseq
      (fun _ h => h)
      (fun _ r1 _ hr1 => ⟨hr1.1.trans (Nat.min_le_left M _), hr1.2⟩) (by omega)
  let P1 : Env (.prod (.list .nat) .bool :: t0 :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ Sat (aEnc ℓ Pt) (.list .nat) (M, nc) (envHd ρ₁).1
  have hfold2 : SessOK w (aEnc ℓ Pt) A WD P1 (liftSessReC C K Dh encPt encT decT lam I hw0
        (.foldM M (.fst .v0) .nil (.ret (.cons .v0 .v1))))
      (fun _ l' => Sat (aEnc ℓ Pt) (.list .nat) (M, nc) l') 0 := by
    rw [liftSessReC_foldM_qFree C K Dh encPt encT decT lam I hw0 M _ _ _ rfl rfl]
    rw [show liftSessReC C K Dh encPt encT decT lam I hw0 (.ret (.cons .v0 .v1)) =
      .ret (.cons .v0 .v1) from liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 _ rfl]
    refine (SessOK.foldM (enc := aEnc ℓ Pt) M
      (Expr.fst (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) .v0)
      (Expr.nil (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (t := .nat))
      (.ret (.cons .v0 .v1))
      (fun _ x => x ≤ nc)
      (fun _ j acc => acc.length ≤ j ∧ ∀ y ∈ acc, y ≤ nc)
      (Bl := 0) (Bz := 0) (Bf := 0) hMfit
      (fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _⟩)
        exact ⟨trivial, le_rfl, fun x hx => hp₁.2.2 x (List.mem_of_mem_take hx)⟩)
      (fun ρ₁ _ _ => ⟨exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ rfl ρ₁, le_rfl, Nat.zero_le _,
        fun _ h => absurd h List.not_mem_nil⟩)
      (fun j hj => SessOK.ret A WD
        (fun ρ' hp' _ => by
          rcases ρ' with (_ | ⟨(x : ℕ), _ | ⟨(ac : List ℕ), _⟩⟩)
          have hacL : ac.length ≤ j := hp'.2.2.1
          dsimp only [exprFitsW, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
          exact ⟨trivial, trivial, fits_mono (by omega) hM⟩)
        (fun ρ' hp' _ => by
          rcases ρ' with (_ | ⟨x, _ | ⟨ac, _⟩⟩)
          have hacL : ac.length ≤ j := hp'.2.2.1
          refine ⟨?_, fun y hy => ?_⟩
          · dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, List.length_cons]
            omega
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact hp'.2.1
            · exact hp'.2.2.2 y hy)
        (fun _ _ _ => le_rfl))).conseq
      (fun _ h => h)
      (fun _ l' _ hl' => ⟨hl'.1.trans (Nat.min_le_left M _), hl'.2⟩) (by omega)
  exact (SessOK.bind hpair (SessOK.bind hfold1 hfold2)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

/-- `SessOK` for `ghostAcceptC (withAtomicSmp I) gE iE` (`dynX ≤ Bg + Bi`). -/
theorem ghostAcceptC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (nc : ℕ) (hnc : Fits w (nc + 1)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (ghostChainT ℓ Pt)}
    {iE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat} {Bg Bi : ℕ}
    (hg : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) gE)
      (fun _ g => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g) Bg)
    (hi : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) iE)
      (fun _ i => i ≤ nc) Bi) :
    SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReC C K Dh encPt encT decT lam I (by omega) (ghostAcceptC (withAtomicSmp I) gE iE))
      (fun _ g' => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g')
      (Bg + Bi) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h4001 : Fits w 4001 := lt_of_lt_of_le (by norm_num) h2pow
  have h2000 : Fits w 2000 := fits_mono (by omega) h4001
  have h2001 : Fits w 2001 := fits_mono (by omega) h4001
  have h1fit : Fits w 1 := fits_mono (by omega) h4001
  have h0fit : Fits w 0 := fits_mono (by omega) h4001
  dsimp only [ghostAcceptC]
  rw [liftSessReC_bind]
  have hpair := liftSessReE_pair_sessOK hg hi
  let t0 := Ty.prod (ghostChainT ℓ Pt) .nat
  let P0 : Env (t0 :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) (envHd ρ₀).1 ∧ (envHd ρ₀).2 ≤ nc
  have hcond : SessOK w (aEnc ℓ Pt) A WD P0
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.lt (.fst (.snd (.snd (.fst .v0)))) (.snd .v0)))
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
  let initE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (t0 :: Γ)
      (.prod .nat (.prod .nat (.list .nat))) :=
    let g0 : Expr _ _ (ghostChainT ℓ Pt) := .fst .v0
    let i0 : Expr _ _ .nat := .snd .v0
    let last0 : Expr _ _ .nat := .fst (.snd (.snd g0))
    let sk0 : Expr _ _ (.list .nat) := .snd (.snd (.snd g0))
    let mE : Expr _ _ .nat := minN (.sub (.sub i0 (.nat 1)) last0) (.nat 2000)
    .pair mE (.pair (.sub i0 mE) sk0)
  let stepE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.prod .nat (.prod .nat (.list .nat)) :: t0 :: Γ)
      (.prod .nat (.prod .nat (.list .nat))) :=
    .ite (.eqN (.fst .v0) (.nat 0)) .v0
      (.pair (.sub (.fst .v0) (.nat 1)) (.pair (.add (.fst (.snd .v0)) (.nat 1))
          (.cons (.fst (.snd .v0)) (.snd (.snd .v0)))))
  have hthen : SessOK w (aEnc ℓ Pt) A WD (fun ρ₀ => P0 ρ₀ ∧ True) (liftSessReC C K Dh encPt encT decT lam I hw0
        (.bind (.iter 2000 initE (.ret stepE)) (.ret (.pair (.fst (.fst .v1)) (.pair (.fst (.snd (.fst .v1)))
              (.pair (.snd .v1) (takeListE 2000 (.snd (.snd .v0)))))))))
      (fun _ g' => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g') 0 := by
    rw [liftSessReC_bind, liftSessReC_iter_qFree C K Dh encPt encT decT lam I hw0 2000 initE (.ret stepE) rfl]
    rw [show liftSessReC C K Dh encPt encT decT lam I hw0 (.ret stepE) = .ret stepE from
      liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 stepE rfl]
    have hiter : SessOK w (aEnc ℓ Pt) A WD (fun ρ₀ => P0 ρ₀ ∧ True) (.iter 2000 initE (.ret stepE))
        (fun _ st => ∀ x ∈ st.2.2, x ≤ nc) 0 :=
      (SessOK.iter 2000 initE (.ret stepE)
        (fun ρ₀ j st => st.1 + st.2.1 ≤ (envHd ρ₀).2 ∧ st.2.2.length ≤ 2000 + j ∧ ∀ x ∈ st.2.2, x ≤ nc)
        (Be := 0) (Bb := 0) h2000
        (fun ρ₀ hp₀ _ => by
          rcases ρ₀ with (_ | ⟨⟨g, i⟩, ρTail⟩)
          have hsk : g.2.2.2.length ≤ 2000 ∧ ∀ x ∈ g.2.2.2, x ≤ nc := hp₀.1.2.1.2.2.2
          let mE0 : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (t0 :: Γ) .nat :=
            minN (.sub (.sub (.snd .v0) (.nat 1)) (.fst (.snd (.snd (.fst .v0))))) (.nat 2000)
          have hmFits : exprFitsW w (aEnc ℓ Pt) mE0 (.cons (g, i) ρTail) := by
            dsimp only [mE0, minN, CryptoGames.SM.leN, exprFitsW, Expr.eval, Expr.v0, Env.get_cons_zero]
            refine ⟨⟨⟨⟨trivial, h1fit⟩, trivial⟩, h2000⟩, ⟨trivial, trivial⟩, ?_⟩
            by_cases hm : 2000 < i - 1 - g.2.2.1 <;> simp [hm]
          have hinitFits : exprFitsW w (aEnc ℓ Pt) initE (.cons (g, i) ρTail) :=
            ⟨hmFits, ⟨trivial, hmFits⟩, trivial⟩
          refine ⟨hinitFits, le_of_eq (exprWork_of_noOpE WD.f initE rfl _), ?_⟩
          simp only [initE, CryptoGames.SM.minN_eval, Expr.eval, Expr.v0, Env.get_cons_zero]
          have hmle : min (i - 1 - g.2.2.1) 2000 ≤ i :=
            (Nat.min_le_left _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
          exact ⟨(Nat.add_sub_of_le hmle).le, hsk.1, hsk.2⟩)
        (fun j hj => SessOK.ret A WD
          (fun ρ' hp' _ => by
            rcases ρ' with (_ | ⟨⟨(cnt : ℕ), (cur : ℕ), (acc : List ℕ)⟩, _ | ⟨⟨g, (i : ℕ)⟩, _⟩⟩)
            have hi : i ≤ nc := hp'.1.1.2.2
            have hsum : cnt + cur ≤ i := hp'.2.1
            have hlen : acc.length ≤ 2000 + j := hp'.2.2.1
            dsimp only [stepE, exprFitsW, Expr.eval, Expr.v0, Env.get_cons_zero]
            refine ⟨⟨trivial, h0fit⟩, ?_⟩
            by_cases hc0 : cnt = 0
            · simp [hc0]
            · simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ⟨⟨trivial, h1fit⟩, ⟨trivial, h1fit, fits_mono (by omega) hnc⟩,
                trivial, trivial, fits_mono (by omega) h4001⟩)
          (fun ρ' hp' _ => by
            rcases ρ' with (_ | ⟨⟨(cnt : ℕ), (cur : ℕ), (acc : List ℕ)⟩, _ | ⟨⟨g, (i : ℕ)⟩, _⟩⟩)
            have hi : i ≤ nc := hp'.1.1.2.2
            have hsum : cnt + cur ≤ i := hp'.2.1
            have hlen : acc.length ≤ 2000 + j := hp'.2.2.1
            have hacc : ∀ x ∈ acc, x ≤ nc := hp'.2.2.2
            dsimp only [stepE, Expr.eval, Expr.v0, Env.get_cons_zero]
            show (if decide (cnt = 0) = true then (cnt, cur, acc) else (cnt - 1, cur + 1, cur :: acc)).1 +
                 (if decide (cnt = 0) = true then (cnt, cur, acc) else (cnt - 1, cur + 1, cur :: acc)).2.1 ≤ i ∧
                 (if decide (cnt = 0) = true then (cnt, cur, acc)
                  else (cnt - 1, cur + 1, cur :: acc)).2.2.length ≤ 2000 + (j + 1) ∧
                 ∀ x ∈ (if decide (cnt = 0) = true then (cnt, cur, acc)
                        else (cnt - 1, cur + 1, cur :: acc)).2.2, x ≤ nc
            by_cases hc0 : cnt = 0
            · simp only [hc0, decide_true, ↓reduceIte]
              exact ⟨by omega, by omega, hacc⟩
            · simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by omega, by dsimp only [List.length_cons]; omega, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · exact hacc x hx)
          (fun _ _ _ => le_rfl))).conseq
        (fun _ h => h) (fun _ _ _ h => h.2.2) (by omega)
    let outThenE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (.prod .nat (.prod .nat (.list .nat)) :: t0 :: Γ) (ghostChainT ℓ Pt) :=
      .pair (.fst (.fst .v1))
        (.pair (.fst (.snd (.fst .v1))) (.pair (.snd .v1) (takeListE 2000 (.snd (.snd .v0)))))
    have houtThen : SessOK w (aEnc ℓ Pt) A WD
        (fun ρ₁ : Env (.prod .nat (.prod .nat (.list .nat)) :: t0 :: Γ) =>
          (P0 (envTl ρ₁) ∧ True) ∧ ∀ x ∈ (envHd ρ₁).2.2, x ≤ nc)
        (liftSessReC C K Dh encPt encT decT lam I hw0 (.ret outThenE))
        (fun _ g' => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g') 0 := by
      rw [show liftSessReC C K Dh encPt encT decT lam I hw0 (.ret outThenE) = .ret outThenE from
        liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 outThenE rfl]
      exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial, trivial, h2000, trivial, fun _ _ => trivial⟩)
        (fun ρ₁ hp₁ _ => by
          rcases ρ₁ with (_ | ⟨st, _ | ⟨⟨g, i⟩, _⟩⟩)
          have hg0 := hp₁.1.1.2.1
          have hi0 := hp₁.1.1.2.2
          have hst : ∀ x ∈ st.2.2, x ≤ nc := hp₁.2
          dsimp only [outThenE, takeListE, ghostChainShp, Sat, Expr.eval, Expr.v0, Expr.v1,
            Env.get_cons_zero, Env.get_cons_succ]
          simp only [List.map_id']
          exact ⟨hg0.1, hg0.2.1, hi0, List.length_take_le 2000 _, fun x hx => hst x (List.mem_of_mem_take hx)⟩)
        (fun ρ₁ _ _ => le_of_eq (exprWork_of_noOpE WD.f outThenE rfl ρ₁))
    exact (SessOK.bind hiter houtThen).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  have helse : SessOK w (aEnc ℓ Pt) A WD (fun ρ₀ => P0 ρ₀ ∧ True) (liftSessReC C K Dh encPt encT decT lam I hw0
        (.bind (eraseFirstNatC (withAtomicSmp I) 2000 (.snd (.snd (.snd (.fst .v0)))) (.snd .v0))
          (.ret (.pair (.fst (.fst .v1)) (.pair (.fst (.snd (.fst .v1)))
              (.pair (.fst (.snd (.snd (.fst .v1)))) .v0))))))
      (fun _ g' => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g') 0 := by
    rw [liftSessReC_bind]
    have hsk0 : SessOK w (aEnc ℓ Pt) A WD (fun ρ₀ => P0 ρ₀ ∧ True)
        (liftSessReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.snd (.fst .v0)))))
        (fun _ l => Sat (aEnc ℓ Pt) (.list .nat) (2000, nc) l) 0 := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A WD (fun _ _ _ => trivial)
        (fun ρ₀ hp₀ _ => by rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.1.2.1.2.2.2)
        (fun _ _ _ => le_rfl)
    have htgt0 : SessOK w (aEnc ℓ Pt) A WD (fun ρ₀ => P0 ρ₀ ∧ True)
        (liftSessReE C K Dh encPt encT decT lam I hw0 (.snd .v0))
        (fun _ _ => True) 0 := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    have her := eraseFirstNatC_sessOK hw64 2000 nc h2001 hsk0 htgt0
    have houtElse : SessOK w (aEnc ℓ Pt) A WD
        (fun ρ₁ : Env (.list .nat :: t0 :: Γ) =>
          (P0 (envTl ρ₁) ∧ True) ∧ Sat (aEnc ℓ Pt) (.list .nat) (2000, nc) (envHd ρ₁))
        (liftSessReC C K Dh encPt encT decT lam I hw0 (.ret (.pair (.fst (.fst .v1))
            (.pair (.fst (.snd (.fst .v1))) (.pair (.fst (.snd (.snd (.fst .v1)))) .v0)))))
        (fun _ g' => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g') 0 := by
      rw [show liftSessReC C K Dh encPt encT decT lam I hw0 _ = _ from
        liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 _ rfl]
      exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
        (fun ρ₁ hp₁ _ => by
          rcases ρ₁ with (_ | ⟨sk', _ | ⟨⟨g, _⟩, _⟩⟩)
          exact ⟨hp₁.1.1.2.1.1, hp₁.1.1.2.1.2.1, hp₁.1.1.2.1.2.2.1, hp₁.2⟩)
        (fun _ _ _ => le_rfl)
    exact (SessOK.bind her houtElse).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  have hite := liftSessReC_ite_sessOK hcond (hthen.conseq (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h) le_rfl)
    (helse.conseq (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h) le_rfl)
  exact (SessOK.bind hpair hite).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

/-- `SessOK` for `getChainDE csE ciE` (`dynX ≤ Bcs + Bci`). -/
theorem getChainDE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (nc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {csE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list (ghostChainT ℓ Pt))}
    {ciE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat} {Bcs Bci : ℕ}
    (hcs : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) csE)
      (fun _ cs => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs) Bcs)
    (hci : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) ciE)
      (fun _ _ => True) Bci) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) (getChainDE csE ciE))
      (fun _ g => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g)
      (Bcs + Bci) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h7 : Fits w 7 := lt_of_lt_of_le (by norm_num) h2pow
  have h6 : Fits w 6 := fits_mono (by omega) h7
  have h0 : Fits w 0 := fits_mono (by omega) h6
  dsimp only [getChainDE]
  have hdef : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0
        (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))))
      (fun _ g => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, h0, h0, trivial⟩)
      (fun _ _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩)
      (fun _ _ _ => le_rfl)
  exact (listGetDConstE_sessOK 5 h6 hcs hci hdef).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

/-- `SessOK` for `ghostRejectsE gE iE` (`dynX ≤ Bg + Bi`). -/
theorem ghostRejectsE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (ghostChainT ℓ Pt)}
    {iE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat} {Bg Bi : ℕ}
    (hg : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) gE)
      (fun _ _ => True) Bg)
    (hi : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) iE)
      (fun _ _ => True) Bi) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) (ghostRejectsE gE iE))
      (fun _ _ => True) (Bg + Bi) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h232 : Fits w (2 ^ 32) := lt_of_lt_of_le (by norm_num) h2pow
  have h25k : Fits w 25000 := fits_mono (by norm_num : 25000 ≤ 2 ^ 32) h232
  have h2k : Fits w 2000 := fits_mono (by norm_num : 2000 ≤ 2 ^ 32) h232
  have h1 : Fits w 1 := fits_mono (by norm_num : 1 ≤ 2 ^ 32) h232
  dsimp only [ghostRejectsE, eLet]
  have hpair := liftSessReE_pair_sessOK hg hi
  let bodyE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.prod (ghostChainT ℓ Pt) .nat :: Γ) .bool :=
    let last0 : Expr _ _ .nat := .fst (.snd (.snd (.fst .v0)))
    let sk0 : Expr _ _ (.list .nat) := .snd (.snd (.snd (.fst .v0)))
    let i0 : Expr _ _ .nat := .snd .v0
    .ite (.not (.lt last0 i0)) (.not (.anyB 2000 sk0 (.eqN .v0 (.snd .v1))))
      (orE (.lt (.nat 25000) (.sub (.sub i0 (.nat 1)) last0)) (.not (.lt i0 (.nat (2 ^ 32)))))
  have hbody : SessOK w (aEnc ℓ Pt) A WD
      (fun ρ₁ : Env (.prod (ghostChainT ℓ Pt) .nat :: Γ) => P (envTl ρ₁) ∧ True ∧ True)
      (liftSessReE C K Dh encPt encT decT lam I hw0 bodyE)
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A WD (fun ρ₁ _ _ => ?_) (fun _ _ _ => trivial)
      (fun ρ₁ _ _ => le_of_eq (exprWork_of_noOpE WD.f bodyE rfl ρ₁))
    rcases ρ₁ with (_ | ⟨⟨g, i⟩, _⟩)
    have h232' : Fits w 4294967296 := h232
    dsimp only [bodyE, orE, exprFitsW, Expr.eval, Expr.v0, Env.get_cons_zero]
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    by_cases hlt1 : g.2.2.1 < i
    · simp only [hlt1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨h25k, ⟨trivial, h1⟩, trivial⟩, ?_⟩
      by_cases hlt2 : 25000 < i - 1 - g.2.2.1
      · simp [hlt2]
      · simp only [hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, h232'⟩
    · simp only [hlt1, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨h2k, trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) _ => True) hpair hbody).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)

/-- `SessOK` for `pushChainE csE gE` (`dynX ≤ Bcs + Bg`). -/
theorem pushChainE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (nc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {csE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list (ghostChainT ℓ Pt))}
    {gE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (ghostChainT ℓ Pt)} {Bcs Bg : ℕ}
    (hcs : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) csE)
      (fun _ cs => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs) Bcs)
    (hg : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) gE)
      (fun _ g => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g) Bg) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) (pushChainE csE gE))
      (fun _ cs' => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs')
      (Bcs + Bg) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h7 : Fits w 7 := lt_of_lt_of_le (by norm_num) h2pow
  have h6 : Fits w 6 := fits_mono (by omega) h7
  have h5 : Fits w 5 := fits_mono (by omega) h6
  have h4 : Fits w 4 := fits_mono (by omega) h6
  have h1 : Fits w 1 := fits_mono (by omega) h6
  have hconsFold : ∀ (xs : List (ghostChainT ℓ Pt).denote) (y : (ghostChainT ℓ Pt).denote),
      xs.foldr (fun x acc => x :: acc) [y] = xs ++ [y] := by
    intro xs y; induction xs with | nil => rfl | cons _ xs ih => simp [ih]
  dsimp only [pushChainE, eLet]
  have hpair := liftSessReE_pair_sessOK hcs hg
  let t0 := Ty.prod (.list (ghostChainT ℓ Pt)) (ghostChainT ℓ Pt)
  let P0 : Env (t0 :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) (envHd ρ₀).1 ∧
      Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) (envHd ρ₀).2
  let cs1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (t0 :: Γ) (.list (ghostChainT ℓ Pt)) :=
    .foldrB 5 (.fst .v0) (.cons (.snd .v0) .nil) (.cons .v0 .v1)
  have hcs1 : SessOK w (aEnc ℓ Pt) A WD P0 (liftSessReE C K Dh encPt encT decT lam I hw0 cs1E)
      (fun ρ₀ l => l = (envHd ρ₀).1 ++ [(envHd ρ₀).2]) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A WD (fun ρ₀ _ _ => ?_) (fun ρ₀ hp₀ _ => ?_)
      (fun ρ₀ _ _ => le_of_eq (exprWork_of_noOpE WD.f cs1E rfl ρ₀))
    · rcases ρ₀ with (_ | ⟨⟨cs, g⟩, _⟩)
      refine ⟨h5, trivial, ⟨trivial, trivial, h1⟩, fun j _ _ => ⟨trivial, trivial, ?_⟩⟩
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      have hfoldEq : ((((cs.take 5).drop (j + 1)).foldr (fun y acc => y :: acc) [g])).length ≤ 6 := by
        rw [hconsFold, List.length_append, List.length_singleton]
        have h1' : ((cs.take 5).drop (j + 1)).length ≤ (cs.take 5).length := by simp
        have h2' := List.length_take_le 5 cs
        omega
      exact fits_mono (Nat.add_le_add_right hfoldEq 1) h7
    · rcases ρ₀ with (_ | ⟨⟨cs, g⟩, ρTail⟩)
      have ht : cs.take 5 = cs := List.take_of_length_le hp₀.2.1.1
      change cs1E.eval (.cons (cs, g) ρTail) = cs ++ [g]
      dsimp only [cs1E, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      rw [ht, hconsFold]
  have hcond : SessOK w (aEnc ℓ Pt) A WD P0
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.lt (.nat 4) (.len (.fst .v0))))
      (fun ρ₀ b => b = decide (4 < (envHd ρ₀).1.length)) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A WD (fun _ _ _ => ⟨h4, trivial⟩)
      (fun ρ₀ _ _ => by rcases ρ₀ with (_ | ⟨_, _⟩); rfl) (fun _ _ _ => le_rfl)
  have hunc0 := unconsB_sessOK 6 h6 rfl hcs1
  have hunc : SessOK w (aEnc ℓ Pt) A WD P0 (liftSessReE C K Dh encPt encT decT lam I hw0 (unconsB 6 cs1E))
      (fun ρ₀ y => ∀ p, y = some p →
        decide (4 < (envHd ρ₀).1.length) = true →
          Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) p.2) 0 :=
    hunc0.conseq (fun _ h => h)
      (fun ρ₀ y hp₀ ⟨l, hlEq, hy⟩ p hp hdec => by
        rcases ρ₀ with (_ | ⟨⟨cs, g⟩, _⟩)
        have hcsSat : cs.length ≤ 5 ∧ ∀ x ∈ cs, Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) x := hp₀.2.1
        have hgSat : Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g := hp₀.2.2
        change decide (4 < cs.length) = true at hdec
        change l = cs ++ [g] at hlEq
        subst l
        have h5Eq : cs.length = 5 := by
          have := of_decide_eq_true hdec
          have := hcsSat.1
          omega
        have ht : (cs ++ [g]).take 6 = cs ++ [g] := List.take_of_length_le (by simp [h5Eq])
        rw [ht, hp] at hy
        cases cs with
        | nil => simp at h5Eq
        | cons c0 csTl =>
            dsimp only [List.cons_append, unconsOpt] at hy
            injection hy with hpEq
            subst hpEq
            refine ⟨by simp at h5Eq ⊢; omega, fun x hx => ?_⟩
            rcases List.mem_append.mp hx with hx | hx
            · exact hcsSat.2 x (List.mem_cons_of_mem c0 hx)
            · simp only [List.mem_singleton] at hx
              subst hx; exact hgSat) le_rfl
  have hnil : SessOK w (aEnc ℓ Pt) A WD P0 (liftSessReE C K Dh encPt encT decT lam I hw0 .nil)
      (fun ρ₀ cs' => decide (4 < (envHd ρ₀).1.length) = true →
        Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs') 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A WD (fun _ _ _ => trivial)
      (fun _ _ _ _ => ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩) (fun _ _ _ => le_rfl)
  have hsnd0 : SessOK w (aEnc ℓ Pt) A WD
      (fun ρ₁ : Env (.prod (ghostChainT ℓ Pt) (.list (ghostChainT ℓ Pt)) :: t0 :: Γ) =>
        P0 (envTl ρ₁) ∧
          (decide (4 < (envHd (envTl ρ₁)).1.length) = true →
            Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) (envHd ρ₁).2))
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.snd .v0))
      (fun ρ₁ cs' => decide (4 < (envHd (envTl ρ₁)).1.length) = true →
        Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs') 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A WD (fun _ _ _ => trivial)
      (fun ρ₁ hp₁ _ hdec => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2 hdec) (fun _ _ _ => le_rfl)
  have hthen := (liftSessReE_caseOpt_sessOK
    (Q := fun (ρ₀ : Env (t0 :: Γ)) cs' =>
      decide (4 < (envHd ρ₀).1.length) = true →
        Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs')
    hunc hnil hsnd0).conseq
    (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have helse : SessOK w (aEnc ℓ Pt) A WD P0 (liftSessReE C K Dh encPt encT decT lam I hw0 cs1E)
      (fun ρ₀ cs' => decide (4 < (envHd ρ₀).1.length) = false →
        Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs') 0 :=
    hcs1.conseq (fun _ h => h)
      (fun ρ₀ cs' hp₀ hEq hdec => by
        rcases ρ₀ with (_ | ⟨⟨cs, g⟩, _⟩)
        have hcsSat : cs.length ≤ 5 ∧ ∀ x ∈ cs, Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) x := hp₀.2.1
        have hgSat : Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g := hp₀.2.2
        change decide (4 < cs.length) = false at hdec
        change cs' = cs ++ [g] at hEq
        subst cs'
        have hle4 : cs.length ≤ 4 := by
          have := of_decide_eq_false hdec; omega
        refine ⟨by simp; omega, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact hcsSat.2 x hx
        · simp only [List.mem_singleton] at hx
          subst hx; exact hgSat) le_rfl
  have hite : SessOK w (aEnc ℓ Pt) A WD P0 (liftSessReE C K Dh encPt encT decT lam I hw0
        (.ite (.lt (.nat 4) (.len (.fst .v0))) (.caseOpt (unconsB 6 cs1E) .nil (.snd .v0)) cs1E))
      (fun _ cs' => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs') 0 :=
    (liftSessReE_ite_u_sessOK hcond hthen helse).conseq (B' := 0) (fun _ h => h)
      (fun _ _ _ h => by
        rcases h with ⟨hc, ht⟩ | ⟨hc, he⟩
        · exact ht hc.symm
        · exact he hc.symm)
      (by omega)
  exact (liftSessReE_letE_sessOK
    (Qb := fun (_ : Env Γ) cs' =>
      Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs')
    hpair hite).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

/-- `SessOK` for `modifyChainAcceptC (withAtomicSmp I) csE ciE iE` (`dynX ≤ Bcs + Bci + Bi`). -/
theorem modifyChainAcceptC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (nc : ℕ) (hnc : Fits w (nc + 1)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {csE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list (ghostChainT ℓ Pt))}
    {ciE iE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat} {Bcs Bci Bi : ℕ}
    (hcs : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) csE)
      (fun _ cs => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs) Bcs)
    (hci : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) ciE)
      (fun _ _ => True) Bci)
    (hi : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) iE)
      (fun _ i => i ≤ nc) Bi) :
    SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReC C K Dh encPt encT decT lam I (by omega) (modifyChainAcceptC (withAtomicSmp I) csE ciE iE))
      (fun _ cs' => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs')
      (Bcs + Bci + Bi) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h7 : Fits w 7 := lt_of_lt_of_le (by norm_num) h2pow
  have h6 : Fits w 6 := fits_mono (by omega) h7
  dsimp only [modifyChainAcceptC]
  rw [liftSessReC_bind, liftSessReC_bind]
  have harg := liftSessReE_pair_sessOK hcs (liftSessReE_pair_sessOK hci hi)
  let t0 := Ty.prod (.list (ghostChainT ℓ Pt)) (.prod .nat .nat)
  let P0 : Env (t0 :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) (envHd ρ₀).1 ∧
      True ∧ (envHd ρ₀).2.2 ≤ nc
  have hcs0 : SessOK w (aEnc ℓ Pt) A WD P0 (liftSessReE C K Dh encPt encT decT lam I hw0 (.fst .v0))
      (fun _ cs => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs) 0 :=
    noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.1
  have hci0 : SessOK w (aEnc ℓ Pt) A WD P0 (liftSessReE C K Dh encPt encT decT lam I hw0 (.fst (.snd .v0)))
      (fun _ _ => True) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ => trivial)
  have hi0 : SessOK w (aEnc ℓ Pt) A WD P0 (liftSessReE C K Dh encPt encT decT lam I hw0 (.snd (.snd .v0)))
      (fun _ i => i ≤ nc) 0 :=
    noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2
  have hg := getChainDE_sessOK hw64 nc hcs0 hci0
  have hacc := (ghostAcceptC_sessOK hw64 nc hnc hg hi0) <~ (by omega : 0 + 0 + 0 ≤ 0)
  let P1 : Env (ghostChainT ℓ Pt :: t0 :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) (envHd ρ₁)
  have hcs1 : SessOK w (aEnc ℓ Pt) A WD P1 (liftSessReE C K Dh encPt encT decT lam I hw0 (.fst .v1))
      (fun _ l => l.length ≤ 5 ∧ l.length ≤ 5 ∧
        ∀ x ∈ l, Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) x) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩)
      exact ⟨hp₁.1.2.1.1, hp₁.1.2.1.1, hp₁.1.2.1.2⟩
  have hci1 : SessOK w (aEnc ℓ Pt) A WD P1 (liftSessReE C K Dh encPt encT decT lam I hw0 (.fst (.snd .v1)))
      (fun _ _ => True) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ => trivial)
  have hv0 : SessOK w (aEnc ℓ Pt) A WD P1 (liftSessReE C K Dh encPt encT decT lam I hw0 .v0)
      (fun _ g => Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp nc) g) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2
  have hset := (listSetAtConstE_sessOK 5 h6 5 hcs1 hci1 hv0).conseq
    (Q' := fun (_ : Env (ghostChainT ℓ Pt :: t0 :: Γ)) cs' =>
      Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs')
    (fun _ h => h) (fun _ _ _ ⟨_, h5, hm⟩ => ⟨h5, hm⟩) (by omega : 0 + 0 + 0 ≤ 0)
  exact (SessOK.bind harg (SessOK.bind (Qb := fun _ cs' => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp nc) cs') hacc hset)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

/-- `SessOK` for `anyChainKeyNoneE csE` (`0` work). -/
theorem anyChainKeyNoneE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {csE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list (ghostChainT ℓ Pt))} {Bcs : ℕ}
    (hcs : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) csE)
      (fun _ _ => True) Bcs) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) (anyChainKeyNoneE csE))
      (fun _ _ => True) Bcs := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h5 : Fits w 5 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [anyChainKeyNoneE]
  have hcs' := hcs.conseq
    (Q' := fun _ (xs : List (ghostChainT ℓ Pt).denote) =>
      (xs.take 5).length ≤ 5 ∧ ∀ x ∈ xs.take 5, True)
    (fun _ h => h) (fun _ xs _ _ => ⟨List.length_take_le 5 xs, fun _ _ => trivial⟩) le_rfl
  exact (liftSessReE_anyB_sessOK 5 5 h5 hcs' (noGrow_sessOK (.caseOpt (.fst .v0) (.bool true) (.bool false)) rfl
      (fun _ _ _ => trivial))).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega : Bcs + 5 * 0 ≤ Bcs)

/-- `SessOK` for `mInWinE sE pE` (`0` work). -/
theorem mInWinE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {sE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simMirT ℓ Pt)}
    {pE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool} {Bs Bp : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) sE) (fun _ _ => True) Bs)
    (hp : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) pE) (fun _ _ => True) Bp) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I (by omega) (mInWinE sE pE))
      (fun _ _ => True) (Bs + Bp) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h0fit : Fits w 0 := lt_of_lt_of_le (by norm_num) h2pow
  have h1fit : Fits w 1 := lt_of_lt_of_le (by norm_num) h2pow
  have h2fit : Fits w 2 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [mInWinE, eLet]
  have harg := liftSessReE_pair_sessOK hs hp
  let tTop := Ty.prod (simMirT ℓ Pt) .bool
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ (True ∧ True)
  have hbody : SessOK w (aEnc ℓ Pt) A WD P1 (liftSessReE C K Dh encPt encT decT lam I hw0
        (.not (sendsInE (.snd .v0) (pGet (mEpoch (.fst .v0)) (.snd .v0)))))
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A WD (fun ρ₁ _ _ => ?_) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    rcases ρ₁ with (_ | ⟨⟨_, qb⟩, _⟩)
    cases qb <;>
      (dsimp only [sendsInE, pGet, mEpoch, Expr.v0, exprFitsW, Expr.eval, Env.get]
       exact ⟨⟨trivial, ⟨trivial, trivial⟩, trivial, by split_ifs <;> exact trivial⟩, trivial,
         ⟨⟨h2fit, trivial⟩, by first | exact h0fit | exact h1fit⟩⟩)
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True) harg hbody).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)

private theorem div32_succ_bound (x y : ℕ) (h : x ≤ y) : (x + 31) / 32 ≤ y / 32 + 1 := by omega

private theorem div64_add_bound (x y : ℕ) : (x + y) / 64 ≤ x / 64 + y / 64 + 1 := by omega

/-- Kernel-safe `Fits w` bound for `.bytesEq 32 32` when the left operand has length `≤ L_honest ℓ`
(`0` large-constant `omega` calls!). -/
theorem bytesEq_honest_ioFits {ℓ w W_cap : ℕ} (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {a b : Bytes} (ha : a.length ≤ L_honest ℓ) (hb : b.length ≤ W_cap) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (a, b) + 1)) := by
  have hLhMax : 6 * 10 ^ 6 + 2 ^ 22 = 10194304 := by norm_num
  have hLhDiv : (10194304 + 31) / 32 = 318572 := by norm_num
  have hc30 : 3072 * 318578 ≤ 2 ^ 30 := by norm_num
  have haMax : a.length ≤ 10194304 := by dsimp only [L_honest] at ha; linarith
  have haDiv : (a.length + 31) / 32 ≤ 318572 := by
    have h1 := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right haMax 31)
    linarith
  have hbDiv : (b.length + 31) / 32 ≤ W_cap / 32 + 1 := div32_succ_bound b.length W_cap hb
  have hdivW : 32 * (W_cap / 32) ≤ W_cap := Nat.mul_div_le W_cap 32
  have hioEq : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (a, b) + 1 =
      (1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) + 1 + 1 := rfl
  have hioLe : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (a, b) + 1 ≤ 318578 + W_cap / 32 := by linarith
  have h16w : opFitsK * w ≤ 3072 := by dsimp only [opFitsK]; linarith
  have hm1 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (a, b) + 1) ≤
      3072 * (318578 + W_cap / 32) := Nat.mul_le_mul h16w hioLe
  have hw96 : 3072 * (W_cap / 32) ≤ 100 * W_cap := by
    have hring : 3072 * (W_cap / 32) = 96 * (32 * (W_cap / 32)) := by ring
    linarith
  have hm2 : 3072 * (318578 + W_cap / 32) ≤ 100 * W_cap + 2 ^ 30 := by linarith
  exact fits_mono (hm1.trans hm2) hWio

/-- Kernel-safe `spqrSiteD1600` work bound (`≤ 150 * ℓ + 2 ^ 27`, **`0 * n`!**) for `.bytesEq 32 32`
when the left operand has length `≤ L_honest ℓ`. -/
theorem bytesEq_honest_work_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {a b : Bytes} (ha : a.length ≤ L_honest ℓ) : (spqrSiteD1600 (w := w) (by omega) qc).f
      (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (a, b) ≤ 150 * ℓ + 2 ^ 27 := by
  have h222 : (2 ^ 22 : ℕ) / 64 = 65536 := by norm_num
  have hc27 : 1600 * 65602 ≤ 2 ^ 27 := by norm_num
  have hbeq := bytesEq_siteD1600_le hw64 qc 32 32 a b
  have hmin : min a.length b.length ≤ 6 * ℓ + 2 ^ 22 := by
    dsimp only [L_honest] at ha
    exact (Nat.min_le_left _ _).trans ha
  have hdiv1 : min a.length b.length / 64 ≤ (6 * ℓ + 2 ^ 22) / 64 :=
    Nat.div_le_div_right hmin
  have hdiv2 := div64_add_bound (6 * ℓ) (2 ^ 22)
  have hmul64 : 64 * ((6 * ℓ) / 64) ≤ 6 * ℓ := Nat.mul_div_le (6 * ℓ) 64
  have h25 : 1600 * ((6 * ℓ) / 64) = 25 * (64 * ((6 * ℓ) / 64)) := by ring
  refine hbeq.trans ?_
  change 1600 * (min a.length b.length / 64 + 32 + 32 + 1) ≤ 150 * ℓ + 2 ^ 27
  linarith

/-- `SessOK` for `mInTransitE L sE qE wE` with **zero `n` dependence** (`0 * n`!):
returns BOTH `Sat … r` AND `r.2.2 = w` on `res = some r`! -/
theorem mInTransitE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (L q j W_cap : ℕ) (hL : Fits w L) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {sE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simMirT ℓ Pt)}
    {qE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)} {Qw : Env Γ → Bytes → Prop}
    {Bs Bq Bw : ℕ} (hs : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) sE)
      (fun _ s => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j) s) Bs)
    (hqP : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) qE)
      (fun _ _ => True) Bq)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) wE)
      (fun ρ wv => wv.length ≤ W_cap ∧ Qw ρ wv) Bw) :
    let recShp : Shp (simRecT ℓ Pt) := (((), (natCap j, natCap j)), ((ℓ / 32 + 1, 8 * ℓ), honestBytesShp ℓ))
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (mInTransitE L sE qE wE))
      (fun ρ res => ∀ r, res = some r → Sat (aEnc ℓ Pt) (simRecT ℓ Pt) recShp r ∧ ∃ wv, Qw ρ wv ∧ r.2.2 = wv)
      (Bs + Bq + Bw + L * (150 * ℓ + 2 ^ 27)) := by
  intro recShp
  let hw0 : 0 < w := by omega
  dsimp only [mInTransitE, eLet]
  have harg := liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hqP hw)
  let tTop := Ty.prod (simMirT ℓ Pt) (.prod .bool (B 32))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j) (envHd ρ₁).1 ∧
      True ∧ ((envHd ρ₁).2.2.length ≤ W_cap ∧ Qw (envTl ρ₁) (envHd ρ₁).2.2)
  have htrs : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam I hw0 (mTrans (.fst .v0)))
      (fun _ xs => (xs.take L).length ≤ L ∧ ∀ r ∈ xs.take L,
        Sat (aEnc ℓ Pt) (simRecT ℓ Pt) recShp r) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _ (fun _ _ _ => trivial)
      (fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨s, _⟩, _⟩)
        exact ⟨List.length_take_le L _, fun r hr => hp₁.2.1.2.2.2.2.2.1.2 r (List.mem_of_mem_take hr)⟩)
      (fun _ _ _ => le_rfl)
  let predE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (simRecT ℓ Pt :: tTop :: Γ) .bool :=
    .and (boolEq (posSender (srecPos .v0)) (.fst (.snd .v1)))
      (sOpPure (.bytesEq 32 32) (.pair (srecCt .v0) (.snd (.snd .v1))))
  have hpred : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ₂ : Env (simRecT ℓ Pt :: tTop :: Γ) =>
        P1 (envTl ρ₂) ∧ Sat (aEnc ℓ Pt) (simRecT ℓ Pt) recShp (envHd ρ₂))
      (liftSessReE C K Dh encPt encT decT lam I hw0 predE)
      (fun ρ₂ b => b = true → (envHd ρ₂).2.2 = (envHd (envTl ρ₂)).2.2)
      (150 * ℓ + 2 ^ 27) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₂ hp₂ _ => ?_) (fun ρ₂ _ _ => ?_) (fun ρ₂ hp₂ _ => ?_)
    · rcases ρ₂ with (_ | ⟨r, _ | ⟨⟨s0, q0, wv⟩, ρTail⟩⟩)
      have hrLen : r.2.2.length ≤ L_honest ℓ := len_le_of_sat_bytes32 hp₂.2.2.2
      have hwLen : wv.length ≤ W_cap := hp₂.1.2.2.2.1
      exact ⟨exprFitsW_of_noGrowE w (aEnc ℓ Pt) (boolEq (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (posSender (srecPos .v0)) (.fst (.snd .v1))) rfl
        (.cons r (.cons (s0, (q0, wv)) ρTail) : Env (simRecT ℓ Pt :: tTop :: Γ)),
        ⟨trivial, trivial⟩, trivial,
        bytesEq_honest_ioFits Pt hw192 hℓ hWio hrLen hwLen⟩
    · rcases ρ₂ with (_ | ⟨r, _ | ⟨⟨_, _, wv⟩, _⟩⟩)
      intro hbTrue
      dsimp only [predE, srecCt, Expr.eval, eval_sOpPure, AtomicPureOp.eval,
        Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hbTrue
      exact eq_of_beq (Bool.and_eq_true_iff.mp hbTrue).2
    · rcases ρ₂ with (_ | ⟨r, _ | ⟨⟨s0, q0, wv⟩, ρTail⟩⟩)
      have hrLen : r.2.2.length ≤ L_honest ℓ := len_le_of_sat_bytes32 hp₂.2.2.2
      let bEqE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (simRecT ℓ Pt :: tTop :: Γ) .bool :=
        boolEq (posSender (srecPos .v0)) (.fst (.snd .v1))
      have h0 : exprWork (spqrSiteD1600 (w := w) hw0 qc).f bEqE (.cons r (.cons (s0, (q0, wv)) ρTail)) = 0 :=
        exprWork_of_noOpE _ bEqE rfl _
      change exprWork (spqrSiteD1600 (w := w) hw0 qc).f bEqE (.cons r (.cons (s0, (q0, wv)) ρTail)) +
        ((0 + 0) + (spqrSiteD1600 (w := w) hw0 qc).f
          (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (r.2.2, wv)) ≤ 150 * ℓ + 2 ^ 27
      rw [h0, Nat.zero_add, Nat.zero_add]
      exact bytesEq_honest_work_le hw64 qc hrLen
  have hfind := liftSessReE_findB_sessOK L L hL htrs hpred
  have hfind' : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.findB L (mTrans (.fst .v0)) predE))
      (fun ρ₁ res => ∀ r, res = some r →
        Sat (aEnc ℓ Pt) (simRecT ℓ Pt) recShp r ∧ ∃ wv, Qw (envTl ρ₁) wv ∧ r.2.2 = wv)
      (L * (150 * ℓ + 2 ^ 27)) :=
    hfind.conseq (fun _ h => h)
      (fun ρ₁ res hp₁ hres r hr => by
        rcases ρ₁ with (_ | ⟨⟨_, _, wv⟩, _⟩)
        obtain ⟨hsat, hEq⟩ := hres r hr
        exact ⟨hsat, wv, hp₁.2.2.2.2, hEq rfl⟩)
      (by rw [Nat.zero_add])
  exact (liftSessReE_letE_sessOK (Qb := fun ρ res => ∀ r, res = some r →
      Sat (aEnc ℓ Pt) (simRecT ℓ Pt) recShp r ∧ ∃ wv, Qw ρ wv ∧ r.2.2 = wv)
    harg hfind').conseq (fun _ h => h) (fun _ _ _ h => h) (by linarith)

private theorem exprFitsW_healedByE {S : Sig} {O : Ops S} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)}
    (tL : Expr O Γ (.opt .nat)) (d : ℕ) (e : Expr O Γ .nat) (ρ : Env Γ)
    (htL : exprFitsW w enc tL ρ) (he : exprFitsW w enc e ρ)
    (hd : Fits w d) (hsum : ∀ t : ℕ, tL.eval ρ = some t → Fits w (t + d)) :
    exprFitsW w enc (healedByE tL d e) ρ := by
  dsimp only [healedByE, CryptoGames.SM.leN, exprFitsW, Expr.eval, Expr.v0, Expr.v1,
    Env.get_cons_zero, Env.get_cons_succ]
  refine ⟨⟨htL, he⟩, trivial, ?_⟩
  cases h : tL.eval ρ with
  | none => trivial
  | some t => exact ⟨trivial, trivial, hd, hsum t h⟩

/-- `SessOK` for `mSafeInjE sE` (`dynX ≤ Bs`). -/
theorem mSafeInjE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (q j : ℕ) (hnc3 : Fits w (natCap j + 3)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {sE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simMirT ℓ Pt)} {Bs : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 sE)
      (fun _ s => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j) s) Bs) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 (mSafeInjE sE))
      (fun _ _ => True) Bs := by
  have h3 : Fits w 3 := fits_mono (by omega) hnc3
  dsimp only [mSafeInjE, eLet]
  let bodyE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (simMirT ℓ Pt :: Γ) .bool :=
    healedByE (mTL .v0) 3 (minN (.fst (mEpoch .v0)) (.snd (mEpoch .v0)))
  have hbody : SessOK w (aEnc ℓ Pt) A WD
      (fun ρ₁ : Env (simMirT ℓ Pt :: Γ) =>
        P (envTl ρ₁) ∧ Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j) (envHd ρ₁))
      (liftSessReE C K Dh encPt encT decT lam I hw0 bodyE)
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A WD (fun ρ₁ hp₁ _ => ?_) (fun _ _ _ => trivial)
      (fun ρ₁ _ _ => le_of_eq (exprWork_of_noOpE WD.f bodyE rfl ρ₁))
    rcases ρ₁ with (_ | ⟨s, ρ₀⟩)
    have htL : Sat (aEnc ℓ Pt) (.opt .nat) (natCap j) s.2.2.2.2.1 := hp₁.2.2.2.2.2.1
    exact exprFitsW_healedByE (mTL (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) .v0) 3
      (minN (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.fst (mEpoch .v0)) (.snd (mEpoch .v0)))
      (.cons s ρ₀)
      trivial
      (exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ rfl _)
      h3
      (fun t ht => by
        change s.2.2.2.2.1 = some t at ht
        rw [ht] at htL
        have : t ≤ natCap j := htL
        exact fits_mono (by omega) hnc3)
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) _ => True) hs hbody).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)

/-- `SessOK` for `mChallContainsE L sE posE` (`dynX ≤ Bs + Bpos`). -/
theorem mChallContainsE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (L : ℕ) (hL : Fits w L) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {sE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simMirT ℓ Pt)}
    {posE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ posTy} {Bs Bpos : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 sE) (fun _ _ => True) Bs)
    (hpos : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReE C K Dh encPt encT decT lam I hw0 posE) (fun _ _ => True) Bpos) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 (mChallContainsE L sE posE))
      (fun _ _ => True) (Bs + Bpos) := by
  dsimp only [mChallContainsE, eLet]
  have hpair := liftSessReE_pair_sessOK hs hpos
  let bodyE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.prod (simMirT ℓ Pt) posTy :: Γ) .bool :=
    .anyB L (mChall (.fst .v0)) (posEq .v0 (.snd .v1))
  have hbody : SessOK w (aEnc ℓ Pt) A WD
      (fun ρ₁ : Env (.prod (simMirT ℓ Pt) posTy :: Γ) => P (envTl ρ₁) ∧ True ∧ True)
      (liftSessReE C K Dh encPt encT decT lam I hw0 bodyE)
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A WD (fun _ _ _ => ⟨hL, trivial, fun _ _ => exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ rfl _⟩)
      (fun _ _ _ => trivial) (fun ρ₁ _ _ => le_of_eq (exprWork_of_noOpE WD.f bodyE rfl ρ₁))
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) _ => True) hpair hbody).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)

/-- `SessOK` for `mTrivialE L sE posE` (`dynX ≤ Bs + Bpos`). -/
theorem mTrivialE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (L q j : ℕ) (hL : Fits w L) (hnc3 : Fits w (natCap j + 3)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {sE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simMirT ℓ Pt)}
    {posE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ posTy} {Bs Bpos : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 sE)
      (fun _ s => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j) s) Bs)
    (hpos : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReE C K Dh encPt encT decT lam I hw0 posE) (fun _ _ => True) Bpos) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 (mTrivialE L sE posE))
      (fun _ _ => True) (Bs + Bpos) := by
  have h3 : Fits w 3 := fits_mono (by omega) hnc3
  dsimp only [mTrivialE, eLet]
  have hpair := liftSessReE_pair_sessOK hs hpos
  let bodyE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.prod (simMirT ℓ Pt) posTy :: Γ) .bool :=
    let s0 : Expr _ _ (simMirT ℓ Pt) := .fst .v0
    let p0 : Expr _ _ posTy := .snd .v0
    orE (mCompContainsE L s0 p0)
      (.and (.not (.anyB L (mTrans s0) (posEq (srecPos .v0) (.snd .v1))))
        (.not (healedByE (mTL s0) 3 (posEpoch p0))))
  have hbody : SessOK w (aEnc ℓ Pt) A WD
      (fun ρ₁ : Env (.prod (simMirT ℓ Pt) posTy :: Γ) =>
        P (envTl ρ₁) ∧ Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j) (envHd ρ₁).1 ∧ True)
      (liftSessReE C K Dh encPt encT decT lam I hw0 bodyE)
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A WD (fun ρ₁ hp₁ _ => ?_) (fun _ _ _ => trivial)
      (fun ρ₁ _ _ => le_of_eq (exprWork_of_noOpE WD.f bodyE rfl ρ₁))
    rcases ρ₁ with (_ | ⟨⟨s, pos⟩, ρ₀⟩)
    have htL : Sat (aEnc ℓ Pt) (.opt .nat) (natCap j) s.2.2.2.2.1 := hp₁.2.1.2.2.2.2.1
    have hc1 : exprFitsW w (aEnc ℓ Pt)
        (mCompContainsE (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) L (.fst .v0) (.snd .v0))
        (.cons (s, pos) ρ₀) :=
      ⟨⟨trivial, trivial⟩, hL, trivial, fun _ _ => exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ rfl _⟩
    have hc2 : exprFitsW w (aEnc ℓ Pt) (Expr.and (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (.not (.anyB L (mTrans (.fst .v0)) (posEq (srecPos .v0) (.snd .v1))))
          (.not (healedByE (mTL (.fst .v0)) 3 (posEpoch (.snd .v0)))))
        (.cons (s, pos) ρ₀) :=
      ⟨⟨hL, trivial, fun _ _ => exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ rfl _⟩, exprFitsW_healedByE
          (mTL (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.fst .v0)) 3
          (posEpoch (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.snd .v0))
          (.cons (s, pos) ρ₀) trivial trivial h3
          (fun t ht => by
            change s.2.2.2.2.1 = some t at ht
            rw [ht] at htL
            have : t ≤ natCap j := htL
            exact fits_mono (by omega) hnc3)⟩
    dsimp only [bodyE, orE, exprFitsW]
    refine ⟨hc1, ?_⟩
    cases (mCompContainsE (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        L (.fst .v0) (.snd .v0)).eval (.cons (s, pos) ρ₀)
    · exact hc2
    · trivial
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) _ => True) hpair hbody).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)

private theorem foldr_filter_len_and_mem {α : Type} (p : α → Bool) : ∀ (ys : List α),
      let r := ys.foldr (fun x acc => if p x then acc else x :: acc) []
      r.length ≤ ys.length ∧ ∀ y ∈ r, y ∈ ys
  | [] => ⟨le_rfl, fun _ h => h⟩
  | x :: ys => by
      obtain ⟨hlen, hmem⟩ := foldr_filter_len_and_mem p ys
      dsimp only [List.foldr]
      cases p x
      · refine ⟨Nat.succ_le_succ hlen, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hmem y hy)
      · exact ⟨hlen.trans (Nat.le_succ _), fun y hy => List.mem_cons_of_mem x (hmem y hy)⟩

/-- `SessOK` for `mAcceptE L sE pE posE` (`simMirShp ℓ q j → simMirShp ℓ q j'`, `dynX ≤ Bs + Bp + 2 * Bpos`). -/
theorem mAcceptE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (L q j j' : ℕ) (hj : j ≤ j') (hL1 : Fits w (L + 1)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {sE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simMirT ℓ Pt)}
    {pE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {posE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ posTy} {Bs Bp Bpos : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 sE)
      (fun _ s => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j) s) Bs)
    (hp : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 pE) (fun _ _ => True) Bp)
    (hpos : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 posE)
      (fun _ pos => Sat (aEnc ℓ Pt) posTy ((), (natCap j', natCap j')) pos) Bpos) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 (mAcceptE L sE pE posE))
      (fun _ s' => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j') s')
      (Bs + Bp + 2 * Bpos) := by
  have hL : Fits w L := fits_mono (by omega) hL1
  have hsm : Shp.Le (simMirT ℓ Pt) (simMirShp ℓ q j) (simMirShp ℓ q j') := simMirShp_mono ℓ q hj
  have hs' := hs.conseq (fun _ h => h) (fun _ s _ h => sat_mono (aEnc ℓ Pt) (simMirT ℓ Pt) _ _ s hsm h) le_rfl
  dsimp only [mAcceptE, mDeleteE, eLet]
  let delBody : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.prod (simMirT ℓ Pt) posTy :: Γ) (simMirT ℓ Pt) :=
    let s0 : Expr _ _ (simMirT ℓ Pt) := .fst .v0
    let trs' := Expr.foldrB L (mTrans s0) .nil (.ite (posEq (srecPos .v0) (.snd .v2)) .v1 (.cons .v0 .v1))
    let ch' := Expr.foldrB L (mChall s0) .nil (.ite (posEq .v0 (.snd .v2)) .v1 (.cons .v0 .v1))
    let cp' := Expr.foldrB L (mComp s0) .nil (.ite (posEq .v0 (.snd .v2)) .v1 (.cons .v0 .v1))
    mMk (mB s0) (mWin s0) (mEpoch s0) (mIdx s0) (mTL s0) trs' ch' cp' (mMaxAcc s0) (mLeaks s0) (mCorrs s0)
  have hdelBody : SessOK w (aEnc ℓ Pt) A WD
      (fun ρd : Env (.prod (simMirT ℓ Pt) posTy :: Γ) =>
        P (envTl ρd) ∧ Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j') (envHd ρd).1 ∧
          Sat (aEnc ℓ Pt) posTy ((), (natCap j', natCap j')) (envHd ρd).2)
      (liftSessReE C K Dh encPt encT decT lam I hw0 delBody)
      (fun _ s1 => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j') s1) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A WD (fun ρd _ _ => ?_) (fun ρd hpd _ => ?_)
      (fun ρd _ _ => le_of_eq (exprWork_of_noOpE WD.f delBody rfl ρd))
    · rcases ρd with (_ | ⟨⟨s, pos⟩, ρ₀⟩)
      have hfitFold : ∀ {α : Type} (xs : List α) (pred : α → Bool), ∀ (k : ℕ), (xs.take L)[k]? ≠ none →
            Fits w (((((xs.take L).drop (k + 1)).foldr
              (fun y acc => if pred y then acc else y :: acc) []).length) + 1) := by
        intro α xs pred k _
        have h1 := (foldr_filter_len_and_mem pred ((xs.take L).drop (k + 1))).1
        have h2 : ((xs.take L).drop (k + 1)).length ≤ (xs.take L).length := by simp
        have h3 := List.length_take_le L xs
        exact fits_mono (by omega) hL1
      let peq (a b : posTy.denote) : Bool :=
        (posEq (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Γ := [posTy, posTy])
          .v0 .v1).eval (.cons a (.cons b .nil))
      have hpeq1 : ∀ x (acc : List (simRecT ℓ Pt).denote),
          (posEq (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (srecPos .v0) (.snd .v2)).eval
            (.cons x (.cons acc (.cons (s, pos) ρ₀)) :
              Env (simRecT ℓ Pt :: .list (simRecT ℓ Pt) :: .prod (simMirT ℓ Pt) posTy :: Γ)) =
          peq x.1 pos :=
        fun _ _ => rfl
      have hpeq2 : ∀ x (acc : List posTy.denote),
          (posEq (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) .v0 (.snd .v2)).eval
            (.cons x (.cons acc (.cons (s, pos) ρ₀)) :
              Env (posTy :: .list posTy :: .prod (simMirT ℓ Pt) posTy :: Γ)) =
          peq x pos :=
        fun _ _ => rfl
      dsimp only [delBody, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
        mMaxAcc, mLeaks, mCorrs, exprFitsW]
      refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_, ?_, trivial, trivial, trivial⟩
      · refine ⟨hL, trivial, trivial, fun k x hk => ?_⟩
        refine ⟨exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ rfl _, ?_⟩
        dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hk
        dsimp only [Expr.eval]
        simp only [hpeq1]
        cases peq x.1 pos
        · exact ⟨trivial, trivial, hfitFold s.2.2.2.2.2.1 _ k (by simp [hk])⟩
        · trivial
      · refine ⟨hL, trivial, trivial, fun k x hk => ?_⟩
        refine ⟨exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ rfl _, ?_⟩
        dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hk
        dsimp only [Expr.eval]
        simp only [hpeq2]
        cases peq x pos
        · exact ⟨trivial, trivial, hfitFold s.2.2.2.2.2.2.1 _ k (by simp [hk])⟩
        · trivial
      · refine ⟨hL, trivial, trivial, fun k x hk => ?_⟩
        refine ⟨exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ rfl _, ?_⟩
        dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hk
        dsimp only [Expr.eval]
        simp only [hpeq2]
        cases peq x pos
        · exact ⟨trivial, trivial, hfitFold s.2.2.2.2.2.2.2.1 _ k (by simp [hk])⟩
        · trivial
    · rcases ρd with (_ | ⟨⟨s, pos⟩, ρ₀⟩)
      have hsSat : Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j') s := hpd.2.1
      let peq (a b : posTy.denote) : Bool :=
        (posEq (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Γ := [posTy, posTy])
          .v0 .v1).eval (.cons a (.cons b .nil))
      have htrs := foldr_filter_len_and_mem (fun x : (simRecT ℓ Pt).denote => peq x.1 pos) (s.2.2.2.2.2.1.take L)
      have hch := foldr_filter_len_and_mem (fun x : posTy.denote => peq x pos) (s.2.2.2.2.2.2.1.take L)
      have hcp := foldr_filter_len_and_mem (fun x : posTy.denote => peq x pos) (s.2.2.2.2.2.2.2.1.take L)
      have hpeq1 : ∀ x (acc : List (simRecT ℓ Pt).denote),
          (posEq (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (srecPos .v0) (.snd .v2)).eval
            (.cons x (.cons acc (.cons (s, pos) ρ₀)) :
              Env (simRecT ℓ Pt :: .list (simRecT ℓ Pt) :: .prod (simMirT ℓ Pt) posTy :: Γ)) =
          peq x.1 pos :=
        fun _ _ => rfl
      have hpeq2' : ∀ x (acc : List posTy.denote),
          (posEq (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) .v0 (.snd .v2)).eval
            (.cons x (.cons acc (.cons (s, pos) ρ₀)) :
              Env (posTy :: .list posTy :: .prod (simMirT ℓ Pt) posTy :: Γ)) =
          peq x pos :=
        fun _ _ => rfl
      dsimp only [delBody, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
        mMaxAcc, mLeaks, mCorrs, Expr.eval]
      simp only [hpeq1, hpeq2']
      refine ⟨hsSat.1, hsSat.2.1, hsSat.2.2.1, hsSat.2.2.2.1, hsSat.2.2.2.2.1, ?_, ?_, ?_,
        hsSat.2.2.2.2.2.2.2.2.1, hsSat.2.2.2.2.2.2.2.2.2.1, hsSat.2.2.2.2.2.2.2.2.2.2⟩
      · exact ⟨(htrs.1.trans (List.length_take_le' _ _)).trans hsSat.2.2.2.2.2.1.1,
          fun r hr => hsSat.2.2.2.2.2.1.2 r (List.mem_of_mem_take (htrs.2 r hr))⟩
      · exact ⟨(hch.1.trans (List.length_take_le' _ _)).trans hsSat.2.2.2.2.2.2.1.1,
          fun r hr => hsSat.2.2.2.2.2.2.1.2 r (List.mem_of_mem_take (hch.2 r hr))⟩
      · exact ⟨(hcp.1.trans (List.length_take_le' _ _)).trans hsSat.2.2.2.2.2.2.2.1.1,
          fun r hr => hsSat.2.2.2.2.2.2.2.1.2 r (List.mem_of_mem_take (hcp.2 r hr))⟩
  have hdel := liftSessReE_letE_sessOK
    (Qb := fun (_ : Env Γ) s1 => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j') s1)
    (liftSessReE_pair_sessOK hs' hpos) hdelBody
  have harg := liftSessReE_pair_sessOK hdel (liftSessReE_pair_sessOK hp hpos)
  let accBody : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.prod (simMirT ℓ Pt) (.prod .bool posTy) :: Γ) (simMirT ℓ Pt) :=
    let s0 : Expr _ _ (simMirT ℓ Pt) := .fst .v0
    let p0 : Expr _ _ .bool := .fst (.snd .v0)
    let pos0 : Expr _ _ posTy := .snd (.snd .v0)
    let ep := posEpoch pos0
    let idx := posIdx pos0
    mMk (mB s0) (mWin s0) (pSet (mEpoch s0) p0 (maxN (pGet (mEpoch s0) p0) ep))
      (mIdx s0) (mTL s0) (mTrans s0) (mChall s0) (mComp s0)
      (maxAccSet (mMaxAcc s0) p0 ep (maxN (maxAccGet (mMaxAcc s0) p0 ep) idx))
      (mLeaks s0) (mCorrs s0)
  have haccBody : SessOK w (aEnc ℓ Pt) A WD
      (fun ρa : Env (.prod (simMirT ℓ Pt) (.prod .bool posTy) :: Γ) =>
        P (envTl ρa) ∧ Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j') (envHd ρa).1 ∧
          True ∧ Sat (aEnc ℓ Pt) posTy ((), (natCap j', natCap j')) (envHd ρa).2.2)
      (liftSessReE C K Dh encPt encT decT lam I hw0 accBody)
      (fun _ s' => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j') s') 0 :=
    noGrow_sessOK accBody rfl fun ρa hpa _ => by
      rcases ρa with (_ | ⟨⟨s1, (pval : Bool), pos⟩, ρTail⟩)
      have hs1 : Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j') s1 := hpa.2.1
      have hep : pos.2.1 ≤ natCap j' := hpa.2.2.2.2.1
      have hidx : pos.2.2 ≤ natCap j' := hpa.2.2.2.2.2
      change Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j') (accBody.eval (.cons (s1, (pval, pos)) ρTail))
      cases pval
      · simp only [accBody, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
          mMaxAcc, mLeaks, mCorrs, posEpoch, posIdx, maxAccGet, maxAccSet,
          pGet, pSet, CryptoGames.SM.maxN_eval,
          Expr.eval, Expr.v0, Env.get_cons_zero, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hs1.1, hs1.2.1, ⟨max_le hs1.2.2.1.1 hep, hs1.2.2.1.2⟩, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1,
          hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1, ?_, hs1.2.2.2.2.2.2.2.2.2.1,
          hs1.2.2.2.2.2.2.2.2.2.2⟩
        refine ⟨fun k => ?_, hs1.2.2.2.2.2.2.2.2.1.2⟩
        dsimp only [Function.update]
        split_ifs
        · show max _ _ ≤ natCap j'
          exact max_le (hs1.2.2.2.2.2.2.2.2.1.1 _) hidx
        · exact hs1.2.2.2.2.2.2.2.2.1.1 k
      · simp only [accBody, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
          mMaxAcc, mLeaks, mCorrs, posEpoch, posIdx, maxAccGet, maxAccSet,
          pGet, pSet, CryptoGames.SM.maxN_eval,
          Expr.eval, Expr.v0, Env.get_cons_zero, ↓reduceIte]
        refine ⟨hs1.1, hs1.2.1, ⟨hs1.2.2.1.1, max_le hs1.2.2.1.2 hep⟩, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1,
          hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1, ?_, hs1.2.2.2.2.2.2.2.2.2.1,
          hs1.2.2.2.2.2.2.2.2.2.2⟩
        refine ⟨hs1.2.2.2.2.2.2.2.2.1.1, fun k => ?_⟩
        dsimp only [Function.update]
        split_ifs
        · show max _ _ ≤ natCap j'
          exact max_le (hs1.2.2.2.2.2.2.2.2.1.2 _) hidx
        · exact hs1.2.2.2.2.2.2.2.2.1.2 k
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) s' => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j') s')
    harg haccBody).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

private theorem foldr_findIdx_bounds {α : Type} (p : α → Bool) : ∀ (ys : List α),
      let r := ys.foldr
        (fun x (acc : Option ℕ × ℕ) =>
          (if p x then some 0 else acc.1.map (· + 1), acc.2 + 1))
        (none, 0)
      r.2 = ys.length ∧ ∀ k, r.1 = some k → k < ys.length
  | [] => ⟨rfl, fun _ h => nomatch h⟩
  | x :: ys => by
      obtain ⟨hlen, hk⟩ := foldr_findIdx_bounds p ys
      dsimp only [List.foldr]
      refine ⟨by dsimp only [List.length_cons]; omega, fun k h => ?_⟩
      by_cases hp : p x = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h
        subst h; simp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨k0, hk0, rfl⟩ := h
        have := hk k0 hk0
        simp; omega

/-- `SessOK` for `findChainIdxE csE rkE` (`Sat (.opt .nat) 5`, `dynX ≤ Bcs + Brk + 80000`). -/
theorem findChainIdxE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {csE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list (ghostChainT ℓ Pt))}
    {rkE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PK} {Bcs Brk : ℕ}
    (hcs : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) csE)
      (fun _ _ => True) Bcs)
    (hrk : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) rkE)
      (fun _ _ => True) Brk) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (findChainIdxE csE rkE))
      (fun _ ci? => Sat (aEnc ℓ Pt) (.opt .nat) 5 ci?)
      (Bcs + Brk + 80000) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hlt64 : 16 * 192 * 7 < 2 ^ 64 := by norm_num
  have h6 : Fits w 6 := lt_of_lt_of_le (by norm_num) h2pow
  have h5 : Fits w 5 := fits_mono (by omega) h6
  have h1 : Fits w 1 := fits_mono (by omega) h6
  have h0 : Fits w 0 := fits_mono (by omega) h6
  dsimp only [findChainIdxE, eLet]
  have harg := liftSessReE_pair_sessOK hcs hrk
  let tTop := Ty.prod (.list (ghostChainT ℓ Pt)) PK
  let stepE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (ghostChainT ℓ Pt :: .prod (.opt .nat) .nat :: tTop :: Γ) (.prod (.opt .nat) .nat) :=
    .pair
      (.caseOpt (.fst .v0) (eMapOpt (.fst .v1) (.add .v0 (.nat 1)))
        (.ite (sOpPure .pkEq (.pair .v0 (.snd .v3))) (.some (.nat 0)) (eMapOpt (.fst .v2) (.add .v0 (.nat 1)))))
      (.add (.snd .v1) (.nat 1))
  have hstepEval : ∀ (rk : PublicKey) (g : (ghostChainT ℓ Pt).denote)
      (acc : Option ℕ × ℕ) (cs : List (ghostChainT ℓ Pt).denote) (ρ₀ : Env Γ),
      stepE.eval (.cons g (.cons acc (.cons (cs, rk) ρ₀))) =
        (if (match g.1 with | none => false | some pk => pk == rk)
         then some 0 else acc.1.map (· + 1), acc.2 + 1) := by
    intro rk g ⟨a1, a2⟩ _ _
    rcases g with ⟨_ | pk, _⟩
    · cases a1 <;> simp [stepE, eMapOpt, Expr.eval, Expr.v0, Expr.v1]
    · cases a1 <;> by_cases h : (pk == rk) = true <;>
        simp [stepE, eMapOpt, Expr.eval, eval_sOpPure, AtomicPureOp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, h]
  let bodyE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (tTop :: Γ) (.opt .nat) :=
    .fst (.foldrB 5 (.fst .v0) (.pair .none (.nat 0)) stepE)
  have hbody : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ₁ : Env (tTop :: Γ) => P (envTl ρ₁) ∧ True ∧ True)
      (liftSessReE C K Dh encPt encT decT lam I hw0 bodyE)
      (fun _ ci? => Sat (aEnc ℓ Pt) (.opt .nat) 5 ci?) 80000 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₁ _ _ => ?_) (fun ρ₁ _ _ => ?_) (fun ρ₁ _ _ => ?_)
    · rcases ρ₁ with (_ | ⟨⟨cs, rk⟩, ρ₀⟩)
      refine ⟨h5, trivial, ⟨trivial, h0⟩, fun j g _ => ?_⟩
      set ys := (cs.take 5).drop (j + 1)
      have hysLen : ys.length ≤ 5 := by
        have h1' : ys.length ≤ (cs.take 5).length := by simp [ys]
        exact h1'.trans (List.length_take_le 5 cs)
      have hfoldEq : (ys.foldr (fun y acc => stepE.eval (.cons y (.cons acc (.cons (cs, rk) ρ₀)))) (none, 0)) =
          ys.foldr (fun y (acc : Option ℕ × ℕ) =>
            (if (match y.1 with | none => false | some pk => pk == rk)
             then some 0 else acc.1.map (· + 1), acc.2 + 1)) (none, 0) := by
        congr 1; funext y acc; exact hstepEval rk y acc cs ρ₀
      set acc := ys.foldr (fun y acc => stepE.eval (.cons y (.cons acc (.cons (cs, rk) ρ₀)))) (none, 0)
      have haccB : acc.2 = ys.length ∧ ∀ k, acc.1 = some k → k < ys.length := by
        rw [hfoldEq]
        exact foldr_findIdx_bounds _ ys
      have mapFits : exprFitsW w (aEnc ℓ Pt) (eMapOpt (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            (.fst .v1) (.add .v0 (.nat 1)))
          (.cons g (.cons acc (.cons (cs, rk) ρ₀)) :
            Env (ghostChainT ℓ Pt :: .prod (.opt .nat) .nat :: tTop :: Γ)) := by
        dsimp only [eMapOpt, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        refine ⟨trivial, ?_⟩
        cases ha1 : acc.1 with
        | none => trivial
        | some k =>
            have hk : k < 5 := lt_of_lt_of_le (haccB.2 k ha1) hysLen
            exact ⟨trivial, h1, fits_mono hk h5⟩
      change exprFitsW w (aEnc ℓ Pt) stepE
        (.cons g (.cons acc (.cons (cs, rk) ρ₀)) : Env (ghostChainT ℓ Pt :: .prod (.opt .nat) .nat :: tTop :: Γ))
      have hacc2 : acc.2 ≤ 5 := haccB.1.le.trans hysLen
      dsimp only [stepE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      refine ⟨⟨trivial, ?_⟩, ⟨trivial, h1, fits_mono (Nat.add_le_add_right hacc2 1) h6⟩⟩
      cases g.1 with
      | none => exact mapFits
      | some pk =>
          have hpkFit : opFitsK * w * ((atomicPureOps ℓ Pt).ioW .pkEq (pk, rk) + 1) < 2 ^ w := by
            have hio : (atomicPureOps ℓ Pt).ioW .pkEq (pk, rk) = 6 := rfl
            rw [hio]; dsimp only [opFitsK]
            have hm : 16 * w * 7 ≤ 16 * 192 * 7 := Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 16 hw192)
            exact lt_of_lt_of_le (lt_of_le_of_lt hm hlt64) h2pow
          let ρPk : Env (PK :: ghostChainT ℓ Pt :: .prod (.opt .nat) .nat :: tTop :: Γ) :=
            .cons pk (.cons g (.cons acc (.cons (cs, rk) ρ₀)))
          refine ⟨⟨⟨trivial, trivial⟩, trivial, hpkFit⟩, ?_⟩
          dsimp only [ρPk, eval_sOpPure, AtomicPureOp.eval, Expr.eval, Expr.v0, Expr.v3,
            Env.get_cons_zero, Env.get_cons_succ]
          by_cases hpeq : (pk == rk) = true
          · simp only [hpeq, ↓reduceIte]
            exact h0
          · simp only [hpeq, Bool.false_eq_true, ↓reduceIte]
            dsimp only [ρPk, eMapOpt, exprFitsW, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]
            refine ⟨trivial, ?_⟩
            cases ha1 : acc.1 with
            | none => trivial
            | some k =>
                have hk : k < 5 := lt_of_lt_of_le (haccB.2 k ha1) hysLen
                exact ⟨trivial, h1, fits_mono hk h5⟩
    · rcases ρ₁ with (_ | ⟨⟨cs, rk⟩, ρ₀⟩)
      have hfoldEq : ((cs.take 5).foldr
          (fun y acc => stepE.eval (.cons y (.cons acc (.cons (cs, rk) ρ₀)))) (none, 0)) =
          (cs.take 5).foldr (fun y (acc : Option ℕ × ℕ) =>
            (if (match y.1 with | none => false | some pk => pk == rk)
             then some 0 else acc.1.map (· + 1), acc.2 + 1)) (none, 0) := by
        congr 1; funext y acc; exact hstepEval rk y acc cs ρ₀
      have hb := foldr_findIdx_bounds
        (fun y : (ghostChainT ℓ Pt).denote =>
          match y.1 with | none => false | some pk => pk == rk)
        (cs.take 5)
      dsimp only [bodyE, Expr.eval, Expr.v0, Env.get_cons_zero]
      rw [hfoldEq]
      cases hres : ((cs.take 5).foldr _ (none, 0)).1 with
      | none => trivial
      | some k =>
          have hk := hb.2 k hres
          have htk := List.length_take_le 5 cs
          show k ≤ 5; omega
    · rcases ρ₁ with (_ | ⟨⟨cs, rk⟩, ρ₀⟩)
      dsimp only [bodyE, exprWork, Expr.v0, Expr.eval, Env.get_cons_zero]
      have hstepW : ∀ g acc, exprWork (spqrSiteD1600 (w := w) hw0 qc).f stepE
            (.cons g (.cons acc (.cons (cs, rk) ρ₀))) ≤ 16000 := by
        intro g acc
        dsimp only [stepE, eMapOpt, exprWork, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        cases g.1 with
        | none =>
            cases acc.1 <;> simp [Option.elim]
        | some pk =>
            have hst := exprWork_pureOp_step hw64 qc .pkEq (.pair .v0 (.snd .v3))
              (.cons pk (.cons g (.cons acc (.cons (cs, rk) ρ₀))))
            have hp0 : exprWork (spqrSiteD1600 (w := w) (by omega) qc).f
                (Expr.pair (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) .v0 (.snd .v3))
                (.cons pk (.cons g (.cons acc (.cons (cs, rk) ρ₀)))) = 0 := by
              generalize (spqrSiteD1600 (w := w) (by omega) qc).f = wf; rfl
            have hio : (atomicPureOps ℓ Pt).ioW .pkEq (pk, rk) = 6 := rfl
            have hc : (atomicPureOps ℓ Pt).cost .pkEq = 2 := rfl
            have hev : (Expr.pair (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) .v0 (.snd .v3)).eval
                (.cons pk (.cons g (.cons acc (.cons (cs, rk) ρ₀)))) = (pk, rk) := rfl
            rw [hp0, Nat.zero_add, hev, hc, hio] at hst
            have h12800 : 1600 * (2 + 6) ≤ 16000 := by norm_num
            have hst' : exprWork (spqrSiteD1600 (w := w) hw0 qc).f (sOpPure .pkEq (.pair .v0 (.snd .v3)))
                (.cons pk (.cons g (.cons acc (.cons (cs, rk) ρ₀)))) ≤ 16000 :=
              hst.trans h12800
            change 0 + (exprWork (spqrSiteD1600 (w := w) hw0 qc).f (sOpPure .pkEq (.pair .v0 (.snd .v3)))
                (.cons pk (.cons g (.cons acc (.cons (cs, rk) ρ₀)))) +
              max 0 (0 + Option.elim acc.1 0 (fun _ => 0 + 0))) + (0 + 0) ≤ 16000
            cases acc.1 <;>
              { simp only [Option.elim, Nat.add_zero, Nat.zero_add, max_self]
                exact hst' }
      have hf := foldrX_le_length_mul
        (fun x acc => stepE.eval (.cons x (.cons acc (.cons (cs, rk) ρ₀)))) 16000 hstepW
        (cs.take 5) (none, 0)
      have htk := List.length_take_le 5 cs
      simp only [Nat.zero_add]
      exact hf.trans (by have := Nat.mul_le_mul_right 16000 htk; omega)
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) ci? => Sat (aEnc ℓ Pt) (.opt .nat) 5 ci?)
    harg hbody).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

end PureChainAndMirrorHelpers

/-! ## §2. Crypto/Curve Predicates, `fsReceiveAtomicE`, `fig8ReceiveAtomicE`, & `Kept` Receive/Eval -/

section KeptAndCryptoPoly

private abbrev grpG1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (o : AtomicGroupOp) : { op // (sessTblL ℓ Pt W C K Dh encPt encT decT lam op).isSome = true } :=
  ⟨Sum.inl (Sum.inl (Sum.inr o)), rfl⟩

private abbrev symG1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (o : AtomicSymOp) :
    { op // (sessTblL ℓ Pt W C K Dh encPt encT decT lam op).isSome = true } :=
  ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))), rfl⟩

private abbrev ptEncG1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    { op // (sessTblL ℓ Pt W C K Dh encPt encT decT lam op).isSome = true } :=
  ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl AtomicPtEncOp.ptEncPk)))), rfl⟩


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_ckaSt
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (γ : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) :
    SatE (ckaStT (ℓ := ℓ) (Pt := Pt)) ((1, 768), (1, 256)) γ := by
  cases γ with
  | inl p => exact sat_pt768 hPt p
  | inr k => exact sat_bv256 k

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem optPtBitsLe_768
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (op : Option Pt) :
    optPtBitsLe 768 op := by
  cases op with
  | none => trivial
  | some p => exact (hPt p).trans (by norm_num)

/-- `SessOK` for `injOKAtomicE wE = sOpCurve .checkRatchetKeyOnCurve wE` (`≤ Bw + 873 * W_cap + 2 ^ 20`). -/
theorem injOKAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (W_cap : ℕ)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {wE : Expr (aSessOps) Γ (B 32)}
 {Bw : ℕ}
 (hw : SOKw A (WD16 (by omega) qc) P (lReE (by omega) wE) (fun _ bs => bs.length ≤ W_cap) Bw) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by
          omega) (injOKAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) wE))
      (fun _ _ => True)
      (Bw + 873 * W_cap + 2 ^ 20) := by
  dsimp only [injOKAtomicE, sOpCurve, sessCurveOp]
  have hwSat := hw.conseq (Q' := fun _ bs => SatE (B 32) (wireBytesShp W_cap) bs)
    (fun _ h => h) (fun _ _ _ h => sat_bytes32_of_len_le h) le_rfl
  have hq := liftSessReE_curveOp_poly_sessOK hw64 hPt hℓ A qc hSuite
    .checkRatchetKeyOnCurve (wireBytesShp W_cap) hwSat
  have hdom : tyDomBits ((atomicCurveCheckOps ℓ decT encT).dom .checkRatchetKeyOnCurve) (wireBytesShp W_cap) =
      9 * W_cap + 1 := rfl
  have hc : 97 * 25 + 66 * 1024 + 192 + 33064 ≤ (2 : ℕ) ^ 20 := by norm_num
  exact hq <~T (by rw [hdom]; linarith)

/-- `SessOK` for `isZeroPtOptAtomicE tOptE` (`≤ Bt + 2 ^ 20`). -/
theorem isZeroPtOptAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {tOptE : Expr (aSessOps) Γ (.opt PtT)}
 {Bt : ℕ}
 (ht : SOKw A (WD16 (by omega) qc) P (lReE (by omega) tOptE) (fun _ _ => True) Bt) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by
          omega) (isZeroPtOptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) tOptE))
      (fun _ _ => True)
      (Bt + 2 ^ 20) := by
  dsimp only [isZeroPtOptAtomicE, sOpGrp, sessGroupOp]
  have ht' := ht.conseq (Q' := fun _ (opt : Option Pt) => ∀ p, opt = some p → SatE PtT (1, 768) p)
    (fun _ h => h) (fun _ _ _ _ p _ => sat_pt768 hPt p) le_rfl
  let P1 : Env (PtT :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ SatE PtT (1, 768) (envHd ρ₁)
  have hnone := (noGrow_sessOK (A := A) (WD := WD16 (by omega) qc)
    (P := P) (Q := fun _ _ => True) (.bool false) rfl (fun _ _ _ => trivial)) <~ (Nat.zero_le (2 ^ 20))
  have hq := liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .ptIsZero (1, 768)
    (noGrow_sessOK (A := A) (WD := WD16 (by omega) qc) (P := P1) (Q := fun _ va => SatE PtT (1, 768) va)
      .v0 rfl (fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2))
  have hdom : tyDomBits ((AtomicGroupOp.ptIsZero).dom ℓ Pt) (1, 768) = 768 := rfl
  have hc20 : 0 + 97 * (24 + 768) + 312 * 1024 + 192 + 33310 ≤ (2 : ℕ) ^ 20 := by norm_num
  have hsome := hq.conseq (B' := 2 ^ 20) (fun _ h => h) (fun _ _ _ _ => trivial) (by rw [hdom]; linarith)
  exact liftSessReE_caseOpt_sessOK (Q := fun _ _ => True) ht' hnone hsome

/-- `SessOK` for `optPtEqAtomicE a b` (`≤ Ba + Bb + 2 ^ 20`). -/
theorem optPtEqAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a b : Expr (aSessOps) Γ (.opt PtT)}
 {Ba Bb : ℕ}
 (ha : SOKw A (WD16 (by omega) qc) P (lReE (by omega) a) (fun _ _ => True) Ba)
 (hb : SOKw A (WD16 (by omega) qc) P (lReE (by omega) b) (fun _ _ => True) Bb) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (optPtEqAtomicE a b))
      (fun _ _ => True) (Ba + Bb + 2 ^ 20) := by
  let hw0 : 0 < w := by omega
  dsimp only [optPtEqAtomicE, opGroup, sOpGrp, eLet]
  have harg := liftSessReE_pair_sessOK ha hb
  let tTop := Ty.prod (.opt (PtT (ℓ := ℓ) (Pt := Pt))) (.opt PtT)
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ True
  have hscrA : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.fst .v0)) (fun _ y => ∀ x, y = some x → True) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ _ _ => trivial)
  have hnoneA : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.caseOpt (.snd .v0) (.bool true) (.bool false)))
      (fun _ _ => True) (2 ^ 20) :=
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial)) <~ (Nat.zero_le _)
  let P2 : Env (PtT :: tTop :: Γ) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ True
  have hscrB : SOKw A (WD16 hw0 qc) P2 (lReE hw0 (.snd .v1)) (fun _ y => ∀ x, y = some x → True) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ _ _ => trivial)
  have hnoneB : SOKw A (WD16 hw0 qc) P2 (lReE hw0 (.bool false)) (fun _ _ => True) (2 ^ 20) :=
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial)) <~ (Nat.zero_le _)
  let P3 : Env (PtT :: PtT :: tTop :: Γ) → Prop := fun ρ₃ => P2 (envTl ρ₃) ∧ True
  have hparg : SOKw A (WD16 hw0 qc) P3 (lReE hw0 (.pair .v1 .v0))
      (fun _ p => SatE (.prod PtT PtT) ((1, 768), (1, 768)) p) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ => ⟨sat_pt768 hPt _, sat_pt768 hPt _⟩)
  have hptEq : SOKw A (WD16 hw0 qc) P3 (lReE hw0 (sessGroupOp .ptEq (.pair .v1 .v0)))
      (fun _ _ => True) (2 ^ 20) := by
    have hq := liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .ptEq ((1, 768), (1, 768)) hparg
    have hc : 0 + 97 * (24 + tyDomBits (AtomicGroupOp.dom ℓ Pt .ptEq) ((1, 768), (1, 768))) +
        312 * 1024 + w + 33310 ≤ 2 ^ 20 := by
      dsimp only [AtomicGroupOp.dom, PtT, tyDomBits]
      have hc0 : 97 * (24 + (768 + 768)) + 312 * 1024 + 192 + 33310 ≤ 2 ^ 20 := by norm_num
      linarith
    exact hq <~T hc
  have hsomeA := (liftSessReE_caseOpt_sessOK hscrB hnoneB hptEq) <~T (Nat.zero_add _).le
  have hbody := liftSessReE_caseOpt_sessOK hscrA hnoneA hsomeA
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True) (harg <~T le_rfl) hbody).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by linarith)

/-- Asymmetric `SessOK` for `sameWireFig8AtomicE c1 c2` (`c1` honest wire `≤ L_honest ℓ`, `c2` wire `≤ W_cap`):
**`0 * n` dynamic work** (`≤ Bc1 + Bc2 + 150 * ℓ + 2 ^ 27 + 2 ^ 21`)! -/
theorem sameWireFig8AtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (W_cap : ℕ) (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {c1 c2 : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bc1 Bc2 : ℕ}
 (hc1 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) c1) (fun _ v => v.2.2.1.1.length ≤ L_honest ℓ) Bc1)
 (hc2 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) c2) (fun _ v => v.2.2.1.1.length ≤ W_cap) Bc2) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (sameWireFig8AtomicE c1 c2))
      (fun _ _ => True) (Bc1 + Bc2 + 150 * ℓ + 2 ^ 27 + 2 ^ 21) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  dsimp only [sameWireFig8AtomicE, opPure, eLet]
  have harg := liftSessReE_pair_sessOK hc1 hc2
  let tTop := Ty.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (envHd ρ₁).1.2.2.1.1.length ≤ L_honest ℓ ∧ (envHd ρ₁).2.2.2.1.1.length ≤ W_cap
  let xE : Expr (aSessOps) (tTop :: Γ) fig8CtT := .fst .v0
  let yE : Expr (aSessOps) (tTop :: Γ) fig8CtT := .snd .v0
  have heq1 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.eqN (.fst (.fst xE)) (.fst (.fst yE))))
      (fun _ _ => True) 0 := noGrow_sessOK _ rfl (fun _ _ _ => trivial)
  have hptEq := optPtEqAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite
    (P := P1) (a := .snd (.fst xE)) (b := .snd (.fst yE))
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial)) (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
  have heq2 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.eqN (.fst (.snd xE)) (.fst (.snd yE))))
      (fun _ _ => True) 0 := noGrow_sessOK _ rfl (fun _ _ _ => trivial)
  have hbytesEq : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (sOpPure (.bytesEq 32 32)
          (.pair (.fst (.fst (.snd (.snd xE)))) (.fst (.fst (.snd (.snd yE)))))))
      (fun _ _ => True) (150 * ℓ + 2 ^ 27) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ?_) (fun _ _ _ => trivial) (fun ρ₁ hp₁ _ => ?_)
    · rcases ρ₁ with (_ | ⟨⟨c1v, c2v⟩, _⟩)
      exact ⟨⟨trivial, trivial⟩, trivial, bytesEq_honest_ioFits Pt hw192 hℓ hWio hp₁.2.1 hp₁.2.2⟩
    · rcases ρ₁ with (_ | ⟨⟨c1v, c2v⟩, _⟩)
      change (0 + 0) + (WD16 hw0 qc).f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (c1v.2.2.1.1, c2v.2.2.1.1) ≤ _
      rw [Nat.add_zero, Nat.zero_add]
      exact bytesEq_honest_work_le hw64 qc hp₁.2.1
  have hu64Eq : SOKw A (WD16 hw0 qc) P1 (lReE hw0
        (sOpPure .u64Eq (.pair (.snd (.fst (.snd (.snd xE)))) (.snd (.fst (.snd (.snd yE)))))))
      (fun _ _ => True) 10000 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₁ _ _ => ?_) (fun _ _ _ => trivial) (fun ρ₁ _ _ => ?_)
    · rcases ρ₁ with (_ | ⟨⟨c1v, c2v⟩, _⟩)
      have hc : 16 * 192 * 6 < 2 ^ 64 := by norm_num
      refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
      change opFitsK * w * (4 + 1) < 2 ^ w
      dsimp only [opFitsK]
      exact lt_of_lt_of_le (lt_of_le_of_lt
        ((Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left 16 hw192)).trans (by norm_num)) hc) h2pow
    · rcases ρ₁ with (_ | ⟨⟨c1v, c2v⟩, _⟩)
      have hp := pureOp_siteD1600_le hw64 qc .u64Eq (c1v.2.2.1.2, c2v.2.2.1.2)
      have hc : (atomicPureOps ℓ Pt).cost .u64Eq = 2 := rfl
      have hio : (atomicPureOps ℓ Pt).ioW .u64Eq (c1v.2.2.1.2, c2v.2.2.1.2) = 4 := rfl
      rw [hc, hio] at hp
      change (0 + 0) + (WD16 hw0 qc).f (.inl (.inl (.inl (.inl .u64Eq)))) (c1v.2.2.1.2, c2v.2.2.1.2) ≤ 10000
      rw [Nat.add_zero, Nat.zero_add]
      exact hp.trans (by norm_num)
  have hbody := liftSessReE_and_sessOK heq1
    (liftSessReE_and_sessOK hptEq (liftSessReE_and_sessOK heq2 (liftSessReE_and_sessOK hbytesEq hu64Eq)))
  have hc21 : 0 + ((0 + 0 + 2 ^ 20) + (0 + 10000)) ≤ 2 ^ 21 := by norm_num
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True) harg (hbody <~T le_rfl)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by linarith)

/-- Asymmetric `SessOK` for `eqFig8CAtomicE c1 c2` (`c1` honest wire `≤ L_honest ℓ`, `c2` wire `≤ W_cap`):
**`0 * n` dynamic work** (`≤ Bc1 + Bc2 + 150 * ℓ + 2 ^ 28`)! -/
theorem eqFig8CAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (W_cap : ℕ) (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {c1 c2 : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bc1 Bc2 : ℕ}
 (hc1 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) c1) (fun _ v => v.2.2.1.1.length ≤ L_honest ℓ) Bc1)
 (hc2 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) c2) (fun _ v => v.2.2.1.1.length ≤ W_cap) Bc2) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (eqFig8CAtomicE c1 c2))
      (fun _ _ => True) (Bc1 + Bc2 + 150 * ℓ + 2 ^ 28) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  dsimp only [eqFig8CAtomicE, opPure, eLet]
  have harg := liftSessReE_pair_sessOK hc1 hc2
  let tTop := Ty.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (envHd ρ₁).1.2.2.1.1.length ≤ L_honest ℓ ∧ (envHd ρ₁).2.2.2.1.1.length ≤ W_cap
  have hsw := sameWireFig8AtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite W_cap hWio
    (P := P1) (c1 := .fst .v0) (c2 := .snd .v0)
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1)
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2)
  have hbv : SOKw A (WD16 hw0 qc) P1 (lReE hw0
        (sOpPure .bv256Eq (.pair (.snd (.snd (.snd (.fst .v0)))) (.snd (.snd (.snd (.snd .v0)))))))
      (fun _ _ => True) 10000 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun _ _ _ => ?_) (fun _ _ _ => trivial) (fun ρ₁ _ _ => ?_)
    · have hc : 16 * 192 * 6 < 2 ^ 64 := by norm_num
      refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
      change opFitsK * w * (4 + 1) < 2 ^ w
      dsimp only [opFitsK]
      exact lt_of_lt_of_le (lt_of_le_of_lt
        ((Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left 16 hw192)).trans (by norm_num)) hc) h2pow
    · rcases ρ₁ with (_ | ⟨⟨c1v, c2v⟩, _⟩)
      have hp := pureOp_siteD1600_le hw64 qc .bv256Eq (c1v.2.2.2, c2v.2.2.2)
      have hc : (atomicPureOps ℓ Pt).cost .bv256Eq = 2 := rfl
      have hio : (atomicPureOps ℓ Pt).ioW .bv256Eq (c1v.2.2.2, c2v.2.2.2) = 4 := rfl
      rw [hc, hio] at hp
      change (0 + 0) + (WD16 hw0 qc).f (.inl (.inl (.inl (.inl .bv256Eq)))) (c1v.2.2.2, c2v.2.2.2) ≤ 10000
      rw [Nat.add_zero, Nat.zero_add]
      exact hp.trans (by norm_num)
  have hbody := liftSessReE_and_sessOK hsw hbv
  have hc28 : 2 ^ 27 + 2 ^ 21 + 10000 ≤ 2 ^ 28 := by norm_num
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True) harg (hbody <~T le_rfl)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by linarith)

/-- `SessOK` for `senderToFreshVrAtomicE vE` (`0` work). -/
theorem senderToFreshVrAtomicE_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 (nc : ℕ)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {vE : Expr (aSessOps) Γ (fsSendStT (ℓ := ℓ) (Pt := Pt))}
 {Bv : ℕ}
 (hv : SOKw A WD P (lReE hw0 vE) (fun _ u => u.2 ≤ nc) Bv) :
    SOKw A WD P (lReE hw0 (senderToFreshVrAtomicE vE))
      (fun _ rs => rs.2.1 ≤ nc ∧ rs.2.2 = []) Bv := by
  dsimp only [senderToFreshVrAtomicE, eLet]
  have hbody : SOKw A WD (fun ρ₁ : Env (fsSendStT (ℓ := ℓ) (Pt := Pt) :: Γ) => P (envTl ρ₁) ∧ (envHd ρ₁).2 ≤ nc)
      (lReE hw0 (.pair (.fst .v0) (.pair (.snd .v0) .nil)))
      (fun _ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.1 ≤ nc ∧ rs.2.2 = []) 0 :=
    noGrow_sessOK (.pair (.fst .v0) (.pair (.snd .v0) .nil)) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩)
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
      exact ⟨hp₁.2, trivial⟩
  exact (liftSessReE_letE_sessOK
    (Qb := fun (_ : Env Γ) (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
      rs.2.1 ≤ nc ∧ rs.2.2 = []) hv hbody) <~ (Nat.add_zero Bv).le

/-- `SessOK` for `sanRSAtomicE T vE` (`0` work). -/
theorem sanRSAtomicE_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 (T nc skC : ℕ) (hT : Fits w T) (hTSk : T ≤ skC)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {vE : Expr (aSessOps) Γ (fsRecvStT (ℓ := ℓ) (Pt := Pt))}
 {Bv : ℕ}
 (hv : SOKw A WD P (lReE hw0 vE) (fun _ v => v.2.1 ≤ nc ∧ ∀ p ∈ v.2.2, p.1 ≤ nc) Bv) :
    SOKw A WD P (lReE hw0 (sanRSAtomicE T vE))
      (fun _ v' =>
        SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), (nc, (skC, (nc, (1, 256))))) v' ∧
        v'.2.2.length ≤ T) Bv := by
  dsimp only [sanRSAtomicE, eLet]
  have hbody : SOKw A WD
      (fun ρ₁ : Env (fsRecvStT (ℓ := ℓ) (Pt := Pt) :: Γ) =>
        P (envTl ρ₁) ∧ (envHd ρ₁).2.1 ≤ nc ∧ ∀ p ∈ (envHd ρ₁).2.2, p.1 ≤ nc)
      (lReE hw0 (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.take (.nat T) (.snd (.snd .v0))))))
      (fun _ v' =>
        SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), (nc, (skC, (nc, (1, 256))))) v' ∧
        v'.2.2.length ≤ T) 0 :=
    noOp_fits_sessOK _ rfl (fun _ _ _ => ⟨trivial, trivial, hT, trivial⟩)
      (fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨ck, _, sk⟩, _⟩)
        have htk : (sk.take T).length ≤ T := List.length_take_le T sk
        exact ⟨⟨sat_bv256 ck, hp₁.2.1, htk.trans hTSk, fun p hp =>
          ⟨hp₁.2.2 p (List.mem_of_mem_take hp), sat_bv256 p.2⟩⟩, htk⟩)
  exact (liftSessReE_letE_sessOK
    (Qb := fun (_ : Env Γ) v' =>
      SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), (nc, (skC, (nc, (1, 256))))) v' ∧
      v'.2.2.length ≤ T) hv hbody).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

/-- `SessOK` for `sanGammaAtomicE stE` (`≤ Bst + 2 ^ 20`). -/
theorem sanGammaAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (nc : ℕ) (hnc1 : Fits w (nc + 1))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stE : Expr (aSessOps) Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
 {Bst : ℕ}
 (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE) (fun _ st => st.2.2.2.2.2.2 ≤ nc) Bst) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (sanGammaAtomicE stE))
      (fun _ γ => SatE (ckaStT (ℓ := ℓ) (Pt := Pt)) ((1, 768), (1, 256)) γ)
      (Bst + 2 ^ 20) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h0fit : Fits w 0 := lt_of_lt_of_le (by norm_num) h2pow
  have h1fit : Fits w 1 := lt_of_lt_of_le (by norm_num) h2pow
  have h2fit : Fits w 2 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [sanGammaAtomicE, opGroup, sOpGrp, opPure, eLet]
  let P1 : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ (envHd ρ₁).2.2.2.2.2.2 ≤ nc
  have hcond : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))))
      (fun _ _ => True) 0 :=
    noOp_fits_sessOK _ rfl
      (fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨st, _⟩)
        have htFit : Fits w (st.2.2.2.2.2.2 + 1) := fits_mono (Nat.add_le_add_right hp₁.2 1) hnc1
        dsimp only [sendsInE, f8Id, f8Tcur, Expr.v0, exprFitsW, Expr.eval, Env.get_cons_zero]
        refine ⟨⟨trivial, trivial, h1fit, htFit⟩, trivial, ?_⟩
        by_cases hb : st.1 = true
        · simp [hb, h2fit, h0fit]
        · simp [hb, h2fit, h1fit])
      (fun _ _ _ => trivial)
  have hscr : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (f8Gamma .v0))
      (fun _ v => (∀ x, v = .inl x → True) ∧ (∀ y, v = .inr y → True)) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
  let P2R : Env (BV256 :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) → Prop :=
    fun ρ₂ => P1 (envTl ρ₂) ∧ True
  have hptLam : SOKw A (WD16 hw0 qc) P2R (lReE hw0 (.inl (sessGroupOp .ptLam .unit)))
      (fun _ γ => SatE (ckaStT (ℓ := ℓ) (Pt := Pt)) ((1, 768), (1, 256)) γ)
      (2 ^ 20) := by
    have hq := liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .ptLam ()
      (noGrow_sessOK (P := P2R) .unit rfl (fun _ _ _ => trivial))
    have hc : 0 + 97 * (24 + tyDomBits (AtomicGroupOp.dom ℓ Pt .ptLam) ()) + 312 * 1024 + w + 33310 ≤ 2 ^ 20 := by
      dsimp only [AtomicGroupOp.dom, tyDomBits]
      have hc0 : 97 * 24 + 312 * 1024 + 192 + 33310 ≤ 2 ^ 20 := by norm_num
      linarith
    exact (liftSessReE_inl_sessOK hq).conseq (fun _ h => h) (fun _ _ _ _ => sat_ckaSt hPt _) hc
  have hthen := (liftSessReE_caseSum_sessOK
    (Q := fun (_ : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ)) γ =>
      SatE (ckaStT (ℓ := ℓ) (Pt := Pt)) ((1, 768), (1, 256)) γ)
    hscr
    ((noGrow_sessOK (.inl .v0) rfl (fun _ _ _ => sat_ckaSt hPt _)) <~ (Nat.zero_le _))
    (hptLam.conseq (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add _).le
  let P2L : Env (PtT :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) → Prop :=
    fun ρ₂ => P1 (envTl ρ₂) ∧ True
  have hbvLit : SOKw A (WD16 hw0 qc) P2L (lReE hw0 (.inr (sOpPure (.bv256Lit 0#256) .unit)))
      (fun _ γ => SatE (ckaStT (ℓ := ℓ) (Pt := Pt)) ((1, 768), (1, 256)) γ)
      (2 ^ 20) := by
    have hp : SOKw A (WD16 hw0 qc) P2L (lReE hw0 (sOpPure (.bv256Lit 0#256) .unit)) (fun _ _ => True) 10000 :=
      (liftSessReE_pureOp_sessOK hw64 A qc (.bv256Lit 0#256)
        (noGrow_sessOK (P := P2L) (Q := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
        (fun _ _ _ _ => by
          have hc : 16 * 192 * 4 < 2 ^ 64 := by norm_num
          have hcost : (atomicPureOps ℓ Pt).cost (.bv256Lit 0#256) = 2 := rfl
          have hio : (atomicPureOps ℓ Pt).ioW (.bv256Lit 0#256) () = 2 := rfl
          refine ⟨valFitsW_bv256 hw64 0#256, ?_, trivial, ?_⟩
          · change opFitsK * w * (2 + 1) < 2 ^ w
            dsimp only [opFitsK]
            exact lt_of_lt_of_le (lt_of_le_of_lt
              ((Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 16 hw192)).trans (by norm_num)) hc) h2pow
          · rw [hcost, hio]; norm_num)) <~ (Nat.zero_add 10000).le
    exact (liftSessReE_inr_sessOK hp).conseq (fun _ h => h) (fun _ _ _ _ => sat_ckaSt hPt _) (by norm_num)
  have helse := (liftSessReE_caseSum_sessOK
    (Q := fun (_ : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ)) γ =>
      SatE (ckaStT (ℓ := ℓ) (Pt := Pt)) ((1, 768), (1, 256)) γ)
    hscr
    (hbvLit.conseq (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) le_rfl)
    ((noGrow_sessOK (.inr .v0) rfl (fun _ _ _ => sat_ckaSt hPt _)) <~ (Nat.zero_le _))) <~ (Nat.zero_add _).le
  have hite := liftSessReE_ite_sessOK hcond hthen helse
  exact (liftSessReE_letE_sessOK
    (Qb := fun (_ : Env Γ) γ =>
      SatE (ckaStT (ℓ := ℓ) (Pt := Pt)) ((1, 768), (1, 256)) γ)
    hst hite).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)

/-- `SessOK` for `sanAtAtomicE T tE stE`: preserves `(keptShp q j).1` (`≤ Bt + Bst + 2 ^ 20`). -/
theorem sanAtAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (T q j : ℕ) (hT : Fits w T) (hTSk : T ≤ skCap q) (hnc1 : Fits w (natCap j + 1))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {tE : Expr (aSessOps) Γ .nat}
 {stE : Expr (aSessOps) Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
 {Bt Bst : ℕ}
 (ht : SOKw A (WD16 (by omega) qc) P (lReE (by omega) tE) (fun _ _ => True) Bt)
 (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE)
 (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 st) Bst) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (sanAtAtomicE T tE stE))
      (fun _ st' => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 st')
      (Bt + Bst + 2 ^ 20) := by
  let hw0 : 0 < w := by omega
  let rsShp : Shp (fsRecvStT (ℓ := ℓ) (Pt := Pt)) := ((1, 256), (natCap j, (skCap q, (natCap j, (1, 256)))))
  dsimp only [sanAtAtomicE, f8Mk, eLet]
  have harg := liftSessReE_pair_sessOK ht hst
  let tTop := Ty.prod .nat (fig8StT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ True ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 (envHd ρ₁).2
  have hvrNew : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.tset (f8VR (.snd .v0)) (.fst .v0)
          (.caseOpt (.tget (f8VR (.snd .v0)) (.fst .v0)) .none (.some (sanRSAtomicE T .v0)))))
      (fun _ vr' => SatE (.tbl (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt)))) rsShp vr') 0 := by
    have hm0 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (f8VR (.snd .v0)))
        (fun _ vr => SatE (.tbl (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt)))) rsShp vr) 0 :=
      noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨_, st⟩, _⟩); exact hp₁.2.2.2.2.2.1
    have hi0 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.fst .v0))
        (fun _ _ => True) 0 := noGrow_sessOK _ rfl (fun _ _ _ => trivial)
    have htget : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.tget (f8VR (.snd .v0)) (.fst .v0)))
        (fun _ ov => ∀ v, ov = some v → SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShp v) 0 :=
      noGrow_sessOK _ rfl fun ρ₁ hp₁ _ v hv => by
        rcases ρ₁ with (_ | ⟨⟨t0, st⟩, _⟩)
        have h1 : SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShp (st.2.2.2.1 t0) := hp₁.2.2.2.2.2.1 t0
        simp only [f8VR, Expr.eval, Expr.v0, Env.get_cons_zero] at hv
        rw [hv] at h1; exact h1
    have hsanSome : SOKw A (WD16 hw0 qc)
        (fun ρ₂ : Env (fsRecvStT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) =>
          P1 (envTl ρ₂) ∧ SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShp (envHd ρ₂))
        (lReE hw0 (.some (sanRSAtomicE T .v0)))
        (fun _ ov => SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShp ov) 0 := by
      have hv0 : SOKw A (WD16 hw0 qc)
          (fun ρ₂ : Env (fsRecvStT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) =>
            P1 (envTl ρ₂) ∧ SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShp (envHd ρ₂))
          (lReE hw0 .v0)
          (fun _ v => v.2.1 ≤ natCap j ∧ ∀ p ∈ v.2.2, p.1 ≤ natCap j) 0 :=
        noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨v, _⟩)
          exact ⟨hp₂.2.2.1, fun p hp => (hp₂.2.2.2.2 p hp).1⟩
      exact (liftSessReE_some_sessOK (sanRSAtomicE_sessOK T (natCap j) (skCap q) hT hTSk hv0)).conseq
        (fun _ h => h) (fun _ _ _ ⟨v', hEq, hv'⟩ => by rw [hEq]; exact hv'.1) le_rfl
    have ha0 := liftSessReE_caseOpt_sessOK
      (Q := fun (_ : Env (tTop :: Γ)) ov =>
        SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShp ov)
      htget
      (noGrow_sessOK .none rfl (fun _ _ _ => (trivial : SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShp none)))
      hsanSome
    exact (liftSessReE_tset_sessOK hm0 hi0 ha0).conseq (fun _ h => h)
      (fun _ tbl' _ ⟨m₀, k, v, hEq, hm, _, hv⟩ i => by
        rw [hEq]; by_cases hi : i = k
        · simp [hi]; exact hv
        · simp [hi]; exact hm i)
      (by omega)
  have hgamma := sanGammaAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite (natCap j) hnc1
    (P := P1) (stE := .snd .v0)
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨_, st⟩, _⟩); exact hp₁.2.2.2.2.2.2.2.2)
  have hid0 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (f8Id (.snd .v0)))
      (fun _ _ => True) 0 := noGrow_sessOK _ rfl (fun _ _ _ => trivial)
  have hroot0 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (f8Root (.snd .v0))) (fun _ r => SatE BV256 (1, 256) r) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ => sat_bv256 _)
  have hvs0 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (f8VS (.snd .v0)))
      (fun _ vs => SatE (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt))) ((1, 256), natCap j) vs) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨_, st⟩, _⟩); exact hp₁.2.2.2.2.1
  have hcur0 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (f8Cur (.snd .v0))) (fun _ op => SatE (.opt PtT) (1, 768) op) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ => sat_optPt hPt _)
  have htcur0 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (f8Tcur (.snd .v0))) (fun _ tc => tc ≤ natCap j) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨_, st⟩, _⟩); exact hp₁.2.2.2.2.2.2.2.2
  have hbody := liftSessReE_pair_sessOK hid0
    (liftSessReE_pair_sessOK hroot0 (liftSessReE_pair_sessOK hvs0 (liftSessReE_pair_sessOK hvrNew
          (liftSessReE_pair_sessOK hgamma (liftSessReE_pair_sessOK hcur0 htcur0)))))
  exact (liftSessReE_letE_sessOK
    (Qb := fun (_ : Env Γ) st' =>
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 st')
    harg hbody).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)

/-- `SessOK` for `runFig8WithIds idA idB ckaRecvExpr arg` (`≤ Barg + 2 ^ 21`). -/
theorem ckaRecvExpr_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {arg : Expr (aSessOps) Γ (.prod ckaStT PtT)}
 {Barg : ℕ}
 (harg : SOKw A (WD16 (by omega) qc) P (lReE (by omega) arg) (fun _ _ => True) Barg) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (runFig8WithIds idA idB (ckaRecvExpr ℓ Pt C Dh encPt encT lam) arg))
      (fun _ _ => True) (Barg + 2 ^ 21) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h768 : Fits w 768 := lt_of_lt_of_le (by norm_num) h2pow
  have hBaseW : (WD16 (by omega) qc).q (grpTag C K Dh encPt encT decT lam I .ptBase) () ≤ 400000 := by
    have hq := hSuite.xq_prim (grpG1 (W := W) C K Dh encPt encT decT lam .ptBase) () () trivial
    have hc : polyPrimWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I) w
        (grpG1 (W := W) C K Dh encPt encT decT lam .ptBase) () ≤ 400000 := by
      dsimp only [grpG1, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface,
        withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, grpTbl,
        atomicSessionOps, atomicFig8Ops, ReductionDsl.atomicFsOps, atomicGroupOps,
        Ops.sum, sLayPtK, PtT, tyDomBits]
      linarith
    exact hq.trans hc
  have hDhW : ∀ (k : BitVec 256) (p : Pt), (BitCodec.encode p).length ≤ 768 → (WD16 (by omega) qc).q
        (grpTag C K Dh encPt encT decT lam I .ptDh) (k, p) ≤ 500000 := by
    intro k p _
    have hq := hSuite.xq_prim (grpG1 (W := W) C K Dh encPt encT decT lam .ptDh)
      ((1, 256), (1, 768)) (k, p) ⟨sat_bv256 k, sat_pt768 hPt p⟩
    have hc : polyPrimWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I) w
        (grpG1 (W := W) C K Dh encPt encT decT lam .ptDh) ((1, 256), (1, 768)) ≤ 500000 := by
      dsimp only [grpG1, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface,
        withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, grpTbl,
        atomicSessionOps, atomicFig8Ops, ReductionDsl.atomicFsOps, atomicGroupOps,
        Ops.sum, sLayPtK, BV256, PtT, tyDomBits]
      linarith
    exact hq.trans hc
  have hf := ckaRecvExpr_sessOK (I := I) (A := A) (Wd := WD16 (by omega) qc) h768 hBaseW
    (fun p _ => (hPt p).trans (by norm_num)) hDhW (fun _ _ q0 _ _ => (hPt q0).trans (by norm_num))
  have hm : max 400000 500000 = 500000 := Nat.max_eq_right (by norm_num)
  have hc21 : 500000 + 2 ^ 19 ≤ (2 : ℕ) ^ 21 := by norm_num
  exact (runFig8WithIds_poly_sessOK hw64 hw192 idA idB (a := .prod ckaStT PtT) (b := .prod ckaStT PtT)
    (Pf := fun va => (BitCodec.encode va.2).length ≤ 768) (Qf := fun _ _ => True) harg
    (fun _ va _ _ => (hPt va.2).trans (by norm_num)) (hf <~T le_rfl)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by rw [hm]; linarith)

/-- `SessOK` for `runFig8WithIds idA idB prngUpExpr arg` (`≤ Barg + 2 ^ 21`). -/
theorem prngUpExpr_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {arg : Expr (aSessOps) Γ (.prod BV256 PtT)}
 {Barg : ℕ}
 (harg : SOKw A (WD16 (by omega) qc) P (lReE (by omega) arg) (fun _ _ => True) Barg) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (runFig8WithIds idA idB (prngUpExpr ℓ Pt C Dh encPt encT lam) arg))
      (fun _ _ => True) (Barg + 2 ^ 21) := by
  have hExt : ∀ (σ : BitVec 256) (p : Pt), (BitCodec.encode p).length ≤ 768 → (WD16 (by omega) qc).q
        (grpTag C K Dh encPt encT decT lam I .extractPrfTag) (σ, p) ≤ 500000 := by
    intro σ p _
    have hq := hSuite.xq_prim (grpG1 (W := W) C K Dh encPt encT decT lam .extractPrfTag)
      ((1, 256), (1, 768)) (σ, p) ⟨sat_bv256 σ, sat_pt768 hPt p⟩
    have hc : polyPrimWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I) w
        (grpG1 (W := W) C K Dh encPt encT decT lam .extractPrfTag)
        ((1, 256), (1, 768)) ≤ 500000 := by
      dsimp only [grpG1, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface,
        withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, grpTbl,
        atomicSessionOps, atomicFig8Ops, ReductionDsl.atomicFsOps, atomicGroupOps,
        Ops.sum, sLayPtK, BV256, PtT, tyDomBits]
      linarith
    exact hq.trans hc
  have hExp : ∀ t : BitVec 256, (WD16 (by omega) qc).q
        (grpTag C K Dh encPt encT decT lam I .rootExpandPrg) t ≤ 500000 := by
    intro t
    have hq := hSuite.xq_prim (grpG1 (W := W) C K Dh encPt encT decT lam .rootExpandPrg) (1, 256) t (sat_bv256 t)
    have hc : polyPrimWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I) w
        (grpG1 (W := W) C K Dh encPt encT decT lam .rootExpandPrg) (1, 256) ≤ 500000 := by
      dsimp only [grpG1, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface,
        withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, grpTbl,
        atomicSessionOps, atomicFig8Ops, ReductionDsl.atomicFsOps, atomicGroupOps,
        Ops.sum, sLayPtK, BV256, tyDomBits]
      linarith
    exact hq.trans hc
  have hf := prngUpExpr_sessOK (I := I) (A := A) (Wd := WD16 (by omega) qc) hw64 hExt hExp
  have hc21 : (500000 + 500000) + 2 ^ 19 ≤ (2 : ℕ) ^ 21 := by norm_num
  exact (runFig8WithIds_poly_sessOK hw64 hw192 idA idB (a := .prod BV256 PtT) (b := .prod BV256 BV256)
    (Pf := fun va => (BitCodec.encode va.2).length ≤ 768) (Qf := fun _ _ => True) harg
    (fun _ va _ _ => (hPt va.2).trans (by norm_num)) (hf <~T le_rfl)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by linarith)

/-! ### Heartbeat-Split `aeadDecExpr_fits_poly_sessOK` & `fsRecvExpr_fits_poly_sessOK` (`0` `maxHeartbeats`!) -/


abbrev aeadArgT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT)

abbrev aeadMksT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod BV256 (.prod BV128 U32))


end AutoVars

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem aeadDec_parse_fits_ok
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {Wd : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 (hw : 64 ≤ w) {ptCap wLen pqCap adCap bLit8 bApp0 bParse : ℕ}
 (hWLenFit : Fits w (9 * (wLen + 8) + 1))
 (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
 (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
 (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
 (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen → Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
 (ser, List.replicate 8 0#8) ≤ bApp0)
 (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
 Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
 (ser ++ List.replicate 8 0#8) ≤ bParse) :
    let P0t : Env [aeadArgT ℓ Pt, .prod IdKey IdKey] → Prop := fun ρ =>
      (let (_, (((_, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
       ser.length ≤ wLen ∧ optPtBitsLe ptCap T? ∧
       pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap) ∧ True
    SOKw A Wd P0t
      (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .signalMsgParse)) (Expr.op (O := aFig8Ops)
            (Sum.inl (Sum.inl .bytesAppend8))
            (.pair (.fst (.fst (.snd (.snd (.var .zero))))) (Expr.op (O := aFig8Ops)
                (Sum.inl (Sum.inl (.bytesLit 8 (List.replicate 8 0#8)))) .unit)))))
      (fun ρ (res : (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).denote) =>
        ∀ hdr ct pq ad?, res = some (hdr, (ct, (pq, ad?))) →
          ct.length + pq.length + optBytesLen ad? ≤ (envHd ρ).2.2.1.1.length + 8)
      (bLit8 + bApp0 + bParse) := by
  intro P0t
  have hlit8 : SOKw A Wd P0t (lRE I hw0 (Expr.op (O := aFig8Ops)
          (Sum.inl (Sum.inl (.bytesLit 8 (List.replicate 8 0#8)))) .unit))
      (fun _ bs => bs = List.replicate 8 0#8) bLit8 :=
    (liftReE_op_atomicPure (.bytesLit 8 (List.replicate 8 0#8)) (liftReE_unit P0t) (Bo := bLit8)
      (fun _ x _ _ _ => by
        cases x
        exact ⟨valFitsW_bytes_of_le (M := 8) (lt_of_lt_of_le (by norm_num : 9 * 8 + 1 < 2 ^ 64)
          (Nat.pow_le_pow_right (by omega) hw))
          (show (List.replicate 8 (0#8 : BitVec 8)).length ≤ 8 by simp),
          fits_opIo_small hw (by decide : 1 + ((8 + 31) / 32 + 1) ≤ 10000), hLit8, rfl⟩)) <~ (by omega)
  have hser0 : SOKw A Wd P0t (lRE I hw0 (.fst (.fst (.snd (.snd (.var .zero))))))
      (fun ρ s => s = (envHd ρ).2.2.1.1) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) (fun _ _ _ => le_rfl)
  have happ0 : SOKw A Wd P0t (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .bytesAppend8))
          (.pair (.fst (.fst (.snd (.snd (.var .zero))))) (Expr.op (O := aFig8Ops)
              (Sum.inl (Sum.inl (.bytesLit 8 (List.replicate 8 0#8)))) .unit))))
      (fun ρ bs => bs = (envHd ρ).2.2.1.1 ++ List.replicate 8 0#8) (bLit8 + bApp0) :=
    (liftReE_op_atomicPure .bytesAppend8 (liftReE_pair hser0 hlit8) (Bo := bApp0)
      (fun ρ p hP hp _ => by
        rcases ρ with _ | ⟨⟨_, _, ⟨⟨ser, _⟩, _⟩⟩, _⟩
        have hpe : p = (ser, List.replicate 8 0#8) := Prod.ext hp.1 hp.2; subst hpe
        have htake : (List.replicate 8 (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 := by simp
        have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, List.replicate 8 0#8) =
            ser ++ List.replicate 8 0#8 := by
          change ser ++ (List.replicate 8 (0#8 : BitVec 8)).take 8 = _; rw [htake]
        have hserLe : ser.length ≤ wLen := hP.1.1
        have hblen : (ser ++ List.replicate 8 (0#8 : BitVec 8)).length = ser.length + 8 := by
          rw [List.length_append, List.length_replicate]
        have ha := Nat.div_le_div_right (c := 32) (by omega : ser.length + 31 ≤ wLen + 8 + 31)
        have hb := Nat.div_le_div_right (c := 32)
          (by omega : (ser ++ List.replicate 8 0#8).length + 31 ≤ wLen + 8 + 31)
        have hio : Fits w (opFitsK * w * ((aFig8Ops).ioW
            (Sum.inl (Sum.inl .bytesAppend8)) (ser, List.replicate 8 0#8) + 1)) := by
          refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoApp
          change (1 + ((ser.length + 31) / 32 + 1) + ((8 + 31) / 32 + 1)) +
            (((AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, List.replicate 8 0#8)).length + 31) / 32 + 1) + 1 ≤ _
          rw [hres]; omega
        refine ⟨?_, hio, hApp0 ser hserLe, hres⟩
        rw [hres]; exact valFitsW_bytes_of_le (M := wLen + 8) hWLenFit (by omega))) <~ (by omega)
  exact liftReE_op_atomicPure .signalMsgParse happ0 (Bo := bParse)
    (fun ρ body hP hbody _ => by
      rcases ρ with _ | ⟨⟨_, _, ⟨⟨ser, _⟩, _⟩⟩, _⟩
      have hbEq : body = ser ++ List.replicate 8 0#8 := hbody
      have hserLe : ser.length ≤ wLen := hP.1.1
      have hblen : body.length = ser.length + 8 := by rw [hbEq, List.length_append, List.length_replicate]
      have hsum_all : ∀ hdr ct pq ad?, AtomicPureOp.eval ℓ Pt .signalMsgParse body = some (hdr, (ct, (pq, ad?))) →
          ct.length + pq.length + optBytesLen ad? ≤ ser.length + 8 := fun hdr ct pq ad? hm => by
        have := signalMsgParse_eval_sum_le ℓ Pt body hm; omega
      have hfit : ValFitsW w (sEnc) (.opt signalParsedT) (AtomicPureOp.eval ℓ Pt .signalMsgParse body) := by
        generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
        cases parsed with
        | none => trivial
        | some v' =>
            rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩
            have hs := hsum_all _ _ _ _ hpm
            have hctLe : ct.length ≤ wLen + 8 := by omega
            have hpqLe : pq.length ≤ wLen + 8 := by omega
            refine ⟨⟨valFitsW_u8 hw v8, valFitsW_pk hw pk, valFitsW_u32 hw u1, valFitsW_u32 hw u2⟩,
              valFitsW_bytes_of_le (M := wLen + 8) hWLenFit hctLe,
              valFitsW_bytes_of_le (M := wLen + 8) hWLenFit hpqLe, ?_⟩
            cases ad? with
            | none => trivial
            | some a =>
                have haLe : a.length ≤ wLen + 8 := by simp [optBytesLen] at hs; omega
                exact valFitsW_bytes_of_le (M := wLen + 8) hWLenFit haLe
      have hio : Fits w (opFitsK * w * ((aFig8Ops).ioW (Sum.inl (Sum.inl .signalMsgParse)) body + 1)) := by
        have hbin : (body.length + 31) / 32 ≤ (wLen + 8 + 31) / 32 := Nat.div_le_div_right (by omega)
        refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoParse
        change ((body.length + 31) / 32 + 1) +
          ReductionDsl.Ty.io (.opt signalParsedT) (AtomicPureOp.eval ℓ Pt .signalMsgParse body) + 1 ≤ _
        generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
        cases parsed with
        | none => change _ + 1 + 1 ≤ _; omega
        | some v' =>
            rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩
            have hs := hsum_all _ _ _ _ hpm
            have hct := Nat.div_le_div_right (c := 32) (by omega : ct.length + 31 ≤ wLen + 8 + 31)
            have hpq := Nat.div_le_div_right (c := 32) (by omega : pq.length + 31 ≤ wLen + 8 + 31)
            cases ad? with
            | none =>
                have : ReductionDsl.Ty.io (.opt signalParsedT) (some ((v8, pk, u1, u2), ct, pq, none)) =
                    1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
                      (1 + ((pq.length + 31) / 32 + 1) + 1))) := rfl
                rw [this]; omega
            | some a =>
                have had := Nat.div_le_div_right (c := 32)
                  (by simp [optBytesLen] at hs; omega : a.length + 31 ≤ wLen + 8 + 31)
                have : ReductionDsl.Ty.io (.opt signalParsedT) (some ((v8, pk, u1, u2), ct, pq, some a)) =
                    1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
                      (1 + ((pq.length + 31) / 32 + 1) + (1 + ((a.length + 31) / 32 + 1))))) := rfl
                rw [this]; omega
      exact ⟨hfit, hio, hbEq ▸ hParse ser hserLe, hsum_all⟩)

private theorem aeadDec_hdr_env_ok
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {Wd : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 (hw : 64 ≤ w) {ptCap wLen pqCap adCap : ℕ}
 (hIoPqEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) + ((pqCap + 31) / 32 + 1) + 1 + 1)))
 (hIoAdEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) + ((adCap + 31) / 32 + 1) + 1 + 1)))
 {bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat : ℕ}
 (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
 (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
 (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap → Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
 (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
 (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
 (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
 (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
 (hU32OfNat : ∀ n : ℕ, Fits w n → Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
 (ρ₀ : Env (aeadMksT ℓ Pt :: signalParsedT :: [aeadArgT ℓ Pt, .prod IdKey IdKey]))
 {encKey macKey : BitVec 256} {iv : BitVec 128} {u0 pn : BitVec 32}
 {hdr : BitVec 8 × PublicKey × BitVec 32 × BitVec 32}
 {ct pqP pqPub ser : List (BitVec 8)} {adP? adPub? : Option (List (BitVec 8))}
 {seed aSalt cSalt : BitVec 256} {i t : ℕ} {T? : Option Pt} {tag : BitVec 64}
 {idA idB : IdentityKey}
 (hEq0 : ρ₀ = .cons (encKey, macKey, iv, u0) (.cons (hdr, ct, pqP, adP?)
 (.cons (seed, (((i, (t, T?)), (pn, pqPub, aSalt, adPub?)), ((ser, tag), cSalt))) (.cons (idA, idB) .nil))))
 (hserLe : ser.length ≤ wLen)
 (hsumLe : ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8)
 (hTpt : optPtBitsLe ptCap T?)
 (hpqPubLe : pqPub.length ≤ pqCap)
 (hadPubLe : optBytesLen adPub? ≤ adCap)
 {P2 : Env (aeadMksT ℓ Pt :: signalParsedT :: [aeadArgT ℓ Pt, .prod IdKey IdKey]) → Prop}
 (hP2Eq : ∀ ρ'', P2 ρ'' → ρ'' = ρ₀) :
    let wPq : ℕ := Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub)
    let wAd : ℕ := Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)
    SOKw A Wd P2
      (lRE I hw0 (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u8Eq))
            (.pair (.fst (.fst (.var (.succ .zero)))) (Expr.op (O := aFig8Ops)
                (Sum.inl (Sum.inl (.u8Lit currentVersion))) .unit)))
          (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .pkEq)) (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
                (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
                  (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
                  (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero)))))
            (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u32Eq))
                (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero))))))
                  (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u32OfNat))
                    (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1)))))
              (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u32Eq))
                  (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero))))))
                    (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
                (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl (.bytesEq 32 32)))
                    (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
                      (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
                  (optBytesEqExpr ℓ Pt C Dh encPt encT lam (.snd (.snd (.snd (.var (.succ .zero)))))
                    (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))))))))
      (fun _ _ => True)
      ((bU8Lit + bU8Eq) + ((max (bPkLit + bPkOf) bPtEnc + bPkEq) +
        ((bU32OfNat + bU32Eq) + (bU32Eq + (wPq + wAd))))) := by
  intro wPq wAd
  subst hEq0
  have hsrk : SOKw A Wd P2 (lRE I hw0 (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
          (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
          (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))
      (fun _ _ => True) (max (bPkLit + bPkOf) bPtEnc) := by
    have hopt : SOKw A Wd P2 (lRE I hw0 (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero)))))))))
        (fun _ op => optPtBitsLe ptCap op) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
        (fun ρ'' hP _ => by rw [hP2Eq ρ'' hP]; exact hTpt) (fun _ _ _ => le_rfl)
    exact (srkExpr_sessOK hw _ hopt hPkLit hPkOf hPtEnc).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)
  have hu8Eq : SOKw A Wd P2 (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u8Eq))
          (.pair (.fst (.fst (.var (.succ .zero)))) (Expr.op (O := aFig8Ops)
              (Sum.inl (Sum.inl (.u8Lit currentVersion))) .unit))))
      (fun _ _ => True) (bU8Lit + bU8Eq) :=
    liftReE_of_qFree _ rfl
      (fun _ _ _ => ⟨⟨trivial, ⟨trivial, valFitsW_u8 hw currentVersion,
        fits_opIo_small hw (by decide : 1 + 1 ≤ 10000)⟩⟩,
        trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩)
      (fun _ _ _ => trivial)
      (fun ρ'' hP _ => by
        rw [hP2Eq ρ'' hP]
        change (0 + (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) ())) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) (hdr.1, currentVersion) ≤ _
        have := hU8Eq (hdr.1, currentVersion); omega)
  have hpkEq : SOKw A Wd P2 (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .pkEq))
          (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
            (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
              (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
              (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))))
      (fun _ _ => True) (max (bPkLit + bPkOf) bPtEnc + bPkEq) :=
    (liftReE_op_atomicPure .pkEq (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_fst
        (liftReE_var (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0) P2 (.succ .zero))))) hsrk)
      (Q := fun _ _ => True) (Bo := bPkEq)
      (fun _ p _ _ _ => ⟨trivial,
        fits_opIo_small hw (by decide : (1 + 2 + 2) + 1 ≤ 10000), hPkEq p, trivial⟩)) <~T (by omega)
  have hu32Eq1 : SOKw A Wd P2 (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u32Eq))
          (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero))))))
            (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u32OfNat))
              (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1))))))
      (fun _ _ => True) (bU32OfNat + bU32Eq) := by
    have h1 : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
    refine liftReE_of_qFree _ rfl ?_ (fun _ _ _ => trivial) ?_
    · intro ρ'' hP hfit
      rw [hP2Eq ρ'' hP] at hfit ⊢
      have hiFit : Fits w (i - 1) := lt_of_le_of_lt (Nat.sub_le i 1) hfit.2.2.1.2.1.1.1
      exact ⟨⟨trivial, ⟨⟨trivial, h1⟩, valFitsW_u32 hw _, fits_u32OfNat_ioW hw hiFit⟩⟩,
        trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩
    · intro ρ'' hP hfit
      rw [hP2Eq ρ'' hP] at hfit ⊢
      have hiFit : Fits w (i - 1) := lt_of_le_of_lt (Nat.sub_le i 1) hfit.2.2.1.2.1.1.1
      change (0 + (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) (i - 1))) +
        Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) _ ≤ _
      exact Nat.add_le_add (by rw [Nat.zero_add, Nat.zero_add]; exact hU32OfNat (i - 1) hiFit) (hU32Eq _)
  have hu32Eq2 : SOKw A Wd P2 (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u32Eq))
          (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero))))))
            (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
      (fun _ _ => True) bU32Eq :=
    liftReE_of_qFree _ rfl
      (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩)
      (fun _ _ _ => trivial)
      (fun ρ'' hP _ => by
        rw [hP2Eq ρ'' hP]
        change 0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) (hdr.2.2.2, pn) ≤ _
        have := hU32Eq (hdr.2.2.2, pn); omega)
  have hpqEq : SOKw A Wd P2 (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl (.bytesEq 32 32)))
          (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
            (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))))
      (fun _ _ => True) wPq :=
    liftReE_of_qFree _ rfl
      (fun ρ'' hP _ => by
        rw [hP2Eq ρ'' hP]
        refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
        refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoPqEq
        change (1 + ((pqP.length + 31) / 32 + 1) + ((pqPub.length + 31) / 32 + 1)) + 1 + 1 ≤ _
        have h1 := Nat.div_le_div_right (c := 32) (by omega : pqP.length + 31 ≤ wLen + 8 + 31)
        have h2 := Nat.div_le_div_right (c := 32) (by omega : pqPub.length + 31 ≤ pqCap + 31)
        omega)
      (fun _ _ _ => trivial)
      (fun ρ'' hP _ => by rw [hP2Eq ρ'' hP]; change 0 + wPq ≤ wPq; omega)
  have hadEq : SOKw A Wd P2 (lRE I hw0 (optBytesEqExpr ℓ Pt C Dh encPt encT lam
          (.snd (.snd (.snd (.var (.succ .zero)))))
          (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))))
      (fun _ _ => True) wAd :=
    liftReE_of_qFree _ rfl
      (fun ρ'' hP _ => by
        rw [hP2Eq ρ'' hP]
        cases adP? with
        | none => cases adPub? <;> exact ⟨trivial, trivial, trivial⟩
        | some a =>
            cases adPub? with
            | none => exact ⟨trivial, trivial, trivial⟩
            | some b =>
                refine ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, trivial, ?_⟩⟩
                refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoAdEq
                change (1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) + 1 + 1 ≤ _
                have ha : a.length ≤ wLen + 8 := by simp [optBytesLen] at hsumLe; omega
                have hb : b.length ≤ adCap := by simp [optBytesLen] at hadPubLe; exact hadPubLe
                have h1 := Nat.div_le_div_right (c := 32) (by omega : a.length + 31 ≤ wLen + 8 + 31)
                have h2 := Nat.div_le_div_right (c := 32) (by omega : b.length + 31 ≤ adCap + 31)
                omega)
      (fun _ _ _ => trivial)
      (fun ρ'' hP _ => by
        rw [hP2Eq ρ'' hP]
        cases adP? with
        | none => cases adPub? <;> exact Nat.zero_le _
        | some a =>
            cases adPub? with
            | none => exact Nat.zero_le _
            | some b =>
                change 0 + (0 + (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b))) ≤ _
                simp only [Nat.zero_add]; exact le_rfl)
  exact (liftReE_and hu8Eq (liftReE_and hpkEq (liftReE_and hu32Eq1
    (liftReE_and hu32Eq2 (liftReE_and hpqEq hadEq))))) <~T le_rfl

theorem aeadDecExpr_fits_poly_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {Wd : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 (hw : 64 ≤ w)
 {ptCap wLen pqCap adCap : ℕ}
 (hℓ : Fits w (8 * ℓ))
 (hWLenFit : Fits w (9 * (wLen + 8) + 1))
 (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
 (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
 (hIoPqEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) + ((pqCap + 31) / 32 + 1) + 1 + 1)))
 (hIoAdEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) + ((adCap + 31) / 32 + 1) + 1 + 1)))
 {bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
 bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
 (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
 (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
 (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen → Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
 (ser, List.replicate 8 0#8) ≤ bApp0)
 (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
 Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
 (ser ++ List.replicate 8 0#8) ≤ bParse)
 (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
 (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
 (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
 (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
 Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
 (ser, toLEBytes 8 tag) ≤ bAppTag)
 (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
 (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
 (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap → Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
 (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
 (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
 (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
 (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
 (hU32OfNat : ∀ n : ℕ, Fits w n → Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
 (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64) (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
 (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
 (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
 ser.length ≤ wLen →
 ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
 pqPub.length ≤ pqCap → optBytesLen adPub? ≤ adCap →
 Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
 (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
 Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
 (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
 Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
 Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SOKw A Wd
      (fun ρ : Env [aeadArgT ℓ Pt, .prod IdKey IdKey] =>
        let (_, (((_, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
        ser.length ≤ wLen ∧ optPtBitsLe ptCap T? ∧
        pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap)
      (lRE I hw0 (aeadDecExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True)
      (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
        bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
        2 * bU32Eq + bU32OfNat + bJoint) := by
  dsimp only [aeadDecExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opSym,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opPure]
  let P0 : Env [aeadArgT ℓ Pt, .prod IdKey IdKey] → Prop := fun ρ =>
    let (_, (((_, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
    ser.length ≤ wLen ∧ optPtBitsLe ptCap T? ∧
    pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap
  have hcond : SOKw A Wd P0 (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .bv256Eq))
          (.pair (.snd (.snd (.snd (.var .zero)))) (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero))))))))))
      (fun _ _ => True) bBvEq :=
    liftReE_of_qFree _ rfl
      (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩)
      (fun _ _ _ => trivial)
      (fun ρ _ _ => by
        rcases ρ with _ | ⟨_, _⟩
        change 0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) _ ≤ bBvEq
        rw [Nat.zero_add]; exact hBvEq _)
  let P0t : Env [aeadArgT ℓ Pt, .prod IdKey IdKey] → Prop := fun ρ => P0 ρ ∧ True
  have hparse := aeadDec_parse_fits_ok (I := I) (A := A) (Wd := Wd) hw
    (ptCap := ptCap) (pqCap := pqCap) (adCap := adCap)
    hWLenFit hIoApp hIoParse hLit8 hApp0 hParse
  let P1 : Env (signalParsedT :: [aeadArgT ℓ Pt, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P0t (envTl ρ') ∧
    ((envHd ρ').2.1.length + (envHd ρ').2.2.1.length +
      optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.1.1.length + 8)
  have hmU32Lit : SOKw A Wd P1 (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl (.u32Lit 0#32))) .unit))
      (fun _ _ => True) bU32Lit :=
    (liftReE_op_atomicPure (.u32Lit 0#32) (liftReE_unit P1) (Q := fun _ _ => True) (Bo := bU32Lit)
      (fun _ u _ _ _ => by
        cases u
        exact ⟨valFitsW_u32 hw 0#32, fits_opIo_small hw (by decide : 1 + 1 ≤ 10000), hU32Lit, trivial⟩)) <~T (by omega)
  have hmMks : SOKw A Wd P1 (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inr (Sum.inr .deriveMsgKeys)))
          (.pair (.fst (.var (.succ .zero))) (.pair (Expr.op (O := aFig8Ops)
              (Sum.inl (Sum.inl (.u32Lit 0#32))) .unit)
              (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))))))))
      (fun _ _ => True) (bU32Lit + bDerive) := by
    have hv := liftReE_var (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0) P1
      (.succ .zero : Var (signalParsedT :: [aeadArgT ℓ Pt, .prod IdKey IdKey]) (aeadArgT ℓ Pt))
    have hseed := liftReE_fst hv
    have hsalt := liftReE_some (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd
      (liftReE_fst (liftReE_snd hv))))))
    exact (liftReE_op_sym .deriveMsgKeys (liftReE_pair hseed (liftReE_pair hmU32Lit hsalt)) (Bq := bDerive)
      (Q := fun _ _ => True)
      (fun _ x _ _ _ => hDerive x)
      (fun _ _ y _ _ _ _ => ⟨⟨valFitsW_bv256 hw y.1, valFitsW_bv256 hw y.2.1,
        valFitsW_bv128 hw y.2.2.1, valFitsW_u32 hw y.2.2.2⟩, trivial⟩)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)
  let Binner : ℕ := bU64Le + bAppTag + bU8Eq + bU8Lit + bPkEq +
    max (bPkLit + bPkOf) bPtEnc + 2 * bU32Eq + bU32OfNat + bJoint
  have hinner : SOKw A Wd
      (fun ρ'' : Env (aeadMksT ℓ Pt :: signalParsedT :: [aeadArgT ℓ Pt, .prod IdKey IdKey]) =>
        P1 (envTl ρ'') ∧ True)
      (lRE I hw0 (.ite (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inr (Sum.inr .signalMsgVerifyMac))) (.pair
                (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .bytesAppend8))
                  (.pair (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
                    (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u64LeBytes))
                      (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
                (.pair (.snd (.snd (.snd (.var (.succ .zero))))) (.pair
                    (.fst (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
                      (.var (.succ (.succ (.succ .zero))))
                      (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
                    (.pair
                      (.snd (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
                        (.var (.succ (.succ (.succ .zero))))
                        (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
                      (.fst (.snd (.var .zero))))))))
            (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u8Eq)) (.pair (.fst (.fst (.var (.succ .zero))))
                  (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl (.u8Lit currentVersion))) .unit)))
              (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .pkEq))
                  (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
                    (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
                      (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
                      (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero)))))
                (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u32Eq))
                    (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero))))))
                      (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u32OfNat))
                        (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1)))))
                  (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u32Eq))
                      (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero))))))
                        (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
                    (.and (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl (.bytesEq 32 32)))
                        (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
                          (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
                      (optBytesEqExpr ℓ Pt C Dh encPt encT lam (.snd (.snd (.snd (.var (.succ .zero)))))
                        (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))))))))
          (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inr (Sum.inr .aes256CbcDec))) (.pair (.fst (.var .zero))
              (.pair (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var (.succ .zero)))))))
          .none))
      (fun _ _ => True) Binner := by
    refine sessOK_by_env fun ρ₀ hρ₀ => ?_
    rcases ρ₀ with _ | ⟨⟨encKey, macKey, iv, u0⟩, _ | ⟨⟨hdr, ct, pqP, adP?⟩,
      _ | ⟨⟨seed, ⟨⟨⟨i, t, T?⟩, ⟨pn, pqPub, aSalt, adPub?⟩⟩, ⟨⟨ser, tag⟩, cSalt⟩⟩⟩, _ | ⟨⟨idA, idB⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
    let idsPair := if t % 2 = 1 then (idA, idB) else (idB, idA)
    let idS := idsPair.1
    let idR := idsPair.2
    let P2 : Env (aeadMksT ℓ Pt :: signalParsedT :: [aeadArgT ℓ Pt, .prod IdKey IdKey]) → Prop :=
      fun ρ'' =>
        (P1 (envTl ρ'') ∧ True) ∧
          ρ'' = .cons (encKey, macKey, iv, u0) (.cons (hdr, ct, pqP, adP?)
            (.cons (seed, (((i, (t, T?)), (pn, pqPub, aSalt, adPub?)), ((ser, tag), cSalt)))
              (.cons (idA, idB) .nil)))
    have hserLe : ser.length ≤ wLen := hρ₀.1.1.1.1
    have hTpt : optPtBitsLe ptCap T? := hρ₀.1.1.1.2.1
    have hpqPubLe : pqPub.length ≤ pqCap := hρ₀.1.1.1.2.2.1
    have hadPubLe : optBytesLen adPub? ≤ adCap := hρ₀.1.1.1.2.2.2
    have hsumLe : ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 := hρ₀.1.2
    let wMac : ℕ := Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
      (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey))))
    let wPq : ℕ := Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub)
    let wAd : ℕ := Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)
    let wDec : ℕ := Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct))
    have hJt : wMac + wPq + wAd + wDec ≤ bJoint :=
      hJoint ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hserLe hsumLe hpqPubLe hadPubLe
    have hfullWire : SOKw A Wd P2 (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .bytesAppend8))
            (.pair (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
              (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u64LeBytes))
                (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))))
        (fun _ bs => bs = ser ++ toLEBytes 8 tag) (bU64Le + bAppTag) := by
      have hu64 : SOKw A Wd P2 (lRE I hw0 (Expr.op (O := aFig8Ops) (Sum.inl (Sum.inl .u64LeBytes))
              (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))
          (fun _ bs => bs = toLEBytes 8 tag) bU64Le :=
        liftReE_of_qFree _ rfl
          (fun ρ'' hP _ => by
            rcases hP with ⟨_, rfl⟩
            refine ⟨trivial, valFitsW_bytes_of_le (M := 8) (lt_of_lt_of_le (by norm_num : 9 * 8 + 1 < 2 ^ 64)
                  (Nat.pow_le_pow_right (by omega) hw))
                (show (toLEBytes 8 tag).length ≤ 8 by rw [toLEBytes8_length]),
              fits_opIo_small hw (by
                change 1 + ((toLEBytes 8 tag).length + 31) / 32 + 1 ≤ 10000
                rw [toLEBytes8_length]; decide)⟩)
          (fun ρ'' hP _ => by rcases hP with ⟨_, rfl⟩; rfl)
          (fun ρ'' hP _ => by
            rcases hP with ⟨_, rfl⟩
            change 0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le
            have := hU64Le tag; omega)
      have hser2 : SOKw A Wd P2 (lRE I hw0 (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))
          (fun _ bs => bs = ser) 0 :=
        liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
          (fun ρ'' hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
      exact (liftReE_op_atomicPure .bytesAppend8 (liftReE_pair hser2 hu64) (Bo := bAppTag)
        (fun _ p _ hp _ => by
          have hpe : p = (ser, toLEBytes 8 tag) := Prod.ext hp.1 hp.2; subst hpe
          have htlen : (toLEBytes 8 tag).length = 8 := toLEBytes8_length tag
          have htake : (toLEBytes 8 tag).take 8 = toLEBytes 8 tag := List.take_of_length_le (by omega)
          have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, toLEBytes 8 tag) = ser ++ toLEBytes 8 tag := by
            change ser ++ (toLEBytes 8 tag).take 8 = _; rw [htake]
          have hlen : (ser ++ toLEBytes 8 tag).length = ser.length + 8 := by rw [List.length_append, htlen]
          have ha := Nat.div_le_div_right (c := 32) (by omega : ser.length + 31 ≤ wLen + 8 + 31)
          have hb := Nat.div_le_div_right (c := 32)
            (by omega : (ser ++ toLEBytes 8 tag).length + 31 ≤ wLen + 8 + 31)
          have hio : Fits w (opFitsK * w * ((aFig8Ops).ioW
              (Sum.inl (Sum.inl .bytesAppend8)) (ser, toLEBytes 8 tag) + 1)) := by
            refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoApp
            change (1 + ((ser.length + 31) / 32 + 1) + (((toLEBytes 8 tag).length + 31) / 32 + 1)) +
              (((AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, toLEBytes 8 tag)).length + 31) / 32 + 1) + 1 ≤ _
            rw [htlen, hres]; omega
          exact ⟨hres ▸ valFitsW_bytes_of_le (M := wLen + 8) hWLenFit (by omega),
            hio, hAppTag ser tag hserLe, hres⟩)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    have hids : SOKw A Wd P2 (lRE I hw0
          (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
            (.var (.succ (.succ (.succ .zero))))
            (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
        (fun _ p => p = idsPair) 0 := by
      refine liftReE_of_qFree _ rfl ?_ ?_ (fun _ _ _ => le_rfl)
      · intro ρ'' hP _
        rcases hP with ⟨_, rfl⟩
        have h2 : Fits w 2 := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
        have h1 : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
        refine ⟨⟨⟨h2, trivial⟩, h1⟩, ?_⟩
        by_cases he : t % 2 = 1 <;> (change (if decide (t % 2 = 1) = true then True else True ∧ True); simp [he])
      · intro ρ'' hP _
        rcases hP with ⟨_, rfl⟩
        change (if decide (t % 2 = 1) = true then (idA, idB) else (idB, idA)) = idsPair
        by_cases he : t % 2 = 1 <;> simp [idsPair, he]
    have hmk : SOKw A Wd P2 (lRE I hw0 (.fst (.snd (.var .zero)))) (fun _ k => k = macKey) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
        (fun ρ'' hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
    have hadP : SOKw A Wd P2 (lRE I hw0 (.snd (.snd (.snd (.var (.succ .zero)))))) (fun _ a => a = adP?) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
        (fun ρ'' hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
    have hmacOk := (liftReE_op_sym .signalMsgVerifyMac (liftReE_pair hfullWire (liftReE_pair hadP
        (liftReE_pair (liftReE_fst hids) (liftReE_pair (liftReE_snd hids) hmk))))
      (Bq := wMac) (Q := fun _ _ => True)
      (fun _ x _ hx _ => by
        have h1 : x.1 = ser ++ toLEBytes 8 tag := hx.1
        have h2 : x.2.1 = adP? := hx.2.1
        have h3 : x.2.2.1 = idS := by
          obtain ⟨p, hp, hfst⟩ := hx.2.2.1; rw [hfst, hp]
        have h4 : x.2.2.2.1 = idR := by
          obtain ⟨p, hp, hsnd⟩ := hx.2.2.2.1; rw [hsnd, hp]
        have h5 : x.2.2.2.2 = macKey := hx.2.2.2.2
        have hxe : x = (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) :=
          Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))
        rw [hxe])
      (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)) <~T
      (by show (bU64Le + bAppTag + (0 + (0 + (0 + 0)))) + wMac ≤ (bU64Le + bAppTag) + wMac; omega)
    have hhdrOk := aeadDec_hdr_env_ok (I := I) (A := A) (Wd := Wd) hw hIoPqEq hIoAdEq
      hPkLit hPkOf hPtEnc hU8Lit hU8Eq hPkEq hU32Eq hU32OfNat
      _ rfl hserLe hsumLe hTpt hpqPubLe hadPubLe (P2 := P2) (fun _ h => h.2)
    have hguard := liftReE_and hmacOk hhdrOk
    have hdec : SOKw A Wd (fun ρ'' => P2 ρ'' ∧ True) (lRE I hw0 (Expr.op (O := aFig8Ops)
            (Sum.inl (Sum.inr (Sum.inr .aes256CbcDec)))
            (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero))))
                (.fst (.snd (.var (.succ .zero))))))))
        (fun _ _ => True) wDec := by
      have ha : SOKw A Wd (fun ρ'' => P2 ρ'' ∧ True) (lRE I hw0 (.pair (.fst (.var .zero))
              (.pair (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var (.succ .zero)))))))
          (fun _ x => x = (encKey, (iv, ct))) 0 :=
        liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ'' hP _ => by rcases hP with ⟨⟨_, rfl⟩, _⟩; rfl) (fun _ _ _ => le_rfl)
      exact (liftReE_op_sym .aes256CbcDec ha (Bq := wDec) (Q := fun _ _ => True) (fun _ x _ hx _ => by rw [hx])
        (fun _ _ om _ _ _ _ => ⟨valFitsW_opt_plain hℓ om, trivial⟩)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)
    have hnone := (liftReE_none (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0)
      (t := PlainT) P2) <~T (Nat.zero_le wDec)
    exact (liftReE_ite_u (hguard <~T le_rfl)
      (hdec.conseq (fun _ h => ⟨h, trivial⟩) (fun _ _ _ _ => trivial) le_rfl)
      hnone) <~T
      (by
        show (((bU64Le + bAppTag) + wMac) + ((bU8Lit + bU8Eq) + ((max (bPkLit + bPkOf) bPtEnc + bPkEq) +
          ((bU32OfNat + bU32Eq) + (bU32Eq + (wPq + wAd)))))) + wDec ≤ Binner
        dsimp only [Binner]; omega)
  have hletMks := liftReE_letE (Qb := fun _ _ => True) hmMks hinner
  have hcase := liftReE_caseOpt (Qa := fun (ρ : Env [aeadArgT ℓ Pt, .prod IdKey IdKey])
        (x : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) =>
      x.2.1.length + x.2.2.1.length + optBytesLen x.2.2.2 ≤ (envHd ρ).2.2.1.1.length + 8)
    hparse
    (fun ρ x _ hx => by rcases x with ⟨hdr, ct, pq, ad?⟩; exact hx hdr ct pq ad? rfl)
    ((liftReE_none (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0) (t := PlainT) _) <~T (Nat.zero_le _))
    hletMks
  exact (liftReE_ite_u hcond (hcase.conseq (fun _ h => ⟨h, trivial⟩) (fun _ _ _ _ => trivial) le_rfl)
    ((liftReE_none (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0) (t := PlainT) P0) <~T (Nat.zero_le _))).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by dsimp only [Binner]; omega)

end AutoVars

abbrev fsRecvInT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod fsRecvStT (.prod fig8HdrT lctT)


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem fsRecv_someFound_fits_ok
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {Wd : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 (B0 M ptCap wLen : ℕ) (hB0 : Fits w B0) (hB01 : Fits w (B0 + 1)) :
    let P1 : Env (lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) → Prop := fun ρ' =>
      (let (rs, hdr, (_, wsc)) := envHd (envTl ρ')
       Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
       rs.2.1 + maxForwardJumps ≤ M ∧ (∀ p ∈ rs.2.2.take B0, p.1 ≤ M) ∧
       wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap hdr.2) ∧
      (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.2.1.1.length + 8 ∧
      (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ wLen + 8
    SOKw A Wd
      (fun ρ'' : Env (.prod .nat BV256 :: lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) =>
        P1 (envTl ρ'') ∧ True)
      (lRE I hw0 (.some (.pair (.snd (.var .zero)) (.pair (.fst (.fst (.var (.succ (.succ .zero)))))
            (.pair (.fst (.snd (.fst (.var (.succ (.succ .zero))))))
              (.foldrB B0 (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) .nil (.ite (.eqN (.fst (.var .zero))
                    (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
                  (.var (.succ .zero))
                  (.cons (.var .zero) (.var (.succ .zero))))))))))
      (fun ρ'' res => ∀ mk rs', res = some (mk, rs') →
        rs'.2.1 ≤ (envHd (envTl (envTl ρ''))).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ B0 + maxForwardJumps ∧
        ∀ p ∈ rs'.2.2, p.1 ≤ M) 0 := by
  intro P1
  let P2s : Env (.prod .nat BV256 :: lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) → Prop :=
    fun ρ'' => P1 (envTl ρ'') ∧ True
  have hflMem : ∀ (k : ℕ) (xs : List (ℕ × BitVec 256)) (p : ℕ × BitVec 256),
      p ∈ xs.foldr (fun (e : ℕ × BitVec 256) (acc : List (ℕ × BitVec 256)) =>
        if decide (e.1 = k) = true then acc else e :: acc) [] → p ∈ xs := by
    intro k xs; induction xs with
    | nil => intro _ h; exact nomatch h
    | cons x xs ih =>
        intro p hp
        dsimp only [List.foldr_cons] at hp
        split_ifs at hp with heq
        · exact List.mem_cons_of_mem x (ih p hp)
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (ih p hp')
  have hfl : ∀ (k : ℕ) (xs : List (ℕ × BitVec 256)),
      (xs.foldr (fun (e : ℕ × BitVec 256) (acc : List (ℕ × BitVec 256)) =>
        if decide (e.1 = k) = true then acc else e :: acc) []).length ≤ xs.length := by
    intro k xs; induction xs with
    | nil => exact le_rfl
    | cons x xs ih =>
        dsimp only [List.foldr_cons]
        by_cases h : x.1 = k
        · have ht : decide (x.1 = k) = true := decide_eq_true h
          rw [ht]; simp only [↓reduceIte]; exact le_trans ih (Nat.le_succ _)
        · have hf : decide (x.1 = k) = false := decide_eq_false h
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact Nat.add_le_add_right ih 1
  have hfilt : SOKw A Wd P2s (lRE I hw0 (.foldrB B0 (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) .nil
          (.ite (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
            (.var (.succ .zero))
            (.cons (.var .zero) (.var (.succ .zero))))))
      (fun _ (ys : List (ℕ × BitVec 256)) =>
        ys.length ≤ B0 ∧ ∀ p ∈ ys, p.1 ≤ M) 0 := by
    refine liftReE_of_qFree _ rfl ?_ ?_ ?_
    · intro ρ'' _ _
      rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
      refine ⟨hB0, trivial, trivial, fun j x _ => ?_⟩
      refine ⟨⟨trivial, trivial⟩, ?_⟩
      by_cases h : x.1 = idx
      · change (if decide (x.1 = idx) = true then True else _)
        simp [h]
      · change (if decide (x.1 = idx) = true then True else True ∧ True ∧ Fits w (_ + 1))
        simp only [decide_eq_true_eq, h, ↓reduceIte]
        have hsub : ((sk.take B0).drop (j + 1)).length ≤ B0 := by rw [List.length_drop, List.length_take]; omega
        have hlen := hfl idx ((sk.take B0).drop (j + 1))
        have hfit : Fits w ((((sk.take B0).drop (j + 1)).foldr (fun e acc =>
            if decide (e.1 = idx) = true then acc else e :: acc) []).length + 1) :=
          lt_of_le_of_lt (Nat.add_le_add_right (le_trans hlen hsub) 1) hB01
        exact ⟨trivial, trivial, hfit⟩
    · intro ρ'' hP _
      rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
      have h1 := (hfl idx (sk.take B0)).trans (List.length_take_le B0 sk)
      exact ⟨h1, fun p hp => hP.1.1.2.2.2.1 p (hflMem idx (sk.take B0) p hp)⟩
    · intro ρ'' _ _
      rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
      simp only [exprWork, Expr.eval, Env.get, Nat.zero_add, Nat.add_zero]
      have hz0 : ∀ (l acc : List (ℕ × BitVec 256)), foldrX
            (fun (e : ℕ × BitVec 256) (a : List (ℕ × BitVec 256)) =>
              if decide (e.1 = idx) = true then a else e :: a)
            (fun _ _ => max (0 : ℕ) 0) l acc = 0 := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons e es ih => intro _; simp only [foldrX, ih]; rfl
      exact le_of_eq (hz0 (sk.take B0) [])
  have hlastE : SOKw A Wd P2s (lRE I hw0 (.fst (.snd (.fst (.var (.succ (.succ .zero)))))))
      (fun ρ'' l => l = (envHd (envTl (envTl ρ''))).1.2.1) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl) (fun _ _ _ => le_rfl)
  exact (liftReE_some (liftReE_pair
    (liftReE_snd (liftReE_var (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0) P2s .zero))
    (liftReE_pair (liftReE_fst (liftReE_fst (liftReE_var (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0)
        P2s (.succ (.succ .zero)))))
      (liftReE_pair hlastE hfilt)))).conseq (fun _ h => h)
    (fun ρ'' res _ hres mk rs' hEq => by
      rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, last, _⟩, _⟩, _⟩⟩⟩
      obtain ⟨x, hx, hsome⟩ := hres
      have h1 : x = (mk, rs') := Option.some.inj (hsome.symm.trans hEq)
      subst h1
      have hlast : rs'.2.1 = last := hx.2.2.1
      exact ⟨le_trans (le_of_eq hlast) (le_trans (Nat.le_add_right _ maxForwardJumps) (Nat.le_succ _)),
        le_trans hx.2.2.2.1 (Nat.le_add_right _ _), hx.2.2.2.2⟩)
    (by omega)

private theorem fsRecv_skipFold_fits_ok
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {Wd : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 (hw : 64 ≤ w) (B0 M ptCap wLen : ℕ) (hB0 : Fits w B0)
 {bLitC bLitM bHmac : ℕ}
 (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
 (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
 (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
 Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac) :
    let P1 : Env (lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) → Prop := fun ρ' =>
      (let (rs, hdr, (_, wsc)) := envHd (envTl ρ')
       Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
       rs.2.1 + maxForwardJumps ≤ M ∧ (∀ p ∈ rs.2.2.take B0, p.1 ≤ M) ∧
       wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap hdr.2) ∧
      (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.2.1.1.length + 8 ∧
      (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ wLen + 8
    SOKw A Wd (fun ρ' => P1 ρ' ∧ True)
      (lRE I hw0 (.ite
          (.and (.lt (.fst (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.snd (.var (.succ .zero))))))
            (.not (.lt (.nat maxForwardJumps)
              (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1)))))
          (.letE (.foldrB maxForwardJumps
              (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
                (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
              (.pair (.fst (.fst (.var (.succ .zero)))) (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
                  (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero))))))))
              (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
                (.pair (.fst (.var .zero)) (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                    (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                      (.snd (.snd (.var (.succ (.succ .zero))))))))))
            (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var .zero)))
              (.some (.pair (.snd (.var .zero)) (.pair (.fst (.var .zero))
                  (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
                    (.snd (.snd (.var (.succ .zero))))))))))
          .none))
      (fun ρ' res => ∀ mk rs', res = some (mk, rs') → rs'.2.1 ≤ (envHd (envTl ρ')).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ B0 + maxForwardJumps ∧
        ∀ p ∈ rs'.2.2, p.1 ≤ M)
      ((maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac)) := by
  intro P1
  let postKey : Env (lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) →
      Option (BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) → Prop :=
    fun ρ' res => ∀ mk rs', res = some (mk, rs') → rs'.2.1 ≤ (envHd (envTl ρ')).1.2.1 + maxForwardJumps + 1 ∧
      rs'.2.2.length ≤ B0 + maxForwardJumps ∧
      ∀ p ∈ rs'.2.2, p.1 ≤ M
  have hMFJ : Fits w maxForwardJumps :=
    lt_of_lt_of_le (by norm_num [maxForwardJumps] : maxForwardJumps < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
  have hMFJ1 : Fits w (maxForwardJumps + 1) :=
    lt_of_lt_of_le (by norm_num [maxForwardJumps] : maxForwardJumps + 1 < 2 ^ 64)
      (Nat.pow_le_pow_right (by omega) hw)
  let P1c : Env (lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P1 ρ' ∧
    (envHd (envTl ρ')).1.2.1 < (envHd (envTl ρ')).2.2.1 ∧
    ¬ (maxForwardJumps < (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1)
  have hcond1 : SOKw A Wd (fun ρ' => P1 ρ' ∧ True) (lRE I hw0
        (.and (.lt (.fst (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.snd (.var (.succ .zero))))))
          (.not (.lt (.nat maxForwardJumps)
            (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))))))
      (fun ρ' b => b = true → (envHd (envTl ρ')).1.2.1 < (envHd (envTl ρ')).2.2.1 ∧
        ¬ (maxForwardJumps < (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1)) 0 :=
    liftReE_of_qFree _ rfl
      (fun _ _ _ => ⟨⟨trivial, trivial⟩, hMFJ, ⟨⟨trivial, trivial⟩,
        lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)⟩⟩)
      (fun ρ' _ _ hb => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨_, last, _⟩, _, idx, _⟩, _⟩⟩
        change (decide (last < idx) && !decide (maxForwardJumps < idx - last - 1)) = true at hb
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hb
        exact hb)
      (fun _ _ _ => le_rfl)
  have hskipFold : SOKw A Wd P1c (lRE I hw0 (.foldrB maxForwardJumps
          (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
            (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
          (.pair (.fst (.fst (.var (.succ .zero)))) (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
              (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero))))))))
          (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero)))) (.pair (.fst (.var .zero))
              (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                  (.snd (.snd (.var (.succ (.succ .zero)))))))))))
      (fun ρ' st => ∃ m ≤ maxForwardJumps, st.2.1 = (envHd (envTl ρ')).1.2.1 + m ∧ st.2.2.length ≤ B0 + m ∧
        ∀ p ∈ st.2.2, p.1 ≤ M)
      (maxForwardJumps * (bLitC + bLitM + 2 * bHmac)) := by
    let Inv : Env (lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) → ℕ →
        (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
      fun ρ' j st => st.2.1 = (envHd (envTl ρ')).1.2.1 + j ∧ st.2.2.length ≤ B0 + j ∧ ∀ p ∈ st.2.2, p.1 ≤ M
    have hunits := unitsPowExpr_sessOK (I := I) (A := A) (Wd := Wd) (P := P1c) 15
      (lt_of_lt_of_le (by norm_num : 2 ^ 15 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw))
    have hl : SOKw A Wd P1c (lRE I hw0
          (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
            (unitsPowExpr ℓ Pt C Dh encPt encT lam 15)))
        (fun _ xs => ∀ x ∈ xs.take maxForwardJumps, True) 0 := by
      have hlen : SOKw A Wd P1c (lRE I hw0
            (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1)))
          (fun _ _ => True) 0 :=
        liftReE_of_qFree _ rfl
          (fun _ _ _ => ⟨⟨trivial, trivial⟩, lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64)
            (Nat.pow_le_pow_right (by omega) hw)⟩)
          (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
      exact (liftReE_take hlen hunits).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) (by omega)
    have hz : SOKw A Wd P1c (lRE I hw0 (.pair (.fst (.fst (.var (.succ .zero))))
            (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
              (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero)))))))))
        (fun ρ' st => Inv ρ' 0 st) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial, hB0, trivial⟩)
        (fun ρ' hP _ => by
          rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩
          exact ⟨by show last = last + 0; rw [Nat.add_zero],
            by show (sk.take B0).length ≤ B0 + 0; rw [Nat.add_zero]; exact List.length_take_le B0 sk,
            hP.1.1.2.2.2.1⟩)
        (fun _ _ _ => le_rfl)
    have hstep : ∀ j < maxForwardJumps, SOKw A Wd
        (fun ρ4 : Env (.unit :: fsRecvStT :: lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) =>
          P1c (envTl (envTl ρ4)) ∧ True ∧ Inv (envTl (envTl ρ4)) j (envHd (envTl ρ4)))
        (lRE I hw0 (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
            (.pair (.fst (.var .zero)) (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                  (.snd (.snd (.var (.succ (.succ .zero))))))))))
        (fun ρ4 y => Inv (envTl (envTl ρ4)) (j + 1) y)
        (bLitC + bLitM + 2 * bHmac) := by
      intro j hj
      let Ps : Env (.unit :: fsRecvStT :: lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) → Prop :=
        fun ρ4 => P1c (envTl (envTl ρ4)) ∧ True ∧ Inv (envTl (envTl ρ4)) j (envHd (envTl ρ4))
      have hcg := chainGenExpr_sessOK hw (.fst (.var (.succ .zero)))
        ((liftReE_fst (liftReE_var (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0) Ps
          (.succ .zero))) <~T le_rfl)
        hLitC hLitM hHmac
      have hbody : SOKw A Wd (fun ρ5 : Env (.prod BV256 BV256 :: .unit :: fsRecvStT :: lpubT ::
              [fsRecvInT ℓ Pt, .prod IdKey IdKey]) =>
            Ps (envTl ρ5) ∧ True)
          (lRE I hw0 (.pair (.fst (.var .zero)) (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                  (.snd (.snd (.var (.succ (.succ .zero)))))))))
          (fun ρ5 y => Inv (envTl (envTl (envTl ρ5))) (j + 1) y) 0 := by
        refine liftReE_of_qFree _ rfl ?_ ?_ (fun _ _ _ => le_rfl)
        · intro ρ5 hP _
          rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, stLast, stSk⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, _⟩, _⟩, _⟩⟩⟩⟩⟩
          have h1Fit : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
          have hlastEq : stLast = last + j := hP.1.2.2.1
          have hskLe : stSk.length ≤ B0 + j := hP.1.2.2.2.1
          have hlastFit : Fits w (stLast + 1) :=
            lt_of_le_of_lt (show stLast + 1 ≤ last + maxForwardJumps + 1 by
              have : j + 1 ≤ maxForwardJumps := hj
              rw [hlastEq]; exact Nat.add_le_add_left (Nat.le_succ_of_le this) last) hP.1.1.1.1.1
          have hlenFit : Fits w (stSk.length + 1) :=
            lt_of_le_of_lt (show stSk.length + 1 ≤ B0 + maxForwardJumps by
              have h1 : stSk.length + 1 ≤ (B0 + j) + 1 := Nat.add_le_add_right hskLe 1
              rw [Nat.add_assoc] at h1
              exact le_trans h1 (Nat.add_le_add_left hj B0)) hP.1.1.1.1.2.1
          exact ⟨trivial, ⟨trivial, h1Fit, hlastFit⟩, ⟨⟨trivial, h1Fit, hlastFit⟩, trivial⟩,
            trivial, hlenFit⟩
        · intro ρ5 hP _
          rcases ρ5 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, stLast, stSk⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, _⟩, _⟩, _⟩⟩⟩⟩⟩
          have h1 : stLast = last + j := hP.1.2.2.1
          have h2 : stSk.length ≤ B0 + j := hP.1.2.2.2.1
          have h3 : ∀ p ∈ stSk, p.1 ≤ M := hP.1.2.2.2.2
          have hM : last + maxForwardJumps ≤ M := hP.1.1.1.1.2.2.1
          refine ⟨by show stLast + 1 = last + (j + 1); rw [h1, Nat.add_assoc],
            by show stSk.length + 1 ≤ B0 + (j + 1); exact Nat.add_le_add_right h2 1, ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · show stLast + 1 ≤ M
            have hj1 : j + 1 ≤ maxForwardJumps := hj
            calc stLast + 1 = last + (j + 1) := by rw [h1, Nat.add_assoc]
              _ ≤ last + maxForwardJumps := Nat.add_le_add_left hj1 last
              _ ≤ M := hM
          · exact h3 p hp'
      exact (liftReE_letE (Qb := fun ρ4 y => Inv (envTl (envTl ρ4)) (j + 1) y) hcg hbody).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    exact (liftReE_foldrB maxForwardJumps hMFJ hMFJ1 (fun _ _ => True) Inv hl hz hstep).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  let Psk : Env (fsRecvStT :: lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) → Prop := fun ρ'' =>
    P1c (envTl ρ'') ∧ ∃ m ≤ maxForwardJumps,
      (envHd ρ'').2.1 = (envHd (envTl (envTl ρ''))).1.2.1 + m ∧
      (envHd ρ'').2.2.length ≤ B0 + m ∧
      ∀ p ∈ (envHd ρ'').2.2, p.1 ≤ M
  have hcgLast := chainGenExpr_sessOK hw (.fst (.var .zero))
    ((liftReE_fst (liftReE_var (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0) Psk .zero)) <~T le_rfl)
    hLitC hLitM hHmac
  have hpack : SOKw A Wd (fun ρ3 : Env (.prod BV256 BV256 :: fsRecvStT :: lpubT ::
          [fsRecvInT ℓ Pt, .prod IdKey IdKey]) =>
        Psk (envTl ρ3) ∧ True)
      (lRE I hw0 (.some (.pair (.snd (.var .zero)) (.pair (.fst (.var .zero))
            (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
              (.snd (.snd (.var (.succ .zero)))))))))
      (fun ρ3 res => postKey (envTl (envTl ρ3)) res) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun ρ3 hP _ mk rs' hEq => by
        rcases ρ3 with _ | ⟨⟨ckN, mkN⟩, _ | ⟨⟨_, _, skN⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, _⟩, _, idx, _⟩, _⟩⟩⟩⟩
        change some (mkN, (ckN, (idx, skN))) = some (mk, rs') at hEq
        have hpair := Option.some.inj hEq
        have hrs : (ckN, (idx, skN)) = rs' := congrArg Prod.snd hpair
        rw [← hrs]
        obtain ⟨m, hm, _, hskLe, hmemM⟩ := hP.1.2
        have hskip : ¬ (maxForwardJumps < idx - last - 1) := hP.1.1.2.2
        exact ⟨show idx ≤ last + maxForwardJumps + 1 by
            have h1 : idx - last - 1 ≤ maxForwardJumps := Nat.le_of_not_lt hskip
            have h2 : idx - last ≤ maxForwardJumps + 1 := Nat.sub_le_iff_le_add.mp h1
            exact Nat.sub_le_iff_le_add.mp h2 |>.trans (by rw [Nat.add_comm, Nat.add_assoc]),
          le_trans hskLe (Nat.add_le_add_left hm B0), hmemM⟩)
      (fun _ _ _ => le_rfl)
  have hinnerCG := liftReE_letE (b := .opt (.prod BV256 fsRecvStT))
    (Qb := fun ρ'' res => postKey (envTl ρ'') res) hcgLast hpack
  have hthen := liftReE_letE (Qb := postKey) hskipFold
    (hinnerCG.conseq (fun _ ⟨h1, m, hm, hlast, hsk, hmem⟩ => ⟨h1, m, hm, hlast, hsk, hmem⟩)
      (fun _ _ _ h => h) le_rfl)
  have helse := (liftReE_none (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0) (t := .prod BV256 fsRecvStT)
    (fun ρ' : Env (lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) =>
      (P1 ρ' ∧ True) ∧ True)).conseq (Q' := postKey) (fun _ h => h)
    (fun _ _ _ hr _ _ hEq => by cases hr.symm.trans hEq)
    (Nat.zero_le (maxForwardJumps * (bLitC + bLitM + 2 * bHmac) + (0 + bLitC + bLitM + 2 * bHmac + 0)))
  exact (liftReE_ite hcond1 (hthen.conseq (fun _ ⟨h1, h2⟩ => ⟨h1.1, h2 rfl⟩) (fun _ _ _ h => h) le_rfl)
    (helse.conseq (fun _ ⟨h1, _⟩ => ⟨h1, trivial⟩) (fun _ _ _ h => h) le_rfl) (fun hq _ _ _ => by cases hq)
    (fun hq _ _ _ => by cases hq)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by
      have : maxForwardJumps * (bLitC + bLitM + 2 * bHmac) + (bLitC + bLitM + 2 * bHmac) =
          (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) := by ring
      omega)

theorem fsRecvExpr_fits_poly_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {Wd : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 (hw : 64 ≤ w) (B0 B M : ℕ)
 (hB0 : Fits w B0) (hB01 : Fits w (B0 + 1)) (hB : Fits w B)
 {ptCap wLen : ℕ}
 (hℓ : Fits w (8 * ℓ))
 (hWLenFit : Fits w (9 * (wLen + 8) + 1))
 (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
 (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
 (hIoBytesEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) + ((wLen + 8 + 31) / 32 + 1) + 1 + 1)))
 {bLitC bLitM bHmac bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
 bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
 (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
 (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
 (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
 Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac)
 (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
 (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
 (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen → Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
 (ser, List.replicate 8 0#8) ≤ bApp0)
 (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
 Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
 (ser ++ List.replicate 8 0#8) ≤ bParse)
 (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
 (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
 (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
 (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
 Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
 (ser, toLEBytes 8 tag) ≤ bAppTag)
 (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
 (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
 (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap → Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
 (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
 (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
 (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
 (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
 (hU32OfNat : ∀ n : ℕ, Fits w n → Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
 (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64) (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
 (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
 (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
 ser.length ≤ wLen →
 ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
 pqPub.length ≤ wLen + 8 → optBytesLen adPub? ≤ wLen + 8 →
 Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
 (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
 Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
 (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
 Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
 Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SOKw A Wd
      (fun ρ : Env [fsRecvInT ℓ Pt, .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        rs.2.1 + maxForwardJumps ≤ M ∧ (∀ p ∈ rs.2.2.take B0, p.1 ≤ M) ∧
        wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap hdr.2)
      (lRE I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ B0 + maxForwardJumps ∧
        (∀ p ∈ rs'.2.2, p.1 ≤ M) ∧
        i' ≤ B)
      ((bLit8 + bApp0 + bParse) + (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) +
        (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
          bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
          2 * bU32Eq + bU32OfNat + bJoint)) := by
  dsimp only [fsRecvExpr]
  let P0 : Env [fsRecvInT ℓ Pt, .prod IdKey IdKey] → Prop := fun ρ =>
    let (rs, hdr, (_, wsc)) := envHd ρ
    Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
    rs.2.1 + maxForwardJumps ≤ M ∧ (∀ p ∈ rs.2.2.take B0, p.1 ≤ M) ∧
    wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap hdr.2
  have hwsc : SOKw A Wd P0 (lRE I hw0 (.snd (.snd (.snd (.var .zero)))))
      (fun ρ x => x = (envHd ρ).2.2.2 ∧ x.1.1.length ≤ wLen) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ hP _ => by rcases ρ with _ | ⟨⟨_, _, _, _⟩, _⟩; exact ⟨rfl, hP.2.2.2.2.1⟩)
      (fun _ _ _ => le_rfl)
  have hlpub := lPubOfExpr_sessOK (I := I) (A := A) (Wd := Wd) hw
    hWLenFit hIoApp hIoParse (.snd (.snd (.snd (.var .zero))))
    (fun ρ => (envHd ρ).2.2.2) hwsc hLit8 hApp0 hParse
  let P1 : Env (lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P0 (envTl ρ') ∧
    (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.2.1.1.length + 8 ∧
    (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ wLen + 8
  have hfound : SOKw A Wd P1 (lRE I hw0 (.findB B0 (.snd (.snd (.fst (.var (.succ .zero)))))
          (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))
      (fun _ _ => True) 0 := by
    have hsk : SOKw A Wd P1 (lRE I hw0 (.snd (.snd (.fst (.var (.succ .zero))))))
        (fun _ (xs : List (ℕ × BitVec 256)) => (xs.take B0).length ≤ B0 ∧ ∀ x ∈ xs.take B0, True) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
        (fun _ _ _ => ⟨List.length_take_le _ _, fun _ _ => trivial⟩) (fun _ _ _ => le_rfl)
    have hpred : SOKw A Wd
        (fun ρ'' : Env (.prod .nat BV256 :: lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) =>
          P1 (envTl ρ'') ∧ True)
        (lRE I hw0 (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))
        (fun _ _ => True) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    exact (liftReE_findB B0 B0 hB0 hsk hpred).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)
  have hsomeFound := fsRecv_someFound_fits_ok (I := I) (A := A) (Wd := Wd) B0 M ptCap wLen hB0 hB01
  have hnoneFound := fsRecv_skipFold_fits_ok (I := I) (A := A) (Wd := Wd) hw B0 M ptCap wLen hB0 hLitC hLitM hHmac
  have hkeyOpt := liftReE_caseOpt (Qa := fun _ _ => True) hfound (fun _ _ _ _ => trivial)
    hnoneFound (hsomeFound.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))
  let P2 : Env (.prod BV256 fsRecvStT :: lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]) → Prop :=
    fun ρ'' =>
      P1 (envTl ρ'') ∧
      (envHd ρ'').2.2.1 ≤ (envHd (envTl (envTl ρ''))).1.2.1 + maxForwardJumps + 1 ∧
      (envHd ρ'').2.2.2.length ≤ B0 + maxForwardJumps ∧
      (∀ p ∈ (envHd ρ'').2.2.2, p.1 ≤ M)
  have hdecArg : SOKw A Wd P2 (lRE I hw0 (.pair (.fst (.var .zero))
          (.pair (.pair (.pair (.fst (.snd (.snd (.var (.succ (.succ .zero))))))
            (.fst (.snd (.var (.succ (.succ .zero)))))) (.var (.succ .zero)))
            (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))))
      (fun _ a =>
        a.2.2.1.1.length ≤ wLen ∧ optPtBitsLe ptCap a.2.1.1.2.2 ∧
        a.2.1.2.2.1.length ≤ wLen + 8 ∧ optBytesLen a.2.1.2.2.2.2 ≤ wLen + 8) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩)
      (fun ρ'' hP _ => by
        rcases ρ'' with _ | ⟨_, _ | ⟨pub, _ | ⟨⟨_, hdr, _, wsc⟩, _⟩⟩⟩
        have hlen : pub.2.1.length + optBytesLen pub.2.2.2 ≤ wLen + 8 := hP.1.2.2
        change wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap hdr.2 ∧
          pub.2.1.length ≤ wLen + 8 ∧ optBytesLen pub.2.2.2 ≤ wLen + 8
        exact ⟨hP.1.1.2.2.2.2.1, hP.1.1.2.2.2.2.2, by omega, by omega⟩)
      (fun _ _ _ => le_rfl)
  have hdecApp := liftReE_appAux (a := aeadArgT ℓ Pt) (b := .opt PlainT)
    (Paux := fun a _ =>
      a.2.2.1.1.length ≤ wLen ∧ optPtBitsLe ptCap a.2.1.1.2.2 ∧
      a.2.1.2.2.1.length ≤ wLen + 8 ∧ optBytesLen a.2.1.2.2.2.2 ≤ wLen + 8)
    (Qaux := fun _ _ _ => True)
    (aeadDecExpr ℓ Pt C Dh encPt encT lam) _ (.succ (.succ (.succ .zero))) hdecArg
    (aeadDecExpr_fits_poly_sessOK (I := I) (A := A) (Wd := Wd) (pqCap := wLen + 8) (adCap := wLen + 8)
      hw hℓ hWLenFit hIoApp hIoParse hIoBytesEq hIoBytesEq
      hBvEq hLit8 hApp0 hParse hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc
      hU8Lit hU8Eq hPkEq hU32Eq hU32OfNat hJoint)
    (fun _ x _ hx => hx) (fun _ _ _ _ _ _ => trivial)
  let postOut : Env [fsRecvInT ℓ Pt, .prod IdKey IdKey] →
      Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) →
      Prop :=
    fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
      rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
      rs'.2.2.length ≤ B0 + maxForwardJumps ∧
      (∀ p ∈ rs'.2.2, p.1 ≤ M) ∧
      i' ≤ B
  have hretSome : SOKw A Wd (fun ρ3 : Env (PlainT :: .prod BV256 fsRecvStT :: lpubT ::
          [fsRecvInT ℓ Pt, .prod IdKey IdKey]) =>
        P2 (envTl ρ3) ∧ True)
      (lRE I hw0 (.some (.pair (.snd (.var (.succ .zero)))
          (.pair (.ite (.lt (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat B))
            (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat B))
            (.pair (.var (.succ (.succ .zero))) (.var .zero))))))
      (fun ρ3 res => postOut (envTl (envTl (envTl ρ3))) res) 0 :=
    liftReE_of_qFree _ rfl
      (fun ρ3 _ _ => by
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, idx, _⟩, _⟩⟩⟩⟩
        refine ⟨trivial, ⟨⟨trivial, hB⟩, ?_⟩, trivial, trivial⟩
        by_cases h : idx < B <;>
          [exact (by change (if decide (idx < B) = true then True else Fits w B); simp [h]);
           exact (by change (if decide (idx < B) = true then True else Fits w B); simp [h, hB])])
      (fun ρ3 hP _ rs' i' pub m hEq => by
        rcases ρ3 with _ | ⟨m0, _ | ⟨⟨_, rs0⟩, _ | ⟨pub0, _ | ⟨⟨_, _, idx, _⟩, _⟩⟩⟩⟩
        change some (rs0, (if decide (idx < B) = true then idx else B, (pub0, m0))) =
          some (rs', (i', (pub, m))) at hEq
        have hp := Option.some.inj hEq
        have hrs : rs0 = rs' := congrArg Prod.fst hp
        have hi : (if decide (idx < B) = true then idx else B) = i' :=
          congrArg (fun z => z.2.1) hp
        subst hrs
        refine ⟨hP.1.2.1, hP.1.2.2.1, hP.1.2.2.2, ?_⟩
        by_cases h : idx < B
        · have ht : decide (idx < B) = true := decide_eq_true h
          rw [ht] at hi; simp only [↓reduceIte] at hi; rw [← hi]; exact Nat.le_of_lt h
        · have hf : decide (idx < B) = false := decide_eq_false h
          rw [hf] at hi; simp only [Bool.false_eq_true, ↓reduceIte] at hi; exact le_of_eq hi.symm)
      (fun _ _ _ => le_rfl)
  have hdecCase := liftReE_caseOpt
    (Q := fun (ρ'' : Env (.prod BV256 fsRecvStT :: lpubT ::
        [fsRecvInT ℓ Pt, .prod IdKey IdKey])) res =>
      postOut (envTl (envTl ρ'')) res)
    (Qa := fun _ _ => True) hdecApp (fun _ _ _ _ => trivial)
    ((liftReE_none (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0)
      (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq
      (fun _ h => h)
      (fun _ _ _ hr _ _ _ _ hEq => by cases hr.symm.trans hEq) le_rfl)
    hretSome
  have hkeyCase := liftReE_caseOpt
    (Q := fun (ρ' : Env (lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey])) res =>
      postOut (envTl ρ') res)
    (Qa := fun (ρ' : Env (lpubT :: [fsRecvInT ℓ Pt, .prod IdKey IdKey]))
        (kr : BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
      kr.2.2.1 ≤ (envHd (envTl ρ')).1.2.1 + maxForwardJumps + 1 ∧
      kr.2.2.2.length ≤ B0 + maxForwardJumps ∧
      ∀ p ∈ kr.2.2.2, p.1 ≤ M)
    hkeyOpt (fun _ kr _ h => h kr.1 kr.2 rfl)
    ((liftReE_none (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0)
      (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq
      (fun _ h => h)
      (fun _ _ _ hr _ _ _ _ hEq => by cases hr.symm.trans hEq) (Nat.zero_le _))
    hdecCase
  exact (liftReE_caseOpt (Q := postOut) (Qa := fun (ρ : Env [fsRecvInT ℓ Pt, .prod IdKey IdKey])
        (pub : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) =>
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8 ∧
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ wLen + 8)
    hlpub (fun _ pub _ h => let h' := h pub rfl; ⟨h'.1, h'.2.1⟩)
    ((liftReE_none (I := I) (enc := sEnc) (A := A) (Wd := Wd) (hw0 := hw0)
      (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq
      (fun _ h => h)
      (fun _ _ _ hr _ _ _ _ hEq => by cases hr.symm.trans hEq) (Nat.zero_le _))
    hkeyCase).conseq (fun _ h => h) (fun _ _ _ h => h) (by linarith)

/-! ### Extracted Op-Weight Helpers & `fsReceiveAtomicE_poly_sessOK` (`0` `maxHeartbeats`!) -/

private theorem poly_hmac1_xq_le [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (k : BitVec 256) (s : List (BitVec 8)) (hs : s.length = 1) :
    (WD16 (by omega) qc).q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ 720000 := by
  have hsSat : SatE (B 1) (1, 10) s := by
    refine ⟨?_, ?_⟩
    · show (s.length + (1 - 1)) / 1 ≤ 1; rw [hs]
    · show (sEnc (.bytes 1) s).length ≤ 10; rw [aEnc_bytes_length, hs]
  have hq := hSuite.xq_prim (symG1 (W := W) C K Dh encPt encT decT lam (.hmacSha256Op 1))
    ((1, 256), (1, 10)) (k, s) ⟨sat_bv256 k, hsSat⟩
  have hb1 : bits 1 = 1 := rfl
  have hc : polyPrimWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I := I) w
      (symG1 (W := W) C K Dh encPt encT decT lam (.hmacSha256Op 1))
      ((1, 256), (1, 10)) ≤ 720000 := by
    dsimp only [symG1, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface,
      withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, symTbl,
      atomicSessionOps, atomicFig8Ops, ReductionDsl.atomicFsOps, atomicSymOps,
      Ops.sum, sLayPtK, BV256, B, tyDomBits]
    change 97 * (24 + 2 * bits 1 + (256 + 10)) + (147 + 2) * 1024 + 147 + w + 33000 ≤ 720000
    rw [hb1]; linarith
  exact hq.trans hc

private theorem poly_deriveMsgKeys_xq_le [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (x : BitVec 256 × BitVec 32 × Option (BitVec 256)) :
    (WD16 (by omega) qc).q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ 750000 := by
  rcases x with ⟨seed, u0, salt?⟩
  have hsSat : SatE (.opt BV256) (1, 256) salt? := by
    cases salt? with | none => trivial | some s => exact sat_bv256 s
  have hq := hSuite.xq_prim (symG1 (W := W) C K Dh encPt encT decT lam .deriveMsgKeys)
    ((1, 256), ((1, 32), (1, 256))) (seed, (u0, salt?)) ⟨sat_bv256 seed, sat_u32 u0, hsSat⟩
  have hc : polyPrimWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I := I) w
      (symG1 (W := W) C K Dh encPt encT decT lam .deriveMsgKeys)
      ((1, 256), ((1, 32), (1, 256))) ≤ 750000 := by
    dsimp only [symG1, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface,
      withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, symTbl,
      atomicSessionOps, atomicFig8Ops, ReductionDsl.atomicFsOps, atomicSymOps,
      Ops.sum, sLayPtK, BV256, BV128, U32, tyDomBits]
    linarith
  exact hq.trans hc

private theorem poly_ptEnc_xq_le [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (p : Pt) :
    (WD16 (by omega) qc).q (ptEncTag C K Dh encPt encT decT lam I) p ≤ 310000 := by
  have hq := hSuite.xq_prim (ptEncG1 (W := W) C K Dh encPt encT decT lam) (1, 768) p (sat_pt768 hPt p)
  have hc : polyPrimWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I := I) w
      (ptEncG1 (W := W) C K Dh encPt encT decT lam) (1, 768) ≤ 310000 := by
    dsimp only [ptEncG1, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface,
      withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, ptEncTbl,
      atomicSessionOps, atomicFig8Ops, ReductionDsl.atomicFsOps, atomicPtEncOps,
      Ops.sum, sLayPtK, PK, PtT, tyDomBits]
    linarith
  exact hq.trans hc

private theorem poly_aeadJoint_xq_le [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (wLen : ℕ)
 (ser : List (BitVec 8)) (tag : BitVec 64)
 (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
 (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
 (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128)
 (hser : ser.length ≤ wLen)
 (hsum : ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8) :
    let Wd := WD16 (by omega) qc
    Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
        (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
      (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
        Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
      Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤
      1771 * wLen + 12000 * ℓ + 12000000 := by
  intro Wd
  have hwMac : Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
      (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) ≤
      873 * wLen + 873 * optBytesLen adP? + 800000 := by
    have hfwLen : (ser ++ toLEBytes 8 tag).length ≤ wLen + 8 := by
      rw [List.length_append, toLEBytes8_length]; omega
    have hadSat : SatE (.opt (B 32)) ((optBytesLen adP? + 31) / 32, 9 * optBytesLen adP? + 1) adP? := by
      cases adP? with
      | none => trivial
      | some _ => exact sat_bytes32_of_len_le le_rfl
    have hq := hSuite.xq_prim (symG1 (W := W) C K Dh encPt encT decT lam .signalMsgVerifyMac)
      (((wLen + 8 + 31) / 32, 9 * (wLen + 8) + 1), (((optBytesLen adP? + 31) / 32, 9 * optBytesLen adP? + 1),
        ((2, 256), ((2, 256), (1, 256)))))
      (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey))))
      ⟨sat_bytes32_of_len_le hfwLen, hadSat, sat_idKey idS, sat_idKey idR, sat_bv256 macKey⟩
    have hc : polyPrimWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I) w
        (symG1 (W := W) C K Dh encPt encT decT lam .signalMsgVerifyMac)
        (((wLen + 8 + 31) / 32, 9 * (wLen + 8) + 1), (((optBytesLen adP? + 31) / 32, 9 * optBytesLen adP? + 1),
          ((2, 256), ((2, 256), (1, 256))))) ≤
        873 * wLen + 873 * optBytesLen adP? + 800000 := by
      dsimp only [symG1, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface,
        withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, symTbl,
        atomicSessionOps, atomicFig8Ops, ReductionDsl.atomicFsOps, atomicSymOps,
        Ops.sum, sLayPtK, B, IdKey, BV256, tyDomBits]
      linarith
    exact hq.trans hc
  have hwPq : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) ≤
      25 * pqP.length + 104000 := by
    have hb : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) ≤
        1600 * (min pqP.length pqPub.length / 64 + 32 + 32 + 1) :=
      bytesEq_siteD1600_le hw64 qc 32 32 pqP pqPub
    have hm : min pqP.length pqPub.length ≤ pqP.length := Nat.min_le_left _ _
    have hd : 64 * (min pqP.length pqPub.length / 64) ≤ min pqP.length pqPub.length := Nat.mul_div_le _ 64
    have hr : 1600 * (min pqP.length pqPub.length / 64) = 25 * (64 * (min pqP.length pqPub.length / 64)) := by ring
    exact hb.trans (by linarith)
  have hwAd : (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) ≤
      25 * optBytesLen adP? + 104000 := by
    cases adP? with
    | none => exact Nat.zero_le _
    | some a =>
        cases adPub? with
        | none => exact Nat.zero_le _
        | some b =>
            have hb : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b) ≤
                1600 * (min a.length b.length / 64 + 32 + 32 + 1) :=
              bytesEq_siteD1600_le hw64 qc 32 32 a b
            have hm : min a.length b.length ≤ a.length := Nat.min_le_left _ _
            have hd : 64 * (min a.length b.length / 64) ≤ min a.length b.length := Nat.mul_div_le _ 64
            have hr : 1600 * (min a.length b.length / 64) = 25 * (64 * (min a.length b.length / 64)) := by ring
            have haEq : optBytesLen (some a) = a.length := rfl
            dsimp only [Option.elim]
            rw [haEq]
            exact hb.trans (by linarith)
  have hwDec : Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤
      873 * ct.length + 11376 * ℓ + 10500000 := by
    have hivSat : SatE BV128 (1, 128) iv :=
      ⟨le_rfl, by show (BitCodec.encode iv).length ≤ 128; rw [encode_bv_length]⟩
    have hq := hSuite.xq_prim (symG1 (W := W) C K Dh encPt encT decT lam .aes256CbcDec)
      ((1, 256), ((1, 128), ((ct.length + 31) / 32, 9 * ct.length + 1)))
      (encKey, (iv, ct))
      ⟨sat_bv256 encKey, hivSat, sat_bytes32_of_len_le le_rfl⟩
    have hc : polyPrimWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I) w
        (symG1 (W := W) C K Dh encPt encT decT lam .aes256CbcDec)
        ((1, 256), ((1, 128), ((ct.length + 31) / 32, 9 * ct.length + 1))) ≤
        873 * ct.length + 11376 * ℓ + 10500000 := by
      dsimp only [symG1, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface,
        withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, symTbl,
        atomicSessionOps, atomicFig8Ops, ReductionDsl.atomicFsOps, atomicSymOps,
        Ops.sum, sLayPtK, BV256, BV128, B, PlainT, tyDomBits]
      have h14 : (2 : ℕ) ^ 14 = 16384 := by norm_num
      rw [h14]; linarith
    exact hq.trans hc
  have hcons : ct.length + pqP.length + optBytesLen adP? ≤ wLen + 8 := by omega
  linarith

private theorem poly_signalMsgParse_work_le
 (hw64 : 64 ≤ w)
 (qc : QueryCode (sBaseI))
 {wLen : ℕ} (ser : List (BitVec 8)) (hser : ser.length ≤ wLen) :
    (WD16 (by omega) qc).f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
      (ser ++ List.replicate 8 0#8) ≤ 100 * wLen + 50 * ℓ + 70000 := by
  let body := ser ++ List.replicate 8 0#8
  have hbLen : body.length = ser.length + 8 := by rw [List.length_append, List.length_replicate]
  have hp := pureOp_siteD1600_le hw64 qc .signalMsgParse body
  have hcost : (atomicPureOps ℓ Pt).cost .signalMsgParse = ℓ / 32 + 18 := rfl
  have hdIn : (body.length + 31) / 32 ≤ wLen / 32 + 2 := by omega
  have hioOut : ReductionDsl.Ty.io (.opt signalParsedT)
      (AtomicPureOp.eval ℓ Pt .signalMsgParse body) ≤ wLen / 32 + 20 := by
    generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
    cases parsed with
    | none => exact Nat.le_add_left 1 _
    | some v' =>
        rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩
        have hs : ct.length + pq.length + optBytesLen ad? ≤ wLen + 8 := by
          have := signalMsgParse_eval_sum_le ℓ Pt body hpm; omega
        have hdiv3 : (ct.length + 31) / 32 + (pq.length + 31) / 32 +
            (optBytesLen ad? + 31) / 32 ≤ wLen / 32 + 4 := by
          have hc1 : 32 * (ct.length / 32) ≤ ct.length := Nat.mul_div_le _ 32
          have hc2 : 32 * (pq.length / 32) ≤ pq.length := Nat.mul_div_le _ 32
          have hc3 : 32 * (optBytesLen ad? / 32) ≤ optBytesLen ad? := Nat.mul_div_le _ 32
          have hd1 : (ct.length + 31) / 32 ≤ ct.length / 32 + 1 := by omega
          have hd2 : (pq.length + 31) / 32 ≤ pq.length / 32 + 1 := by omega
          have hd3 : (optBytesLen ad? + 31) / 32 ≤ optBytesLen ad? / 32 + 1 := by omega
          have hsumDiv : ct.length / 32 + pq.length / 32 + optBytesLen ad? / 32 ≤ (wLen + 8) / 32 :=
            (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
          omega
        cases ad? with
        | none =>
            have : ReductionDsl.Ty.io (.opt signalParsedT) (some ((v8, pk, u1, u2), ct, pq, none)) =
                1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
                  (1 + ((pq.length + 31) / 32 + 1) + 1))) := rfl
            rw [this]; omega
        | some a =>
            have haEq : optBytesLen (some a) = a.length := rfl
            rw [haEq] at hdiv3
            have : ReductionDsl.Ty.io (.opt signalParsedT) (some ((v8, pk, u1, u2), ct, pq, some a)) =
                1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
                  (1 + ((pq.length + 31) / 32 + 1) + (1 + ((a.length + 31) / 32 + 1))))) := rfl
            rw [this]; omega
  have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse body ≤ 2 * (wLen / 32) + 23 := by
    change ((body.length + 31) / 32 + 1) +
      ReductionDsl.Ty.io (.opt signalParsedT) (AtomicPureOp.eval ℓ Pt .signalMsgParse body) ≤ _
    linarith
  have hℓMul : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
  have hwMul : 32 * (wLen / 32) ≤ wLen := Nat.mul_div_le wLen 32
  have h1600ℓ : 1600 * (ℓ / 32) = 50 * (32 * (ℓ / 32)) := by ring
  have h3200w : 1600 * (2 * (wLen / 32)) = 100 * (32 * (wLen / 32)) := by ring
  rw [hcost] at hp
  exact hp.trans (by linarith)

/-- **`fsReceiveAtomicE_poly_sessOK` on `spqrSiteD1600` + `DFQuerySuite`:**
exact `2271 * wLen + 13000 * ℓ + 2 ^ 36` slope (`0 * q`, Regime B `Fits w (400 * wLen + 2 ^ 31)`!). -/
theorem fsReceiveAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (B0 B_cap ncNext skC wLen : ℕ)
 (hB0MfjFit : Fits w (B0 + maxForwardJumps))
 (hB : Fits w B_cap)
 (hncFit : Fits w ncNext)
 (hB0Sk : B0 + maxForwardJumps ≤ skC)
 (hWio : Fits w (400 * wLen + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {vE : Expr (aSessOps) Γ (fsRecvStT (ℓ := ℓ) (Pt := Pt))}
 {cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bv Bc : ℕ}
 (hv : SOKw A (WD16 (by omega) qc) P (lReE (by omega) vE)
 (fun _ v => v.2.1 + maxForwardJumps + 1 ≤ ncNext ∧ ∀ p ∈ v.2.2.take B0, p.1 ≤ ncNext) Bv)
 (hc : SOKw A (WD16 (by omega) qc) P (lReE (by omega) cE) (fun _ c => c.2.2.1.1.length ≤ wLen) Bc) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (fsReceiveAtomicE idA idB B0 B_cap vE cE))
      (fun _ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) → SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt))
          ((1, 256), (ncNext, (skC, (ncNext, (1, 256))))) rs' ∧
        i' ≤ B_cap)
      (Bv + Bc + 2271 * wLen + 13000 * ℓ + 2 ^ 36) := by
  let hw0 : 0 < w := by omega
  let Wd := WD16 hw0 qc
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hmfjVal : maxForwardJumps = 25000 := rfl
  have hB0 : Fits w B0 := fits_mono (by rw [hmfjVal]; omega) hB0MfjFit
  have hB01 : Fits w (B0 + 1) := fits_mono (by rw [hmfjVal]; omega) hB0MfjFit
  have hℓFit : Fits w (8 * ℓ) := lt_of_lt_of_le (lt_of_le_of_lt (by omega : 8 * ℓ ≤ 8000000) (by norm_num)) h2pow
  have hc73 : 73 ≤ (2 : ℕ) ^ 31 := by norm_num
  have hWLenFit : Fits w (9 * (wLen + 8) + 1) := fits_mono (by linarith) hWio
  have hwDiv : (wLen + 8 + 31) / 32 ≤ wLen / 32 + 2 := by omega
  have hwMul : 32 * (wLen / 32) ≤ wLen := Nat.mul_div_le wLen 32
  have h16w : opFitsK * w ≤ 3072 := by dsimp only [opFitsK]; linarith
  have hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)) := by
    have h1 : 2 * ((wLen + 8 + 31) / 32 + 1) + 8 ≤ 2 * (wLen / 32) + 14 := by linarith
    have h2 := Nat.mul_le_mul h16w h1
    have h3 : 3072 * 2 * (wLen / 32) = 192 * (32 * (wLen / 32)) := by ring
    have hc0 : 3072 * 14 ≤ 2 ^ 31 := by norm_num
    exact fits_mono (h2.trans (by linarith)) hWio
  have hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)) := by
    have h1 : 4 * ((wLen + 8 + 31) / 32 + 1) + 20 ≤ 4 * (wLen / 32) + 32 := by linarith
    have h2 := Nat.mul_le_mul h16w h1
    have h3 : 3072 * 4 * (wLen / 32) = 384 * (32 * (wLen / 32)) := by ring
    have hc0 : 3072 * 32 ≤ 2 ^ 31 := by norm_num
    exact fits_mono (h2.trans (by linarith)) hWio
  have hIoBytesEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((wLen + 8 + 31) / 32 + 1) + 1 + 1)) := by
    have h1 : 1 + ((wLen + 8 + 31) / 32 + 1) + ((wLen + 8 + 31) / 32 + 1) + 1 + 1 ≤
        2 * (wLen / 32) + 9 := by linarith
    have h2 := Nat.mul_le_mul h16w h1
    have h3 : 3072 * 2 * (wLen / 32) = 192 * (32 * (wLen / 32)) := by ring
    have hc0 : 3072 * 9 ≤ 2 ^ 31 := by norm_num
    exact fits_mono (h2.trans (by linarith)) hWio
  have hLit1 : ∀ b0 : BitVec 8,
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [b0])) () ≤ 10000 := fun b0 => by
    have hp := pureOp_siteD1600_le hw64 qc (.bytesLit 1 [b0]) ()
    have hcost : (atomicPureOps ℓ Pt).cost (.bytesLit 1 [b0]) = 2 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 1 [b0]) () = 3 := by
      change 1 + (([b0].length + 31) / 32 + 1) = 3; simp only [List.length_singleton]
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ 10000 := fun p => by
    have hp := pureOp_siteD1600_le hw64 qc .bv256Eq p
    have hcost : (atomicPureOps ℓ Pt).cost .bv256Eq = 2 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW .bv256Eq p = 4 := rfl
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ 32000 := by
    have hp := pureOp_siteD1600_le hw64 qc (.bytesLit 8 (List.replicate 8 0#8)) ()
    have hcost : (atomicPureOps ℓ Pt).cost (.bytesLit 8 (List.replicate 8 0#8)) = 16 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 8 (List.replicate 8 0#8)) () = 3 := by
      change 1 + (((List.replicate 8 (0#8 : BitVec 8)).length + 31) / 32 + 1) = 3
      rw [List.length_replicate]
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hApp8 : ∀ (ser eight : List (BitVec 8)), ser.length ≤ wLen → eight.length = 8 →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8) (ser, eight) ≤
        100 * wLen + 20000 := fun ser eight hser height => by
    have hp := pureOp_siteD1600_le hw64 qc .bytesAppend8 (ser, eight)
    have hcost : (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 := rfl
    have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, eight) = ser ++ eight := by
      change ser ++ eight.take 8 = _; rw [List.take_of_length_le (le_of_eq height)]
    have hlenOut : (ser ++ eight).length = ser.length + 8 := by rw [List.length_append, height]
    have hd1 : (ser.length + 31) / 32 ≤ wLen / 32 + 1 := by omega
    have hd2 : (ser.length + 8 + 31) / 32 ≤ wLen / 32 + 2 := by omega
    have hio : (atomicPureOps ℓ Pt).ioW .bytesAppend8 (ser, eight) ≤ 2 * (wLen / 32) + 9 := by
      change (1 + ((ser.length + 31) / 32 + 1) + ((eight.length + 31) / 32 + 1)) +
        (((AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, eight)).length + 31) / 32 + 1) ≤ _
      rw [height, hres, hlenOut]; omega
    have h3200 : 1600 * (2 * (wLen / 32)) = 100 * (32 * (wLen / 32)) := by ring
    rw [hcost] at hp; exact hp.trans (by linarith)
  have hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ 10000 := by
    have hp := pureOp_siteD1600_le hw64 qc (.u32Lit 0#32) ()
    have hcost : (atomicPureOps ℓ Pt).cost (.u32Lit 0#32) = 1 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW (.u32Lit 0#32) () = 2 := rfl
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hU64Le : ∀ tag : BitVec 64,
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ 20000 := fun tag => by
    have hp := pureOp_siteD1600_le hw64 qc .u64LeBytes tag
    have hcost : (atomicPureOps ℓ Pt).cost .u64LeBytes = 8 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW .u64LeBytes tag = 3 := by
      change 1 + (((toLEBytes 8 tag).length + 31) / 32 + 1) = 3; rw [toLEBytes8_length]
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤
      110000 := by
    have hp := pureOp_siteD1600_le hw64 qc (.pbytesLit 32 (vecU8 dummyKey.bytes)) ()
    have hvlen : (vecU8 dummyKey.bytes).length = 32 := by simp [vecU8]
    have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
    have hcost : (atomicPureOps ℓ Pt).cost (.pbytesLit 32 (vecU8 dummyKey.bytes)) = 64 := by
      dsimp only [atomicPureOps, AtomicPureOp.cost]; rw [hp32, hvlen]
    have hio : (atomicPureOps ℓ Pt).ioW (.pbytesLit 32 (vecU8 dummyKey.bytes)) () = 3 := by
      change 1 + (((vecU8 dummyKey.bytes).length + 31) / 32 + 1) = 3; rw [hvlen]
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ 60000 := by
    have hp := pureOp_siteD1600_le hw64 qc .pkOfPbytes (vecU8 dummyKey.bytes)
    have hvlen : (vecU8 dummyKey.bytes).length = 32 := by simp [vecU8]
    have hcost : (atomicPureOps ℓ Pt).cost .pkOfPbytes = 33 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW .pkOfPbytes (vecU8 dummyKey.bytes) = 4 := by
      change (((vecU8 dummyKey.bytes).length + 31) / 32 + 1) + 2 = 4; rw [hvlen]
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ 10000 := by
    have hp := pureOp_siteD1600_le hw64 qc (.u8Lit currentVersion) ()
    have hcost : (atomicPureOps ℓ Pt).cost (.u8Lit currentVersion) = 1 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW (.u8Lit currentVersion) () = 2 := rfl
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ 10000 := fun p => by
    have hp := pureOp_siteD1600_le hw64 qc .u8Eq p
    have hcost : (atomicPureOps ℓ Pt).cost .u8Eq = 1 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW .u8Eq p = 4 := rfl
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ 16000 := fun p => by
    have hp := pureOp_siteD1600_le hw64 qc .pkEq p
    have hcost : (atomicPureOps ℓ Pt).cost .pkEq = 2 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW .pkEq p = 6 := rfl
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ 10000 := fun p => by
    have hp := pureOp_siteD1600_le hw64 qc .u32Eq p
    have hcost : (atomicPureOps ℓ Pt).cost .u32Eq = 1 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW .u32Eq p = 4 := rfl
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hU32OfNat : ∀ n : ℕ, Fits w n →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ 10000 := fun n hn => by
    have hb : bits n ≤ 192 := (bits_le_of_fits (by omega) hn).trans hw192
    have hb0 : bits n / 256 = 0 := Nat.div_eq_zero_iff.mpr (.inr (by omega))
    have hp := pureOp_siteD1600_le hw64 qc .u32OfNat n
    have hcost : (atomicPureOps ℓ Pt).cost .u32OfNat = 1 := rfl
    have hio : (atomicPureOps ℓ Pt).ioW .u32OfNat n = 2 := by change (bits n / 256 + 1) + 1 = 2; rw [hb0]
    rw [hcost, hio] at hp; exact hp.trans (by norm_num)
  have hf := fsRecvExpr_fits_poly_sessOK (I := I) (A := A) (Wd := Wd) (ptCap := 768)
    hw64 B0 B_cap ncNext hB0 hB01 hB hℓFit hWLenFit hIoApp hIoParse hIoBytesEq
    (hLit1 chainKeySeed) (hLit1 messageKeySeed) (poly_hmac1_xq_le hw64 hw192 A qc hSuite) hBvEq hLit8
    (fun ser hs => hApp8 ser _ hs List.length_replicate)
    (fun ser hs => poly_signalMsgParse_work_le hw64 qc ser hs) hU32Lit
    (poly_deriveMsgKeys_xq_le hw64 hw192 A qc hSuite) hU64Le
    (fun ser tag hs => hApp8 ser _ hs (toLEBytes8_length tag)) hPkLit hPkOf
    (fun p _ => poly_ptEnc_xq_le hw64 hw192 hPt A qc hSuite p) hU8Lit hU8Eq hPkEq hU32Eq hU32OfNat
    (fun ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hser hsum _ _ =>
      poly_aeadJoint_xq_le hw64 hw192 A qc hSuite wLen
        ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hser hsum)
  dsimp only [fsReceiveAtomicE]
  have harg := liftSessReE_pair_sessOK hv hc
  exact (runFig8WithIds_poly_sessOK hw64 hw192 idA idB (a := fsRecvInT ℓ Pt)
    (b := .opt (.prod fsRecvStT (.prod .nat (.prod lpubT PlainT))))
    (Pf := fun x =>
      let (rs, hdr, (_, wsc)) := x
      Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
      rs.2.1 + maxForwardJumps ≤ ncNext ∧ (∀ p ∈ rs.2.2.take B0, p.1 ≤ ncNext) ∧
      wsc.1.1.length ≤ wLen ∧ optPtBitsLe 768 hdr.2)
    (Qf := fun x res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
      rs'.2.1 ≤ x.1.2.1 + maxForwardJumps + 1 ∧
      rs'.2.2.length ≤ B0 + maxForwardJumps ∧
      (∀ p ∈ rs'.2.2, p.1 ≤ ncNext) ∧
      i' ≤ B_cap)
    harg
    (fun _ ⟨v, c⟩ _ ⟨⟨hv1, hv2⟩, hc1⟩ =>
      ⟨fits_mono hv1 hncFit, hB0MfjFit, le_trans (Nat.le_succ _) hv1, hv2, hc1, optPtBitsLe_768 hPt c.1.2⟩)
    hf).conseq
    (fun _ h => h) (fun _ res _ ⟨⟨_, _⟩, ⟨⟨hv1, _⟩, _⟩, hqf⟩ rs' i' pub m hEq => by
      obtain ⟨hl1, hl2, hmem, hi⟩ := hqf rs' i' pub m hEq
      exact ⟨⟨sat_bv256 rs'.1, hl1.trans hv1, hl2.trans hB0Sk, fun p hp => ⟨hmem p hp, sat_bv256 p.2⟩⟩, hi⟩)
    (by
      dsimp only [maxForwardJumps]
      have hc0 : (32000 + (100 * wLen + 20000) + (100 * wLen + 50 * ℓ + 70000)) +
          (25000 + 1) * (10000 + 10000 + 2 * 720000) +
          (10000 + 32000 + (100 * wLen + 20000) + (100 * wLen + 50 * ℓ + 70000) +
            10000 + 750000 + 20000 + (100 * wLen + 20000) + 10000 + 10000 + 16000 +
            max (110000 + 60000) 310000 + 2 * 10000 + 10000 +
            (1771 * wLen + 12000 * ℓ + 12000000)) + 2 ^ 19 ≤
          2271 * wLen + 13000 * ℓ + 2 ^ 36 := by
        have hm : max (110000 + 60000) 310000 = 310000 := by norm_num
        rw [hm]
        have hc36 : 32000 + 20000 + 70000 + 25001 * 1460000 +
            10000 + 32000 + 20000 + 70000 + 10000 + 750000 + 20000 + 20000 +
            10000 + 10000 + 16000 + 310000 + 20000 + 10000 + 12000000 + 2 ^ 19 ≤ 2 ^ 36 := by
          norm_num
        linarith
      linarith)

/-- `SessOK` for `fig8ReceiveAtomicE idA idB B0 B stE cE` (`(keptShp q j).1 → (keptShp q (j + 1)).1`,
`t' ≤ B ∧ i' ≤ B`, budget `≤ Bst + Bc + 2271 * wLen + 13000 * ℓ + 2 ^ 36 + 2 ^ 23`). -/
theorem fig8ReceiveAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (B0 B_cap q j wLen : ℕ)
 (hB0MfjFit : Fits w (B0 + maxForwardJumps))
 (hB : Fits w B_cap)
 (hnc1 : Fits w (natCap (j + 1) + 1))
 (hB0Sk : B0 + maxForwardJumps ≤ skCap q)
 (hWio : Fits w (400 * wLen + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stE : Expr (aSessOps) Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
 {cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bst Bc : ℕ}
 (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE)
 (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 st) Bst)
 (hc : SOKw A (WD16 (by omega) qc) P (lReE (by omega) cE) (fun _ c => c.2.2.1.1.length ≤ wLen) Bc) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (fig8ReceiveAtomicE idA idB B0 B_cap stE cE))
      (fun _ res => ∀ st' t' i' pub m, res = some (st', (t', (i', (pub, m)))) →
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 st' ∧
        t' ≤ B_cap ∧ i' ≤ B_cap)
      (Bst + Bc + 2271 * wLen + 13000 * ℓ + 2 ^ 36 + 2 ^ 23) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h0fit : Fits w 0 := lt_of_lt_of_le (by norm_num) h2pow
  have h1fit : Fits w 1 := lt_of_lt_of_le (by norm_num) h2pow
  have h2fit : Fits w 2 := lt_of_lt_of_le (by norm_num) h2pow
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (Nat.le_succ _) hnc1
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hncStep : natCap j + maxForwardJumps + 1 ≤ natCap (j + 1) := by
    dsimp only [natCap, maxForwardJumps]; linarith
  let rsShpJ : Shp (fsRecvStT (ℓ := ℓ) (Pt := Pt)) := ((1, 256), (natCap j, (skCap q, (natCap j, (1, 256)))))
  let rsShpJ1 : Shp (fsRecvStT (ℓ := ℓ) (Pt := Pt)) :=
    ((1, 256), (natCap (j + 1), (skCap q, (natCap (j + 1), (1, 256)))))
  let s1Shp : Shp (fig8StT (ℓ := ℓ) (Pt := Pt)) :=
    ((), ((1, 256), (((1, 256), natCap (j + 1)), (rsShpJ, (((1, 768), (1, 256)), ((1, 768), natCap (j + 1)))))))
  let outT := Ty.opt (.prod (fig8StT (ℓ := ℓ) (Pt := Pt))
    (.prod .nat (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))))
  let postOut : outT.denote → Prop := fun res =>
    ∀ st' t' i' pub m, res = some (st', (t', (i', (pub, m)))) →
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 st' ∧
      t' ≤ B_cap ∧ i' ≤ B_cap
  dsimp only [fig8ReceiveAtomicE]
  have harg := liftSessReE_pair_sessOK hst hc
  let tTop := Ty.prod (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 (envHd ρ₁).1 ∧
      (envHd ρ₁).2.2.2.1.1.length ≤ wLen
  have hguard : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (orE (sendsInE (f8Id (.fst .v0)) (.fst (.fst (.snd .v0))))
          (.lt (.add (f8Tcur (.fst .v0)) (.nat 1)) (.fst (.fst (.snd .v0))))))
      (fun _ _ => True) 0 := by
    dsimp only [orE]
    have hg1 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (sendsInE (f8Id (.fst .v0)) (.fst (.fst (.snd .v0)))))
        (fun _ _ => True) 0 :=
      noOp_fits_sessOK _ rfl
        (fun ρ₁ _ _ => by
          rcases ρ₁ with (_ | ⟨⟨st, _⟩, _⟩)
          dsimp only [sendsInE, f8Id, Expr.v0, exprFitsW, Expr.eval, Env.get_cons_zero]
          refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
          by_cases hb : st.1 = true
          · simp [hb, h2fit, h0fit]
          · simp [hb, h2fit, h1fit])
        (fun _ _ _ => trivial)
    have hg2 : SOKw A (WD16 hw0 qc) P1 (lReE hw0
          (.lt (.add (f8Tcur (.fst .v0)) (.nat 1)) (.fst (.fst (.snd .v0)))))
        (fun _ _ => True) 0 :=
      noOp_fits_sessOK _ rfl
        (fun ρ₁ hp₁ _ => by
          rcases ρ₁ with (_ | ⟨⟨st, _⟩, _⟩)
          have htcFit : Fits w (st.2.2.2.2.2.2 + 1) :=
            fits_mono (Nat.add_le_add_right (hp₁.2.1.2.2.2.2.2.2.trans hncLe) 1) hnc1
          exact ⟨⟨trivial, h1fit, htcFit⟩, trivial⟩)
        (fun _ _ _ => trivial)
    exact (liftSessReE_ite_sessOK (Q := fun _ _ => True) hg1
      (noGrow_sessOK (.bool true) rfl (fun _ _ _ => trivial)) hg2) <~T (Nat.add_zero 0).le
  have hs1Opt : SOKw A (WD16 hw0 qc) P1 (lReE hw0
        (.ite (.eqN (.fst (.fst (.snd .v0))) (.add (f8Tcur (.fst .v0)) (.nat 1)))
          (.caseOpt (.snd (.fst (.snd .v0))) .none
            (eLet (runFig8WithIds idA idB (ckaRecvExpr ℓ Pt C Dh encPt encT lam) (.pair (f8Gamma (.fst .v1)) .v0))
              (eLet (runFig8WithIds idA idB (prngUpExpr ℓ Pt C Dh encPt encT lam)
                  (.pair (f8Root (.fst .v2)) (.snd .v0)))
                (.some (f8Mk (f8Id (.fst .v3)) (.fst .v0) (f8VS (.fst .v3))
                  (.tset (f8VR (.fst .v3)) (.fst (.fst (.snd .v3)))
                    (.some (.pair (.snd .v0) (.pair (.nat 0) .nil))))
                  (.fst .v1) (f8Cur (.fst .v3)) (.fst (.fst (.snd .v3))))))))
          (.some (.fst .v0))))
      (fun _ opt => ∀ s1, opt = some s1 → SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) s1Shp s1)
      (2 ^ 23) := by
    have heqCond : SOKw A (WD16 hw0 qc) P1 (lReE hw0
          (.eqN (.fst (.fst (.snd .v0))) (.add (f8Tcur (.fst .v0)) (.nat 1))))
        (fun ρ₁ b => b = true → (envHd ρ₁).2.1.1 ≤ natCap (j + 1)) 0 :=
      noOp_fits_sessOK _ rfl
        (fun ρ₁ hp₁ _ => by
          rcases ρ₁ with (_ | ⟨⟨st, _⟩, _⟩)
          exact ⟨trivial, trivial, h1fit,
            fits_mono (Nat.add_le_add_right (hp₁.2.1.2.2.2.2.2.2.trans hncLe) 1) hnc1⟩)
        (fun ρ₁ hp₁ _ hb => by
          rcases ρ₁ with (_ | ⟨⟨st, c⟩, _⟩)
          simp only [f8Tcur, Expr.eval, Expr.v0, Env.get_cons_zero] at hb
          have heq : c.1.1 = st.2.2.2.2.2.2 + 1 := of_decide_eq_true hb
          have htc : st.2.2.2.2.2.2 ≤ natCap j := hp₁.2.1.2.2.2.2.2.2
          have hncPlus : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
          show c.1.1 ≤ natCap (j + 1)
          rw [heq]; exact (Nat.add_le_add_right htc 1).trans hncPlus)
    have hscrPt : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.snd (.fst (.snd .v0))))
        (fun _ y => ∀ x, y = some x → True) 0 :=
      noGrow_sessOK _ rfl (fun _ _ _ _ _ => trivial)
    let P2pt : Env (PtT :: tTop :: Γ) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ True
    have hcka := ckaRecvExpr_poly_sessOK hw64 hw192 hPt idA idB A qc hSuite
      (P := P2pt) (arg := .pair (f8Gamma (.fst .v1)) .v0)
      (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
    let P3k : Env (.prod ckaStT PtT :: PtT :: tTop :: Γ) → Prop := fun ρ₃ => P2pt (envTl ρ₃) ∧ True
    have hup := prngUpExpr_poly_sessOK hw64 hw192 hPt idA idB A qc hSuite
      (P := P3k) (arg := .pair (f8Root (.fst .v2)) (.snd .v0))
      (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
    let P4p : Env (.prod BV256 BV256 :: .prod ckaStT PtT :: PtT :: tTop :: Γ) → Prop :=
      fun ρ₄ => P3k (envTl ρ₄) ∧ True
    let QaS1 : Env (tTop :: Γ) → (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote → Prop :=
      fun ρ₁ opt => (envHd ρ₁).2.1.1 ≤ natCap (j + 1) →
        ∀ s1, opt = some s1 → SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) s1Shp s1
    have hpackS1 : SOKw A (WD16 hw0 qc) P4p (lReE hw0 (.some (f8Mk (f8Id (.fst .v3)) (.fst .v0) (f8VS (.fst .v3))
            (.tset (f8VR (.fst .v3)) (.fst (.fst (.snd .v3))) (.some (.pair (.snd .v0) (.pair (.nat 0) .nil))))
            (.fst .v1) (f8Cur (.fst .v3)) (.fst (.fst (.snd .v3))))))
        (fun ρ₄ opt => QaS1 (envTl (envTl (envTl ρ₄))) opt) 0 :=
      noOp_fits_sessOK _ rfl
        (fun _ _ _ => ⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial, h0fit, trivial⟩,
          trivial, trivial, trivial⟩)
        (fun ρ₄ hp₄ _ ht0 s1 hs1 => by
          rcases ρ₄ with (_ | ⟨pOut, _ | ⟨kOut, _ | ⟨_, _ | ⟨⟨st, c⟩, _⟩⟩⟩⟩)
          simp only [f8Mk, f8Id, f8VS, f8VR, f8Cur, Expr.eval, Expr.v0, Expr.v1, Expr.v3,
            Env.get_cons_zero, Env.get_cons_succ] at hs1
          have hEq := Option.some.inj hs1
          rw [← hEq]
          have hst0 := hp₄.1.1.1.2.1
          refine ⟨trivial, sat_bv256 pOut.1, ?_, ?_, sat_ckaSt hPt kOut.1, sat_optPt hPt st.2.2.2.2.2.1, ht0⟩
          · rcases st with ⟨_, _, vs?, _⟩
            cases vs? with
            | none => trivial
            | some vs =>
                have hvs : SatE (fsSendStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), natCap j) vs := hst0.2.2.1
                exact ⟨hvs.1, hvs.2.trans hncLe⟩
          · intro k
            by_cases hk : k = c.1.1
            · simp [hk]
              exact ⟨sat_bv256 pOut.2, Nat.zero_le _, Nat.zero_le _, fun _ hm => nomatch hm⟩
            · simp [hk]; exact hst0.2.2.2.1 k)
    have hlet2 := liftSessReE_letE_sessOK
      (Qb := fun (ρ₃ : Env (.prod ckaStT PtT :: PtT :: tTop :: Γ)) opt =>
        QaS1 (envTl (envTl ρ₃)) opt)
      hup hpackS1
    have hlet1 := liftSessReE_letE_sessOK (Qb := fun (ρ₂ : Env (PtT :: tTop :: Γ)) opt => QaS1 (envTl ρ₂) opt)
      hcka hlet2
    have hc23 : 0 + ((0 + 2 ^ 21) + ((0 + 2 ^ 21) + 0)) ≤ 2 ^ 23 := by norm_num
    have hcasePt := (liftSessReE_caseOpt_sessOK (Q := QaS1) hscrPt
      ((noGrow_sessOK .none rfl (fun _ _ _ _ _ h => nomatch h)) <~ (Nat.zero_le _))
      hlet1) <~ hc23
    have helseEq : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.some (.fst .v0)))
        (fun _ opt => ∀ s1, opt = some s1 → SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) s1Shp s1)
        (2 ^ 23) :=
      (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ s1 hs1 => by
        rcases ρ₁ with (_ | ⟨⟨st, _⟩, _⟩)
        have hEq := Option.some.inj hs1; subst hEq
        have hst0 := hp₁.2.1
        refine ⟨trivial, hst0.2.1, ?_, hst0.2.2.2.1, hst0.2.2.2.2.1, hst0.2.2.2.2.2.1,
          hst0.2.2.2.2.2.2.trans hncLe⟩
        rcases st with ⟨_, _, vs?, _⟩
        cases vs? with
        | none => trivial
        | some vs =>
            have hvs : SatE (fsSendStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), natCap j) vs := hst0.2.2.1
            exact ⟨hvs.1, hvs.2.trans hncLe⟩) <~ (Nat.zero_le _)
    exact (liftSessReE_ite_u_sessOK heqCond hcasePt helseEq).conseq (fun _ h => h)
      (fun _ _ _ h => h.elim (fun ⟨ht, hq⟩ => hq (ht rfl)) (fun ⟨_, hq⟩ => hq))
      (Nat.zero_add _).le
  let P2s1 : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) s1Shp (envHd ρ₂)
  have htgetVR : SOKw A (WD16 hw0 qc) P2s1 (lReE hw0 (.tget (f8VR .v0) (.fst (.fst (.snd .v1)))))
      (fun _ ov => ∀ v, ov = some v → SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShpJ v) 0 :=
    noGrow_sessOK _ rfl fun ρ₂ hp₂ _ v hv => by
      rcases ρ₂ with (_ | ⟨s1, _ | ⟨⟨_, c⟩, _⟩⟩)
      have h1 : SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShpJ (s1.2.2.2.1 c.1.1) := hp₂.2.2.2.2.1 c.1.1
      simp only [f8VR, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hv
      rw [hv] at h1; exact h1
  let P3vr : Env (fsRecvStT (ℓ := ℓ) (Pt := Pt) :: fig8StT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop :=
    fun ρ₃ => P2s1 (envTl ρ₃) ∧ SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShpJ (envHd ρ₃)
  have hfs := fsReceiveAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc hSuite
    B0 B_cap (natCap (j + 1)) (skCap q) wLen hB0MfjFit hB hncFit hB0Sk hWio
    (P := P3vr) (vE := .v0) (cE := .snd .v2)
    (noGrow_sessOK _ rfl fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨v, _⟩)
      exact ⟨(Nat.add_le_add_right (Nat.add_le_add_right hp₃.2.2.1 _) 1).trans hncStep,
        fun p hp => (hp₃.2.2.2.2 p (List.mem_of_mem_take hp)).1.trans hncLe⟩)
    (noGrow_sessOK _ rfl fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hp₃.1.1.2.2)
  let fsResT := Ty.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt)) (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))
  let P4fs : Env (fsResT :: fsRecvStT (ℓ := ℓ) (Pt := Pt) ::
      fig8StT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₄ =>
    P3vr (envTl ρ₄) ∧ (SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShpJ1 (envHd ρ₄).1 ∧ (envHd ρ₄).2.1 ≤ B_cap)
  have hpackOut : SOKw A (WD16 hw0 qc) P4fs (lReE hw0 (.some (.pair (f8Mk (f8Id .v2) (f8Root .v2) (f8VS .v2)
            (.tset (f8VR .v2) (.fst (.fst (.snd .v3))) (.some (.fst .v0)))
            (f8Gamma .v2) (f8Cur .v2) (f8Tcur .v2))
          (.pair (.ite (.lt (.fst (.fst (.snd .v3))) (.nat B_cap))
            (.fst (.fst (.snd .v3))) (.nat B_cap)) (.snd .v0)))))
      (fun _ res => postOut res) 0 :=
    noOp_fits_sessOK _ rfl
      (fun ρ₄ _ _ => by
        rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, c⟩, _⟩⟩⟩⟩)
        refine ⟨⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩,
          ⟨⟨trivial, hB⟩, ?_⟩, trivial⟩
        by_cases h : c.1.1 < B_cap <;>
          [exact (by change (if decide (c.1.1 < B_cap) = true then True else Fits w B_cap); simp [h]);
           exact (by change (if decide (c.1.1 < B_cap) = true then True else Fits w B_cap); simp [h, hB])])
      (fun ρ₄ hp₄ _ st' t' i' pub m hEq => by
        rcases ρ₄ with (_ | ⟨⟨rs', i0, pub0, m0⟩, _ | ⟨_, _ | ⟨s1, _ | ⟨⟨_, c⟩, _⟩⟩⟩⟩)
        have hp := Option.some.inj hEq
        have hstEq : (s1.1, s1.2.1, s1.2.2.1, (fun k => if k = c.1.1 then some rs' else s1.2.2.2.1 k),
            s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) = st' := congrArg Prod.fst hp
        have htEq : (if decide (c.1.1 < B_cap) = true then c.1.1 else B_cap) = t' :=
          congrArg (fun z => z.2.1) hp
        have hiEq : i0 = i' := congrArg (fun z => z.2.2.1) hp
        rw [← hstEq, ← hiEq]
        have hs1 := hp₄.1.1.2
        have hrs' := hp₄.2.1
        refine ⟨⟨trivial, hs1.2.1, hs1.2.2.1, ?_, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2⟩, ?_, hp₄.2.2⟩
        · intro k
          by_cases hk : k = c.1.1
          · simp [hk]; exact hrs'
          · simp only [hk, ↓reduceIte]
            cases hs1k : s1.2.2.2.1 k with
            | none => trivial
            | some vk =>
                have hvk : SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShpJ (s1.2.2.2.1 k) := hs1.2.2.2.1 k
                rw [hs1k] at hvk
                exact ⟨hvk.1, hvk.2.1.trans hncLe, hvk.2.2.1, fun p hp =>
                  ⟨(hvk.2.2.2 p hp).1.trans hncLe, (hvk.2.2.2 p hp).2⟩⟩
        · by_cases h : c.1.1 < B_cap
          · have ht : decide (c.1.1 < B_cap) = true := decide_eq_true h
            rw [ht] at htEq; simp only [↓reduceIte] at htEq; rw [← htEq]; exact Nat.le_of_lt h
          · have hf : decide (c.1.1 < B_cap) = false := decide_eq_false h
            rw [hf] at htEq; simp only [Bool.false_eq_true, ↓reduceIte] at htEq; exact le_of_eq htEq.symm)
  have hcaseFs := (liftSessReE_caseOpt_sessOK (Q := fun (_ : Env (fsRecvStT (ℓ := ℓ) (Pt := Pt) ::
        fig8StT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) res => postOut res)
    (hfs.conseq (Q' := fun _ res => ∀ x : fsResT.denote, res = some x →
        SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShpJ1 x.1 ∧ x.2.1 ≤ B_cap)
      (fun _ h => h)
      (fun _ res _ h x hx => by
        rcases x with ⟨rs', i', pub, m⟩; exact h rs' i' pub m hx)
      (by simp only [Nat.zero_add]; exact le_rfl))
    (noGrow_sessOK .none rfl (fun _ _ _ _ _ _ _ _ h => nomatch h)) hpackOut) <~ (Nat.add_zero _).le
  have hcaseVR := (liftSessReE_caseOpt_sessOK
    (Q := fun (_ : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) res => postOut res)
    htgetVR
    ((noGrow_sessOK .none rfl (fun _ _ _ _ _ _ _ _ h => nomatch h)) <~ (Nat.zero_le _)) hcaseFs) <~
    (Nat.zero_add _).le
  have hcaseS1 := liftSessReE_caseOpt_sessOK (Q := fun (_ : Env (tTop :: Γ)) res => postOut res) hs1Opt
    ((noGrow_sessOK .none rfl (fun _ _ _ _ _ _ _ _ h => nomatch h)) <~ (Nat.zero_le _)) hcaseVR
  have hiteGuard := liftSessReE_ite_sessOK (Q := fun (_ : Env (tTop :: Γ)) res => postOut res) hguard
    ((noGrow_sessOK .none rfl (fun _ _ _ _ _ _ _ _ h => nomatch h)) <~ (Nat.zero_le _)) hcaseS1
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) res => postOut res) harg hiteGuard).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)

/-- `SessOK` for `keptRecvAtomicE idA idB T kE cE` (`keptShp q j → keptShp q (j + 1)`,
`≤ Bk + Bc + 2271 * wLen + 13000 * ℓ + 2 ^ 37`). -/
theorem keptRecvAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (T q j wLen : ℕ)
 (hTMfjFit : Fits w (T + maxForwardJumps))
 (hnc1 : Fits w (natCap (j + 1) + 1))
 (hTSk : T + maxForwardJumps ≤ skCap q)
 (hWio : Fits w (400 * wLen + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {kE : Expr (aSessOps) Γ (keptT ℓ Pt)}
 {cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bk Bc : ℕ}
 (hk : SOKw A (WD16 (by omega) qc) P (lReE (by omega) kE) (fun _ k => SatE (keptT ℓ Pt) (keptShp q j) k) Bk)
 (hc : SOKw A (WD16 (by omega) qc) P (lReE (by omega) cE) (fun _ c => c.2.2.1.1.length ≤ wLen) Bc) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (keptRecvAtomicE idA idB T kE cE))
      (fun _ k' => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k')
      (Bk + Bc + 2271 * wLen + 13000 * ℓ + 2 ^ 37) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h0fit : Fits w 0 := lt_of_lt_of_le (by norm_num) h2pow
  have hTFit : Fits w T := fits_mono (Nat.le_add_right T _) hTMfjFit
  have hTSk0 : T ≤ skCap q := (Nat.le_add_right T _).trans hTSk
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (Nat.le_succ _) hnc1
  have hncj1 : Fits w (natCap j + 1) := fits_mono (Nat.add_le_add_right hncLe 1) hnc1
  have hncStep : natCap j + maxForwardJumps + 1 ≤ natCap (j + 1) := by
    dsimp only [natCap, maxForwardJumps]; linarith
  let rsShpJ : Shp (fsRecvStT (ℓ := ℓ) (Pt := Pt)) := ((1, 256), (natCap j, (skCap q, (natCap j, (1, 256)))))
  let rsShpJ1 : Shp (fsRecvStT (ℓ := ℓ) (Pt := Pt)) :=
    ((1, 256), (natCap (j + 1), (skCap q, (natCap (j + 1), (1, 256)))))
  have hrsMono : ∀ {ov : Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote},
      SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShpJ ov →
      SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShpJ1 ov := by
    intro ov hov; cases ov with
    | none => trivial
    | some v =>
        exact ⟨hov.1, hov.2.1.trans hncLe, hov.2.2.1, fun p hp =>
          ⟨(hov.2.2.2 p hp).1.trans hncLe, (hov.2.2.2 p hp).2⟩⟩
  dsimp only [keptRecvAtomicE, eLet]
  have harg := liftSessReE_pair_sessOK hk hc
  let tTop := Ty.prod (keptT ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (keptT ℓ Pt) (keptShp q j) (envHd ρ₁).1 ∧ (envHd ρ₁).2.2.2.1.1.length ≤ wLen
  have hscrFull : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.fst (.fst .v0))) (fun _ opt => ∀ st, opt = some st →
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 st) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ st hst => by
      rcases ρ₁ with (_ | ⟨⟨⟨k1, _⟩, _⟩, _⟩)
      have h1 := hp₁.2.1.1
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hst
      dsimp only [envHd] at h1
      rw [hst] at h1; exact h1
  have hnoneFull : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.pair .none (.tset (.snd (.fst .v0)) (.fst (.fst (.snd .v0)))
          (.caseOpt (.tget (.snd (.fst .v0)) (.fst (.fst (.snd .v0)))) .none
            (.caseOpt (fsReceiveAtomicE idA idB T 0 (sanRSAtomicE T .v0) (.snd .v1)) .none (.some (.fst .v0)))))))
      (fun _ k' => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k')
      (2271 * wLen + 13000 * ℓ + 2 ^ 36 + 2 ^ 25) := by
    have hm0 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.snd (.fst .v0)))
        (fun _ rs => SatE (.tbl (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt)))) rsShpJ rs) 0 :=
      noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨k, _⟩, _⟩); exact hp₁.2.1.2
    have hi0 : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.fst (.fst (.snd .v0))))
        (fun _ _ => True) 0 := noGrow_sessOK _ rfl (fun _ _ _ => trivial)
    have htget : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.tget (.snd (.fst .v0)) (.fst (.fst (.snd .v0)))))
        (fun _ ov => ∀ v, ov = some v → SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShpJ v) 0 :=
      noGrow_sessOK _ rfl fun ρ₁ hp₁ _ v hv => by
        rcases ρ₁ with (_ | ⟨⟨k, c⟩, _⟩)
        have h1 : SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShpJ (k.2 c.1.1) := hp₁.2.1.2 c.1.1
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hv
        rw [hv] at h1; exact h1
    let P2v : Env (fsRecvStT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₂ =>
      P1 (envTl ρ₂) ∧ SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShpJ (envHd ρ₂)
    have hsanV := sanRSAtomicE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0)
      (A := A) (WD := WD16 hw0 qc)
      T (natCap j) (skCap q) hTFit hTSk0
      (P := P2v) (vE := .v0)
      (noGrow_sessOK (P := P2v) .v0 rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨v, _⟩)
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
        exact ⟨hp₂.2.2.1, fun p hp => (hp₂.2.2.2.2 p hp).1⟩)
    have hfsV := fsReceiveAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc hSuite
      T 0 (natCap (j + 1)) (skCap q) wLen hTMfjFit h0fit hncFit hTSk hWio
      (P := P2v) (vE := sanRSAtomicE T .v0) (cE := .snd .v1)
      (hsanV.conseq (fun _ h => h)
        (fun _ v' _ ⟨hv', _⟩ =>
          ⟨(Nat.add_le_add_right (Nat.add_le_add_right hv'.2.1 _) 1).trans hncStep,
           fun p hp => (hv'.2.2.2 p (List.mem_of_mem_take hp)).1.trans hncLe⟩)
        le_rfl)
      (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2)
    have hcaseFsV := liftSessReE_caseOpt_sessOK
      (Q := fun (_ : Env (fsRecvStT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) ov =>
        SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShpJ1 ov)
      (hfsV.conseq
        (Q' := fun _ res =>
          ∀ x : (Ty.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))
            (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))).denote,
            res = some x → SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShpJ1 x.1)
        (fun _ h => h)
        (fun _ res _ h x hx => by rcases x with ⟨rs', i', pub, m⟩; exact (h rs' i' pub m hx).1)
        le_rfl)
      (noGrow_sessOK .none rfl (fun _ _ _ => by dsimp only [Expr.eval]; trivial))
      (noGrow_sessOK (.some (.fst .v0)) rfl fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨_, _⟩); exact hp₃.2)
    have hcaseVR := liftSessReE_caseOpt_sessOK
      (Q := fun (_ : Env (tTop :: Γ)) ov =>
        SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShpJ1 ov)
      htget
      ((noGrow_sessOK .none rfl (fun _ _ _ => by dsimp only [Expr.eval]; trivial)) <~ (Nat.zero_le _))
      hcaseFsV
    have htset := liftSessReE_tset_sessOK hm0 hi0 hcaseVR
    exact (liftSessReE_pair_sessOK (noGrow_sessOK
        (Q := fun _ (x : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) =>
          SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (keptShp q (j + 1)).1 x)
        .none rfl (fun _ _ _ => by dsimp only [Expr.eval]; trivial))
      htset).conseq (fun _ h => h)
      (fun _ _ _ ⟨hk1, m₀, key, val, hEq, hm, _, hv⟩ => by
        refine ⟨hk1, fun i => ?_⟩
        rw [hEq]
        by_cases hi : i = key
        · simp [hi]; exact hv
        · simp [hi]; exact hrsMono (hm i))
      (by
        have hc20_25 : (2 : ℕ) ^ 20 ≤ 2 ^ 25 := by norm_num
        linarith)
  let P2st : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 (envHd ρ₂)
  have hsomeFull : SOKw A (WD16 hw0 qc) P2st (lReE hw0 (.caseOpt (fig8ReceiveAtomicE idA idB T 0
            (sanAtAtomicE T (.fst (.fst (.snd .v1))) .v0) (.snd .v1))
          (.pair .none (f8VR .v0))
          (.pair (.some (.fst .v0)) (.snd (.fst .v2)))))
      (fun _ k' => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k')
      (2271 * wLen + 13000 * ℓ + 2 ^ 36 + 2 ^ 25) := by
    have hsan := sanAtAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite T q j
      hTFit hTSk0 hncj1 (P := P2st) (tE := .fst (.fst (.snd .v1))) (stE := .v0)
      (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
      (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2)
    have hf8 := fig8ReceiveAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc hSuite
      T 0 q j wLen hTMfjFit h0fit hnc1 hTSk hWio
      (P := P2st) (stE := sanAtAtomicE T (.fst (.fst (.snd .v1))) .v0) (cE := .snd .v1)
      hsan
      (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2)
    have hnoneRec : SOKw A (WD16 hw0 qc) P2st (lReE hw0 (.pair .none (f8VR .v0)))
        (fun _ k' => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k') 0 :=
      noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _⟩)
        exact ⟨trivial, fun i => hrsMono (hp₂.2.2.2.2.1 i)⟩
    let f8ResT := Ty.prod (fig8StT (ℓ := ℓ) (Pt := Pt))
      (.prod .nat (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))
    have hsomeRec : SOKw A (WD16 hw0 qc)
        (fun ρ₃ : Env (f8ResT :: fig8StT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) =>
          P2st (envTl ρ₃) ∧
            SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 (envHd ρ₃).1)
        (lReE hw0 (.pair (.some (.fst .v0)) (.snd (.fst .v2))))
        (fun _ k' => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k') 0 :=
      noGrow_sessOK (.pair (.some (.fst .v0)) (.snd (.fst .v2))) rfl fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩)
        simp only [Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]
        exact ⟨hp₃.2, fun i => hrsMono (hp₃.1.1.2.1.2 i)⟩
    exact (liftSessReE_caseOpt_sessOK
      (Q := fun (_ : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) k' =>
        SatE (keptT ℓ Pt) (keptShp q (j + 1)) k')
      (hf8.conseq (Q' := fun _ res => ∀ x : f8ResT.denote, res = some x →
          SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 x.1)
        (fun _ h => h)
        (fun _ res _ h x hx => by
          rcases x with ⟨st', t', i', pub, m⟩; exact (h st' t' i' pub m hx).1)
        le_rfl)
      hnoneRec hsomeRec) <~
      (by
        have hc25 : (2 : ℕ) ^ 20 + 2 ^ 23 ≤ 2 ^ 25 := by norm_num
        linarith)
  have hbody := liftSessReE_caseOpt_sessOK
    (Q := fun (_ : Env (tTop :: Γ)) k' => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k')
    hscrFull hnoneFull hsomeFull
  have hc37 : 2 ^ 36 + 2 ^ 25 ≤ 2 ^ 37 := by norm_num
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) k' => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k')
    harg hbody).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)

/-- Polymorphic `SessOK` for `keptEvalAtomicE`, bounding the updated kept-message state
with `keptShp q (j + 1)`. -/
theorem keptEvalAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (T B_cap q j ncC wLen : ℕ)
 (hTMfjFit : Fits w (T + maxForwardJumps))
 (hB : Fits w B_cap)
 (hnc1 : Fits w (natCap (j + 1) + 1))
 (hTSk : T + maxForwardJumps ≤ skCap q)
 (hBnc : B_cap ≤ ncC)
 (hWio : Fits w (400 * wLen + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {kE : Expr (aSessOps) Γ (keptT ℓ Pt)}
 {cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bk Bc : ℕ}
 (hk : SOKw A (WD16 (by omega) qc) P (lReE (by omega) kE) (fun _ k => SatE (keptT ℓ Pt) (keptShp q j) k) Bk)
 (hc : SOKw A (WD16 (by omega) qc) P (lReE (by omega) cE) (fun _ c => c.1.1 ≤ ncC ∧ c.2.2.1.1.length ≤ wLen) Bc) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (keptEvalAtomicE idA idB T B_cap kE cE))
      (fun _ res => ∀ inner r, res = some inner → inner = some r → r.1 ≤ ncC ∧ r.2.1 ≤ B_cap)
      (Bk + Bc + 2271 * wLen + 13000 * ℓ + 2 ^ 37) := by
  let hw0 : 0 < w := by omega
  have hTFit : Fits w T := fits_mono (Nat.le_add_right T _) hTMfjFit
  have hTSk0 : T ≤ skCap q := (Nat.le_add_right T _).trans hTSk
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (Nat.le_succ _) hnc1
  have hncj1 : Fits w (natCap j + 1) := fits_mono (Nat.add_le_add_right hncLe 1) hnc1
  have hncStep : natCap j + maxForwardJumps + 1 ≤ natCap (j + 1) := by
    dsimp only [natCap, maxForwardJumps]; linarith
  let rsShpJ : Shp (fsRecvStT (ℓ := ℓ) (Pt := Pt)) := ((1, 256), (natCap j, (skCap q, (natCap j, (1, 256)))))
  let postK : (Ty.opt (.opt (kDecOutT ℓ Pt))).denote → Prop := fun res =>
    ∀ inner r, res = some inner → inner = some r → r.1 ≤ ncC ∧ r.2.1 ≤ B_cap
  dsimp only [keptEvalAtomicE, eLet]
  have harg := liftSessReE_pair_sessOK hk hc
  let tTop := Ty.prod (keptT ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (keptT ℓ Pt) (keptShp q j) (envHd ρ₁).1 ∧
      (envHd ρ₁).2.1.1 ≤ ncC ∧ (envHd ρ₁).2.2.2.1.1.length ≤ wLen
  have hscrFull : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.fst (.fst .v0))) (fun _ opt => ∀ st, opt = some st →
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 st) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ st hst => by
      rcases ρ₁ with (_ | ⟨⟨⟨k1, _⟩, _⟩, _⟩)
      have h1 := hp₁.2.1.1
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hst
      dsimp only [envHd] at h1
      rw [hst] at h1; exact h1
  have hnoneFull : SOKw A (WD16 hw0 qc) P1 (lReE hw0
        (.caseOpt (.tget (.snd (.fst .v0)) (.fst (.fst (.snd .v0)))) .none
          (.some (.caseOpt (fsReceiveAtomicE idA idB T B_cap (sanRSAtomicE T .v0) (.snd .v1))
            .none (.some (.pair (.fst (.fst (.snd .v2))) (.snd .v0)))))))
      (fun _ res => postK res)
      (2271 * wLen + 13000 * ℓ + 2 ^ 36 + 2 ^ 25) := by
    have htget : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.tget (.snd (.fst .v0)) (.fst (.fst (.snd .v0)))))
        (fun _ ov => ∀ v, ov = some v → SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShpJ v) 0 :=
      noGrow_sessOK _ rfl fun ρ₁ hp₁ _ v hv => by
        rcases ρ₁ with (_ | ⟨⟨k, c⟩, _⟩)
        have h1 : SatE (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) rsShpJ (k.2 c.1.1) := hp₁.2.1.2 c.1.1
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hv
        rw [hv] at h1; exact h1
    let P2v : Env (fsRecvStT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₂ =>
      P1 (envTl ρ₂) ∧ SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt)) rsShpJ (envHd ρ₂)
    have hsanV := sanRSAtomicE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0)
      (A := A) (WD := WD16 hw0 qc)
      T (natCap j) (skCap q) hTFit hTSk0
      (P := P2v) (vE := .v0)
      (noGrow_sessOK (P := P2v) .v0 rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨v, _⟩)
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
        exact ⟨hp₂.2.2.1, fun p hp => (hp₂.2.2.2.2 p hp).1⟩)
    have hfsV := fsReceiveAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc hSuite
      T B_cap (natCap (j + 1)) (skCap q) wLen hTMfjFit hB hncFit hTSk hWio
      (P := P2v) (vE := sanRSAtomicE T .v0) (cE := .snd .v1)
      (hsanV.conseq (fun _ h => h)
        (fun _ v' _ ⟨hv', _⟩ =>
          ⟨(Nat.add_le_add_right (Nat.add_le_add_right hv'.2.1 _) 1).trans hncStep,
           fun p hp => (hv'.2.2.2 p (List.mem_of_mem_take hp)).1.trans hncLe⟩)
        le_rfl)
      (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2)
    have hinnerFs := liftSessReE_caseOpt_sessOK
      (Q := fun (_ : Env (fsRecvStT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) inner =>
        ∀ r : (kDecOutT ℓ Pt).denote, inner = some r → r.1 ≤ ncC ∧ r.2.1 ≤ B_cap)
      (hfsV.conseq
        (Q' := fun _ res =>
          ∀ x : (Ty.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))
            (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))).denote,
            res = some x → x.2.1 ≤ B_cap)
        (fun _ h => h)
        (fun _ res _ h x hx => by rcases x with ⟨rs', i', pub, m⟩; exact (h rs' i' pub m hx).2)
        le_rfl)
      (noGrow_sessOK .none rfl (fun _ _ _ _ h => nomatch h))
      (noGrow_sessOK (.some (.pair (.fst (.fst (.snd .v2))) (.snd .v0))) rfl
        (fun ρ₃ hp₃ _ r hr => by
          rcases ρ₃ with (_ | ⟨⟨_, _, _, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩)
          have hEq := Option.some.inj hr; rw [← hEq]
          exact ⟨hp₃.1.1.2.2.1, hp₃.2⟩))
    exact (liftSessReE_caseOpt_sessOK (Q := fun (_ : Env (tTop :: Γ)) res => postK res) htget
      ((noGrow_sessOK .none rfl (fun _ _ _ _ _ h => nomatch h)) <~ (Nat.zero_le _))
      ((liftSessReE_some_sessOK hinnerFs).conseq (fun _ h => h)
        (fun _ _ _ ⟨_, hEq, hv⟩ inner r h1 h2 => by
          have := Option.some.inj (hEq.symm.trans h1); subst this; exact hv r h2) le_rfl)) <~
      (by
        have hc20_25 : (2 : ℕ) ^ 20 ≤ 2 ^ 25 := by norm_num
        linarith)
  let P2st : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 (envHd ρ₂)
  have hsomeFull : SOKw A (WD16 hw0 qc) P2st (lReE hw0 (.some (.caseOpt (fig8ReceiveAtomicE idA idB T B_cap
            (sanAtAtomicE T (.fst (.fst (.snd .v1))) .v0) (.snd .v1))
          .none (.some (.snd .v0)))))
      (fun _ res => postK res)
      (2271 * wLen + 13000 * ℓ + 2 ^ 36 + 2 ^ 25) := by
    have hsan := sanAtAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite T q j
      hTFit hTSk0 hncj1 (P := P2st) (tE := .fst (.fst (.snd .v1))) (stE := .v0)
      (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
      (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2)
    have hf8 := fig8ReceiveAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc hSuite
      T B_cap q j wLen hTMfjFit hB hnc1 hTSk hWio
      (P := P2st) (stE := sanAtAtomicE T (.fst (.fst (.snd .v1))) .v0) (cE := .snd .v1)
      hsan
      (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2)
    let f8ResT := Ty.prod (fig8StT (ℓ := ℓ) (Pt := Pt))
      (.prod .nat (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))
    have hinner := liftSessReE_caseOpt_sessOK
      (Q := fun (_ : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) inner =>
        ∀ r : (kDecOutT ℓ Pt).denote, inner = some r → r.1 ≤ ncC ∧ r.2.1 ≤ B_cap)
      (hf8.conseq (Q' := fun _ res => ∀ x : f8ResT.denote, res = some x → x.2.1 ≤ ncC ∧ x.2.2.1 ≤ B_cap)
        (fun _ h => h)
        (fun _ res _ h x hx => by
          rcases x with ⟨st', t', i', pub, m⟩
          obtain ⟨_, ht', hi'⟩ := h st' t' i' pub m hx
          exact ⟨ht'.trans hBnc, hi'⟩)
        le_rfl)
      (noGrow_sessOK .none rfl (fun _ _ _ _ h => nomatch h))
      (noGrow_sessOK (.some (.snd .v0)) rfl fun ρ₃ hp₃ _ r hr => by
        rcases ρ₃ with (_ | ⟨⟨_, _, _, _⟩, _⟩)
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hr
        have hEq := Option.some.inj hr; rw [← hEq]
        exact hp₃.2)
    have hc25 : (2 : ℕ) ^ 20 + 2 ^ 23 ≤ 2 ^ 25 := by norm_num
    exact (liftSessReE_some_sessOK hinner).conseq (fun _ h => h)
      (fun _ _ _ ⟨_, hEq, hv⟩ inner r h1 h2 => by
        have := Option.some.inj (hEq.symm.trans h1); subst this; exact hv r h2)
      (by linarith)
  have hbody := liftSessReE_caseOpt_sessOK (Q := fun (_ : Env (tTop :: Γ)) res => postK res)
    hscrFull hnoneFull hsomeFull
  have hc37 : 2 ^ 36 + 2 ^ 25 ≤ 2 ^ 37 := by norm_num
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) res => postK res) harg hbody).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)

/-- `SessOK` for `sentEvalAtomicE idA idB L B_cap sentE cE c'E`
(`r.1 ≤ ncC ∧ r.2.1 ≤ B_cap`, budget `≤ Bs + Bc + Bc' + L * (150 * ℓ + 2 ^ 28) + 2271 * wLen + 13000 * ℓ + 2 ^ 37`). -/
theorem sentEvalAtomicE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (L B_cap q j ncC W_c wLen : ℕ)
 (hL : Fits w L) (hB : Fits w B_cap)
 (hncFit : Fits w (natCap (j + 1)))
 (hWcIo : Fits w (100 * W_c + 2 ^ 30))
 (hWio : Fits w (400 * wLen + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sentE : Expr (aSessOps) Γ (.list (sentEntryT ℓ Pt))}
 {cE c'E : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bs Bc Bc' : ℕ}
 (hsent : SOKw A (WD16 (by omega) qc) P (lReE (by omega) sentE) (fun _ sent => SatE (.list (sentEntryT ℓ Pt))
 (listCap q j, (honestFig8CtShp ℓ (natCap j), ((1, 256), natCap j))) sent) Bs)
 (hc : SOKw A (WD16 (by omega) qc) P (lReE (by omega) cE) (fun _ c => c.2.2.1.1.length ≤ W_c) Bc)
 (hc' : SOKw A (WD16 (by omega) qc) P (lReE (by omega) c'E)
 (fun _ c' => c'.1.1 ≤ ncC ∧ c'.2.2.1.1.length ≤ wLen) Bc') :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (sentEvalAtomicE idA idB L B_cap sentE cE c'E))
      (fun _ res => ∀ inner r, res = some inner → inner = some r → r.1 ≤ ncC ∧ r.2.1 ≤ B_cap)
      (Bs + Bc + Bc' + L * (150 * ℓ + 2 ^ 28) + 2271 * wLen + 13000 * ℓ + 2 ^ 37) := by
  let hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hmfjFit : Fits w (0 + maxForwardJumps) :=
    lt_of_lt_of_le (by norm_num [maxForwardJumps] : 0 + maxForwardJumps < 2 ^ 64) h2pow
  have hmfjSk : 0 + maxForwardJumps ≤ skCap q := by dsimp only [skCap, maxForwardJumps]; linarith
  have hncStep : natCap j + maxForwardJumps + 1 ≤ natCap (j + 1) := by
    dsimp only [natCap, maxForwardJumps]; linarith
  let postK : (Ty.opt (.opt (kDecOutT ℓ Pt))).denote → Prop := fun res =>
    ∀ inner r, res = some inner → inner = some r → r.1 ≤ ncC ∧ r.2.1 ≤ B_cap
  dsimp only [sentEvalAtomicE, eLet]
  have harg := liftSessReE_pair_sessOK hsent (liftSessReE_pair_sessOK hc hc')
  let tTop := Ty.prod (.list (sentEntryT ℓ Pt)) (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧
      SatE (.list (sentEntryT ℓ Pt))
        (listCap q j, (honestFig8CtShp ℓ (natCap j), ((1, 256), natCap j))) (envHd ρ₁).1 ∧
      (envHd ρ₁).2.1.2.2.1.1.length ≤ W_c ∧
      ((envHd ρ₁).2.2.1.1 ≤ ncC ∧ (envHd ρ₁).2.2.2.2.1.1.length ≤ wLen)
  have hlst : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.fst .v0)) (fun _ xs => (xs.take L).length ≤ L ∧ ∀ e ∈ xs.take L,
        e.1.2.2.1.1.length ≤ L_honest ℓ ∧ e.2.2 ≤ natCap j) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨sent, _⟩, _⟩)
      refine ⟨List.length_take_le L sent, fun e he => ?_⟩
      have hm := hp₁.2.1.2 e (List.mem_of_mem_take he)
      exact ⟨len_le_of_sat_bytes32 hm.1.2.2.1.1, hm.2.2⟩
  have hpred := eqFig8CAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite W_c hWcIo
    (P := fun ρ₂ : Env (sentEntryT ℓ Pt :: tTop :: Γ) =>
      P1 (envTl ρ₂) ∧ (envHd ρ₂).1.2.2.1.1.length ≤ L_honest ℓ ∧ (envHd ρ₂).2.2 ≤ natCap j)
    (c1 := .fst .v0) (c2 := .fst (.snd .v1))
    (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2.1)
    (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.1)
  have hfind := liftSessReE_findB_sessOK L L hL hlst hpred
  let P2e : Env (sentEntryT ℓ Pt :: tTop :: Γ) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ (envHd ρ₂).2.2 ≤ natCap j
  have hfresh := senderToFreshVrAtomicE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0)
    (A := A) (WD := WD16 hw0 qc)
    (natCap j) (P := P2e) (vE := .snd .v0)
    (noGrow_sessOK (P := P2e) (.snd .v0) rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _⟩)
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
      exact hp₂.2)
  have hfs := fsReceiveAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc hSuite
    0 B_cap (natCap (j + 1)) (skCap q) wLen hmfjFit hB hncFit hmfjSk hWio
    (P := P2e) (vE := senderToFreshVrAtomicE (.snd .v0)) (cE := .snd (.snd .v1))
    (hfresh.conseq (fun _ h => h) (fun _ _ _ ⟨hrs1, hrs2⟩ =>
        ⟨(Nat.add_le_add_right (Nat.add_le_add_right hrs1 _) 1).trans hncStep,
         fun p hp => by rw [hrs2] at hp; exact nomatch hp⟩)
      le_rfl)
    (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2.2)
  have hinner := liftSessReE_caseOpt_sessOK
    (Q := fun (_ : Env (sentEntryT ℓ Pt :: tTop :: Γ)) inner =>
      ∀ r : (kDecOutT ℓ Pt).denote, inner = some r → r.1 ≤ ncC ∧ r.2.1 ≤ B_cap)
    (hfs.conseq (Q' := fun _ res =>
        ∀ x : (Ty.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))
          (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))).denote,
          res = some x → x.2.1 ≤ B_cap)
      (fun _ h => h)
      (fun _ res _ h x hx => by rcases x with ⟨rs', i', pub, m⟩; exact (h rs' i' pub m hx).2)
      le_rfl)
    (noGrow_sessOK .none rfl (fun _ _ _ _ h => nomatch h))
    (noGrow_sessOK (.some (.pair (.fst (.fst (.snd (.snd .v2)))) (.snd .v0))) rfl (fun ρ₃ hp₃ _ r hr => by
        rcases ρ₃ with (_ | ⟨⟨_, _, _, _⟩, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩)
        have hEq := Option.some.inj hr; rw [← hEq]
        exact ⟨hp₃.1.1.2.2.2.1, hp₃.2⟩))
  have hbody := liftSessReE_caseOpt_sessOK (Q := fun (_ : Env (tTop :: Γ)) res => postK res)
    (hfind.conseq (fun _ h => h) (fun _ _ _ h x hx => (h x hx).1.2) le_rfl)
    ((noGrow_sessOK .none rfl (fun _ _ _ _ _ h => nomatch h)) <~ (Nat.zero_le _))
    ((liftSessReE_some_sessOK hinner).conseq (fun _ h => h) (fun _ _ _ ⟨_, hEq, hv⟩ inner r h1 h2 => by
        have := Option.some.inj (hEq.symm.trans h1); subst this; exact hv r h2) le_rfl)
  have hc37 : 2 ^ 36 ≤ 2 ^ 37 := by norm_num
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) res => postK res) harg hbody).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)


end AutoVars

end KeptAndCryptoPoly

/-! ## §3. Halted SPQR Braid-Tracker Delivery Witness (`PolyPrimQuerySuite`) -/

section KemDeliverWitnessPoly

private theorem foldr_len_le {α : Type} : ∀ (ys : List α), ys.foldr (fun _ (acc : ℕ) => 1 + acc) 0 = ys.length
  | [] => rfl
  | _ :: rest => by simp only [List.foldr_cons, foldr_len_le rest, List.length_cons]; omega

private theorem foldr_nth_mem {α : Type} (Inv : α → Prop) (idx : ℕ) : ∀ (ys : List α) (n0 : ℕ) (opt0 : Option α),
      (∀ a ∈ ys, Inv a) →
      (∀ a, opt0 = some a → Inv a) →
      let out := ys.foldr (fun y (p : ℕ × Option α) =>
        (p.1 - 1, if decide (p.1 - 1 = idx) = true then some y else p.2)) (n0, opt0)
      out.1 ≤ n0 ∧ (∀ a, out.2 = some a → Inv a)
  | [], n0, opt0, _, hopt => ⟨le_rfl, hopt⟩
  | y :: rest, n0, opt0, hys, hopt => by
      obtain ⟨hle, hinv⟩ := foldr_nth_mem Inv idx rest n0 opt0 (fun a ha => hys a (List.mem_cons_of_mem y ha)) hopt
      dsimp only [List.foldr]
      refine ⟨(Nat.sub_le _ 1).trans hle, fun a ha => ?_⟩
      split_ifs at ha with hdec
      · injection ha with ha'; subst ha'; exact hys y List.mem_cons_self
      · exact hinv a ha

private theorem foldr_revIdx_cnt {α : Type} (f : α → Option ℕ × ℕ → Option ℕ × ℕ)
    (hf : ∀ x acc, (f x acc).2 = acc.2 + 1) : ∀ (ys : List α), (ys.foldr f (none, 0)).2 = ys.length
  | [] => rfl
  | x :: rest => by
      dsimp only [List.foldr, List.length]
      rw [hf x _, foldr_revIdx_cnt f hf rest]

private theorem foldrX_le_const {α β : Type} (f : α → β → β) {g : α → β → ℕ} {B0 : ℕ}
    (ys : List α) (hg : ∀ x ∈ ys, ∀ acc, g x acc ≤ B0) : ∀ z : β, foldrX f g ys z ≤ ys.length * B0 := by
  induction ys with
  | nil => intro _; simp [foldrX]
  | cons x rest ih =>
      intro z
      dsimp only [foldrX, List.length]
      have hx := hg x List.mem_cons_self (rest.foldr f z)
      have hr := ih (fun y hy acc => hg y (List.mem_cons_of_mem x hy) acc) z
      calc g x (rest.foldr f z) + foldrX f g rest z ≤ B0 + rest.length * B0 := Nat.add_le_add hx hr
        _ = (rest.length + 1) * B0 := by ring

/-- `SessOK` for `findRevHonestIdxE L honestE qBE wE` (`≤ L * (150 * ℓ + 2 ^ 27) + 2 ^ 20`,
**`0 * n` dynamic work** via `bytesEq_honest_work_le`!). -/
theorem findRevHonestIdxE_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)} (L q j W_cap : ℕ)
    (hL1 : Fits w (L + 1)) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {honestE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))}
    {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)}
    (hngH : noGrowE honestE = true) (hngQ : noGrowE qBE = true) (hngW : noGrowE wE = true) (hpre : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))
        (listCap q j, (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap j))) (honestE.eval ρ) ∧
      (wE.eval ρ).length ≤ W_cap) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (findRevHonestIdxE L honestE qBE wE))
      (fun _ _ => True)
      (L * (150 * ℓ + 2 ^ 27) + 2 ^ 20) := by
  have hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h0fit : Fits w 0 := lt_of_lt_of_le (by norm_num) h2pow
  have h1fit : Fits w 1 := lt_of_lt_of_le (by norm_num) h2pow
  have h2fit : Fits w 2 := lt_of_lt_of_le (by norm_num) h2pow
  have hL : Fits w L := fits_mono (Nat.le_succ L) hL1
  dsimp only [findRevHonestIdxE, eLet]
  have htupNg : noGrowE (.pair honestE (.pair qBE wE)) = true := by dsimp only [noGrowE]; simp [hngH, hngQ, hngW]
  have htup := noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P)
    (Q := fun _ x =>
      Sat (aEnc ℓ Pt) (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))
        (listCap q j, (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap j))) x.1 ∧
      x.2.2.length ≤ W_cap)
    (.pair honestE (.pair qBE wE)) htupNg (fun ρ hp _ => (hpre ρ hp))
  let tTop := Ty.prod (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))) (.prod .bool (B 32))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧
      (Sat (aEnc ℓ Pt) (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))
        (listCap q j, (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap j))) (envHd ρ₁).1 ∧
       (envHd ρ₁).2.2.length ≤ W_cap)
  let stepE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: .prod (.opt .nat) .nat :: tTop :: Γ)
      (.prod (.opt .nat) .nat) :=
    let qOther := otherE (.fst (.snd .v2))
    let wv := Expr.snd (.snd .v2)
    let wEntry := Expr.fst .v0
    let epEntry := Expr.fst (.fst (.snd .v0))
    let eqW := sOpPure (.bytesEq 32 32) (.pair wEntry wv)
    let eqSender := sendsInE qOther epEntry
    let matched := Expr.and eqW eqSender
    let prevOpt := Expr.fst .v1
    let cnt := Expr.snd .v1
    let nextOpt := Expr.caseOpt prevOpt (.ite matched (.some cnt) .none) (.some .v0)
    .pair nextOpt (.add cnt (.nat 1))
  have hqBody : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (.fst (.foldrB L (.fst .v0) (.pair .none (.nat 0)) stepE)) = true := rfl
  have hbody : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.fst (.foldrB L (.fst .v0) (.pair .none (.nat 0)) stepE)))
      (fun _ _ => True)
      (L * (150 * ℓ + 2 ^ 27)) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ hqBody]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ?_) (fun _ _ _ => trivial) (fun ρ₁ hp₁ _ => ?_)
    · rcases ρ₁ with (_ | ⟨⟨hon, qb, wv⟩, ρ₀⟩)
      dsimp only [P1, envHd] at hp₁
      let ys := hon.take L
      have hysLen : ys.length ≤ L := List.length_take_le L hon
      refine ⟨hL, trivial, ⟨trivial, h0fit⟩, fun k x hx => ?_⟩
      have hxMem : x ∈ hon := List.mem_of_mem_take (List.mem_of_getElem? hx)
      have hxLen : x.1.length ≤ L_honest ℓ := len_le_of_sat_bytes32 (hp₁.2.1.2 x hxMem).1
      have hioFit := bytesEq_honest_ioFits Pt hw192 hℓ hWio hxLen hp₁.2.2
      have hcntEq : ((ys.drop (k + 1)).foldr
          (fun y acc => stepE.eval (.cons y (.cons acc (.cons (hon, (qb, wv)) ρ₀))))
          (none, 0)).2 = (ys.drop (k + 1)).length :=
        foldr_revIdx_cnt _ (fun _ _ => rfl) _
      have hd : (ys.drop (k + 1)).length ≤ ys.length := by rw [List.length_drop]; exact Nat.sub_le _ _
      change exprFitsW w (aEnc ℓ Pt) stepE
        (.cons x (.cons ((ys.drop (k + 1)).foldr
          (fun y acc => stepE.eval (.cons y (.cons acc (.cons (hon, (qb, wv)) ρ₀))))
          (none, 0)) (.cons (hon, (qb, wv)) ρ₀)))
      rcases hacc : (ys.drop (k + 1)).foldr
          (fun y acc => stepE.eval (.cons y (.cons acc (.cons (hon, (qb, wv)) ρ₀))))
          (none, 0) with ⟨_ | idx0, cnt0⟩
      · have hcnt1 : cnt0 + 1 ≤ L + 1 := by
          have hc0 : cnt0 = (ys.drop (k + 1)).length := by rw [← hcntEq, hacc]
          rw [hc0]; exact Nat.add_le_add_right (hd.trans hysLen) 1
        cases qb
        · refine ⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial, hioFit⟩,
              ⟨⟨trivial, trivial⟩, trivial, ⟨h2fit, trivial⟩, h0fit⟩⟩, ?_⟩,
              ⟨trivial, h1fit, fits_mono hcnt1 hL1⟩⟩
          let bc : Bool := AtomicPureOp.eval ℓ Pt (.bytesEq 32 32) (x.1, wv) &&
            decide (x.2.1.1 % 2 = 0)
          change if bc = true then True else True
          cases bc <;> exact trivial
        · refine ⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial, hioFit⟩,
              ⟨⟨trivial, trivial⟩, trivial, ⟨h2fit, trivial⟩, h1fit⟩⟩, ?_⟩,
              ⟨trivial, h1fit, fits_mono hcnt1 hL1⟩⟩
          let bc : Bool := AtomicPureOp.eval ℓ Pt (.bytesEq 32 32) (x.1, wv) &&
            decide (x.2.1.1 % 2 = 1)
          change if bc = true then True else True
          cases bc <;> exact trivial
      · have hcnt1 : cnt0 + 1 ≤ L + 1 := by
          have hc0 : cnt0 = (ys.drop (k + 1)).length := by rw [← hcntEq, hacc]
          rw [hc0]; exact Nat.add_le_add_right (hd.trans hysLen) 1
        exact ⟨⟨trivial, trivial⟩, ⟨trivial, h1fit, fits_mono hcnt1 hL1⟩⟩
    · rcases ρ₁ with (_ | ⟨⟨hon, qb, wv⟩, ρ₀⟩)
      dsimp only [P1, envHd] at hp₁
      let ys := hon.take L
      have hysLen : ys.length ≤ L := List.length_take_le L hon
      have houter : exprWork (spqrSiteD1600 (w := w) hw0 qc).f
          (.fst (.foldrB L (.fst .v0) (.pair .none (.nat 0)) stepE))
          (.cons (hon, (qb, wv)) ρ₀) =
          0 + foldrX (fun y acc => stepE.eval (.cons y (.cons acc (.cons (hon, (qb, wv)) ρ₀))))
            (fun y acc => exprWork (spqrSiteD1600 (w := w) hw0 qc).f stepE
              (.cons y (.cons acc (.cons (hon, (qb, wv)) ρ₀))))
            ys (none, 0) := rfl
      rw [houter, Nat.zero_add]
      have hfx := foldrX_le_const (fun y acc => stepE.eval (.cons y (.cons acc (.cons (hon, (qb, wv)) ρ₀))))
        (g := fun y acc => exprWork (spqrSiteD1600 (w := w) hw0 qc).f stepE
          (.cons y (.cons acc (.cons (hon, (qb, wv)) ρ₀))))
        (B0 := 150 * ℓ + 2 ^ 27) ys
        (fun y hy ⟨a1, a2⟩ => by
          have hyMem : y ∈ hon := List.mem_of_mem_take hy
          have hyLen : y.1.length ≤ L_honest ℓ := len_le_of_sat_bytes32 (hp₁.2.1.2 y hyMem).1
          have hwEq := bytesEq_honest_work_le hw64 qc (b := wv) hyLen
          cases a1 with
          | some idx0 =>
              have h0 : exprWork (spqrSiteD1600 (w := w) hw0 qc).f stepE
                  (.cons y (.cons (some idx0, a2) (.cons (hon, (qb, wv)) ρ₀))) = 0 := rfl
              rw [h0]; exact Nat.zero_le _
          | none =>
              have hwStep : exprWork (spqrSiteD1600 (w := w) hw0 qc).f stepE
                  (.cons y (.cons (none, a2) (.cons (hon, (qb, wv)) ρ₀))) =
                  0 + (0 + (spqrSiteD1600 (w := w) hw0 qc).f
                    (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (y.1, wv)) := rfl
              rw [hwStep, Nat.zero_add, Nat.zero_add]; exact hwEq)
        (none, 0)
      exact hfx.trans (Nat.mul_le_mul_right _ hysLen)
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True) htup hbody).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by linarith)

/-- `SessOK` for `b64Take48ToB32E suf`: coerces a `B 64` payload suffix under `pqShp` into a `B 32`
list of length `≤ 96` in `≤ Bs + 2 ^ 28` work (`0 * n`). -/
theorem b64Take48ToB32E_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {sufE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 64)} {Bs : ℕ}
    (hsuf : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) sufE)
      (fun _ bs => Sat (aEnc ℓ Pt) (B 64) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) bs) Bs) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (b64Take48ToB32E sufE))
      (fun _ out => out.length ≤ 96)
      (Bs + 2 ^ 28) := by
  have hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h3fit : Fits w 3 := lt_of_lt_of_le (by norm_num) h2pow
  have h16w : opFitsK * w ≤ 3072 := by dsimp only [opFitsK]; linarith
  dsimp only [b64Take48ToB32E]
  have hu64 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam I hw0 (sOpPure (.u64Lit 0#64) .unit))
      (fun _ _ => True) 10000 :=
    (liftSessReE_pureOp_sessOK hw64 A qc (.u64Lit 0#64)
      (noGrow_sessOK (P := P) (Q := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
      (fun _ _ _ _ => by
        have hc : 3072 * 3 < 2 ^ 64 := by norm_num
        have hcost : (atomicPureOps ℓ Pt).cost (.u64Lit 0#64) = 2 := rfl
        have hio : (atomicPureOps ℓ Pt).ioW (.u64Lit 0#64) () = 2 := rfl
        refine ⟨valFitsW_u64 hw64 0#64, ?_, trivial, ?_⟩
        · change Fits w (opFitsK * w * 3)
          exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right 3 h16w) hc) h2pow
        · rw [hcost, hio]; norm_num)) <~ (Nat.zero_add 10000).le
  have hu32 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam I hw0 (sOpPure (.u32Lit 0#32) .unit))
      (fun _ _ => True) 10000 :=
    (liftSessReE_pureOp_sessOK hw64 A qc (.u32Lit 0#32)
      (noGrow_sessOK (P := P) (Q := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
      (fun _ _ _ _ => by
        have hc : 3072 * 3 < 2 ^ 64 := by norm_num
        have hcost : (atomicPureOps ℓ Pt).cost (.u32Lit 0#32) = 1 := rfl
        have hio : (atomicPureOps ℓ Pt).ioW (.u32Lit 0#32) () = 2 := rfl
        refine ⟨valFitsW_u32 hw64 0#32, ?_, trivial, ?_⟩
        · change Fits w (opFitsK * w * 3)
          exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right 3 h16w) hc) h2pow
        · rw [hcost, hio]; norm_num)) <~ (Nat.zero_add 10000).le
  have hasmArg := liftSessReE_pair_sessOK hu64 (liftSessReE_pair_sessOK hu32 hsuf)
  have h96Fit : Fits w (9 * 96 + 1) := lt_of_lt_of_le (by norm_num) h2pow
  have hasm := liftSessReE_pureOp_sessOK hw64 A qc .spqrAssembleMsg
    (Q := fun _ out => out.length ≤ 96) (Bp := 200000000) hasmArg
    (fun _ ⟨ep, idx, sfx⟩ _ ⟨_, _, hsfx⟩ => by
      have hsfxLen : sfx.length ≤ 3600000 := by
        have hb : (aEnc ℓ Pt (.bytes 64) sfx).length ≤ outerPrimCap ℓ := hsfx.2
        rw [aEnc_bytes_length] at hb
        dsimp only [outerPrimCap] at hb
        have hc : 24 * 10 ^ 6 + (2 : ℕ) ^ 23 ≤ 9 * 3600000 + 8 := by norm_num
        linarith
      have houtLen : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (ep, (idx, sfx))).length ≤ 96 :=
        List.length_take_le 96 _
      have hioLe : (atomicPureOps ℓ Pt).ioW .spqrAssembleMsg (ep, (idx, sfx)) ≤ 120000 := by
        have hdiv32s : (sfx.length + 31) / 32 ≤ (3600000 + 31) / 32 :=
          Nat.div_le_div_right (Nat.add_le_add_right hsfxLen 31)
        have hdiv32 : ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (ep, (idx, sfx))).length + 31) / 32 ≤
            (96 + 31) / 32 :=
          Nat.div_le_div_right (Nat.add_le_add_right houtLen 31)
        have hc32s : (3600000 + 31) / 32 = 112500 := by norm_num
        have hc32 : (96 + 31) / 32 = 3 := by norm_num
        change (1 + 1 + (1 + 1 + ((sfx.length + 31) / 32 + 1))) +
          (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (ep, (idx, sfx))).length + 31) / 32 + 1) ≤ 120000
        linarith
      have hcFit : 3072 * 120001 < 2 ^ 64 := by norm_num
      have hcost : (atomicPureOps ℓ Pt).cost .spqrAssembleMsg = 6 := rfl
      refine ⟨valFitsW_bytes_of_le h96Fit houtLen, ?_, houtLen, ?_⟩
      · exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul h16w (Nat.add_le_add_right hioLe 1)) hcFit) h2pow
      · rw [hcost]
        have hm := Nat.mul_le_mul_left 1600 (Nat.add_le_add_left hioLe 6)
        have hc200 : 1600 * (6 + 120000) ≤ 200000000 := by norm_num
        exact hm.trans hc200)
  have hnat3 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.nat 3))
      (fun _ n => n = 3) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _ (fun _ _ _ => h3fit) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)
  have hdrop := liftSessReE_pureOp_sessOK hw64 A qc (.bytesDrop 32)
    (Q := fun _ out => out.length ≤ 96) (Bp := 100000)
    (liftSessReE_pair_sessOK hnat3 hasm) (fun _ ⟨k, bs⟩ _ ⟨hk, hbs⟩ => by
      subst hk
      have houtLen : (bs.drop 3).length ≤ 96 := (List.length_drop ..).le.trans (Nat.sub_le _ _ |>.trans hbs)
      have hioLe : (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) (3, bs) ≤ 12 := by
        have hb3 : bits 3 = 2 := by decide
        have hbs32 : (bs.length + 31) / 32 ≤ 3 :=
          (Nat.div_le_div_right (Nat.add_le_add_right hbs 31)).trans (by norm_num)
        have hout32 : ((bs.drop 3).length + 31) / 32 ≤ 3 :=
          (Nat.div_le_div_right (Nat.add_le_add_right houtLen 31)).trans (by norm_num)
        have h2div : 2 / 256 = 0 := by norm_num
        change (1 + (bits 3 / 256 + 1) + ((bs.length + 31) / 32 + 1)) + (((bs.drop 3).length + 31) / 32 + 1) ≤ 12
        rw [hb3, h2div]; linarith
      have hcFit : 3072 * 13 < 2 ^ 64 := by norm_num
      have hcost : (atomicPureOps ℓ Pt).cost (.bytesDrop 32) = 33 := rfl
      refine ⟨valFitsW_bytes_of_le h96Fit houtLen, ?_, houtLen, ?_⟩
      · exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul h16w (Nat.add_le_add_right hioLe 1)) hcFit) h2pow
      · rw [hcost]
        have hm := Nat.mul_le_mul_left 1600 (Nat.add_le_add_left hioLe 33)
        have hc10 : 1600 * (33 + 12) ≤ 100000 := by norm_num
        exact hm.trans hc10)
  have hc28 : 10000 + 10000 + 200000000 + 100000 ≤ (2 : ℕ) ^ 28 := by norm_num
  exact hdrop <~ (by linarith)

/-- `SessOK` for `listNthOptB L xsE jE` (`0` work when `noOpE`). -/
theorem listNthOptB_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)} (L : ℕ) (hL1 : Fits w (L + 1))
    {t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (Inv : t.denote → Prop)
    {xsE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list t)}
    {jE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat} {Bxs Bj : ℕ}
    (hxs : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) xsE)
      (fun _ xs => ∀ e ∈ xs, Inv e) Bxs)
    (hj : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) jE)
      (fun _ _ => True) Bj) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (listNthOptB L xsE jE))
      (fun _ res => ∀ e, res = some e → Inv e)
      (Bxs + Bj) := by
  have hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h0fit : Fits w 0 := lt_of_lt_of_le (by norm_num) h2pow
  have h1fit : Fits w 1 := lt_of_lt_of_le (by norm_num) h2pow
  have hL : Fits w L := fits_mono (Nat.le_succ L) hL1
  dsimp only [listNthOptB, eLet]
  have harg := liftSessReE_pair_sessOK hxs hj
  let tTop := Ty.prod (.list t) .nat
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ ((∀ e ∈ (envHd ρ₁).1, Inv e) ∧ True)
  let bodyE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (tTop :: Γ) (.opt t) :=
    let xs := Expr.fst .v0
    let len := Expr.foldrB L xs (.nat 0) (.add (.nat 1) .v1)
    .snd (.foldrB L xs (.pair len .none) (let dec := Expr.sub (.fst .v1) (.nat 1)
       .pair dec (.ite (.eqN dec (.snd .v2)) (.some .v0) (.snd .v1))))
  have hnoB : noOpE bodyE = true := rfl
  have hbody : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam I hw0 bodyE)
      (fun _ res => ∀ e, res = some e → Inv e) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ bodyE hnoB)]
    refine SessOK.ret A _ (fun ρ₁ _ _ => ?_) (fun ρ₁ hp₁ _ => ?_)
      (fun ρ₁ _ _ => le_of_eq (exprWork_of_noOpE _ bodyE hnoB ρ₁))
    · rcases ρ₁ with (_ | ⟨⟨xs, idx⟩, _⟩)
      let ys := xs.take L
      have hysLen : ys.length ≤ L := List.length_take_le L xs
      dsimp only [bodyE, Expr.v0, Expr.v1, Expr.v2, exprFitsW, Expr.eval, Env.get]
      refine ⟨hL, trivial, ⟨⟨hL, trivial, h0fit, ?_⟩, trivial⟩, ?_⟩
      · intro k _ _
        have hdropLen : ((ys.drop (k + 1)).foldr (fun _ acc => 1 + acc) 0) ≤ L := by
          rw [foldr_len_le, List.length_drop]
          exact (Nat.sub_le _ _).trans hysLen
        have h1add : 1 + ((ys.drop (k + 1)).foldr (fun _ acc => 1 + acc) 0) ≤ L + 1 := by linarith
        exact ⟨h1fit, trivial, fits_mono h1add hL1⟩
      · intro k _ _
        refine ⟨⟨trivial, h1fit⟩, ⟨⟨trivial, h1fit⟩, trivial⟩, ?_⟩
        let bdec : Bool := decide (((ys.drop (k + 1)).foldr
          (fun y (p : ℕ × Option t.denote) =>
            (p.1 - 1, if decide (p.1 - 1 = idx) = true then some y else p.2))
          ((ys.foldr (fun _ acc => 1 + acc) 0), none)).1 - 1 = idx)
        change if bdec = true then True else True
        cases bdec <;> exact trivial
    · rcases ρ₁ with (_ | ⟨⟨xs, idx⟩, _⟩)
      dsimp only [P1, envHd] at hp₁
      dsimp only [bodyE, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
      exact (foldr_nth_mem Inv idx (xs.take L) _ none (fun a ha => hp₁.2.1 a (List.mem_of_mem_take ha))
        (fun _ h => nomatch h)).2
  exact (liftSessReE_letE_sessOK (Qb := fun _ res => ∀ e, res = some e → Inv e) harg hbody).conseq
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)

/-- `SessOK` for `kemTrackDeliverAtomicE L trE qBE jE`
(`kemTrackReachShp ℓ q j → kemTrackReachShp ℓ q (j + 1)`, budget `≤ Btr + Bq + Bj + 2 ^ 34`, `0 * n`). -/
theorem kemTrackDeliverAtomicE_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    (L q j : ℕ) (hL1 : Fits w (L + 1)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {trE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (kemTrackT ℓ Pt)}
    {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {jE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat} {Btr Bq Bj : ℕ}
    (htr : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) trE)
      (fun _ tr => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr) Btr)
    (hqB : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) qBE)
      (fun _ _ => True) Bq)
    (hj : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) jE)
      (fun _ _ => True) Bj) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (kemTrackDeliverAtomicE L trE qBE jE))
      (fun _ tr' => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
      (Btr + Bq + Bj + 2 ^ 34) := by
  have hw0 : 0 < w := by omega
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h16w : opFitsK * w ≤ 3072 := by dsimp only [opFitsK]; linarith
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  have hTrMono : ∀ tr : (kemTrackT ℓ Pt).denote, Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr →
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr := fun tr hs =>
    sat_mono (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j)
      (kemTrackReachShp ℓ q (j + 1)) tr (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).2 hs
  dsimp only [kemTrackDeliverAtomicE, eLet]
  have harg := liftSessReE_pair_sessOK htr (liftSessReE_pair_sessOK hqB hj)
  let tTop := Ty.prod (kemTrackT ℓ Pt) (.prod .bool .nat)
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) (envHd ρ₁).1 ∧ True ∧ True)
  have hnth := listNthOptB_poly_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (A := A) (qc := qc) hw64 L hL1
    (fun e : (kemSentEntryT ℓ Pt).denote =>
      Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (((1, 64), pqShp), (1, 32)) e)
    (noGrow_sessOK (P := P1) (.fst (.snd (.snd (.snd (.fst .v0))))) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨tr, _⟩, _⟩); exact hp₁.2.1.2.2.2.1.2)
    (noGrow_sessOK (P := P1) (Q := fun _ _ => True) (.snd (.snd .v0)) rfl (fun _ _ _ => trivial))
  have hnone1 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.fst .v0))
      (fun _ tr' => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
      (2 ^ 34) :=
    (noGrow_sessOK (.fst .v0) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨tr, _⟩, _⟩); exact hTrMono tr hp₁.2.1) <~ (Nat.zero_le _)
  let P2 : Env (kemSentEntryT ℓ Pt :: tTop :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (((1, 64), pqShp), (1, 32)) (envHd ρ₂)
  have hsuf1 := b64Take48ToB32E_poly_sessOK hw64 hw192 hℓ A qc (P := P2) (sufE := .snd (.fst .v0))
    (noGrow_sessOK (.snd (.fst .v0)) rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2.1.2)
  have hstQ1 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam I hw0
        (.ite (.fst (.snd .v1)) (.snd (.fst (.snd (.snd (.fst .v1))))) (.fst (.fst (.snd (.snd (.fst .v1)))))))
      (fun _ st => Sat (aEnc ℓ Pt) (B 32) pqShp st) 0 :=
    noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨tr, qb, _⟩, _⟩⟩)
      dsimp only [P2, P1, envHd, envTl] at hp₂
      let b0 : Bool := qb
      change Sat (aEnc ℓ Pt) (B 32) pqShp (if b0 = true then tr.2.2.1.2 else tr.2.2.1.1)
      cases b0
      · exact hp₂.1.2.1.2.2.1.1
      · exact hp₂.1.2.1.2.2.1.2
  have hbraidArg := (liftSessReE_pair_sessOK hstQ1 (liftSessReE_pair_sessOK
      (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P2)
        (Q := fun _ ep => Sat (aEnc ℓ Pt) U64 (1, 64) ep)
        (.fst (.fst .v0)) rfl (fun _ _ _ => sat_u64 _))
      (hsuf1.conseq (Q' := fun _ bs => Sat (aEnc ℓ Pt) (B 32) (4, 865) bs) (fun _ h => h)
        (fun _ bs _ hbs => by
          refine ⟨?_, ?_⟩
          · show (bs.length + 31) / 32 ≤ 4
            exact (Nat.div_le_div_right (Nat.add_le_add_right hbs 31)).trans (by norm_num)
          · show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 865
            rw [aEnc_bytes_length]
            have hc865 : 9 * 96 + 1 ≤ 865 := by norm_num
            linarith)
        le_rfl))).conseq
    (B' := 2 ^ 28) (fun _ h => h) (fun _ _ _ h => h) (by linarith)
  have hbraid := liftSessReE_spqrOp_poly_sessOK hw64 hPt hℓ A qc hSuite
    .spqrBraidRecv (pqShp, ((1, 64), (4, 865))) hbraidArg
  have hbraidDom : tyDomBits ((AtomicSpqrKemOp.spqrBraidRecv).dom ℓ Pt) (pqShp, ((1, 64), (4, 865))) ≤ 2 ^ 25 := by
    change outerPrimCap ℓ + (64 + 865) ≤ 2 ^ 25
    dsimp only [outerPrimCap]
    have hc : 24 * 10 ^ 6 + 2 ^ 23 + (64 + 865) ≤ (2 : ℕ) ^ 25 := by norm_num
    linarith
  have hbraidK : sLayPtK ((AtomicSpqrKemOp.spqrBraidRecv).cod ℓ Pt) ≤ 650 := by
    dsimp only [AtomicSpqrKemOp.cod, sLayPtK, U64, BV256, B]; omega
  have hbraidOpt : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (sOpSpqr .spqrBraidRecv
          (.pair (.ite (.fst (.snd .v1)) (.snd (.fst (.snd (.snd (.fst .v1)))))
              (.fst (.fst (.snd (.snd (.fst .v1))))))
            (.pair (.fst (.fst .v0)) (b64Take48ToB32E (.snd (.fst .v0)))))))))
      (fun _ opt => ∀ x : (Ty.prod (.opt (.prod U64 BV256)) (B 32)).denote, opt = some x →
        Sat (aEnc ℓ Pt) (B 32) pqShp x.2)
      (10 * 2 ^ 30) := by
    have hm1 := Nat.mul_le_mul_left 97 (Nat.add_le_add_left hbraidDom 24)
    have hm2 := Nat.mul_le_mul_right (2 ^ 23) (Nat.add_le_add_right hbraidK 2)
    have hc33 : (2 : ℕ) ^ 28 + 97 * (24 + 2 ^ 25) + 652 * 2 ^ 23 + 650 + 192 + 33000 ≤ 10 * 2 ^ 30 := by norm_num
    have hb2 := liftSessReE_snd_sessOK
      (Q₂ := fun _ (p : Bool × Option ((Option (BitVec 64 × BitVec 256)) × Bytes)) =>
        ∀ x, p.2 = some x → Sat (aEnc ℓ Pt) (B 32) pqShp x.2)
      hbraid
      (fun _ y hy x hx => by
        have hs := hy.1.2.2
        rw [hx] at hs
        exact hs.2)
    exact (liftSessReE_snd_sessOK
      (Q₂ := fun _ opt => ∀ x : (Ty.prod (.opt (.prod U64 BV256)) (B 32)).denote, opt = some x →
        Sat (aEnc ℓ Pt) (B 32) pqShp x.2)
      hb2 (fun _ _ h => h)).conseq (fun _ hp => hp) (fun _ _ _ h => h)
      (by
        have hif : (if AtomicSpqrKemOp.spqrBraidRecv == .spqrChainAddEpoch then 4097 else 97) = 97 :=
          rfl
        rw [hif]; linarith)
  have hnone2 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.fst .v1))
      (fun _ tr' => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
      (2 ^ 30) :=
    (noGrow_sessOK (.fst .v1) rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨tr, _⟩, _⟩⟩); exact hTrMono tr hp₂.1.2.1) <~ (Nat.zero_le _)
  let tBraid := Ty.prod (.opt (.prod (U64 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))))
    (B (ℓ := ℓ) (Pt := Pt) 32)
  let P3 : Env (tBraid :: kemSentEntryT ℓ Pt :: tTop :: Γ) → Prop := fun ρ₃ =>
    P2 (envTl ρ₃) ∧ Sat (aEnc ℓ Pt) (B 32) pqShp (envHd ρ₃).2
  have hsuf2 := b64Take48ToB32E_poly_sessOK hw64 hw192 hℓ A qc (P := P3) (sufE := .snd (.fst .v1))
    (noGrow_sessOK (.snd (.fst .v1)) rfl fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₃.1.2.1.2)
  have hu64_1 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P3
      (liftSessReE C K Dh encPt encT decT lam I hw0 (sOpPure (.u64Lit 1#64) .unit))
      (fun _ _ => True) 10000 :=
    (liftSessReE_pureOp_sessOK hw64 A qc (.u64Lit 1#64)
      (noGrow_sessOK (P := P3) (Q := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
      (fun _ _ _ _ => by
        have hc : 3072 * 3 < 2 ^ 64 := by norm_num
        have hcost : (atomicPureOps ℓ Pt).cost (.u64Lit 1#64) = 2 := rfl
        have hio : (atomicPureOps ℓ Pt).ioW (.u64Lit 1#64) () = 2 := rfl
        refine ⟨valFitsW_u64 hw64 1#64, ?_, trivial, ?_⟩
        · exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right 3 h16w) hc) h2pow
        · rw [hcost, hio]; norm_num)) <~ (Nat.zero_add 10000).le
  have heNext : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P3
      (liftSessReE C K Dh encPt encT decT lam I hw0
        (sOpPure .u64Add (.pair (.fst (.fst .v2)) (sOpPure (.u64Lit 1#64) .unit))))
      (fun _ v => Sat (aEnc ℓ Pt) U64 (1, 64) v) 30000 :=
    (liftSessReE_pureOp_sessOK hw64 A qc .u64Add (Q := fun _ v => Sat (aEnc ℓ Pt) U64 (1, 64) v) (Bp := 20000)
      (liftSessReE_pair_sessOK
        (noGrow_sessOK (P := P3) (Q := fun _ _ => True) (.fst (.fst .v2)) rfl (fun _ _ _ => trivial))
        hu64_1)
      (fun _ _ _ _ => by
        have hc : 3072 * 5 < 2 ^ 64 := by norm_num
        have hcost : (atomicPureOps ℓ Pt).cost .u64Add = 2 := rfl
        have hio : ∀ p, (atomicPureOps ℓ Pt).ioW .u64Add p = 4 := fun _ => rfl
        refine ⟨valFitsW_u64 hw64 _, ?_, sat_u64 _, ?_⟩
        · rw [hio]; exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right 5 h16w) hc) h2pow
        · rw [hcost, hio]; norm_num)) <~ (by norm_num)
  have hu64Eq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P3
      (liftSessReE C K Dh encPt encT decT lam I hw0 (sOpPure .u64Eq (.pair (.fst (.fst .v1))
          (sOpPure .u64Add (.pair (.fst (.fst .v2)) (sOpPure (.u64Lit 1#64) .unit))))))
      (fun _ _ => True) 50000 :=
    (liftSessReE_pureOp_sessOK hw64 A qc .u64Eq (Q := fun _ _ => True) (Bp := 20000) (liftSessReE_pair_sessOK
        (noGrow_sessOK (P := P3) (Q := fun _ _ => True) (.fst (.fst .v1)) rfl (fun _ _ _ => trivial))
        heNext)
      (fun _ _ _ _ => by
        have hc : 3072 * 5 < 2 ^ 64 := by norm_num
        have hcost : (atomicPureOps ℓ Pt).cost .u64Eq = 2 := rfl
        have hio : ∀ p, (atomicPureOps ℓ Pt).ioW .u64Eq p = 4 := fun _ => rfl
        refine ⟨trivial, ?_, trivial, ?_⟩
        · rw [hio]; exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right 5 h16w) hc) h2pow
        · rw [hcost, hio]; norm_num)) <~ (by norm_num)
  have h1ByteFit : Fits w (9 * 1 + 1) := lt_of_lt_of_le (by norm_num) h2pow
  have hlit0 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P3
      (liftSessReE C K Dh encPt encT decT lam I hw0 (sOpPure (.bytesLit 32 [0#8]) .unit))
      (fun _ bs => bs.length = 1) 80000 :=
    (liftSessReE_pureOp_sessOK hw64 A qc (.bytesLit 32 [0#8]) (Q := fun _ bs => bs.length = 1)
      (noGrow_sessOK (P := P3) (Q := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
      (fun _ _ _ _ => by
        have hc : 3072 * 4 < 2 ^ 64 := by norm_num
        have hcost : (atomicPureOps ℓ Pt).cost (.bytesLit 32 [0#8]) = 33 := rfl
        have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 32 [0#8]) () = 3 := by
          change 1 + (([0#8].length + 31) / 32 + 1) = 3; rfl
        refine ⟨valFitsW_bytes_of_le h1ByteFit (le_rfl : [0#8].length ≤ 1), ?_, rfl, ?_⟩
        · rw [hio]; exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right 4 h16w) hc) h2pow
        · rw [hcost, hio]; norm_num)) <~ (Nat.zero_add 80000).le
  have hbytesEq2 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P3
      (liftSessReE C K Dh encPt encT decT lam I hw0 (sOpPure (.bytesEq 32 32)
          (.pair (b64Take48ToB32E (.snd (.fst .v1))) (sOpPure (.bytesLit 32 [0#8]) .unit))))
      (fun _ _ => True) (2 ^ 28 + 300000) :=
    (liftSessReE_pureOp_sessOK hw64 A qc (.bytesEq 32 32) (Q := fun _ _ => True) (Bp := 220000)
      (liftSessReE_pair_sessOK hsuf2 hlit0)
      (fun _ ⟨a, b⟩ _ ⟨ha, hb⟩ => by
        have ha32 : (a.length + 31) / 32 ≤ 3 :=
          (Nat.div_le_div_right (Nat.add_le_add_right ha 31)).trans (by norm_num)
        have hb32 : (b.length + 31) / 32 = 1 := by rw [hb]
        have hioLe : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (a, b) ≤ 10 := by
          change (1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) + 1 ≤ 10
          linarith
        have hc : 3072 * 11 < 2 ^ 64 := by norm_num
        have hcost : (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) = 64 := rfl
        refine ⟨trivial, ?_, trivial, ?_⟩
        · exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul h16w (Nat.add_le_add_right hioLe 1)) hc) h2pow
        · rw [hcost]
          have hm := Nat.mul_le_mul_left 1600 (Nat.add_le_add_left hioLe 64)
          have hc22 : 1600 * (64 + 10) ≤ 220000 := by norm_num
          exact hm.trans hc22)) <~
      (by
        have hc0 : 0 + 80000 + 220000 = 300000 := by norm_num
        linarith)
  have hadvance := (liftSessReE_and_sessOK (liftSessReE_and_sessOK hu64Eq hbytesEq2)
    (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P3) (Q := fun _ _ => True)
      (.caseSum (.fst (.snd (.fst .v2))) (.bool false) (.caseSum .v0 (.bool false) (.bool true)))
      rfl (fun _ _ _ => trivial))).conseq
    (Q' := fun _ _ => True) (B' := 50000 + (2 ^ 28 + 300000))
    (fun _ h => h) (fun _ _ _ _ => trivial) (by linarith)
  have heOut := liftSessReE_ite_sessOK
    (Q := fun (_ : Env (tBraid :: kemSentEntryT ℓ Pt :: tTop :: Γ)) v =>
      Sat (aEnc ℓ Pt) U64 (1, 64) v)
    hadvance heNext
    ((noGrow_sessOK (.fst (.fst .v2)) rfl (fun _ _ _ => sat_u64 _)) <~ (Nat.zero_le 30000))
  have hcOut := liftSessReE_ite_sessOK
    (Q := fun (_ : Env (tBraid :: kemSentEntryT ℓ Pt :: tTop :: Γ)) c =>
      Sat (aEnc ℓ Pt) (kemCoinsT ℓ Pt) ((), ((2, 512), ((2, 512), (1, 256)))) c)
    hadvance
    (noGrow_sessOK (.inl .unit) rfl (fun _ _ _ => trivial))
    (noGrow_sessOK (.fst (.snd (.fst .v2))) rfl fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩); exact hp₃.1.1.2.1.2.1)
  have hv1PairOut : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P3
      (liftSessReE C K Dh encPt encT decT lam I hw0
        (.pair (.ite (.fst (.snd .v2)) (.fst (.fst (.snd (.snd (.fst .v2))))) (.snd .v0))
          (.ite (.fst (.snd .v2)) (.snd .v0) (.snd (.fst (.snd (.snd (.fst .v2))))))))
      (fun _ p => Sat (aEnc ℓ Pt) (.prod (B 32) (B 32)) (pqShp, pqShp) p) 0 :=
    noGrow_sessOK _ rfl fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨bOut, _ | ⟨_, _ | ⟨⟨tr, qb, _⟩, _⟩⟩⟩)
      dsimp only [P3, P2, P1, envHd, envTl] at hp₃
      let b0 : Bool := qb
      change Sat (aEnc ℓ Pt) (.prod (B 32) (B 32)) (pqShp, pqShp)
        ((if b0 = true then tr.2.2.1.1 else bOut.2), (if b0 = true then bOut.2 else tr.2.2.1.2))
      cases b0
      · exact ⟨hp₃.2, hp₃.1.1.2.1.2.2.1.2⟩
      · exact ⟨hp₃.1.1.2.1.2.2.1.1, hp₃.2⟩
  have hrestOut : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P3
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.snd (.fst .v2)))))
      (fun _ r => Sat (aEnc ℓ Pt) (.prod (.list (kemSentEntryT ℓ Pt))
          (.prod (.prod (.tbl .nat) (.tbl .nat)) (.opt (.prod BV512 BV256))))
        (kemTrackReachShp ℓ q (j + 1)).2.2.2 r) 0 :=
    noGrow_sessOK _ rfl fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨⟨tr, _⟩, _⟩⟩⟩)
      exact (hTrMono tr hp₃.1.1.2.1).2.2.2
  have hc30 : (50000 + (2 ^ 28 + 300000) + 30000) +
      ((50000 + (2 ^ 28 + 300000) + 0) + (0 + 0)) ≤ (2 : ℕ) ^ 30 := by norm_num
  have hsome2 :=
    (liftSessReE_pair_sessOK heOut
      (liftSessReE_pair_sessOK hcOut (liftSessReE_pair_sessOK hv1PairOut hrestOut))).conseq
      (Q' := fun (_ : Env (tBraid :: kemSentEntryT ℓ Pt :: tTop :: Γ)) tr' =>
        Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
      (B' := 2 ^ 30)
      (fun _ h => h) (fun _ _ _ ⟨he, hc, hv1, hr⟩ => ⟨he, hc, hv1, hr⟩) hc30
  have hcase2 := (liftSessReE_caseOpt_sessOK
    (Q := fun (_ : Env (kemSentEntryT ℓ Pt :: tTop :: Γ)) tr' =>
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
    hbraidOpt hnone2 hsome2) <~
    (by
      have hc34 : 10 * (2 : ℕ) ^ 30 + 2 ^ 30 ≤ 2 ^ 34 := by norm_num
      exact hc34)
  have hcase1 := (liftSessReE_caseOpt_sessOK
    (Q := fun (_ : Env (tTop :: Γ)) tr' =>
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
    hnth hnone1 hcase2) <~ (Nat.zero_add _).le
  exact (liftSessReE_letE_sessOK
    (Qb := fun _ tr' => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
    harg hcase1).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)

/-- `SessOK` for `kemOnDeliverPostAtomicE L qBE jOptE rrOptE trE`
(`kemTrackReachShp ℓ q j → kemTrackReachShp ℓ q (j + 1)`, budget `≤ Bq + Bj + Brr + Btr + 2 ^ 34`). -/
theorem kemOnDeliverPostAtomicE_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    (L q j : ℕ) (hL1 : Fits w (L + 1)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {jOptE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt .nat)}
    {rrOptE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))}
    {trE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (kemTrackT ℓ Pt)} {Bq Bj Brr Btr : ℕ}
    (hqB : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) qBE)
      (fun _ _ => True) Bq)
    (hjOpt : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) jOptE)
      (fun _ _ => True) Bj)
    (hrrOpt : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) rrOptE)
      (fun _ _ => True) Brr)
    (htr : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) trE)
      (fun _ tr => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr) Btr) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (kemOnDeliverPostAtomicE L qBE jOptE rrOptE trE))
      (fun _ tr' => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
      (Bq + Bj + Brr + Btr + 2 ^ 34) := by
  have hw0 : 0 < w := by omega
  have hTrMono : ∀ tr : (kemTrackT ℓ Pt).denote, Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr →
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr := fun tr hs =>
    sat_mono (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j)
      (kemTrackReachShp ℓ q (j + 1)) tr (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).2 hs
  dsimp only [kemOnDeliverPostAtomicE, eLet]
  have harg := liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hjOpt (liftSessReE_pair_sessOK hrrOpt htr))
  let tTop := Ty.prod .bool (.prod (.opt .nat) (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (kemTrackT ℓ Pt)))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧
      (True ∧ True ∧ True ∧ Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) (envHd ρ₁).2.2.2)
  have hscrRR := noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P1)
    (Q := fun _ opt => ∀ rr : (recvResultT (ℓ := ℓ) (Pt := Pt)).denote, opt = some rr → True)
    (.fst (.snd (.snd .v0))) rfl (fun _ _ _ _ _ => trivial)
  have hnoneRR : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.snd .v0))))
      (fun _ tr' => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
      (2 ^ 34) :=
    (noGrow_sessOK (.snd (.snd (.snd .v0))) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨x, _⟩); exact hTrMono x.2.2.2 hp₁.2.2.2.2) <~ (Nat.zero_le _)
  let P2 : Env (recvResultT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ True
  have hscrSum : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam I hw0 .v0)
      (fun _ v => (∀ x, v = .inl x → True) ∧ (∀ y, v = .inr y → True)) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
  let tAcc : Ty (atomicSig ℓ Pt) := .prod .nat (.prod .nat (.opt PlainT))
  let P3L : Env (.unit :: recvResultT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₃ => P2 (envTl ρ₃) ∧ True
  let P3R : Env (tAcc :: recvResultT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₃ => P2 (envTl ρ₃) ∧ True
  have hinlRR : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P3L
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.snd .v2))))
      (fun _ tr' => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
      (2 ^ 34) :=
    (noGrow_sessOK (.snd (.snd (.snd .v2))) rfl fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩)
      exact hTrMono x.2.2.2 hp₃.1.1.2.2.2.2) <~ (Nat.zero_le _)
  have hscrJ := noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P3R)
    (Q := fun _ opt => ∀ idx : ℕ, opt = some idx → True)
    (.fst (.snd .v2)) rfl (fun _ _ _ _ _ => trivial)
  have hnoneJ : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P3R
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.snd .v2))))
      (fun _ tr' => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
      (2 ^ 34) :=
    (noGrow_sessOK (.snd (.snd (.snd .v2))) rfl fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩)
      exact hTrMono x.2.2.2 hp₃.1.1.2.2.2.2) <~ (Nat.zero_le _)
  let P4 : Env (.nat :: tAcc :: recvResultT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₄ =>
    P3R (envTl ρ₄) ∧ True
  have hdeliv := (kemTrackDeliverAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite L q j hL1
    (P := P4) (trE := .snd (.snd (.snd .v3))) (qBE := .fst .v3) (jE := .v0)
    (noGrow_sessOK _ rfl fun ρ₄ hp₄ _ => by
      rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩)
      exact hp₄.1.1.1.2.2.2.2)
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial)) (noGrow_sessOK _ rfl (fun _ _ _ => trivial))).conseq
    (B' := 2 ^ 34) (fun _ h => h) (fun _ _ _ h => h) (by linarith)
  have hinrRR := (liftSessReE_caseOpt_sessOK
    (Q := fun (_ : Env (tAcc :: recvResultT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) tr' =>
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
    hscrJ hnoneJ hdeliv) <~ (Nat.zero_add _).le
  have hsomeRR := (liftSessReE_caseSum_sessOK
    (Q := fun (_ : Env (recvResultT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) tr' =>
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
    hscrSum hinlRR hinrRR) <~ (Nat.zero_add _).le
  have hcaseRR := (liftSessReE_caseOpt_sessOK
    (Q := fun (_ : Env (tTop :: Γ)) tr' =>
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
    hscrRR hnoneRR hsomeRR) <~ (Nat.zero_add _).le
  exact (liftSessReE_letE_sessOK
    (Qb := fun _ tr' => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
    harg hcaseRR).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)


end KemDeliverWitnessPoly

end Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv
