/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted  -- proof-setup: allow-public-import honestExchangeFailsPolyC, issue1275FixEsPolyC, and swapChunk64StepC appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase  -- proof-setup: allow-public-import honestExchangeFailsPolyC and stepKemFailSendPolyC appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept  -- proof-setup: allow-public-import keptSendAtomicE appears in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux  -- proof-setup: allow-public-import shared PolyPrimQuerySuite and pure/byte/wire helpers
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit  -- proof-setup: allow-public-import kemTrackT appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub  -- proof-setup: allow-public-import stepPostKemSendE appears in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State  -- proof-setup: allow-public-import mAfterCorrFastE, mEpMgmtE, and toGhostE appear in exported signatures
import Computational.Proofs.ReductionDsl.CostAlg.Work
public import Computational.Proofs.ReductionDsl.Fig8Atomic  -- proof-setup: allow-public-import ckaSendExpr, aeadEncExpr, and fsSendExpr appear in exported signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import GhostSnapWF appears in exported signatures
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Target-Polymorphic Corrupt & Send `SessOK` Engine (`AutoSessOuterdfSimSendCorr`)

**Not trusted.** Shared target-polymorphic `{ιW} {W} {I}` `SessOK` certificates for the Corrupt
(`toGhost*`, `mAfterCorrFastE`, `revealSpkChainsE`) and Send (`stepKemFailSendPolyC`,
`honestExchangeFailsPolyC`, `ckaSendExpr`, `aeadEncExpr`, `fsSendExpr`, `fig8SendStepAtomicE`,
`keptSendAtomicE`, `toWireAtomicE`, `mEpMgmtE`) sub-computations used by both `#51` (`simFig8`)
and `#52` (`simDeliverForge`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey currentVersion)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.SM (boolEq healedByE isSomeE maxN maxOptE orE otherE pGet pSet posEpoch posEq
  posIdx posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes toU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicGroupOp AtomicPureOp AtomicSort AtomicSpqrKemOp AtomicSymOp B BV128
  BV256 BV512 Comp Env Expr GhostStT IdKey Iface Ops PK PlainT PtT Sig Ty U32 U64 U8
  UniformSamplerTag Var atomicFig8Ops atomicPtEncOps atomicPureOps atomicSessionOps atomicSig
  bits ckaStT drRecvChainT drSenderChainT fig8CtT fig8HdrT fig8StT fsRecvStT fsSendStT lctT
  liftRen lpubT partyToBool recvResultDec recvResultT signalHdrT wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessCurveOp sessGroupOp
  sessPtDecOp sessPtEncOp sessPureOp sessSpqrKemOp sessSymOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemCoinsT kemSentEntryT kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted (boolOrE bytes2EqLitE
  honestExchangeFailsPolyC issue1275FixEsPolyC issue1275ScanStepPolyE swapChunk64StepC
  swapPairsStep64E)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (boolEqE ekSideIsAE
  encRandBvAtomicE isHeaderReceivedV1E isKeysUnsampledV1E nextKemCoinsAtomicE stepPostKemSendE
  swapPairsStepE trE_c trE_cand trE_e trE_sendCtr trE_sentB trE_st trMk)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (nextKemCandPolyC
  stepKemFailSendPolyC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (defaultMcAtomicE f8Cur f8Gamma
  f8Id f8Mk f8Root f8Tcur f8VR f8VS fig8SendStepAtomicE keptOfStAtomicE keptSendAtomicE opPure)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (compTblEmptyE compTblGetE
  compTblInsertE compTblOfListE compTblTy eLet eval_eLet eval_sOpPure idKeyAtomLitE liftFig8Expr
  mAfterCorrFastE mB mChall mComp mCorrAllowedFastE mCorrs mEpMgmtE mEpoch mIdx mInWinE mLeakE
  mLeaks mMaxAcc mMk mNoBobEpoch0E mNoSpkCorrE mRecordE mSafeChE mTL mTrans mWin pkLitE
  revealSpkChainsE runFig8WithIds sOpGrp sOpPtEnc sOpPure sOpSym scBase scKept scMk scSent
  scSnaps srecPos ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssStopped ssUnackA toGhostE
  toGhostRcSomeE toGhostRcsE toGhostScE toGhostTailE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_mul loopX
  loopX_le_mul)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadEncExpr appAux chainGenExpr ckaSendExpr
  defaultEExpr fsSendExpr opGrp opPtEncPk opSym pkLitExpr prngUpExpr)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (boolEqE_poly_sessOK
  boolOrE_poly_sessOK bv256Eq_poly_sessOK bv512ToBytes64_poly_sessOK bytesCat_poly_sessOK
  bytesDrop_poly_sessOK bytesEq_poly_sessOK bytesLen_poly_sessOK bytesLit_poly_sessOK
  bytesTakeK_poly_sessOK bytesTake_poly_sessOK bytesToBv256_poly_sessOK idKeyAtomLitE_sessOK
  pkLitE_ok pkLitE_sessOK runFig8WithIds_poly_sessOK u32OfNat_ok u32OfNat_poly_sessOK
  u64ToNat_poly_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (PolyPrimQuerySuite fits_opFitsK sOpPure_small_poly_sessOK sOpPure_unit_poly_sessOK sat_bv256 sat_u32 sat_u64 sokWB bytes_len_le_of_sat exprFitsW_of_noOpArithCons exprNoOp exprNoOpArithCons exprNoOpArithConsB exprNoOpArithCons_of_B exprNoOp_of_noOpArithConsB exprWork_of_exprNoOp exprWork_of_noOpArithCons exprWork_pureOp_step liftFig8Expr_eq_inlOpsE liftSessReC_caseOpt_sessOK liftSessReC_ite_sessOK liftSessReE_caseSum_sessOK liftSessReE_grpOp_poly_sessOK liftSessReE_liftFig8Expr_eq liftSessReE_not_sessOK liftSessReE_ptEnc_poly_sessOK liftSessReE_pureOp_sessOK liftSessReE_spqrOp_nonAdd_poly_sessOK liftSessReE_spqrOp_poly_sessOK liftSessReE_symOp_poly_sessOK pure_mem_gsupp_poly qFree_of_exprNoOp qFree_of_noOpArithCons sat_bytes_of_len_le sessOK_liftSessReE_noOpArithCons sessOK_poly_pure sessOK_poly_pureB)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_bv128 valFitsW_bv256
  valFitsW_bytes_of_le valFitsW_pk valFitsW_plain valFitsW_u32 valFitsW_u64 valFitsW_u8)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest RawSnapsWF fig8CrAnsShp
  ghostJoinEval_wf_and_fits_wide honestBytesShp honestFig8CtShp keptShp listCap natCap outerPrimCap
  primAnsShp sat_ghostSt_of_wf simBaseShp simFullShp simMirShp skCap spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (dfReachShp_mono isFixedShpTy kemTrackReachShp
  liftSessReE_caseOpt_sessOK liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK
  liftSessReE_pair_sessOK liftSessReE_snd_sessOK liftSessReE_some_sessOK pureOp_siteD1600_le
  sat_honestBytesShp_of_enc_le sat_primAnsShp_of_isFixedShpTy sessOpAnsCapLocal)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (GhostSnapWF)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_caseSum_qFree liftSessReC_ite_qFree liftSessReC_iter_qFree
  liftSessReC_renameM liftSessReE liftSessReE_of_qFree liftSessReE_renameM)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. Polymorphic Corrupt Helpers (`revealSpkChainsE`, `toGhost*`, `mAfterCorrFastE`) -/

section PolyCorrupt

private theorem exprFitsW_ite_sd {S : Sig} {O : Ops S} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} {t : Ty S}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} (hc : exprFitsW w enc c ρ)
    (ha : c.eval ρ = true → exprFitsW w enc a ρ) (hb : ¬ c.eval ρ = true → exprFitsW w enc b ρ) :
    exprFitsW w enc (.ite c a b) ρ :=
  ⟨hc, by split_ifs with h; exact ha h; exact hb h⟩

private theorem qFree_sOpPure {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (p.dom ℓ Pt)) :
    qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (sOpPure p a) =
      qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) a :=
  Bool.true_and _

@[simp] private theorem env_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get Var.zero = x := rfl

@[simp] private theorem env_get_zero_hd {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) : ρ.get Var.zero = envHd ρ := by
  cases ρ; rfl

@[simp] private theorem env_get_succ_tl {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) (v : Var Γ b) : ρ.get v.succ = (envTl ρ).get v := by
  cases ρ; rfl

@[simp] private theorem env_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get v.succ = ρ.get v := rfl



section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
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

theorem revealSpkChainsE_poly_sessOK
 (hw64 : 64 ≤ w)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {nc : ℕ} {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {csE : Expr (aSessOps) Γ (.list (ghostChainT ℓ Pt))}
 {pkE : Expr (aSessOps) Γ PK}
 {Bcs Bpk : ℕ}
 (hcs : SOKw A (WD16 (by omega) qc) P (lReE (by omega) csE) (fun _ cs => SatE (.list (ghostChainT ℓ Pt))
 (5, ((2, 256), (nc, (nc, (2000, nc))))) cs) Bcs)
 (hpk : SOKw A (WD16 (by omega) qc) P (lReE (by omega) pkE) (fun _ pk => SatE PK (2, 256) pk) Bpk) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (revealSpkChainsE csE pkE))
      (fun _ cs' => SatE (.list (ghostChainT ℓ Pt)) (5, ((2, 256), (nc, (nc, (2000, nc))))) cs')
      (Bcs + Bpk) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [revealSpkChainsE, eLet]
  have hBody : SOKw A (WD16 (by omega) qc)
      (fun ρ' : Env (.prod (.list (ghostChainT ℓ Pt)) PK :: Γ) =>
        P (envTl ρ') ∧ SatE (.list (ghostChainT ℓ Pt)) (5, ((2, 256), (nc, (nc, (2000, nc))))) (envHd ρ').1 ∧
          SatE PK (2, 256) (envHd ρ').2)
      (lReE (by omega) (.mapB 5 (.fst .v0) (.caseOpt (.fst .v0) (.pair (.some (.snd .v1)) (.snd .v0)) .v1)))
      (fun _ cs' => SatE (.list (ghostChainT ℓ Pt)) (5, ((2, 256), (nc, (nc, (2000, nc))))) cs') 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨by norm_num, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
      (fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨⟨cs, pk⟩, _⟩)
        dsimp only [Expr.eval, Expr.v0, Expr.v1, ReductionDsl.Env.get]
        refine ⟨by rw [List.length_map]; exact List.length_take_le 5 cs, ?_⟩
        intro g' hg'
        rw [List.mem_map] at hg'
        obtain ⟨g, hgt, rfl⟩ := hg'
        have hg := hp'.2.1.2 g (List.mem_of_mem_take hgt)
        rcases g with ⟨pk?, tail⟩
        cases pk? with
        | none => exact ⟨hp'.2.2, hg.2⟩
        | some _ => exact hg)
  exact (liftSessReE_letE_sessOK (liftSessReE_pair_sessOK hcs hpk) hBody) <~ (Nat.add_zero _).le

theorem toGhostScE_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {capCr : ℕ} {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stE : Expr (aSessOps) Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
 (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE) (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
 (fig8CrAnsShp capCr fig8CapNat) st) 0) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (toGhostScE stE))
      (fun _ sc => SatE (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) (((2, 256), (1, 256)), ((1, 256), (1, 32))) sc)
      (2 ^ 22) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [toGhostScE, eLet]
  let stShp := fig8CrAnsShp (ℓ := ℓ) (Pt := Pt) capCr fig8CapNat
  let scShp : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) := (((2, 256), (1, 256)), ((1, 256), (1, 32)))
  have hGam : SOKw A (WD16 (by omega) qc)
      (fun ρ₁ : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) =>
        P (envTl ρ₁) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) stShp (envHd ρ₁))
      (lReE (by omega) (.fst (.snd (.snd (.snd (.snd .v0))))))
      (fun _ g =>
        (∀ h, g = .inl h → SatE PtT (1, 768) h) ∧
        (∀ x, g = .inr x → SatE BV256 (1, 256) x)) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨st, _⟩)
      have hgs : SatE (ckaStT (ℓ := ℓ) (Pt := Pt)) ((1, 768), (1, 256)) st.2.2.2.2.1 := hp₁.2.2.2.2.2.1
      exact ⟨fun h hh => by rw [show st.2.2.2.2.1 = .inl h from hh] at hgs; exact hgs,
        fun x hx => by rw [show st.2.2.2.2.1 = .inr x from hx] at hgs; exact hgs⟩
  have hNoneL : SOKw A (WD16 (by omega) qc)
      (fun ρ₂ : Env (PtT :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) =>
        (P (envTl (envTl ρ₂)) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) stShp (envHd (envTl ρ₂))) ∧
        SatE PtT (1, 768) (envHd ρ₂))
      (lReE (by omega) .none)
      (fun _ sc => SatE (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) scShp sc)
      (2 ^ 22) :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial
  have hRight : SOKw A (WD16 (by omega) qc)
      (fun ρ₂ : Env (BV256 :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) =>
        (P (envTl (envTl ρ₂)) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) stShp (envHd (envTl ρ₂))) ∧
        SatE BV256 (1, 256) (envHd ρ₂))
      (lReE (by
            omega) (.caseOpt (.fst (.snd (.snd .v1))) .none (.some (.pair (sOpSym .sessionKeyPairGen .v1)
            (.pair (.fst .v0) (sOpPure .u32OfNat (.snd .v0)))))))
      (fun _ sc => SatE (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) scShp sc)
      (2 ^ 22) := by
    have hVS : SOKw A (WD16 (by omega) qc)
        (fun ρ₂ : Env (BV256 :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) =>
          (P (envTl (envTl ρ₂)) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) stShp (envHd (envTl ρ₂))) ∧
          SatE BV256 (1, 256) (envHd ρ₂))
        (lReE (by omega) (.fst (.snd (.snd .v1))))
        (fun _ vs? => ∀ vs, vs? = some vs → SatE (fsSendStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), fig8CapNat) vs) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₂ hp₂ _ vs hvs => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨st, _⟩⟩)
        have hss : SatE (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt))) ((1, 256), fig8CapNat) st.2.2.1 := hp₂.1.2.2.2.1
        rw [show st.2.2.1 = some vs from hvs] at hss
        exact hss
    have hNoneVS : SOKw A (WD16 (by omega) qc)
        (fun ρ₂ : Env (BV256 :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) =>
          (P (envTl (envTl ρ₂)) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) stShp (envHd (envTl ρ₂))) ∧
          SatE BV256 (1, 256) (envHd ρ₂))
        (lReE (by omega) .none)
        (fun _ sc => SatE (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) scShp sc)
        (2 ^ 22) :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial
    have hSomeVS : SOKw A (WD16 (by omega) qc)
        (fun ρ₃ : Env (fsSendStT (ℓ := ℓ) (Pt := Pt) :: BV256 :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) =>
          ((P (envTl (envTl (envTl ρ₃))) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) stShp (envHd (envTl (envTl ρ₃)))) ∧
            SatE BV256 (1, 256) (envHd (envTl ρ₃))) ∧
          SatE (fsSendStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), fig8CapNat) (envHd ρ₃))
        (lReE (by
            omega) (.some (.pair (sOpSym .sessionKeyPairGen .v1)
            (.pair (.fst .v0) (sOpPure .u32OfNat (.snd .v0))))))
        (fun _ sc => SatE (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) scShp sc)
        (2 ^ 22) := by
      have hV1 : SOKw A (WD16 (by omega) qc)
          (fun ρ₃ : Env (fsSendStT (ℓ := ℓ) (Pt := Pt) :: BV256 :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) =>
            ((P (envTl (envTl (envTl ρ₃))) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) stShp (envHd (envTl (envTl ρ₃)))) ∧
              SatE BV256 (1, 256) (envHd (envTl ρ₃))) ∧
            SatE (fsSendStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), fig8CapNat) (envHd ρ₃))
          (lReE (by omega) .v1)
          (fun _ x => SatE BV256 (1, 256) x) 0 :=
        sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₃ hp₃ _ => by
          rcases ρ₃ with (_ | ⟨_, _ | ⟨x, _⟩⟩); exact hp₃.1.2
      have hKp := (liftSessReE_symOp_poly_sessOK hw64 hPt hℓ A qc hSuite .sessionKeyPairGen (1, 256) hV1).conseq
        (Q' := fun _ kp => SatE (.prod PK BV256) ((2, 256), (1, 256)) kp)
        (B' := 2 ^ 20)
        (fun _ hp => hp) (fun _ _ _ h => h.2 rfl)
        (by
          dsimp only [AtomicSymOp.dom, BV256, tyDomBits,
            Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit.sessOpAnsCapLocal]
          have hc : 0 + 97 * (24 + 0 + 256) + 632 * 1024 + 192 + 33630 ≤ 2 ^ 20 := by norm_num
          exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33630).trans hc)
      have hCkIdx : SOKw A (WD16 (by omega) qc)
          (fun ρ₃ : Env (fsSendStT (ℓ := ℓ) (Pt := Pt) :: BV256 :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) =>
            ((P (envTl (envTl (envTl ρ₃))) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) stShp (envHd (envTl (envTl ρ₃)))) ∧
              SatE BV256 (1, 256) (envHd (envTl ρ₃))) ∧
            SatE (fsSendStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), fig8CapNat) (envHd ρ₃))
          (lReE (by omega) (.pair (.fst .v0) (sOpPure .u32OfNat (.snd .v0))))
          (fun _ ci => SatE (.prod BV256 U32) ((1, 256), (1, 32)) ci) (2 ^ 20) := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        refine SessOK.ret A (WD16 (by omega) qc) (fun ρ₃ hp₃ _ => ?_) (fun ρ₃ hp₃ _ => ?_) (fun ρ₃ hp₃ _ => ?_)
        · rcases ρ₃ with (_ | ⟨⟨ck, idx⟩, tail⟩)
          have hidx : idx < 2 ^ 62 := lt_of_le_of_lt hp₃.2.2 (by dsimp only [fig8CapNat]; norm_num)
          exact ⟨trivial, (u32OfNat_ok hw64 hw192 qc (.snd .v0) (.cons (ck, idx) tail) trivial hidx).1⟩
        · rcases ρ₃ with (_ | ⟨⟨ck, idx⟩, tail⟩)
          have hidx : idx < 2 ^ 62 := lt_of_le_of_lt hp₃.2.2 (by dsimp only [fig8CapNat]; norm_num)
          exact ⟨hp₃.2.1, (u32OfNat_ok hw64 hw192 qc (.snd .v0) (.cons (ck, idx) tail) trivial hidx).2.1⟩
        · rcases ρ₃ with (_ | ⟨⟨ck, idx⟩, tail⟩)
          have hidx : idx < 2 ^ 62 := lt_of_le_of_lt hp₃.2.2 (by dsimp only [fig8CapNat]; norm_num)
          have hu := (u32OfNat_ok hw64 hw192 qc (.snd .v0) (.cons (ck, idx) tail) trivial hidx).2.2
          have hw0_s : exprWork (WD16 (by omega) qc).f (.snd .v0 : Expr (aSessOps) _ _)
              (.cons (ck, idx) tail) = 0 := rfl
          rw [hw0_s] at hu
          have heq_p : exprWork (WD16 (by omega) qc).f
              (.pair (.fst .v0) (sOpPure .u32OfNat (.snd .v0))) (.cons (ck, idx) tail) =
            0 + exprWork (WD16 (by omega) qc).f
              (sOpPure .u32OfNat (.snd .v0)) (.cons (ck, idx) tail) := by
            generalize (WD16 (by omega) qc).f = wf
            rfl
          rw [heq_p, Nat.zero_add]
          exact hu.trans (by norm_num)
      exact (liftSessReE_some_sessOK (liftSessReE_pair_sessOK hKp hCkIdx)).conseq (fun _ hp => hp)
        (fun _ _ _ ⟨sc, hsc, hs⟩ => by rw [hsc]; exact hs)
        (by norm_num)
    exact (liftSessReE_caseOpt_sessOK hVS hNoneVS hSomeVS) <~ (Nat.zero_add _).le
  exact (liftSessReE_letE_sessOK hst (liftSessReE_caseSum_sessOK hGam hNoneL hRight)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem foldr_step_sat {α : Type}
 (step : α → List (Ty.denote (.prod BV256 U32)) → List (Ty.denote (.prod BV256 U32)))
 (hlen_step : ∀ x acc, (step x acc).length ≤ acc.length + 1)
 (hsat_step : ∀ x acc, (∀ e ∈ acc, SatE (.prod BV256 U32) ((1, 256), (1, 32)) e) →
 ∀ e ∈ step x acc, SatE (.prod BV256 U32) ((1, 256), (1, 32)) e) :
    ∀ (xs : List α),
      (xs.foldr step []).length ≤ xs.length ∧
      ∀ e ∈ xs.foldr step [],
        SatE (.prod BV256 U32) ((1, 256), (1, 32)) e
  | [] => ⟨le_rfl, fun _ h => by cases h⟩
  | x :: xs => by
      obtain ⟨hlen, hsat⟩ := foldr_step_sat step hlen_step hsat_step xs
      dsimp only [List.foldr, List.length_cons]
      exact ⟨(hlen_step x _).trans (Nat.succ_le_succ hlen), hsat_step x _ hsat⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem foldr_list_prod_bv_sat {α : Type}
 {n : ℕ} {xs : List α} (hxs : xs.length ≤ n)
 {step : α → List (Ty.denote (.prod BV256 U32)) → List (Ty.denote (.prod BV256 U32))}
 (hlen_step : ∀ x acc, (step x acc).length ≤ acc.length + 1)
 (hsat_step : ∀ x acc, (∀ e ∈ acc, SatE (.prod BV256 U32) ((1, 256), (1, 32)) e) →
 ∀ e ∈ step x acc, SatE (.prod BV256 U32) ((1, 256), (1, 32)) e) :
    SatE (.list (.prod BV256 U32)) (n, ((1, 256), (1, 32))) (xs.foldr step []) := by
  have h := foldr_step_sat (ℓ := ℓ) (Pt := Pt) step hlen_step hsat_step xs
  exact ⟨h.1.trans hxs, h.2⟩

private theorem foldrX_le_of_mem {α β : Type} (f : α → β → β) (g : α → β → ℕ) (c : ℕ) : ∀ (xs : List α) (z : β),
      (∀ x ∈ xs, ∀ acc, g x acc ≤ c) → foldrX f g xs z ≤ xs.length * c
  | [], _, _ => Nat.zero_le _
  | x :: xs, z, h => by
      have ih := foldrX_le_of_mem f g c xs z (fun y hy acc => h y (List.mem_cons_of_mem x hy) acc)
      have hx := h x List.mem_cons_self (xs.foldr f z)
      dsimp only [foldrX, List.length_cons]
      rw [Nat.succ_mul]
      exact (Nat.add_le_add hx ih).trans (by omega)

end AutoVars

private theorem loopX_le_of_mem {α : Type} (K c : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs.take K, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum := List.sum_le_sum hf
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  exact (h1.trans (Nat.le_of_eq h2)).trans (Nat.mul_le_mul_right c (List.length_take_le K xs))


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sTblL" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

theorem toGhostRcsE_poly_sessOK {j : ℕ}
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j ≤ q)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {capCr : ℕ} {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {csE : Expr (aSessOps) Γ (.list (ghostChainT ℓ Pt))}
 {stE : Expr (aSessOps) Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
 (hqfCs : qFree (sTblL) csE = true)
 (hqfSt : qFree (sTblL) stE = true)
 (hcs : SOKw A (WD16 (by omega) qc) P (lReE (by omega) csE) (fun _ cs => SatE (.list (ghostChainT ℓ Pt))
 (5, ((2, 256), (natCap j, (natCap j, (2000, natCap j))))) cs) 0)
 (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE) (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
 (fig8CrAnsShp capCr fig8CapNat) st) 0) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (toGhostRcsE (25000 * q) csE stE))
      (fun _ rcs => SatE (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt)))
        (5, ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))) rcs)
      (2 ^ 28) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h5 : Fits w 5 := lt_of_lt_of_le (by norm_num) h2pow
  have h2000 : Fits w 2000 := lt_of_lt_of_le (by norm_num) h2pow
  have h1 : Fits w 1 := lt_of_lt_of_le (by norm_num) h2pow
  have hBskip : Fits w (25000 * q) := by
    have hlt : 25000 * q < 2 ^ 64 := by
      have hqlt : q < 2 ^ 31 := by omega
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hqlt (by norm_num)) (by norm_num)
    exact lt_of_lt_of_le hlt h2pow
  have hncLt : natCap j < 2 ^ 62 := by
    dsimp only [natCap]
    have hjm : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hjm _) (by norm_num)
  have hqfAll : qFree (sTblL) (toGhostRcsE (25000 * q) csE stE) = true := by
    dsimp only [toGhostRcsE, toGhostRcSomeE, pkLitE, eLet, Expr.v0, Expr.v1, Expr.v2]
    simp only [qFree, qFree_sOpPure, hqfCs, hqfSt, Bool.and_self]
  let pairCsStT := Ty.prod (.list (ghostChainT ℓ Pt)) (fig8StT (ℓ := ℓ) (Pt := Pt))
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ hqfAll]
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ hqfCs] at hcs
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ hqfSt] at hst
  refine SessOK.ret A (WD16 (by omega) qc) (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_)
  · have hcsSat := hcs.post ρ hp hρ (csE.eval ρ) (pure_mem_gsupp_poly _)
    have hstSat := hst.post ρ hp hρ (stE.eval ρ) (pure_mem_gsupp_poly _)
    dsimp only [toGhostRcsE, eLet, Expr.v0, Expr.v1, exprFitsW, Expr.eval, env_get_zero, env_get_succ]
    refine ⟨⟨hcs.fits ρ hp hρ, hst.fits ρ hp hρ⟩, h5, trivial, ?_⟩
    intro g hgt
    have hg := hcsSat.2 g (List.mem_of_mem_take hgt)
    let ρg := Env.cons g (.cons (t := pairCsStT) (csE.eval ρ, stE.eval ρ) ρ)
    have hsrkFit : exprFitsW (O := aSessOps) w (sEnc)
        (.caseOpt (.fst .v0) (pkLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) dummyKey) .v0) ρg := by
      dsimp only [exprFitsW, Expr.eval, Expr.v0, env_get_zero, ρg]
      refine ⟨trivial, ?_⟩
      cases g.1 with
      | none => exact (pkLitE_ok hw64 hw192 qc dummyKey ρg).1
      | some _ => exact trivial
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    cases hvr : (stE.eval ρ).2.2.2.1 g.2.1 with
    | none => exact ⟨hsrkFit, trivial, trivial⟩
    | some vr =>
        have hvrSat : SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt))
            ((1, 256), (fig8CapNat, (capCr, (fig8CapNat, (1, 256))))) vr := by
          have ht := hstSat.2.2.2.1 g.2.1
          rw [hvr] at ht
          exact ht
        dsimp only [toGhostRcSomeE, eLet, exprFitsW]
        refine ⟨⟨trivial, trivial⟩, ⟨hBskip, trivial, trivial, fun _ _ _ => ⟨trivial, trivial, trivial⟩⟩, ?_⟩
        let envGv := Env.cons (t := Ty.prod (ghostChainT ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt)))
          ((Expr.v1 (O := aSessOps)).eval (.cons vr ρg), (Expr.v0 (O := aSessOps)).eval (.cons vr ρg))
          (.cons vr ρg)
        let tblE : Expr (aSessOps) (Ty.prod (ghostChainT ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ::
              fsRecvStT (ℓ := ℓ) (Pt := Pt) :: ghostChainT ℓ Pt :: pairCsStT :: Γ)
            (.tbl (.opt BV256)) :=
          .foldrB (25000 * q) (.snd (.snd (.snd .v0))) (.tconst .none) (.tset .v1 (.fst .v0) (.some (.snd .v0)))
        let tblVal := tblE.eval envGv
        let ρt := Env.cons (t := Ty.tbl (.opt BV256)) tblVal envGv
        have hsrkFit2 : exprFitsW (O := aSessOps) w (sEnc)
            (.caseOpt (.fst (.fst .v1)) (pkLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                (decT := decT) (lam := lam) dummyKey) .v0) ρt := by
          dsimp only [exprFitsW, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ, ρt, envGv, ρg]
          refine ⟨trivial, ?_⟩
          cases g.1 with
          | none => exact (pkLitE_ok hw64 hw192 qc dummyKey ρt).1
          | some _ => exact trivial
        have hliLt : ((Expr.fst (.snd (.snd (.v1 (O := aSessOps))))).eval ρt) < 2 ^ 62 := by
          dsimp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ, ρt, envGv]
          exact lt_of_le_of_lt hvrSat.2.1 (by dsimp only [fig8CapNat]; norm_num)
        refine ⟨hsrkFit2, ⟨trivial, (u32OfNat_ok hw64 hw192 qc (.fst (.snd (.snd .v1))) ρt trivial hliLt).1⟩,
          h2000, trivial, trivial, ?_⟩
        let stepMk : Expr (aSessOps) (.nat :: .list (.prod BV256 U32) :: Ty.tbl (.opt BV256) ::
              Ty.prod (ghostChainT ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ::
              fsRecvStT (ℓ := ℓ) (Pt := Pt) :: ghostChainT ℓ Pt :: pairCsStT :: Γ)
            (.list (.prod BV256 U32)) :=
          .caseOpt (.tget .v2 .v0) .v1 (.cons (.pair .v0 (sOpPure .u32OfNat (.sub .v1 (.nat 1)))) .v2)
        have hstepLen : ∀ (js : List ℕ),
            (js.foldr (fun y acc => stepMk.eval (.cons y (.cons acc ρt))) []).length ≤ js.length := by
          intro js
          induction js with
          | nil => exact le_rfl
          | cons y ys ih =>
              rw [List.foldr_cons]
              dsimp only [stepMk, Expr.eval, Expr.v0, Expr.v1, Expr.v2, ρt, env_get_zero, env_get_succ]
              cases tblVal y with
              | none => exact ih.trans (Nat.le_succ _)
              | some _ => exact Nat.succ_le_succ ih
        have hstepMkFit : ∀ (y : ℕ) (acc : List (BitVec 256 × BitVec 32)), y ∈ g.2.2.2 → acc.length < 2000 →
            exprFitsW w (sEnc) stepMk (.cons y (.cons acc ρt)) := by
          intro y acc hy haccL
          dsimp only [stepMk, exprFitsW, Expr.eval, Expr.v0, Expr.v2, ρt, env_get_zero, env_get_succ]
          refine ⟨⟨trivial, trivial⟩, ?_⟩
          cases tblVal y with
          | none => exact trivial
          | some mk =>
              let envMk : Env (BV256 :: .nat :: .list (.prod BV256 U32) :: Ty.tbl (.opt BV256) ::
                  Ty.prod (ghostChainT ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ::
                  fsRecvStT (ℓ := ℓ) (Pt := Pt) :: ghostChainT ℓ Pt :: pairCsStT :: Γ) :=
                .cons mk (.cons y (.cons acc ρt))
              let subE : Expr (aSessOps) (BV256 :: .nat :: .list (.prod BV256 U32) :: Ty.tbl (.opt BV256) ::
                    Ty.prod (ghostChainT ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ::
                    fsRecvStT (ℓ := ℓ) (Pt := Pt) :: ghostChainT ℓ Pt :: pairCsStT :: Γ)
                  .nat := .sub .v1 (.nat 1)
              have hjLt : subE.eval envMk < 2 ^ 62 := by
                dsimp only [subE, envMk, Expr.eval, Expr.v1, env_get_zero, env_get_succ]
                exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (hg.2.2.2.2 y hy) hncLt)
              have hsubFit : exprFitsW w (sEnc) subE envMk := ⟨trivial, h1⟩
              exact ⟨⟨trivial, (u32OfNat_ok hw64 hw192 qc subE envMk hsubFit hjLt).1⟩,
                trivial, lt_of_lt_of_le (by omega : acc.length + 1 < 2 ^ 64) h2pow⟩
        intro idx j_idx hget
        have hget' : (List.take 2000 g.2.2.2)[idx]? = some j_idx := by
          dsimp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ, ρt, envGv, ρg] at hget
          exact hget
        have hmem : j_idx ∈ g.2.2.2 := List.mem_of_mem_take (List.mem_of_getElem? hget')
        have hidxLt : idx < (g.2.2.2.take 2000).length := (List.getElem?_eq_some_iff.mp hget').1
        have htLen : (g.2.2.2.take 2000).length ≤ 2000 := List.length_take_le 2000 _
        have hl1 := hstepLen (((g.2.2.2.take 2000).drop (idx + 1)))
        rw [List.length_drop] at hl1
        exact hstepMkFit j_idx _ hmem (lt_of_le_of_lt hl1 (by omega))
  · have hcsSat := hcs.post ρ hp hρ (csE.eval ρ) (pure_mem_gsupp_poly _)
    have hstSat := hst.post ρ hp hρ (stE.eval ρ) (pure_mem_gsupp_poly _)
    dsimp only [toGhostRcsE, eLet, Expr.eval]
    refine ⟨by rw [List.length_map]; exact List.length_take_le 5 _, ?_⟩
    intro rc hrc
    rw [List.mem_map] at hrc
    obtain ⟨g, hgt, rfl⟩ := hrc
    have hg := hcsSat.2 g (List.mem_of_mem_take hgt)
    have hsrkSat : SatE PK (2, 256) (match g.1 with | none => dummyKey | some pk => pk) := by
      cases hg1 : g.1 with
      | none => exact ⟨le_rfl, by show (BitCodec.encode dummyKey).length ≤ 256; rw [pk_len]⟩
      | some pk =>
          have hg0 := hg.1
          rw [hg1] at hg0
          exact hg0
    dsimp only [Expr.v0, Expr.v1, Expr.eval, env_get_zero, env_get_succ]
    cases hvr : (stE.eval ρ).2.2.2.1 g.2.1 with
    | none =>
        dsimp only
        have hd : (pkLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) dummyKey).eval
            (Env.cons g (.cons (t := pairCsStT) (csE.eval ρ, stE.eval ρ) ρ)) = dummyKey := by simp
        rw [hd]
        cases hg1 : g.1 with
        | none =>
            rw [hg1] at hsrkSat
            exact ⟨hsrkSat, trivial, Nat.zero_le _, fun _ h => by cases h⟩
        | some pk =>
            rw [hg1] at hsrkSat
            exact ⟨hsrkSat, trivial, Nat.zero_le _, fun _ h => by cases h⟩
    | some vr =>
        have hvrSat : SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt))
            ((1, 256), (fig8CapNat, (capCr, (fig8CapNat, (1, 256))))) vr := by
          have ht := hstSat.2.2.2.1 g.2.1
          rw [hvr] at ht
          exact ht
        dsimp only [toGhostRcSomeE, eLet, Expr.v0, Expr.v1, Expr.v2, Expr.eval, env_get_zero, env_get_succ]
        simp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eval_sOpPure, AtomicPureOp.eval]
        have hd : ∀ {Δ} (e : Env Δ), (pkLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) dummyKey).eval e = dummyKey :=
          fun _ => by simp
        rw [hd]
        refine ⟨by cases hg1 : g.1 <;> (rw [hg1] at hsrkSat; exact hsrkSat),
          ⟨hvrSat.1, ⟨le_rfl, by show (BitCodec.encode (_ : BitVec 32)).length ≤ 32; rw [encode_bv_length]⟩⟩,
          foldr_list_prod_bv_sat (List.length_take_le 2000 _)
            (fun _ acc => by
              split
              · exact Nat.le_succ _
              · rw [List.length_cons])
            (fun _ acc hacc e he => by
              split at he
              · exact hacc e he
              · rcases List.mem_cons.mp he with rfl | hm
                · exact ⟨⟨le_rfl, by show (BitCodec.encode (_ : BitVec 256)).length ≤ 256; rw [encode_bv_length]⟩,
                    ⟨le_rfl, by show (BitCodec.encode (_ : BitVec 32)).length ≤ 32; rw [encode_bv_length]⟩⟩
                · exact hacc e hm)⟩
  · have hcsSat := hcs.post ρ hp hρ (csE.eval ρ) (pure_mem_gsupp_poly _)
    have hstSat := hst.post ρ hp hρ (stE.eval ρ) (pure_mem_gsupp_poly _)
    have hwCs : exprWork (WD16 (by omega) qc).f csE ρ ≤ 0 := hcs.dyn ρ hp hρ
    have hwSt : exprWork (WD16 (by omega) qc).f stE ρ ≤ 0 := hst.dyn ρ hp hρ
    have heq_top : exprWork (WD16 (by omega) qc).f (toGhostRcsE (25000 * q) csE stE) ρ =
      (exprWork (WD16 (by omega) qc).f csE ρ + exprWork (WD16 (by omega) qc).f stE ρ) +
      (0 + loopX 5 (csE.eval ρ) (fun g =>
        exprWork (WD16 (by omega) qc).f
          (.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd .v0)))
            (.pair (.caseOpt (.fst .v0) (pkLitE dummyKey) .v0) (.pair .none .nil))
            (toGhostRcSomeE (25000 * q) .v1 .v0))
          (.cons g (.cons (t := pairCsStT) (csE.eval ρ, stE.eval ρ) ρ)))) := by
      dsimp only [toGhostRcsE, eLet]
      generalize (WD16 (by omega) qc).f = wf
      rfl
    rw [heq_top]
    have hget0 : ∀ {a : Ty (sSig)} {Δ : List (Ty (sSig))}
        (x : a.denote) (e : Env Δ), (Env.cons x e).get Var.zero = x := fun _ _ => rfl
    have hgetS : ∀ {a b : Ty (sSig)} {Δ : List (Ty (sSig))}
        (x : a.denote) (e : Env Δ) (v : Var Δ b), (Env.cons x e).get v.succ = e.get v :=
      fun _ _ _ => rfl
    have hloop : loopX 5 (csE.eval ρ) (fun g =>
        exprWork (WD16 (by omega) qc).f
          (.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd .v0)))
            (.pair (.caseOpt (.fst .v0) (pkLitE dummyKey) .v0) (.pair .none .nil))
            (toGhostRcSomeE (25000 * q) .v1 .v0))
          (.cons g (.cons (t := pairCsStT) (csE.eval ρ, stE.eval ρ) ρ))) ≤ 5 * (2 ^ 25) := by
      refine loopX_le_of_mem 5 (2 ^ 25) (csE.eval ρ) _ fun g hgt => ?_
      have hg := hcsSat.2 g (List.mem_of_mem_take hgt)
      let ρg := Env.cons g (.cons (t := pairCsStT) (csE.eval ρ, stE.eval ρ) ρ)
      cases hvr : (stE.eval ρ).2.2.2.1 g.2.1 with
      | none =>
          have heq_co : exprWork (WD16 (by omega) qc).f
              (.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd .v0)))
                (.pair (.caseOpt (.fst .v0) (pkLitE dummyKey) .v0) (.pair .none .nil))
                (toGhostRcSomeE (25000 * q) .v1 .v0)) ρg =
            0 + (exprWork (WD16 (by omega) qc).f
              (.caseOpt (.fst .v0) (pkLitE dummyKey) .v0) ρg + (0 + 0)) := by
            generalize (WD16 (by omega) qc).f = wf
            simp only [exprWork, Expr.v0, Expr.v1, Expr.eval, hget0, hgetS, ρg, hvr, Option.elim, Nat.zero_add]
          rw [heq_co, Nat.zero_add, Nat.add_zero]
          have hsrkW : exprWork (WD16 (by omega) qc).f
              (.caseOpt (.fst .v0) (pkLitE dummyKey) .v0) ρg ≤ 2 ^ 18 := by
            cases hg1 : g.1 with
            | none =>
                have heq_s : exprWork (WD16 (by omega) qc).f (.caseOpt (.fst .v0) (pkLitE dummyKey) .v0) ρg =
                  0 + exprWork (WD16 (by omega) qc).f (pkLitE dummyKey) ρg := by
                  generalize (WD16 (by omega) qc).f = wf
                  simp only [exprWork, Expr.v0, Expr.eval, hget0, ρg, hg1, Option.elim]
                rw [heq_s, Nat.zero_add]
                exact (pkLitE_ok hw64 hw192 qc dummyKey ρg).2.2
            | some pk =>
                have heq_s : exprWork (WD16 (by omega) qc).f
                    (.caseOpt (.fst .v0) (pkLitE dummyKey) .v0) ρg = 0 := by
                  generalize (WD16 (by omega) qc).f = wf
                  simp only [exprWork, Expr.v0, Expr.eval, hget0, ρg, hg1, Option.elim]
                rw [heq_s]
                exact Nat.zero_le _
          exact hsrkW.trans (by norm_num)
      | some vr =>
          have heq_co : exprWork (WD16 (by omega) qc).f
              (.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd .v0)))
                (.pair (.caseOpt (.fst .v0) (pkLitE dummyKey) .v0) (.pair .none .nil))
                (toGhostRcSomeE (25000 * q) .v1 .v0)) ρg =
            0 + exprWork (WD16 (by omega) qc).f
              (toGhostRcSomeE (25000 * q) .v1 .v0) (.cons vr ρg) := by
            generalize (WD16 (by omega) qc).f = wf
            simp only [exprWork, Expr.v0, Expr.v1, Expr.eval, hget0, hgetS, ρg, hvr, Option.elim, Nat.zero_add]
          rw [heq_co, Nat.zero_add]
          have hvrSat : SatE (fsRecvStT (ℓ := ℓ) (Pt := Pt))
              ((1, 256), (fig8CapNat, (capCr, (fig8CapNat, (1, 256))))) vr := by
            have ht := hstSat.2.2.2.1 g.2.1; rw [hvr] at ht; exact ht
          have htbl0 := exprWork_of_exprNoOp (WD16 (by omega) qc).f
            (Expr.foldrB (25000 * q) (.snd (.snd (.snd .v0))) (.tconst .none)
              (.tset .v1 (.fst .v0) (.some (.snd .v0)))) rfl
            (.cons (t := Ty.prod (ghostChainT ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt))) (g, vr) (.cons vr ρg))
          let tblVal := ((vr.2.2.take (25000 * q)).foldr
            (fun kv (t : ℕ → Option (BitVec 256)) k => if k = kv.1 then some kv.2 else t k)
            (fun _ => none))
          let ρt := Env.cons (t := Ty.tbl (.opt BV256)) tblVal
            (.cons (t := Ty.prod (ghostChainT ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt))) (g, vr) (.cons vr ρg))
          have hsrkW2 : exprWork (WD16 (by omega) qc).f
              (.caseOpt (.fst (.fst .v1)) (pkLitE dummyKey) .v0) ρt ≤ 2 ^ 18 := by
            cases hg1 : g.1 with
            | none =>
                have heq_s : exprWork (WD16 (by omega) qc).f
                    (.caseOpt (.fst (.fst .v1)) (pkLitE dummyKey) .v0) ρt =
                  0 + exprWork (WD16 (by omega) qc).f (pkLitE dummyKey) ρt := by
                  generalize (WD16 (by omega) qc).f = wf
                  simp only [exprWork, Expr.v0, Expr.v1, Expr.eval, hget0, hgetS, ρt, hg1, Option.elim]
                rw [heq_s, Nat.zero_add]
                exact (pkLitE_ok hw64 hw192 qc dummyKey ρt).2.2
            | some pk =>
                have heq_s : exprWork (WD16 (by omega) qc).f
                    (.caseOpt (.fst (.fst .v1)) (pkLitE dummyKey) .v0) ρt = 0 := by
                  generalize (WD16 (by omega) qc).f = wf
                  simp only [exprWork, Expr.v0, Expr.v1, Expr.eval, hget0, hgetS, ρt, hg1, Option.elim]
                rw [heq_s]
                exact Nat.zero_le _
          have hliLt : vr.2.1 < 2 ^ 62 := lt_of_le_of_lt hvrSat.2.1 (by dsimp only [fig8CapNat]; norm_num)
          have hu1 := (u32OfNat_ok hw64 hw192 qc (.fst (.snd (.snd .v1))) ρt trivial hliLt).2.2
          have hw0_1 : exprWork (WD16 (by omega) qc).f (.fst (.snd (.snd .v1)) : Expr (aSessOps) _ _) ρt = 0 := rfl
          rw [hw0_1, Nat.zero_add] at hu1
          let fStep : Expr (aSessOps) (.nat :: .list (.prod BV256 U32) :: .tbl (.opt BV256) ::
                .prod (ghostChainT ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ::
                fsRecvStT (ℓ := ℓ) (Pt := Pt) :: ghostChainT ℓ Pt :: pairCsStT :: Γ)
              (.list (.prod BV256 U32)) :=
            .caseOpt (.tget .v2 .v0) .v1 (.cons (.pair .v0 (sOpPure .u32OfNat (.sub .v1 (.nat 1)))) .v2)
          have hfx : foldrX (fun j' acc => fStep.eval (.cons j' (.cons acc ρt)))
              (fun j' acc => exprWork (WD16 (by omega) qc).f fStep (.cons j' (.cons acc ρt)))
              (g.2.2.2.take 2000) [] ≤ 2000 * 10000 := by
            refine (foldrX_le_of_mem _ _ 10000 (g.2.2.2.take 2000) [] fun j' hj' acc => ?_).trans
              (Nat.mul_le_mul_right 10000 (List.length_take_le 2000 _))
            have hmem : j' ∈ g.2.2.2 := List.mem_of_mem_take hj'
            have hjLt : j' - 1 < 2 ^ 62 :=
              lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (hg.2.2.2.2 j' hmem) hncLt)
            let ρj := Env.cons j' (.cons (t := .list (.prod BV256 U32)) acc ρt)
            have heq_f : exprWork (WD16 (by omega) qc).f fStep ρj =
              Option.elim (tblVal j') 0 (fun mk =>
                exprWork (WD16 (by omega) qc).f
                  (sOpPure .u32OfNat (.sub .v1 (.nat 1))) (.cons (t := BV256) mk ρj)) := by
              dsimp only [fStep, ρj, ρt]
              generalize (WD16 (by omega) qc).f = wf
              cases htj : tblVal j' <;>
                simp only [exprWork, Expr.v0, Expr.v1, Expr.v2, Expr.eval, hget0, hgetS,
                  htj, Option.elim, Nat.zero_add, Nat.add_zero]
            rw [heq_f]
            cases tblVal j' with
            | none => exact Nat.zero_le _
            | some mk =>
                have hu2 := (u32OfNat_ok hw64 hw192 qc (.sub .v1 (.nat 1)) (.cons (t := BV256) mk ρj)
                  ⟨trivial, h1⟩ hjLt).2.2
                have hw0_2 : exprWork (WD16 (by omega) qc).f (.sub .v1 (.nat 1) : Expr (aSessOps) _ _)
                    (.cons (t := BV256) mk ρj) = 0 := rfl
                rw [hw0_2, Nat.zero_add] at hu2
                exact hu2
          have heq_rc : exprWork (WD16 (by omega) qc).f (toGhostRcSomeE (25000 * q) .v1 .v0) (.cons vr ρg) =
            exprWork (WD16 (by omega) qc).f
              (Expr.foldrB (25000 * q) (.snd (.snd (.snd .v0))) (.tconst .none)
                (.tset .v1 (.fst .v0) (.some (.snd .v0))))
              (.cons (t := Ty.prod (ghostChainT ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt))) (g, vr) (.cons vr ρg)) +
            (exprWork (WD16 (by omega) qc).f (.caseOpt (.fst (.fst .v1)) (pkLitE dummyKey) .v0) ρt +
              (exprWork (WD16 (by omega) qc).f (sOpPure .u32OfNat (.fst (.snd (.snd .v1)))) ρt +
                foldrX (fun j' acc => fStep.eval (.cons j' (.cons (t := .list (.prod BV256 U32)) acc ρt)))
                  (fun j' acc => exprWork (WD16 (by omega) qc).f fStep
                    (.cons j' (.cons (t := .list (.prod BV256 U32)) acc ρt)))
                  (g.2.2.2.take 2000) [])) := by
            dsimp only [toGhostRcSomeE, eLet, fStep, ρt, ρg, tblVal]
            generalize (WD16 (by omega) qc).f = wf
            simp only [exprWork, Expr.eval, Expr.v0, Expr.v1, Expr.v2, ReductionDsl.Env.get,
              Nat.zero_add, Nat.add_zero]
          rw [heq_rc, htbl0, Nat.zero_add]
          exact (Nat.add_le_add hsrkW2 (Nat.add_le_add hu1 hfx)).trans (by norm_num)
    rw [Nat.zero_add]
    exact (Nat.add_le_add (Nat.add_le_add hwCs hwSt) hloop).trans (by norm_num)

theorem toGhostE_poly_sessOK {j : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j ≤ q)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {capCr : ℕ} {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sE : Expr (aSessOps) Γ (simBaseT ℓ Pt)}
 {qE : Expr (aSessOps) Γ .bool}
 {stE : Expr (aSessOps) Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
 (hs : SOKw A (WD16 (by omega) qc) P (lReE (by omega) sE) (fun _ s => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) s) 0)
 (hq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qE) (fun _ _ => True) 0)
 (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE) (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
 (fig8CrAnsShp capCr fig8CapNat) st) 0) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (toGhostE idA idB (25000 * q) sE qE stE))
      (fun _ gh => GhostSnapWF gh ∧ SatE (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 25, 2 ^ 25) gh)
      (2 ^ 35) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hnc261 : natCap j ≤ 2 ^ 61 := by
    dsimp only [natCap]
    have hjm : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    exact (Nat.add_le_add_left hjm _).trans (by norm_num)
  have hpqWide : Shp.Le (B (ℓ := ℓ) (Pt := Pt) 32)
      (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (3000001, 27000000) := by
    dsimp only [outerPrimCap, B, Shp.Le]
    have h2 : 18 * ℓ + 2 ^ 23 ≤ 27000000 := by
      have hm := Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)
      exact (Nat.add_le_add_right hm (2 ^ 23)).trans (by norm_num)
    exact ⟨(Nat.add_le_add_right (Nat.div_le_div_right h2) 1).trans (by norm_num), h2⟩
  dsimp only [toGhostE, eLet]
  let inpT := Ty.prod (simBaseT ℓ Pt) (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt)))
  let Pinp : Env (inpT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) (envHd ρ₁).1 ∧ True ∧
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) (envHd ρ₁).2.2
  have hTail : SOKw A (WD16 (by omega) qc) Pinp (lReE (by omega)
        (toGhostTailE (25000 * q) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))))
      (fun _ tail =>
        SatE
          (.prod .bool (.prod .nat (.prod (.list .nat) (.prod (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt)))
              (.prod (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) (B 32))))))
          ((), (2 ^ 61, ((5, 2 ^ 61), ((((2, 256), (1, 256)), ((1, 256), (1, 32))),
             ((5, ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))), (3000001, 27000000)))))) tail)
      (2 ^ 29) := by
    dsimp only [toGhostTailE, eLet]
    let Pinp2 : Env (inpT :: inpT :: Γ) → Prop := fun ρ₂ =>
      Pinp (envTl ρ₂) ∧ SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) (envHd ρ₂).1 ∧
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) (envHd ρ₂).2.2
    have hInp2 : SOKw A (WD16 (by omega) qc) Pinp (lReE (by omega)
          (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))))
        (fun _ v => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) v.1 ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
            (fig8CrAnsShp capCr fig8CapNat) v.2.2) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨trivial, trivial, trivial⟩ fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨s, _, st⟩, _⟩)
        exact ⟨hp₁.2.1, hp₁.2.2.2⟩
    have hPend : SOKw A (WD16 (by omega) qc) Pinp2 (lReE (by omega)
          (.and (.not (.fst (.snd .v0))) (.fst (.snd (.snd (.snd (.fst .v0)))))))
        (fun _ _ => True) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨trivial, trivial⟩ fun _ _ _ => trivial
    have hEp : SOKw A (WD16 (by omega) qc) Pinp2 (lReE (by omega)
          (pGet (mEpoch (.fst (.fst .v0))) (.fst (.snd .v0))))
        (fun _ ep => SatE .nat (2 ^ 61) ep) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩
        fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨⟨s, qB, _⟩, _⟩)
          have hmep := hp₂.2.1.1.2.2.1
          cases qB <;> dsimp only [pGet, mEpoch, Expr.eval, Expr.v0, ReductionDsl.Env.get]
          · exact hmep.1.trans hnc261
          · exact hmep.2.trans hnc261
    have hCEps : SOKw A (WD16 (by omega) qc) Pinp2 (lReE (by omega)
          (.mapB 5 (pGet (.fst (.snd (.snd (.snd (.snd (.snd (.fst .v0))))))) (.fst (.snd .v0)))
            (.fst (.snd .v0))))
        (fun _ ce => SatE (.list .nat) (5, 2 ^ 61) ce) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10
        ⟨by norm_num, ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩, trivial⟩
        fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨⟨s, qB, _⟩, _⟩)
          have hchPair := hp₂.2.1.2.2.2.2.2.1
          have hcs : SatE (.list (ghostChainT ℓ Pt)) (5, ((2, 256), (natCap j, (natCap j, (2000, natCap j)))))
              (if qB then s.2.2.2.2.2.1.2 else s.2.2.2.2.2.1.1) := by
            cases qB
            · exact hchPair.1
            · exact hchPair.2
          dsimp only [pGet, Expr.eval, Expr.v0, ReductionDsl.Env.get]
          refine ⟨by rw [List.length_map]; exact List.length_take_le 5 _, ?_⟩
          intro e he
          rw [List.mem_map] at he
          obtain ⟨g, hgt, rfl⟩ := he
          exact (hcs.2 g (List.mem_of_mem_take hgt)).2.1.trans hnc261
    have hSt0 : SOKw A (WD16 (by omega) qc) Pinp2 (lReE (by omega) (.snd (.snd .v0)))
        (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) st) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨⟨_, _, st⟩, _⟩); exact hp₂.2.2
    have hCs0 : SOKw A (WD16 (by omega) qc) Pinp2 (lReE (by omega)
          (pGet (.fst (.snd (.snd (.snd (.snd (.snd (.fst .v0))))))) (.fst (.snd .v0))))
        (fun _ cs => SatE (.list (ghostChainT ℓ Pt))
          (5, ((2, 256), (natCap j, (natCap j, (2000, natCap j))))) cs) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩
        fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨⟨s, qB, _⟩, _⟩)
          cases qB
          · exact hp₂.2.1.2.2.2.2.2.1.1
          · exact hp₂.2.1.2.2.2.2.2.1.2
    have hSc := toGhostScE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite hSt0
    have hRcs := toGhostRcsE_poly_sessOK hw64 hw192 hq32 hj A qc rfl rfl hCs0 hSt0
    have hPq : SOKw A (WD16 (by omega) qc) Pinp2 (lReE (by omega)
          (pGet (.fst (.snd (.fst .v0))) (.fst (.snd .v0))))
        (fun _ pq => SatE (B 32) (3000001, 27000000) pq) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩
        fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨⟨s, qB, _⟩, _⟩)
          cases qB
          · exact sat_mono _ (B 32) _ _ _ hpqWide hp₂.2.1.2.1.1
          · exact sat_mono _ (B 32) _ _ _ hpqWide hp₂.2.1.2.1.2
    exact (liftSessReE_letE_sessOK hInp2 (liftSessReE_pair_sessOK hPend (liftSessReE_pair_sessOK hEp
          (liftSessReE_pair_sessOK hCEps (liftSessReE_pair_sessOK hSc
              (liftSessReE_pair_sessOK hRcs hPq)))))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)
  have hQ0 : SOKw A (WD16 (by omega) qc) Pinp (lReE (by omega) (.fst (.snd .v0))) (fun _ _ => True) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial
  have hVer : SOKw A (WD16 (by omega) qc) Pinp (lReE (by omega)
        (sOpPure (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) .unit))
      (fun _ v => SatE U32 (1, 32) v) (2 ^ 16) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => ?_) (fun _ _ _ => ?_) (fun ρ₁ _ _ => ?_)
    · have hio : (atomicPureOps ℓ Pt).ioW (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) () = 2 := rfl
      have hv32 : ValFitsW w (sEnc) U32 (BitVec.ofNat 32 currentVersion.toNat) :=
        lt_of_lt_of_le (by change (BitCodec.encode (BitVec.ofNat 32 currentVersion.toNat)).length < 2 ^ 64; rw [encode_bv_length]; norm_num) h2pow
      have hfit32 : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) () + 1)) := by
        rw [hio]; dsimp only [opFitsK]
        exact lt_of_le_of_lt
          (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 16 hw192)) (lt_of_lt_of_le (by norm_num) h2pow)
      exact ⟨trivial, hv32, hfit32⟩
    · exact ⟨le_rfl, by change (BitCodec.encode (BitVec.ofNat 32 currentVersion.toNat)).length ≤ 32; rw [encode_bv_length]⟩
    · have h1 := exprWork_pureOp_step hw64 qc (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) .unit ρ₁
      have hw0_u : exprWork (WD16 (by omega) qc).f (Expr.unit : Expr (aSessOps) _ _) ρ₁ = 0 := rfl
      have hc1 : (atomicPureOps ℓ Pt).cost (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) = 1 := rfl
      have hio1 : (atomicPureOps ℓ Pt).ioW (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) () = 2 := rfl
      rw [hw0_u, hc1, hio1] at h1
      exact h1.trans (by norm_num)
  have hIdLoc : SOKw A (WD16 (by omega) qc) Pinp (lReE (by omega)
        (.ite (.fst (.snd .v0)) (idKeyAtomLitE idB) (idKeyAtomLitE idA)))
      (fun _ ik => SatE IdKey (2, 256) ik) (2 ^ 18) :=
    (liftSessReE_ite_sessOK hQ0 (idKeyAtomLitE_sessOK hw64 hw192 A qc idB)
      (idKeyAtomLitE_sessOK hw64 hw192 A qc idA)) <~ (Nat.zero_add _).le
  have hIdRem : SOKw A (WD16 (by omega) qc) Pinp (lReE (by omega)
        (.some (.ite (.fst (.snd .v0)) (idKeyAtomLitE idA) (idKeyAtomLitE idB))))
      (fun _ ik? => SatE (.opt IdKey) (2, 256) ik?) (2 ^ 18) :=
    liftSessReE_some_sessOK
      ((liftSessReE_ite_sessOK hQ0 (idKeyAtomLitE_sessOK hw64 hw192 A qc idA)
        (idKeyAtomLitE_sessOK hw64 hw192 A qc idB)) <~ (Nat.zero_add _).le)
    |>.conseq (fun _ hp => hp) (fun _ _ _ ⟨ik, hik, hs⟩ => by rw [hik]; exact hs) le_rfl
  have hRk0 : SOKw A (WD16 (by omega) qc) Pinp (lReE (by omega) (.fst (.snd (.snd (.snd .v0)))))
      (fun _ rk => SatE BV256 (1, 256) rk) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨_, _, st⟩, _⟩); exact hp₁.2.2.2.2.1
  have hPn0 : SOKw A (WD16 (by omega) qc) Pinp (lReE (by omega)
        (pGet (.fst (.snd (.snd (.fst .v0)))) (.fst (.snd .v0))))
      (fun _ pn => SatE U32 (1, 32) pn) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩
      fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨s, qB, _⟩, _⟩)
        cases qB
        · exact hp₁.2.1.2.2.1.1
        · exact hp₁.2.1.2.2.1.2
  have hParts := liftSessReE_pair_sessOK hQ0
    (liftSessReE_pair_sessOK hVer (liftSessReE_pair_sessOK hIdLoc (liftSessReE_pair_sessOK hIdRem
          (liftSessReE_pair_sessOK hRk0 (liftSessReE_pair_sessOK hPn0 hTail)))))
  have hJoin := liftSessReE_pureOp_sessOK hw64 A qc .ghostStateJoin
    (Q := fun _ gh => GhostSnapWF gh ∧ SatE (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 25, 2 ^ 25) gh)
    (Bp := 2 ^ 34) hParts
    (fun _ parts _ hsat => by
      obtain ⟨hgWF, hvFit, hioW, hfitOp⟩ := ghostJoinEval_wf_and_fits_wide hw64 hw192 hsat
      have hc : (atomicPureOps ℓ Pt).cost .ghostStateJoin = 16 := rfl
      refine ⟨hvFit, hfitOp, ⟨hgWF, sat_ghostSt_of_wf hgWF⟩, ?_⟩
      rw [hc]
      exact (Nat.mul_le_mul_left 1600 (Nat.add_le_add_left hioW 16)).trans (by norm_num))
  exact (liftSessReE_letE_sessOK
    (liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hq hst)) hJoin).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem foldr_afterCorr_len_and_sat {nc : ℕ}
 (stepF : (simRecT ℓ Pt).denote → List (posTy : Ty (sSig)).denote × (compTblTy (ℓ := ℓ) (Pt := Pt)).denote →
 List (posTy : Ty (sSig)).denote × (compTblTy (ℓ := ℓ) (Pt := Pt)).denote)
 (hstep : ∀ r acc, SatE posTy ((), (nc, nc)) r.1 → (∀ p ∈ acc.1, SatE posTy ((), (nc, nc)) p) →
 (stepF r acc).1.length ≤ acc.1.length + 1 ∧
 ∀ p ∈ (stepF r acc).1, SatE posTy ((), (nc, nc)) p) :
    ∀ (xs : List (simRecT ℓ Pt).denote)
      (init : List (posTy : Ty (sSig)).denote × (compTblTy (ℓ := ℓ) (Pt := Pt)).denote),
      (∀ r ∈ xs, SatE posTy ((), (nc, nc)) r.1) →
      (∀ p ∈ init.1, SatE posTy ((), (nc, nc)) p) →
      (xs.foldr stepF init).1.length ≤ init.1.length + xs.length ∧
      ∀ p ∈ (xs.foldr stepF init).1, SatE posTy ((), (nc, nc)) p
  | [], init, _, hinit => ⟨by simp, hinit⟩
  | r :: xs, init, hxs, hinit => by
      obtain ⟨hl, hs⟩ := foldr_afterCorr_len_and_sat stepF hstep xs init
        (fun r' hr' => hxs r' (List.mem_cons_of_mem r hr')) hinit
      obtain ⟨hl1, hs1⟩ := hstep r (xs.foldr stepF init) (hxs r List.mem_cons_self) hs
      exact ⟨by simp only [List.foldr_cons, List.length_cons]; omega, hs1⟩

private theorem ite_cons_pair_len_and_sat {α β : Type} (P : α → Prop) (b : Bool)
    (x : α) (acc : List α × β) (y1 : β) (hx : P x) (hacc : ∀ z ∈ acc.1, P z) :
    (if b = true then (x :: acc.1, y1) else acc).1.length ≤ acc.1.length + 1 ∧
      ∀ z ∈ (if b = true then (x :: acc.1, y1) else acc).1, P z := by
  cases b
  · exact ⟨Nat.le_succ _, hacc⟩
  · refine ⟨le_rfl, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hm
    · exact hx
    · exact hacc z hm

private theorem ite_prop_both {b : Bool} {P Q : Prop} (hp : P) (hq : Q) : (if b = true then P else Q) := by
  cases b
  · exact hq
  · exact hp

omit [SampleableType Pt] in
theorem mAfterCorrFastE_fitsW {j : ℕ}
 (hw64 : 64 ≤ w)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 {Δ : List (Ty (sSig))}
 (sE : Expr (aSessOps) Δ (simMirT ℓ Pt))
 (pE : Expr (aSessOps) Δ .bool)
 (ρ : Env Δ)
 (hsFit : exprFitsW w (sEnc) sE ρ)
 (hpFit : exprFitsW w (sEnc) pE ρ)
 (hmir : SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (sE.eval ρ)) :
    exprFitsW w (sEnc) (mAfterCorrFastE q sE pE) ρ := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hqFits : Fits w q := lt_of_lt_of_le (by omega) h2pow
  have hq10 : Fits w (q + 10) := lt_of_lt_of_le (by omega) h2pow
  have hlcStep : listCap q j + q + 1 ≤ listCap q (j + 1) := by dsimp only [listCap]; rw [Nat.succ_mul]; omega
  have hlcLt64 : listCap q (j + 1) < 2 ^ 64 := by
    dsimp only [listCap]
    have hqlt : q + 4 ≤ 2 ^ 31 := by omega
    have hjm : (j + 1) * (q + 4) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) hqlt
    exact lt_of_le_of_lt (Nat.add_le_add_right hjm 8) (by norm_num)
  let mir := sE.eval ρ
  let ρm := Env.cons (t := Ty.prod (simMirT ℓ Pt) .bool) (mir, pE.eval ρ) ρ
  let stepE : Expr (aSessOps) (simRecT ℓ Pt :: .prod (.list posTy) (compTblTy (ℓ := ℓ) (Pt := Pt)) ::
        .prod (simMirT ℓ Pt) .bool :: Δ)
      (.prod (.list posTy) (compTblTy (ℓ := ℓ) (Pt := Pt))) :=
    .ite (.and (boolEq (posSender (srecPos .v0)) (otherE (.snd .v2)))
        (.not (compTblGetE (.snd .v1) (srecPos .v0))))
      (.pair (.cons (srecPos .v0) (.fst .v1)) (compTblInsertE (.snd .v1) (srecPos .v0)))
      .v1
  let stepF := fun r acc =>
    stepE.eval (.cons r (.cons (t := Ty.prod (.list posTy) (compTblTy (ℓ := ℓ) (Pt := Pt))) acc ρm))
  have hstepF : ∀ r acc, SatE posTy ((), (natCap j, natCap j)) r.1 →
      (∀ p ∈ acc.1, SatE posTy ((), (natCap j, natCap j)) p) →
      (stepF r acc).1.length ≤ acc.1.length + 1 ∧
      ∀ p ∈ (stepF r acc).1, SatE posTy ((), (natCap j, natCap j)) p := by
    intro r acc hr hacc
    dsimp only [stepF, stepE, srecPos, Expr.v0, Expr.v1, Expr.eval, env_get_zero, env_get_succ]
    exact ite_cons_pair_len_and_sat _ _ r.1 acc _ hr hacc
  have hcompTblFit : exprFitsW (O := aSessOps) w (sEnc) (compTblOfListE q (mComp (.fst .v0))) ρm :=
    exprFitsW_of_noOpArithCons (sEnc) hq10 (compTblOfListE q (mComp (.fst .v0)))
      (by
        unfold compTblOfListE compTblEmptyE compTblInsertE eLet pGet pSet mComp posSender posEpoch posIdx
        dsimp only [exprNoOpArithCons]
        refine ⟨Nat.le_add_right q 10, ?_⟩
        repeat' first | refine ⟨?_, ?_⟩ | exact trivial) ρm
  dsimp only [mAfterCorrFastE, eLet]
  refine ⟨⟨hsFit, hpFit⟩, ?_⟩
  change exprFitsW w (sEnc) _ ρm
  refine ⟨⟨hqFits, trivial, ⟨trivial, hcompTblFit⟩, ?_⟩, ?_⟩
  · intro idx r hget
    let initTbl := (compTblOfListE (O' := aSessOps) q (mComp (.fst .v0))).eval ρm
    let accVal := (((mir.2.2.2.2.2.1).take q).drop (idx + 1)).foldr stepF (mir.2.2.2.2.2.2.2.1, initTbl)
    have hsub := foldr_afterCorr_len_and_sat (ℓ := ℓ) (Pt := Pt) stepF hstepF
      (((mir.2.2.2.2.2.1).take q).drop (idx + 1))
      (mir.2.2.2.2.2.2.2.1, initTbl)
      (fun r' hr' => (hmir.2.2.2.2.2.1.2 r' (List.mem_of_mem_take (List.mem_of_mem_drop hr'))).1)
      hmir.2.2.2.2.2.2.2.1.2
    have hdropL : (((mir.2.2.2.2.2.1).take q).drop (idx + 1)).length < q := by
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, _⟩
      have htq : ((mir.2.2.2.2.2.1).take q).length ≤ q := List.length_take_le q _
      rw [List.length_drop]; omega
    have hcompL : mir.2.2.2.2.2.2.2.1.length ≤ listCap q j := hmir.2.2.2.2.2.2.2.1.1
    have haccFit : Fits w (accVal.1.length + 1) := by
      have hsub1 : accVal.1.length ≤
          mir.2.2.2.2.2.2.2.1.length + (((mir.2.2.2.2.2.1).take q).drop (idx + 1)).length :=
        hsub.1
      exact lt_of_le_of_lt (by omega : accVal.1.length + 1 ≤ listCap q (j + 1)) (lt_of_lt_of_le hlcLt64 h2pow)
    dsimp only [exprFitsW]
    refine ⟨⟨exprFitsW_of_noOpArithCons (sEnc) h10 (boolEq (posSender (srecPos .v0)) (otherE (.snd .v2)))
        (by
          unfold boolEq posSender srecPos otherE
          dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _,
      exprFitsW_of_noOpArithCons (sEnc) h10 (compTblGetE (O' := aSessOps) (.snd .v1) (srecPos .v0))
        (by
          unfold compTblGetE eLet pGet posSender posEpoch posIdx srecPos
          dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _⟩, ?_⟩
    exact ite_prop_both
      ⟨⟨trivial, trivial, haccFit⟩, exprFitsW_of_noOpArithCons (sEnc) h10 (compTblInsertE (O' := aSessOps)
            (.snd .v1) (srecPos .v0))
          (by
            unfold compTblInsertE eLet pGet pSet posSender posEpoch posIdx srecPos
            dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _⟩
      trivial
  · have hleaks0 : mir.2.2.2.2.2.2.2.2.2.1.length ≤ listCap q j := hmir.2.2.2.2.2.2.2.2.2.1.1
    have hcorrs0 : mir.2.2.2.2.2.2.2.2.2.2.length ≤ listCap q j := hmir.2.2.2.2.2.2.2.2.2.2.1
    have hleaksL : mir.2.2.2.2.2.2.2.2.2.1.length + 1 < 2 ^ w :=
      lt_of_le_of_lt (by omega : mir.2.2.2.2.2.2.2.2.2.1.length + 1 ≤ listCap q (j + 1))
        (lt_of_lt_of_le hlcLt64 h2pow)
    have hcorrsL : mir.2.2.2.2.2.2.2.2.2.2.length + 1 < 2 ^ w :=
      lt_of_le_of_lt (by omega : mir.2.2.2.2.2.2.2.2.2.2.length + 1 ≤ listCap q (j + 1))
        (lt_of_lt_of_le hlcLt64 h2pow)
    let Γc := Ty.list posTy :: Ty.prod (simMirT ℓ Pt) .bool :: Δ
    let s0' : Expr (aSessOps) Γc (simMirT ℓ Pt) := .fst .v1
    let p0' : Expr (aSessOps) Γc .bool := .snd .v1
    let s1 : Expr (aSessOps) Γc (simMirT ℓ Pt) :=
      mMk (mB s0') (mWin s0') (mEpoch s0') (mIdx s0') (mTL s0')
        (mTrans s0') (mChall s0') .v0 (mMaxAcc s0') (mLeaks s0') (mCorrs s0')
    let s2 : Expr (aSessOps) Γc (simMirT ℓ Pt) := mLeakE s1 (maxN (.fst (mEpoch s0')) (.snd (mEpoch s0')))
    let finalMirE : Expr (aSessOps) Γc (simMirT ℓ Pt) :=
      mMk (mB s2) (mWin s2) (mEpoch s2) (mIdx s2) (mTL s2)
        (mTrans s2) (mChall s2) (mComp s2) (mMaxAcc s2) (mLeaks s2)
        (.cons (.pair p0' (pGet (mEpoch s0') p0')) (mCorrs s2))
    suffices hcompAll : ∀ comp' : List posTy.denote,
        exprFitsW w (sEnc) finalMirE (.cons comp' ρm) from hcompAll _
    intro comp'
    have hs1Fit : exprFitsW w (sEnc) s1 (.cons comp' ρm) :=
      exprFitsW_of_noOpArithCons (sEnc) h10 s1
        (by
          unfold s1 s0' mMk mB mWin mEpoch mIdx mTL mTrans mChall mMaxAcc mLeaks mCorrs
          dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _
    have hmaxFit : exprFitsW w (sEnc) (maxN (.fst (mEpoch s0')) (.snd (mEpoch s0'))) (.cons comp' ρm) :=
      exprFitsW_of_noOpArithCons (sEnc) h10 _
        (by
          unfold s0' maxN CryptoGames.SM.leN mEpoch
          dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _
    have hs2Fit : exprFitsW w (sEnc) s2 (.cons comp' ρm) := by
      dsimp only [s2, mLeakE, eLet, mMk, exprFitsW]
      refine ⟨⟨hs1Fit, hmaxFit⟩, exprFitsW_of_noOpArithCons (sEnc) h10 (maxOptE (mTL (.fst .v0)) (.snd .v0))
          (by
            unfold maxOptE maxN CryptoGames.SM.leN mTL
            dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        ⟨trivial, trivial, hleaksL⟩, trivial⟩
    have hpGetFit : exprFitsW w (sEnc) (pGet (mEpoch s0') p0') (.cons comp' ρm) :=
      exprFitsW_of_noOpArithCons (sEnc) h10 _
        (by
          unfold s0' p0' pGet mEpoch
          dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _
    dsimp only [finalMirE, mMk]
    exact ⟨hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit,
      ⟨⟨trivial, hpGetFit⟩, hs2Fit, hcorrsL⟩⟩

private theorem ite_bool_le {a b M : ℕ} (c : Bool) (ha : a ≤ M) (hb : b ≤ M) :
    (if c = true then a else b) ≤ M := by
  cases c
  · exact hb
  · exact ha

omit [SampleableType Pt] in
theorem mAfterCorrFastE_sat {j : ℕ}
 {Δ : List (Ty (sSig))}
 (sE : Expr (aSessOps) Δ (simMirT ℓ Pt))
 (pE : Expr (aSessOps) Δ .bool)
 (ρ : Env Δ)
 (hmirJ : SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (sE.eval ρ))
 (hmir1 : SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1)) (sE.eval ρ)) :
    SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1))
      ((mAfterCorrFastE q sE pE).eval ρ) := by
  have hlcStep : listCap q j + q + 1 ≤ listCap q (j + 1) := by dsimp only [listCap]; rw [Nat.succ_mul]; omega
  have hfold_sat : ∀ (fn : (simRecT ℓ Pt).denote → List posTy.denote × (compTblTy (ℓ := ℓ) (Pt := Pt)).denote →
        List posTy.denote × (compTblTy (ℓ := ℓ) (Pt := Pt)).denote)
      (tbl0 : (compTblTy (ℓ := ℓ) (Pt := Pt)).denote),
      (∀ r acc, SatE posTy ((), (natCap (j + 1), natCap (j + 1))) r.1 →
        (∀ p ∈ acc.1, SatE posTy ((), (natCap (j + 1), natCap (j + 1))) p) →
        (fn r acc).1.length ≤ acc.1.length + 1 ∧
        ∀ p ∈ (fn r acc).1, SatE posTy ((), (natCap (j + 1), natCap (j + 1))) p) →
      SatE (.list posTy) (listCap q (j + 1), ((), (natCap (j + 1), natCap (j + 1))))
        (List.foldr fn ((sE.eval ρ).2.2.2.2.2.2.2.1, tbl0)
          (List.take q (sE.eval ρ).2.2.2.2.2.1)).1 := by
    intro fn tbl0 hfn
    have hcompOut := foldr_afterCorr_len_and_sat (ℓ := ℓ) (Pt := Pt) fn hfn
      (List.take q (sE.eval ρ).2.2.2.2.2.1) ((sE.eval ρ).2.2.2.2.2.2.2.1, tbl0)
      (fun r hr => (hmir1.2.2.2.2.2.1.2 r (List.mem_of_mem_take hr)).1)
      hmir1.2.2.2.2.2.2.2.1.2
    refine ⟨?_, hcompOut.2⟩
    dsimp only
    have htq : (List.take q (sE.eval ρ).2.2.2.2.2.1).length ≤ q := List.length_take_le q _
    have hc0 : (sE.eval ρ).2.2.2.2.2.2.2.1.length ≤ listCap q j := hmirJ.2.2.2.2.2.2.2.1.1
    have hlen1 : (List.foldr fn ((sE.eval ρ).2.2.2.2.2.2.2.1, tbl0)
        (List.take q (sE.eval ρ).2.2.2.2.2.1)).1.length ≤
        (sE.eval ρ).2.2.2.2.2.2.2.1.length + (List.take q (sE.eval ρ).2.2.2.2.2.1).length :=
      hcompOut.1
    omega
  have he1 : (sE.eval ρ).2.2.1.1 ≤ natCap (j + 1) := hmir1.2.2.1.1
  have he2 : (sE.eval ρ).2.2.1.2 ≤ natCap (j + 1) := hmir1.2.2.1.2
  dsimp only [simMirShp, mAfterCorrFastE, mLeakE, maxOptE, maxN, CryptoGames.SM.leN, pGet, mMk,
    mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp, mMaxAcc, mLeaks, mCorrs, eLet, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
  refine ⟨trivial, trivial, hmir1.2.2.1, hmir1.2.2.2.1, ?_,
    hmir1.2.2.2.2.2.1, hmir1.2.2.2.2.2.2.1, ?_, hmir1.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · dsimp only [Sat]
    cases htl : (sE.eval ρ).2.2.2.2.1 with
    | none => exact ite_bool_le _ he2 he1
    | some x =>
        have hx : x ≤ natCap (j + 1) := by have hs := hmir1.2.2.2.2.1; rw [htl] at hs; exact hs
        exact ite_bool_le _ (ite_bool_le _ he2 he1) hx
  · refine hfold_sat _ _ (fun r acc hr hacc => ?_)
    dsimp only [srecPos, Expr.eval, env_get_zero]
    exact ite_cons_pair_len_and_sat _ _ r.1 acc _ hr hacc
  · have hleaks0 : (sE.eval ρ).2.2.2.2.2.2.2.2.2.1.length ≤ listCap q j :=
      hmirJ.2.2.2.2.2.2.2.2.2.1.1
    refine ⟨by dsimp only; simp only [List.length_cons]; omega, ?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hm
    · dsimp only [Sat]
      cases htl : (sE.eval ρ).2.2.2.2.1 with
      | none => exact ite_bool_le _ he2 he1
      | some x =>
          have hx : x ≤ natCap (j + 1) := by have hs := hmir1.2.2.2.2.1; rw [htl] at hs; exact hs
          exact ite_bool_le _ (ite_bool_le _ he2 he1) hx
    · exact hmir1.2.2.2.2.2.2.2.2.2.1.2 l hm
  · have hcorrs0 : (sE.eval ρ).2.2.2.2.2.2.2.2.2.2.length ≤ listCap q j :=
      hmirJ.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨by dsimp only; simp only [List.length_cons]; omega, ?_⟩
    intro ce hce
    rcases List.mem_cons.mp hce with rfl | hm
    · refine ⟨trivial, ?_⟩
      cases pE.eval ρ
      · exact hmir1.2.2.1.1
      · exact hmir1.2.2.1.2
    · exact hmir1.2.2.2.2.2.2.2.2.2.2.2 ce hm


end AutoVars

end PolyCorrupt

/-! ## §2. Polymorphic Send Helpers (`stepKemFailSendPolyC`, `aeadEncExpr`, `fig8SendStepAtomicE`, `keptSendAtomicE`, `mEpMgmtE`) -/

section PolySend


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "lReC" => liftSessReC C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

theorem bytes2EqLitE_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {x : Expr (aSessOps) Γ (B 2)}
 (b0 b1 : BitVec 8) {Bx : ℕ}
 (hx : SOKw A (WD16 (by omega) qc) P (lReE (by omega) x) (fun _ bs => bs.length ≤ 2) Bx) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (bytes2EqLitE x b0 b1)) (fun _ _ => True)
      (Bx + 2 ^ 25) := by
  have hLit := (bytesLit_poly_sessOK hw64 hw192 A qc 2 [b0, b1] (by decide)
    (show 2 ≤ 64 by decide) (P := P)).conseq
    (Q' := fun _ (bs : Bytes) => bs.length ≤ 2) (fun _ hp => hp)
    (fun _ (bs : Bytes) _ h => by rw [h.1]; exact le_rfl) le_rfl
  exact (bytesEq_poly_sessOK hw64 hw192 A qc 2 2 (by decide) (by decide)
    (L₁ := 2) (L₂ := 2) (by decide) (by decide)
    (liftSessReE_pair_sessOK hx hLit)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (by norm_num : 2 ^ 24 + 2 ^ 20 ≤ 2 ^ 25) Bx)

theorem issue1275ScanStepPolyE_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env (.prod (B 512) (.opt .bool) :: Γ) → Prop}
 (hP : ∀ ρ, P ρ → (envHd ρ).1.length ≤ 512) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) issue1275ScanStepPolyE) (fun _ out => out.1.length ≤ 512)
      (2 ^ 29) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hOpt : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.snd .v0)) (fun _ y => ∀ b, y = some b → True) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ _ _ => trivial
  have hSome : SOKw A (WD16 (by omega) qc)
      (fun ρ' : Env (.bool :: .prod (B 512) (.opt .bool) :: Γ) => P (envTl ρ') ∧ True)
      (lReE (by omega) .v1)
      (fun _ out => out.1.length ≤ 512) (2 ^ 29) :=
    sessOK_poly_pure hw64 h10 trivial fun ρ' hp' _ => by
      rcases ρ' with (_ | ⟨_, _ | ⟨st, tl⟩⟩)
      exact hP (.cons st tl) hp'.1
  have hRem0 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.fst .v0)) (fun _ bs => bs.length ≤ 512) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨st, tl⟩); exact hP (.cons st tl) hp
  have hLen := bytesLen_poly_sessOK hw64 hw192 A qc 512 (by decide) (L := 512) (by norm_num) hRem0
  have hCondLt : SOKw A (WD16 (by omega) qc) P (lReE (by omega)
        (.lt (.nat 1) (sOpPure (.bytesLen 512) (.fst .v0))))
      (fun _ _ => True) (2 ^ 21) := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hLen
    exact SessOK.ret A _ (fun ρ hp hρ => ⟨lt_of_lt_of_le (by norm_num) h2pow, hLen.fits ρ hp hρ⟩)
      (fun _ _ _ => trivial)
      (fun ρ hp hρ => by
        dsimp only [exprWork]; simp only [Nat.zero_add]
        exact (hLen.dyn ρ hp hρ).trans (by norm_num))
  have hFalseLt : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.pair (.fst .v0) (.some (.bool false))))
      (fun _ out => out.1.length ≤ 512) (2 ^ 28 + 2 ^ 27 + 2 ^ 25) :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial⟩ fun ρ hp _ => by
      rcases ρ with (_ | ⟨st, tl⟩); exact hP (.cons st tl) hp
  have hTake2 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 512 2 (by decide) (by decide)
    (L := 512) (by norm_num) hRem0).conseq
    (Q' := fun _ (bs : Bytes) => bs.length ≤ 2) (B' := 2 ^ 24)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  let P1 : Env (B 2 :: .prod (B 512) (.opt .bool) :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ (envHd ρ₁).length ≤ 2
  have hp2 : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) .v0) (fun _ bs => bs.length ≤ 2) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2
  have hCont := (boolOrE_poly_sessOK (bytes2EqLitE_poly_sessOK hw64 hw192 A qc 0x00#8 0x00#8 hp2)
    (bytes2EqLitE_poly_sessOK hw64 hw192 A qc 0xff#8 0xff#8 hp2)).conseq
    (B' := 2 ^ 27) (fun _ hp => hp) (fun _ _ _ _ => trivial) (by norm_num)
  have hFlip := (boolOrE_poly_sessOK (bytes2EqLitE_poly_sessOK hw64 hw192 A qc 0x00#8 0x01#8 hp2)
    (boolOrE_poly_sessOK (bytes2EqLitE_poly_sessOK hw64 hw192 A qc 0x00#8 0x02#8 hp2)
      (bytes2EqLitE_poly_sessOK hw64 hw192 A qc 0xff#8 0xfe#8 hp2))).conseq
    (B' := 2 ^ 28) (fun _ hp => hp) (fun _ _ _ _ => trivial) (by norm_num)
  have hPairDropArg : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.pair (.nat 2) (.fst .v1)))
      (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 512) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨st, tl⟩⟩)
      exact ⟨show 2 < 2 ^ 60 by norm_num, hP (.cons st tl) hp₁.1⟩
  have hDrop2 := (bytesDrop_poly_sessOK hw64 hw192 A qc 512 (by decide) (L := 512) (by norm_num)
    hPairDropArg).conseq (B' := 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hNoneOpt : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.none : Expr (aSessOps) _ (.opt .bool)))
      (fun _ (_ : Option Bool) => True) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  have hRem1 : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.fst .v1)) (fun _ bs => bs.length ≤ 512) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨st, tl⟩⟩)
      exact hP (.cons st tl) hp₁.1
  have hContTrue := (liftSessReE_pair_sessOK hDrop2 hNoneOpt).conseq
    (Q' := fun _ (out : Bytes × Option Bool) => out.1.length ≤ 512) (B' := 2 ^ 28)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hContFalse := (liftSessReE_pair_sessOK hRem1 (liftSessReE_some_sessOK hFlip)).conseq
    (Q' := fun _ (out : Bytes × Option Bool) => out.1.length ≤ 512) (B' := 2 ^ 28)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hIte := liftSessReE_ite_sessOK hCont hContTrue hContFalse
  have hTrueLt := (liftSessReE_letE_sessOK (t := .prod (B 512) (.opt .bool))
    (Qb := fun _ out => out.1.length ≤ 512) hTake2 hIte).conseq
    (B' := 2 ^ 28 + 2 ^ 27 + 2 ^ 25) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hNoneOptTop := (liftSessReE_ite_sessOK hCondLt hTrueLt hFalseLt).conseq
    (B' := 2 ^ 29) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  exact (liftSessReE_caseOpt_sessOK hOpt hNoneOptTop hSome) <~ (Nat.zero_add _).le

theorem swapPairsStep64E_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env (.prod (B 64) (B 64) :: Γ) → Prop}
 (hP : ∀ ρ, P ρ → (envHd ρ).1.length ≤ 64 ∧ (envHd ρ).2.length ≤ 64) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) swapPairsStep64E)
      (fun _ out => out.1.length ≤ 64 ∧ out.2.length ≤ 64)
      (2 ^ 27) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hRem : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.fst .v0)) (fun _ bs => bs.length ≤ 64) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩); exact (hP (.cons p tl) hp).1
  have hAcc : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.snd .v0)) (fun _ bs => bs.length ≤ 64) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩); exact (hP (.cons p tl) hp).2
  have hLen := bytesLen_poly_sessOK hw64 hw192 A qc 64 (by decide) (L := 64) (by norm_num) hRem
  have hCond : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.lt (.nat 1) (sOpPure (.bytesLen 64) (.fst .v0))))
      (fun _ _ => True) (2 ^ 21) := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hLen
    exact SessOK.ret A _ (fun ρ hp hρ => ⟨lt_of_lt_of_le (by norm_num) h2pow, hLen.fits ρ hp hρ⟩)
      (fun _ _ _ => trivial)
      (fun ρ hp hρ => by
        dsimp only [exprWork]; simp only [Nat.zero_add]
        exact (hLen.dyn ρ hp hρ).trans (by norm_num))
  have hFalse : SOKw A (WD16 (by omega) qc) P (lReE (by omega) .v0)
      (fun _ out => out.1.length ≤ 64 ∧ out.2.length ≤ 64) (2 ^ 26 + 2 ^ 25 + 2 ^ 24) :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩); exact hP (.cons p tl) hp
  have hb0 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 64 1 (by decide) (by decide)
    (L := 64) (by norm_num) hRem).conseq (B' := 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1)
    (by norm_num)
  have hDrop1Arg : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.pair (.nat 1) (.fst .v0)))
      (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 64) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩)
      exact ⟨show 1 < 2 ^ 60 by norm_num, (hP (.cons p tl) hp).1⟩
  have hDrop1 := (bytesDrop_poly_sessOK hw64 hw192 A qc 64 (by decide) (L := 64) (by norm_num)
    hDrop1Arg).conseq (B' := 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hb1 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 64 1 (by decide) (by decide)
    (L := 64) (by norm_num) hDrop1).conseq (B' := 2 ^ 25) (fun _ hp => hp) (fun _ _ _ h => h.1)
    (by norm_num)
  have hSwap2 := (bytesCat_poly_sessOK hw64 hw192 A qc 1 1 (by decide) (by decide)
    (L₁ := 1) (L₂ := 1) (by decide) (by decide) (liftSessReE_pair_sessOK hb1 hb0)).conseq
    (B' := 2 ^ 26) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hDrop2Arg : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.pair (.nat 2) (.fst .v0)))
      (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 64) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩)
      exact ⟨show 2 < 2 ^ 60 by norm_num, (hP (.cons p tl) hp).1⟩
  have hRem' := (bytesDrop_poly_sessOK hw64 hw192 A qc 64 (by decide) (L := 64) (by norm_num)
    hDrop2Arg).conseq (B' := 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hCatAcc := (bytesCat_poly_sessOK hw64 hw192 A qc 64 2 (by decide) (by decide)
    (L₁ := 64) (L₂ := 2) (by decide) (by decide) (liftSessReE_pair_sessOK hAcc hSwap2)).conseq
    (B' := 2 ^ 26 + 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hAcc' := (bytesTakeK_poly_sessOK hw64 hw192 A qc 66 64 (by decide) (by decide)
    (L := 66) (by norm_num) hCatAcc).conseq
    (Q' := fun _ (bs : Bytes) => bs.length ≤ 64) (B' := 2 ^ 26 + 2 ^ 25)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hTrue := (liftSessReE_pair_sessOK hRem' hAcc').conseq
    (B' := 2 ^ 26 + 2 ^ 25 + 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  exact (liftSessReE_ite_sessOK hCond hTrue hFalse).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

theorem swapChunk64StepC_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env (.prod (B 2048) (B 2048) :: Γ) → Prop}
 (hP : ∀ ρ, P ρ → (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048) :
    SOKw A (WD16 (by omega) qc) P
      (lReC (by
          omega) (swapChunk64StepC (I := withAtomicSmp I)
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam)))
      (fun _ out => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048)
      (2 ^ 33) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have h64 : Fits w 64 := lt_of_lt_of_le (by norm_num) h2pow
  have h32 : Fits w 32 := lt_of_lt_of_le (by norm_num) h2pow
  have hRem : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.fst .v0)) (fun _ bs => bs.length ≤ 2048) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩); exact (hP (.cons p tl) hp).1
  have hLen := bytesLen_poly_sessOK hw64 hw192 A qc 2048 (by decide) (L := 2048) (by norm_num) hRem
  have hCond : SOKw A (WD16 (by omega) qc) P (lReE (by omega)
        (.lt (.nat 63) (sOpPure (.bytesLen 2048) (.fst .v0))))
      (fun _ _ => True) (2 ^ 22) := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hLen
    exact SessOK.ret A _ (fun ρ hp hρ => ⟨lt_of_lt_of_le (by norm_num) h2pow, hLen.fits ρ hp hρ⟩)
      (fun _ _ _ => trivial)
      (fun ρ hp hρ => by
        dsimp only [exprWork]; simp only [Nat.zero_add]
        exact (hLen.dyn ρ hp hρ).trans (by norm_num))
  have hFalse : SOKw A (WD16 (by omega) qc) P (lReE (by omega) .v0)
      (fun _ out => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048) (2 ^ 32 + 2 ^ 28) :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩); exact hP (.cons p tl) hp
  have hTrue : SOKw A (WD16 (by
            omega) qc) P (lReC (by omega) (.bind (.iter 32
            (.pair (sOpPure (.bytesTakeK 2048 64) (.fst .v0)) (sOpPure (.bytesLit 64 []) .unit))
            (.ret swapPairsStep64E))
          (.ret (.pair (sOpPure (.bytesDrop 2048) (.pair (.nat 64) (.fst .v1))) (sOpPure (.bytesTakeK 2112 2048)
                (sOpPure (.bytesCat 2048 64) (.pair (.snd .v1) (.snd .v0))))))))
      (fun _ out => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048) (2 ^ 32 + 2 ^ 28) := by
    rw [liftSessReC_bind, liftSessReC_iter_qFree C K Dh encPt encT decT lam I (by omega) 32 _ _ rfl]
    have hTake64 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2048 64 (by decide) (by decide)
      (L := 2048) (by norm_num) hRem).conseq (B' := 2 ^ 25)
      (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
    have hLitNil := (bytesLit_poly_sessOK hw64 hw192 A qc 64 [] (by decide)
      (show 0 ≤ 64 by decide) (P := P)).conseq
      (Q' := fun _ (bs : Bytes) => bs.length ≤ 64) (fun _ hp => hp)
      (fun _ (bs : Bytes) _ h => by rw [h.1]; decide) le_rfl
    have hInit := (liftSessReE_pair_sessOK hTake64 hLitNil).conseq
      (B' := 2 ^ 26) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hInit
    have hIter : SOKw A (WD16 (by omega) qc) P (.iter 32 _ (lReE (by omega) swapPairsStep64E))
        (fun _ out => out.1.length ≤ 64 ∧ out.2.length ≤ 64)
        (2 ^ 26 + 32 * 2 ^ 27) :=
      SessOK.iter 32 _ _ (fun _ _ (out : Bytes × Bytes) => out.1.length ≤ 64 ∧ out.2.length ≤ 64) h32
        (fun ρ hp hρ => ⟨hInit.fits ρ hp hρ, hInit.dyn ρ hp hρ, hInit.post ρ hp hρ _ (pure_mem_gsupp_poly _)⟩)
        (fun _ _ => swapPairsStep64E_poly_sessOK hw64 hw192 A qc fun _ hp' => hp'.2)
    let P1 : Env (.prod (B 64) (B 64) :: .prod (B 2048) (B 2048) :: Γ) → Prop :=
      fun ρ₁ => P (envTl ρ₁) ∧ ((envHd ρ₁).1.length ≤ 64 ∧ (envHd ρ₁).2.length ≤ 64)
    have hDrop64Arg : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.pair (.nat 64) (.fst .v1)))
        (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2048) 0 :=
      sessOK_poly_pureB hw64 h64 rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨p, tl⟩⟩)
        exact ⟨show 64 < 2 ^ 60 by norm_num, (hP (.cons p tl) hp₁.1).1⟩
    have hRem' := (bytesDrop_poly_sessOK hw64 hw192 A qc 2048 (by decide) (L := 2048) (by norm_num)
      hDrop64Arg).conseq (B' := 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
    have hAcc1 : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.snd .v1)) (fun _ bs => bs.length ≤ 2048) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨p, tl⟩⟩); exact (hP (.cons p tl) hp₁.1).2
    have hChunkOut : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.snd .v0)) (fun _ bs => bs.length ≤ 64) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2
    have hCatAcc := (bytesCat_poly_sessOK hw64 hw192 A qc 2048 64 (by decide) (by decide)
      (L₁ := 2048) (L₂ := 64) (by decide) (by decide)
      (liftSessReE_pair_sessOK hAcc1 hChunkOut)).conseq
      (B' := 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
    have hAcc' := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2112 2048 (by decide) (by decide)
      (L := 2112) (by norm_num) hCatAcc).conseq
      (Q' := fun _ (bs : Bytes) => bs.length ≤ 2048) (B' := 2 ^ 26)
      (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
    have hTail := (liftSessReE_pair_sessOK hRem' hAcc').conseq
      (B' := 2 ^ 27) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
    exact (SessOK.bind hIter hTail).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)
  dsimp only [swapChunk64StepC]
  exact (liftSessReC_ite_sessOK hCond hTrue hFalse).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

theorem issue1275FixEsPolyC_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {esE : Expr (aSessOps) Γ (B 2080)} {Bes : ℕ}
 (hes : SOKw A (WD16 (by omega) qc) P (lReE (by omega) esE)
 (fun _ bs => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) bs) Bes) :
    SOKw A (WD16 (by omega) qc) P
      (lReC (by
          omega) (issue1275FixEsPolyC (I := withAtomicSmp I)
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) esE))
      (fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (Bes + 2 ^ 39) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h2048 : Fits w 2048 := lt_of_lt_of_le (by norm_num) h2pow
  have h256 : Fits w 256 := lt_of_lt_of_le (by norm_num) h2pow
  have h32 : Fits w 32 := lt_of_lt_of_le (by norm_num) h2pow
  have hCapGe : 9 * 2080 + 1 ≤ outerPrimCap ℓ := by
    dsimp only [outerPrimCap]
    exact le_trans (by norm_num : 9 * 2080 + 1 ≤ 2 ^ 23) (Nat.le_add_left _ _)
  have hPrimLen : ∀ bs : Bytes, SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) bs →
      bs.length ≤ 2 ^ 22 := fun bs hbs => by
    have h1 := bytes_len_le_of_sat (m := 2080) hbs
    have hop : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
      dsimp only [outerPrimCap]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
    have hdiv : (outerPrimCap ℓ - 1) / 9 ≤ 2 ^ 22 :=
      (Nat.div_le_div_right (Nat.sub_le_sub_right hop 1)).trans (by norm_num)
    exact h1.trans hdiv
  dsimp only [issue1275FixEsPolyC]
  rw [liftSessReC_bind]
  let P1 : Env (B 2080 :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) (envHd ρ₁)
  have hDrop1536Arg : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.pair (.nat 1536) .v0))
      (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2 ^ 22) 0 :=
    sessOK_poly_pureB hw64 h2048 rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨es, _⟩)
      exact ⟨show 1536 < 2 ^ 60 by norm_num, hPrimLen es hp₁.2⟩
  have hDrop1536 := (bytesDrop_poly_sessOK hw64 hw192 A qc 2080 (by decide) (L := 2 ^ 22)
    (by norm_num) hDrop1536Arg).conseq (B' := 2 ^ 34) (fun _ hp => hp) (fun _ _ _ h => h.1)
    (by norm_num)
  have hErrSlice := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2080 512 (by decide) (by decide)
    (L := 2 ^ 22) (by norm_num) hDrop1536).conseq (B' := 2 ^ 35)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hNoneB : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.none : Expr (aSessOps) _ (.opt .bool)))
      (fun _ (_ : Option Bool) => True) 0 :=
    sessOK_poly_pure hw64 h2048 trivial fun _ _ _ => trivial
  have hInitScan := (liftSessReE_pair_sessOK hErrSlice hNoneB).conseq
    (Q' := fun _ (out : Bytes × Option Bool) => out.1.length ≤ 512) (B' := 2 ^ 35)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (Nat.add_zero _).le
  rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hInitScan
  rw [liftSessReC_bind, liftSessReC_iter_qFree C K Dh encPt encT decT lam I (by omega) 256 _ _ rfl]
  have hScanIter : SOKw A (WD16 (by omega) qc) P1 (.iter 256 _ (lReE (by omega) issue1275ScanStepPolyE))
      (fun _ out => out.1.length ≤ 512)
      (2 ^ 35 + 256 * 2 ^ 29) :=
    SessOK.iter 256 _ _ (fun _ _ (out : Bytes × Option Bool) => out.1.length ≤ 512) h256
      (fun ρ₁ hp₁ hρ₁ => ⟨hInitScan.fits ρ₁ hp₁ hρ₁, hInitScan.dyn ρ₁ hp₁ hρ₁,
        hInitScan.post ρ₁ hp₁ hρ₁ _ (pure_mem_gsupp_poly _)⟩)
      (fun _ _ => issue1275ScanStepPolyE_poly_sessOK hw64 hw192 A qc fun _ hp' => hp'.2)
  let P2 : Env (.prod (B 512) (.opt .bool) :: B 2080 :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ (envHd ρ₂).1.length ≤ 512
  have hNeedsFlip : SOKw A (WD16 (by omega) qc) P2 (lReE (by omega) (.caseOpt (.snd .v0) (.bool false) .v0))
      (fun _ _ => True) 0 :=
    sessOK_poly_pureB hw64 h2048 rfl fun _ _ _ => trivial
  have hNoFlip : SOKw A (WD16 (by omega) qc) P2 (lReE (by omega) .v1)
      (fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (2 ^ 38 + 2 ^ 36 + 2 ^ 34) :=
    sessOK_poly_pure hw64 h2048 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨es, _⟩⟩); exact hp₂.1.2
  have hFlipBr : SOKw A (WD16 (by
            omega) qc) P2 (lReC (by omega) (.bind (.iter 32
            (.pair (sOpPure (.bytesTakeK 2080 2048) .v1) (sOpPure (.bytesLit 2048 []) .unit))
            (swapChunk64StepC (I := withAtomicSmp I) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam)))
          (.ret (sOpPure (.bytesCat 2048 32) (.pair (.snd .v0)
              (sOpPure (.bytesTakeK 2080 32) (sOpPure (.bytesDrop 2080) (.pair (.nat 2048) .v2))))))))
      (fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (2 ^ 38 + 2 ^ 36 + 2 ^ 34) := by
    rw [liftSessReC_bind, liftSessReC_iter_qFree C K Dh encPt encT decT lam I (by omega) 32 _ _ rfl]
    have hEs1 : SOKw A (WD16 (by omega) qc) P2 (lReE (by omega) .v1) (fun _ bs => bs.length ≤ 2 ^ 22) 0 :=
      sessOK_poly_pure hw64 h2048 trivial fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨es, _⟩⟩); exact hPrimLen es hp₂.1.2
    have hTake2048 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2080 2048 (by decide) (by decide)
      (L := 2 ^ 22) (by norm_num) hEs1).conseq (B' := 2 ^ 33)
      (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
    have hLitNil := (bytesLit_poly_sessOK hw64 hw192 A qc 2048 [] (by decide)
      (show 0 ≤ 64 by decide) (P := P2)).conseq
      (Q' := fun _ (bs : Bytes) => bs.length ≤ 2048) (fun _ hp => hp)
      (fun _ (bs : Bytes) _ h => by rw [h.1]; decide) le_rfl
    have hInitSwap := (liftSessReE_pair_sessOK hTake2048 hLitNil).conseq
      (B' := 2 ^ 34) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hInitSwap
    have hSwapIter : SOKw A (WD16 (by
            omega) qc) P2 (.iter 32 _ (lReC (by omega)
            (swapChunk64StepC (I := withAtomicSmp I) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam))))
        (fun _ out => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048)
        (2 ^ 34 + 32 * 2 ^ 33) :=
      SessOK.iter 32 _ _ (fun _ _ (out : Bytes × Bytes) => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048) h32
        (fun ρ₂ hp₂ hρ₂ => ⟨hInitSwap.fits ρ₂ hp₂ hρ₂, hInitSwap.dyn ρ₂ hp₂ hρ₂,
          hInitSwap.post ρ₂ hp₂ hρ₂ _ (pure_mem_gsupp_poly _)⟩)
        (fun _ _ => swapChunk64StepC_poly_sessOK hw64 hw192 A qc fun _ hp' => hp'.2)
    let P3 : Env (.prod (B 2048) (B 2048) :: .prod (B 512) (.opt .bool) :: B 2080 :: Γ) → Prop :=
      fun ρ₃ => P2 (envTl ρ₃) ∧ ((envHd ρ₃).1.length ≤ 2048 ∧ (envHd ρ₃).2.length ≤ 2048)
    have hAccOut : SOKw A (WD16 (by omega) qc) P3 (lReE (by omega) (.snd .v0)) (fun _ bs => bs.length ≤ 2048) 0 :=
      sessOK_poly_pure hw64 h2048 trivial fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨_, _⟩); exact hp₃.2.2
    have hDrop2048Arg : SOKw A (WD16 (by omega) qc) P3 (lReE (by omega) (.pair (.nat 2048) .v2))
        (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2 ^ 22) 0 :=
      sessOK_poly_pureB hw64 h2048 rfl fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨es, tl⟩⟩⟩)
        exact ⟨show 2048 < 2 ^ 60 by norm_num, hPrimLen es hp₃.1.1.2⟩
    have hDrop2048 := (bytesDrop_poly_sessOK hw64 hw192 A qc 2080 (by decide) (L := 2 ^ 22)
      (by norm_num) hDrop2048Arg).conseq (B' := 2 ^ 34) (fun _ hp => hp) (fun _ _ _ h => h.1)
      (by norm_num)
    have hTail32 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2080 32 (by decide) (by decide)
      (L := 2 ^ 22) (by norm_num) hDrop2048).conseq (B' := 2 ^ 35)
      (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
    have hCatFinal := (bytesCat_poly_sessOK hw64 hw192 A qc 2048 32 (by decide) (by decide)
      (L₁ := 2048) (L₂ := 32) (by decide) (by decide)
      (liftSessReE_pair_sessOK hAccOut hTail32)).conseq
      (Q' := fun _ (out : Bytes) =>
        SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (B' := 2 ^ 36)
      (fun _ hp => hp)
      (fun _ (out : Bytes) _ h => by
        have hlen2080 : out.length ≤ 2080 := h.1
        have hblk : (out.length + 2079) / 2080 ≤ outerPrimCap ℓ / 9 + 1 := by
          have hle1 : (out.length + 2079) / 2080 ≤ 1 :=
            Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2080)).mpr (by omega))
          exact hle1.trans (Nat.le_add_left 1 _)
        have henc : (sEnc (.bytes 2080) out).length ≤ outerPrimCap ℓ := by
          rw [aEnc_bytes_length]
          exact (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hlen2080) 1).trans hCapGe
        exact ⟨hblk, henc⟩)
      (by norm_num)
    exact (SessOK.bind hSwapIter hCatFinal).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)
  have hIteFlip := liftSessReC_ite_sessOK hNeedsFlip hFlipBr hNoFlip
  have hBindScan := SessOK.bind (b := B 2080)
    (Qb := fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
    hScanIter hIteFlip
  exact (SessOK.bind (b := B 2080)
    (Qb := fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
    hes hBindScan) <~
    (by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left
        (by norm_num : (2 ^ 35 + 256 * 2 ^ 29) + (0 + (2 ^ 38 + 2 ^ 36 + 2 ^ 34)) ≤ 2 ^ 39) Bes)

theorem encRandBvAtomicE_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {rqE : Expr (aSessOps) Γ BV512} {Br : ℕ}
 (hrq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) rqE) (fun _ _ => True) Br) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (encRandBvAtomicE rqE)) (fun _ kv => SatE BV256 (1, 256) kv)
      (Br + 2 ^ 25) := by
  have h1 := (bv512ToBytes64_poly_sessOK hw64 hw192 A qc hrq).conseq
    (Q' := fun _ (bs : Bytes) => bs.length ≤ 64) (fun _ hp => hp)
    (fun _ (bs : Bytes) _ h => h.1.le) le_rfl
  have h2 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 64 32 (by decide) (by decide)
    (L := 64) (by norm_num) h1).conseq (fun _ hp => hp) (fun _ _ _ h => h.1) le_rfl
  exact (bytesToBv256_poly_sessOK hw64 hw192 A qc h2) <~
    (by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact Nat.add_le_add_left
        (by norm_num : 131072 + (1600 * (8400 + 64) + 65536) ≤ 2 ^ 25) Br)

theorem isTagByteV1E_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (b0 : BitVec 8)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {v1E : Expr (aSessOps) Γ (B 32)} {Bv : ℕ}
 (hv1 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) v1E)
 (fun _ bs => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) bs) Bv) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by
          omega) (sOpPure (.bytesEq 1 1)
          (.pair (sOpPure (.bytesTakeK 32 1) v1E) (sOpPure (.bytesLit 1 [b0]) .unit))))
      (fun _ _ => True)
      (Bv + 2 ^ 34) := by
  have hvLen : SOKw A (WD16 (by omega) qc) P (lReE (by omega) v1E) (fun _ (bs : Bytes) => bs.length ≤ 2 ^ 22) Bv :=
    hv1.conseq (fun _ hp => hp) (fun _ (bs : Bytes) _ hbs => by
      have h1 := bytes_len_le_of_sat (m := 32) hbs
      have hop : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
        dsimp only [outerPrimCap]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
      exact h1.trans ((Nat.div_le_div_right (Nat.sub_le_sub_right hop 1)).trans (by norm_num)))
      le_rfl
  have hTake1 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 32 1 (by decide) (by decide)
    (L := 2 ^ 22) (by norm_num) hvLen).conseq (fun _ hp => hp) (fun _ _ _ h => h.1) le_rfl
  have hLit1 := (bytesLit_poly_sessOK hw64 hw192 A qc 1 [b0] (by decide) (show 1 ≤ 64 by decide) (P := P)).conseq
    (Q' := fun _ (bs : Bytes) => bs.length ≤ 1) (fun _ hp => hp)
    (fun _ (bs : Bytes) _ h => by rw [h.1]; exact le_rfl) le_rfl
  exact (bytesEq_poly_sessOK hw64 hw192 A qc 1 1 (by decide) (by decide)
    (L₁ := 1) (L₂ := 1) (by decide) (by decide)
    (liftSessReE_pair_sessOK hTake1 hLit1)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact Nat.add_le_add_left
        (by norm_num : 1600 * (8400 + 2 ^ 22) + (2 ^ 24 + 2 ^ 20) ≤ 2 ^ 34) Bv)

/-- Parametric `SessOK` engine for `honestExchangeFails*C` over any `fixEsC` subroutine. -/
theorem honestExchangeFails_gen_sessOK
 [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 (seedE : Expr (aSessOps) Γ BV512)
 (randE : Expr (aSessOps) Γ BV256)
 {Bs Br Bfix : ℕ}
 (hseed : SOKw A (WD16 (by omega) qc) P (lReE (by omega) seedE) (fun _ s => SatE BV512 (2, 512) s) Bs)
 (hrand : SOKw A (WD16 (by omega) qc) P (lReE (by omega) randE) (fun _ r => SatE BV256 (1, 256) r) Br)
 (fixEsC : Comp (aSessOps) (withAtomicSmp I) (.prod (B 960) (.prod (B 2080) BV256) ::
 .prod (.prod (B 64) (.prod (B 1152) (B 2400))) BV256 :: Γ) (B 2080))
 (hFixEs : ∀ {P1 : Env (.prod (B 960) (.prod (B 2080) BV256) ::
 .prod (.prod (B 64) (.prod (B 1152) (B 2400))) BV256 :: Γ) → Prop},
 (∀ ρ₁, P1 ρ₁ → SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) (envHd ρ₁).2.1) →
 SOKw A (WD16 (by omega) qc) P1
 (lReC (by omega) fixEsC)
 (fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out) Bfix) :
    SOKw A (WD16 (by omega) qc) P
      (lReC (by
          omega) (.bind (.ret (.pair (sessSpqrKemOp .kem768FromSeed seedE) randE))
          (.caseOpt (sessSpqrKemOp .kem768Encaps1 (.pair (.fst (.fst .v0)) (.snd .v0))) (.ret (.bool true))
            (.ite (.not (sessSpqrKemOp .kem768ValidPk (.pair (.fst (.fst .v1)) (.fst (.snd (.fst .v1))))))
              (.ret (.bool true))
              (.bind fixEsC (.ret (.caseOpt (sessSpqrKemOp .kem768Encaps2 (.pair .v0 (.fst (.snd (.fst .v2)))))
                  (.bool true)
                  (.caseOpt (sessSpqrKemOp .kem768Decaps (.pair (.snd (.snd (.fst .v3))) (.pair (.fst .v2) .v0)))
                    (.bool true)
                    (.not (sOpPure .bv256Eq (.pair .v0 (.snd (.snd .v3)))))))))))))
      (fun _ _ => True)
      (Bs + Br + (Bfix + 2 ^ 37 + 2 ^ 36)) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  have hDomLe : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
    dsimp only [outerPrimCap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
  let keysT : Ty (sSig) := .prod (B 64) (.prod (B 1152) (B 2400))
  have hFromSeed := (liftSessReE_spqrOp_nonAdd_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite
    .kem768FromSeed rfl (2, 512) (D := 512) le_rfl hseed).conseq
    (Q' := fun _ k => SatE keysT (pqShp, (pqShp, pqShp)) k)
    (B' := Bs + 2 ^ 35) (fun _ hp => hp) (fun _ _ _ h => h)
    (Nat.add_le_add_left (by norm_num) Bs)
  rw [liftSessReC_bind]
  let pair0T : Ty (sSig) := .prod keysT BV256
  let P0 : Env (pair0T :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ (SatE keysT (pqShp, (pqShp, pqShp)) (envHd ρ₀).1 ∧ SatE BV256 (1, 256) (envHd ρ₀).2)
  have hHdr1 : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) (.fst (.fst .v0)))
      (fun _ hdr => SatE (B 64) pqShp hdr) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.1.1
  have hRand1 : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) (.snd .v0)) (fun _ r => SatE BV256 (1, 256) r) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2
  have hEnc1 := (liftSessReE_spqrOp_nonAdd_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite
    .kem768Encaps1 rfl (pqShp, (1, 256)) (D := (18 * 10 ^ 6 + 2 ^ 23) + 256)
    (Nat.add_le_add_right hDomLe 256) (liftSessReE_pair_sessOK hHdr1 hRand1)).conseq
    (Q' := fun _ y => ∀ x, y = some x → SatE (.prod (B 960) (.prod (B 2080) BV256)) (pqShp, (pqShp, (1, 256))) x)
    (B' := 2 ^ 35)
    (fun _ hp => hp) (fun _ y _ h x hx => by have hs := h; rw [hx] at hs; exact hs)
    (by norm_num)
  have hTrueRet0 : ∀ {Δ : List (Ty (sSig))} {Q0 : Env Δ → Prop} (B0 : ℕ), SOKw A (WD16 (by omega) qc) Q0
        (lReE (by omega) (.bool true))
        (fun _ _ => True) B0 := fun B0 =>
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  let enc1T : Ty (sSig) := .prod (B 960) (.prod (B 2080) BV256)
  let P1 : Env (enc1T :: pair0T :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ SatE enc1T (pqShp, (pqShp, (1, 256))) (envHd ρ₁)
  have hHdr2 : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.fst (.fst .v1)))
      (fun _ hdr => SatE (B 64) pqShp hdr) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.1.1
  have hEk2 : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.fst (.snd (.fst .v1))))
      (fun _ ek => SatE (B 1152) pqShp ek) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.1.2.1
  have hValidPk := (liftSessReE_spqrOp_nonAdd_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite
    .kem768ValidPk rfl (pqShp, pqShp) (D := (18 * 10 ^ 6 + 2 ^ 23) + (18 * 10 ^ 6 + 2 ^ 23))
    (Nat.add_le_add hDomLe hDomLe) (liftSessReE_pair_sessOK hHdr2 hEk2)).conseq
    (Q' := fun _ _ => True) (B' := 2 ^ 35 + 2 ^ 32)
    (fun _ hp => hp) (fun _ _ _ _ => trivial) (by norm_num)
  have hNotValidPk := liftSessReE_not_sessOK (Q := fun _ _ => True) hValidPk
  have hFixEs' := (hFixEs (P1 := P1) (fun _ hp₁ => hp₁.2.2.1)).conseq (Q' := fun _ out => SatE (B 2080) pqShp out)
    (fun _ hp => hp) (fun _ _ _ h => h) le_rfl
  let P2 : Env (B 2080 :: enc1T :: pair0T :: Γ) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ SatE (B 2080) pqShp (envHd ρ₂)
  have hEsFixed : SOKw A (WD16 (by omega) qc) P2 (lReE (by omega) .v0) (fun _ es => SatE (B 2080) pqShp es) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2
  have hEk3 : SOKw A (WD16 (by omega) qc) P2 (lReE (by omega) (.fst (.snd (.fst .v2))))
      (fun _ ek => SatE (B 1152) pqShp ek) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hp₂.1.1.2.1.2.1
  have hEnc2 := (liftSessReE_spqrOp_nonAdd_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite
    .kem768Encaps2 rfl (pqShp, pqShp) (D := (18 * 10 ^ 6 + 2 ^ 23) + (18 * 10 ^ 6 + 2 ^ 23))
    (Nat.add_le_add hDomLe hDomLe) (liftSessReE_pair_sessOK hEsFixed hEk3)).conseq
    (Q' := fun _ y => ∀ ct2, y = some ct2 → SatE (B 128) pqShp ct2)
    (B' := 2 ^ 35 + 2 ^ 32)
    (fun _ hp => hp) (fun _ y _ h ct2 hct2 => by have hs := h; rw [hct2] at hs; exact hs)
    (by norm_num)
  let P3 : Env (B 128 :: B 2080 :: enc1T :: pair0T :: Γ) → Prop := fun ρ₃ =>
    P2 (envTl ρ₃) ∧ SatE (B 128) pqShp (envHd ρ₃)
  have hDk3 : SOKw A (WD16 (by omega) qc) P3 (lReE (by omega) (.snd (.snd (.fst .v3))))
      (fun _ dk => SatE (B 2400) pqShp dk) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); exact hp₃.1.1.1.2.1.2.2
  have hCt1_3 : SOKw A (WD16 (by omega) qc) P3 (lReE (by omega) (.fst .v2))
      (fun _ ct1 => SatE (B 960) pqShp ct1) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hp₃.1.1.2.1
  have hCt2_3 : SOKw A (WD16 (by omega) qc) P3 (lReE (by omega) .v0) (fun _ ct2 => SatE (B 128) pqShp ct2) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨_, _⟩); exact hp₃.2
  have hDec := (liftSessReE_spqrOp_nonAdd_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite
    .kem768Decaps rfl (pqShp, (pqShp, pqShp))
    (D := (18 * 10 ^ 6 + 2 ^ 23) + ((18 * 10 ^ 6 + 2 ^ 23) + (18 * 10 ^ 6 + 2 ^ 23)))
    (Nat.add_le_add hDomLe (Nat.add_le_add hDomLe hDomLe))
    (liftSessReE_pair_sessOK hDk3 (liftSessReE_pair_sessOK hCt1_3 hCt2_3))).conseq
    (Q' := fun _ y => ∀ ss, y = some ss → True)
    (B' := 2 ^ 35 + 2 ^ 32)
    (fun _ hp => hp) (fun _ _ _ _ _ _ => trivial) (by norm_num)
  let P4 : Env (BV256 :: B 128 :: B 2080 :: enc1T :: pair0T :: Γ) → Prop := fun ρ₄ => P3 (envTl ρ₄) ∧ True
  have hEqArgs : SOKw A (WD16 (by omega) qc) P4 (lReE (by omega) (.pair .v0 (.snd (.snd .v3))))
      (fun _ _ => True) 0 :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial⟩ fun _ _ _ => trivial
  have hNotBvEq := (liftSessReE_not_sessOK (Q := fun _ _ => True)
    (bv256Eq_poly_sessOK hw64 hw192 A qc hEqArgs)).conseq
    (B' := 16384) (fun _ hp => hp) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hInnerRet := (liftSessReE_caseOpt_sessOK hEnc2 (hTrueRet0 (2 ^ 35 + 2 ^ 32 + 16384))
    (liftSessReE_caseOpt_sessOK hDec (hTrueRet0 16384) hNotBvEq)).conseq
    (B' := 2 ^ 36 + 2 ^ 34) (fun _ hp => hp) (fun _ _ _ _ => trivial) (by norm_num)
  have hAfterFix : SOKw A (WD16 (by
          omega) qc) P1 (lReC (by omega) (.bind fixEsC
          (.ret (.caseOpt (sessSpqrKemOp .kem768Encaps2 (.pair .v0 (.fst (.snd (.fst .v2))))) (.bool true)
            (.caseOpt (sessSpqrKemOp .kem768Decaps (.pair (.snd (.snd (.fst .v3))) (.pair (.fst .v2) .v0)))
              (.bool true)
              (.not (sOpPure .bv256Eq (.pair .v0 (.snd (.snd .v3))))))))))
      (fun _ _ => True) (Bfix + (2 ^ 36 + 2 ^ 34)) := by
    rw [liftSessReC_bind]
    exact SessOK.bind (Qb := fun _ _ => True) hFixEs' hInnerRet
  have hAfterEnc1 := liftSessReC_ite_sessOK (Q := fun _ _ => True)
    hNotValidPk (hTrueRet0 (Bfix + (2 ^ 36 + 2 ^ 34))) hAfterFix
  have hBody0 := liftSessReC_caseOpt_sessOK (Q := fun _ _ => True) hEnc1
    (hTrueRet0 ((2 ^ 35 + 2 ^ 32) + (Bfix + (2 ^ 36 + 2 ^ 34)))) hAfterEnc1
  exact (SessOK.bind (Qb := fun _ _ => True) (liftSessReE_pair_sessOK hFromSeed hrand) hBody0) <~T
    (by
      calc (Bs + 2 ^ 35 + Br) + (2 ^ 35 + ((2 ^ 35 + 2 ^ 32) + (Bfix + (2 ^ 36 + 2 ^ 34))))
          = Bs + Br + (Bfix + (2 ^ 35 + 2 ^ 35 + (2 ^ 35 + 2 ^ 32) + (2 ^ 36 + 2 ^ 34))) := by ac_rfl
        _ ≤ Bs + Br + (Bfix + 2 ^ 37 + 2 ^ 36) := by
          rw [Nat.add_assoc (Bfix)]
          exact Nat.add_le_add_left (Nat.add_le_add_left (by norm_num) Bfix) (Bs + Br))

/-- Public `SessOK` certificate for `honestExchangeFailsPolyC` (`≤ Bs + Br + 2 ^ 40`),
reused in both `OuterDFSimDFSOKSend` and `OuterDFSimDFSOKRecv`. -/
theorem honestExchangeFailsPolyC_poly_sessOK
 [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 (seedE : Expr (aSessOps) Γ BV512)
 (randE : Expr (aSessOps) Γ BV256)
 {Bs Br : ℕ}
 (hseed : SOKw A (WD16 (by omega) qc) P (lReE (by omega) seedE) (fun _ s => SatE BV512 (2, 512) s) Bs)
 (hrand : SOKw A (WD16 (by omega) qc) P (lReE (by omega) randE) (fun _ r => SatE BV256 (1, 256) r) Br) :
    SOKw A (WD16 (by omega) qc) P
      (lReC (by
          omega) (honestExchangeFailsPolyC (I := withAtomicSmp I)
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) seedE randE))
      (fun _ _ => True)
      (Bs + Br + 2 ^ 40) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [honestExchangeFailsPolyC]
  exact (honestExchangeFails_gen_sessOK hw64 hw192 hPt hℓ A qc hSuite seedE randE hseed hrand
    (issue1275FixEsPolyC (I := withAtomicSmp I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (.fst (.snd .v0)))
    (Bfix := 2 ^ 39)
    (fun hP1 => (issue1275FixEsPolyC_poly_sessOK hw64 hw192 hℓ A qc
      (sessOK_poly_pureB (e := .fst (.snd .v0)) hw64 h10 rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _⟩); exact hP1 _ hp₁)) <~ (Nat.zero_add _).le)) <~T
    (Nat.add_le_add_left (by norm_num : 2 ^ 39 + 2 ^ 37 + 2 ^ 36 ≤ 2 ^ 40) (Bs + Br))

theorem nextKemCoinsAtomicE_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {cE : Expr (aSessOps) Γ (kemCoinsT ℓ Pt)}
 {v1QE : Expr (aSessOps) Γ (B 32)}
 {rqE : Expr (aSessOps) Γ BV512}
 (hc : SOKw A (WD16 (by omega) qc) P (lReE (by omega) cE)
 (fun _ c => SatE (kemCoinsT ℓ Pt) ((), ((2, 512), ((2, 512), (1, 256)))) c) 0)
 (hv1 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) v1QE)
 (fun _ bs => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) bs) 0)
 (hrq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) rqE) (fun _ rq => SatE BV512 (2, 512) rq) 0) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (nextKemCoinsAtomicE cE v1QE rqE))
      (fun _ c => SatE (kemCoinsT ℓ Pt) ((), ((2, 512), ((2, 512), (1, 256)))) c)
      (2 ^ 35) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  let cShp : Shp (kemCoinsT ℓ Pt) := ((), ((2, 512), ((2, 512), (1, 256))))
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  let tupT : Ty (sSig) := .prod (kemCoinsT ℓ Pt) (.prod (B 32) BV512)
  let P0 : Env (tupT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧
      (SatE (kemCoinsT ℓ Pt) cShp (envHd ρ₀).1 ∧ SatE (B 32) pqShp (envHd ρ₀).2.1 ∧
       SatE BV512 (2, 512) (envHd ρ₀).2.2)
  have hC0 : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) (.fst .v0))
      (fun _ c =>
        (∀ u, c = .inl u → True) ∧
        (∀ r, c = .inr r → SatE (.sum BV512 (.prod BV512 BV256)) ((2, 512), ((2, 512), (1, 256))) r)) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨⟨c, _⟩, _⟩)
      exact ⟨fun _ _ => trivial, fun r hr => by
        have hs := hp₀.2.1
        dsimp only [Expr.v0, Expr.eval, Env.get, env_get_zero, envHd] at hr hs
        rw [hr] at hs; exact hs⟩
  let PL : Env (.unit :: tupT :: Γ) → Prop := fun ρL => P0 (envTl ρL) ∧ True
  have hv1L : SOKw A (WD16 (by omega) qc) PL (lReE (by omega) (.fst (.snd .v1)))
      (fun _ bs => SatE (B 32) pqShp bs) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρL hpL _ => by
      rcases ρL with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hpL.1.2.2.1
  have hInlTrue : SOKw A (WD16 (by omega) qc) PL (lReE (by omega) (.inr (.inl (.snd (.snd .v1)))))
      (fun _ c => SatE (kemCoinsT ℓ Pt) cShp c) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρL hpL _ => by
      rcases ρL with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hpL.1.2.2.2
  have hInlFalse : SOKw A (WD16 (by omega) qc) PL (lReE (by omega) (.inl .unit))
      (fun _ c => SatE (kemCoinsT ℓ Pt) cShp c) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  have hInlBr := (liftSessReE_ite_sessOK (isTagByteV1E_poly_sessOK hw64 hw192 hℓ A qc 0x0a#8 hv1L)
    hInlTrue hInlFalse).conseq
    (Q' := fun _ c => SatE (kemCoinsT ℓ Pt) cShp c) (B' := 2 ^ 35)
    (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  let PR : Env (.sum BV512 (.prod BV512 BV256) :: tupT :: Γ) → Prop := fun ρR =>
    P0 (envTl ρR) ∧ SatE (.sum BV512 (.prod BV512 BV256)) ((2, 512), ((2, 512), (1, 256))) (envHd ρR)
  have hCR : SOKw A (WD16 (by omega) qc) PR (lReE (by omega) .v0)
      (fun _ s =>
        (∀ seed, s = .inl seed → SatE BV512 (2, 512) seed) ∧
        (∀ p, s = .inr p → SatE (.prod BV512 BV256) ((2, 512), (1, 256)) p)) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρR hpR _ => by
      rcases ρR with (_ | ⟨s, _⟩)
      exact ⟨fun seed hs => by
        have h0 := hpR.2
        dsimp only [Expr.v0, Expr.eval, Env.get, env_get_zero, envHd] at hs h0
        rw [hs] at h0; exact h0,
        fun p hs => by
        have h0 := hpR.2
        dsimp only [Expr.v0, Expr.eval, Env.get, env_get_zero, envHd] at hs h0
        rw [hs] at h0; exact h0⟩
  let PRL : Env (BV512 :: .sum BV512 (.prod BV512 BV256) :: tupT :: Γ) → Prop := fun ρRL =>
    PR (envTl ρRL) ∧ SatE BV512 (2, 512) (envHd ρRL)
  have hv1RL : SOKw A (WD16 (by omega) qc) PRL (lReE (by omega) (.fst (.snd .v2)))
      (fun _ bs => SatE (B 32) pqShp bs) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρRL hpRL _ => by
      rcases ρRL with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hpRL.1.1.2.2.1
  have hrqRL : SOKw A (WD16 (by omega) qc) PRL (lReE (by omega) (.snd (.snd .v2))) (fun _ _ => True) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  have hEncRandRL := encRandBvAtomicE_poly_sessOK hw64 hw192 A qc hrqRL
  have hSeedRL : SOKw A (WD16 (by omega) qc) PRL (lReE (by omega) .v0) (fun _ s => SatE BV512 (2, 512) s) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρRL hpRL _ => by
      rcases ρRL with (_ | ⟨_, _⟩); exact hpRL.2
  have hPairInr : SOKw A (WD16 (by omega) qc) PRL (lReE (by omega)
        (.inr (.inr (.pair .v0 (encRandBvAtomicE (.snd (.snd .v2)))))))
      (fun _ c => SatE (kemCoinsT ℓ Pt) cShp c) (2 ^ 26) := by
    have hPair := liftSessReE_pair_sessOK hSeedRL hEncRandRL
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hPair
    exact SessOK.ret A _ (fun ρ hp hρ => hPair.fits ρ hp hρ)
      (fun ρ hp hρ => hPair.post ρ hp hρ _ (pure_mem_gsupp_poly _))
      (fun ρ hp hρ => (hPair.dyn ρ hp hρ).trans (by norm_num))
  have hInrInlFalse : SOKw A (WD16 (by omega) qc) PRL (lReE (by omega) (.inr (.inl .v0)))
      (fun _ c => SatE (kemCoinsT ℓ Pt) cShp c) (2 ^ 26) :=
    sessOK_poly_pure hw64 h10 trivial fun ρRL hpRL _ => by
      rcases ρRL with (_ | ⟨_, _⟩); exact hpRL.2
  have hInrInl := (liftSessReE_ite_sessOK (isTagByteV1E_poly_sessOK hw64 hw192 hℓ A qc 0x3a#8 hv1RL)
    hPairInr hInrInlFalse).conseq
    (B' := 2 ^ 35) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hInrInr : SOKw A (WD16 (by omega) qc)
      (fun ρRR : Env (.prod BV512 BV256 :: .sum BV512 (.prod BV512 BV256) :: tupT :: Γ) =>
        PR (envTl ρRR) ∧ SatE (.prod BV512 BV256) ((2, 512), (1, 256)) (envHd ρRR))
      (lReE (by omega) (.inr (.inr .v0)))
      (fun _ c => SatE (kemCoinsT ℓ Pt) cShp c) (2 ^ 35) :=
    sessOK_poly_pure hw64 h10 trivial fun ρRR hpRR _ => by
      rcases ρRR with (_ | ⟨_, _⟩); exact hpRR.2
  have hInrBr := (liftSessReE_caseSum_sessOK
    (Q := fun _ c => SatE (kemCoinsT ℓ Pt) cShp c) hCR hInrInl hInrInr).conseq
    (B' := 2 ^ 35) (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add _).le
  exact (liftSessReE_letE_sessOK (liftSessReE_pair_sessOK hc (liftSessReE_pair_sessOK hv1 hrq))
    (liftSessReE_caseSum_sessOK (Q := fun _ c => SatE (kemCoinsT ℓ Pt) cShp c) hC0 hInlBr hInrBr)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

theorem nextKemCand_gen_sessOK {j : ℕ}
 [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {trE : Expr (aSessOps) Γ (kemTrackT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {rqE : Expr (aSessOps) Γ BV512}
 (htr : SOKw A (WD16 (by omega) qc) P (lReE (by omega) trE)
 (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qBE) (fun _ _ => True) 0)
 (hrq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) rqE) (fun _ rq => SatE BV512 (2, 512) rq) 0)
 (failC : Comp (aSessOps) (withAtomicSmp I) (BV512 :: .sum BV512 (.prod BV512 BV256) ::
 .prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ) .bool)
 {Bfail : ℕ}
 (hFail : ∀ {PRL : Env (BV512 :: .sum BV512 (.prod BV512 BV256) ::
 .prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ) → Prop},
 (∀ ρL, PRL ρL → SatE BV512 (2, 512) (envHd ρL)) →
 SOKw A (WD16 (by omega) qc) PRL
 (lReC (by omega) failC)
 (fun _ _ => True) Bfail) :
    SOKw A (WD16 (by omega) qc) P
      (lReC (by
            omega) (.bind (.ret (.pair trE (.pair qBE rqE))) (.caseOpt (trE_cand (.fst .v0))
            (.ite (.and (boolEqE (ekSideIsAE (trE_e (.fst .v0))) (.fst (.snd .v0)))
                    (isHeaderReceivedV1E (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))))
              (.caseSum (trE_c (.fst .v0)) (.ret .none) (.caseSum .v0 (.bind failC
                    (.ret (.ite .v0 (.some (.pair .v1 (encRandBvAtomicE (.snd (.snd .v3))))) .none)))
                  (.ret .none)))
              (.ret .none))
            (.ret (.some .v0)))))
      (fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
      (Bfail + 2 ^ 35 + 2 ^ 34 + 2 ^ 27) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  rw [liftSessReC_bind]
  let inpT : Ty (sSig) := .prod (kemTrackT ℓ Pt) (.prod .bool BV512)
  let P0 : Env (inpT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧
      (SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) (envHd ρ₀).1 ∧ True ∧ SatE BV512 (2, 512) (envHd ρ₀).2.2)
  have hCand0 : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) (trE_cand (.fst .v0)))
      (fun _ y => ∀ c, y = some c → SatE (.prod BV512 BV256) ((2, 512), (1, 256)) c) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ c hc => by
      rcases ρ₀ with (_ | ⟨⟨tr, _⟩, _⟩)
      have hs : SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) tr.2.2.2.2.2 := hp₀.2.1.2.2.2.2.2
      change tr.2.2.2.2.2 = some c at hc
      rw [hc] at hs; exact hs
  have hSomeCand : SOKw A (WD16 (by omega) qc)
      (fun ρ' : Env (.prod BV512 BV256 :: inpT :: Γ) =>
        P0 (envTl ρ') ∧ SatE (.prod BV512 BV256) ((2, 512), (1, 256)) (envHd ρ'))
      (lReE (by omega) (.some .v0))
      (fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
      (Bfail + 2 ^ 35 + 2 ^ 34 + 2 ^ 27) :=
    sessOK_poly_pure hw64 h10 trivial fun ρ' hp' _ => by
      rcases ρ' with (_ | ⟨_, _⟩); exact hp'.2
  have hNoneRet : ∀ {Δ : List (Ty (sSig))} {Q0 : Env Δ → Prop} (B0 : ℕ), SOKw A (WD16 (by omega) qc) Q0
        (lReE (by omega) (.none : Expr (aSessOps) _ (.opt (.prod BV512 BV256))))
        (fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand) B0 :=
    fun B0 => sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  have hEkE : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) (trE_e (.fst .v0))) (fun _ _ => True) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  have hU64 := u64ToNat_poly_sessOK hw64 hw192 A qc hEkE
  have hEkSide : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) (ekSideIsAE (trE_e (.fst .v0))))
      (fun _ _ => True) (2 ^ 18) := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hU64
    exact SessOK.ret A _
      (fun ρ₀ hp₀ hρ₀ => ⟨⟨lt_of_lt_of_le (by norm_num) h2pow, hU64.fits ρ₀ hp₀ hρ₀⟩,
        lt_of_lt_of_le (by norm_num) h2pow⟩)
      (fun _ _ _ => trivial)
      (fun ρ₀ hp₀ hρ₀ => by
        dsimp only [ekSideIsAE, exprWork]; simp only [Nat.add_zero]
        exact (hU64.dyn ρ₀ hp₀ hρ₀).trans (by norm_num))
  have hQ0 : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) (.fst (.snd .v0))) (fun _ _ => True) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  have hv1Q0 : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) (pGet (trE_st (.fst .v0)) (.fst (.snd .v0))))
      (fun _ bs => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) bs) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨⟨tr, qB, _⟩, _⟩)
      cases qB
      · exact hp₀.2.1.2.2.1.1
      · exact hp₀.2.1.2.2.1.2
  have hHdrRecv := isTagByteV1E_poly_sessOK hw64 hw192 hℓ A qc 0x3a#8 hv1Q0
  have hCond : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega)
        (.and (boolEqE (ekSideIsAE (trE_e (.fst .v0))) (.fst (.snd .v0)))
          (isHeaderReceivedV1E (pGet (trE_st (.fst .v0)) (.fst (.snd .v0))))))
      (fun _ _ => True) (2 ^ 35) := by
    have hBeq := boolEqE_poly_sessOK hEkSide hQ0
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hBeq
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hHdrRecv
    exact SessOK.ret A _ (fun ρ₀ hp₀ hρ₀ => ⟨hBeq.fits ρ₀ hp₀ hρ₀, hHdrRecv.fits ρ₀ hp₀ hρ₀⟩)
      (fun _ _ _ => trivial)
      (fun ρ₀ hp₀ hρ₀ => by
        dsimp only [exprWork]
        exact (Nat.add_le_add (hBeq.dyn ρ₀ hp₀ hρ₀) (hHdrRecv.dyn ρ₀ hp₀ hρ₀)).trans (by norm_num))
  let PR : Env (.sum BV512 (.prod BV512 BV256) :: inpT :: Γ) → Prop := fun ρR =>
    P0 (envTl ρR) ∧ SatE (.sum BV512 (.prod BV512 BV256)) ((2, 512), ((2, 512), (1, 256))) (envHd ρR)
  let PRL : Env (BV512 :: .sum BV512 (.prod BV512 BV256) :: inpT :: Γ) → Prop := fun ρRL =>
    PR (envTl ρRL) ∧ SatE BV512 (2, 512) (envHd ρRL)
  have hHonFails := hFail (PRL := PRL) (fun _ hpL => hpL.2)
  let PRLB : Env (.bool :: BV512 :: .sum BV512 (.prod BV512 BV256) :: inpT :: Γ) → Prop :=
    fun ρB => PRL (envTl ρB) ∧ True
  have hCondB : SOKw A (WD16 (by omega) qc) PRLB (lReE (by omega) .v0) (fun _ _ => True) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  have hSeedB : SOKw A (WD16 (by omega) qc) PRLB (lReE (by omega) .v1) (fun _ s => SatE BV512 (2, 512) s) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρB hpB _ => by
      rcases ρB with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hpB.1.2
  have hRq3 : SOKw A (WD16 (by omega) qc) PRLB (lReE (by omega) (.snd (.snd .v3))) (fun _ _ => True) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  have hSomePair := (liftSessReE_some_sessOK
    (liftSessReE_pair_sessOK hSeedB (encRandBvAtomicE_poly_sessOK hw64 hw192 A qc hRq3))).conseq
    (Q' := fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
    (fun _ hp => hp) (fun _ _ _ ⟨_, hx, h1, h2⟩ => by rw [hx]; exact ⟨h1, h2⟩) le_rfl
  have hPostFails := (liftSessReE_ite_sessOK hCondB hSomePair (hNoneRet (0 + (0 + 2 ^ 25)))).conseq
    (B' := 2 ^ 26) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hInrSum : SOKw A (WD16 (by
            omega) qc) PR (lReC (by omega) (.caseSum .v0 (.bind failC
            (.ret (.ite .v0 (.some (.pair .v1 (encRandBvAtomicE (.snd (.snd .v3))))) .none)))
          (.ret .none)))
      (fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
      (Bfail + 2 ^ 26) := by
    rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam I (by omega) .v0 _ _ rfl]
    rw [liftSessReC_bind]
    have hInlInner := (SessOK.bind (Qb := fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
      hHonFails hPostFails).conseq
      (B' := Bfail + 2 ^ 26) (fun _ hp => hp) (fun _ _ _ h => h) le_rfl
    exact (SessOK.caseSum (Qa := fun _ s => SatE BV512 (2, 512) s) (Qb := fun _ _ => True) (Be := 0)
      (fun ρR hpR _ => by
        rcases ρR with (_ | ⟨r, _⟩)
        exact ⟨trivial, le_rfl,
          fun s hs => by
            have h0 : SatE (.sum BV512 (.prod BV512 BV256)) ((2, 512), ((2, 512), (1, 256))) r := hpR.2
            change r = .inl s at hs
            rw [hs] at h0; exact h0,
          fun _ _ => trivial⟩)
      hInlInner (hNoneRet (Bfail + 2 ^ 26))) <~ (Nat.zero_add _).le
  have hCaseSumTop : SOKw A (WD16 (by
          omega) qc) P0 (lReC (by omega) (.caseSum (trE_c (.fst .v0)) (.ret .none)
          (.caseSum .v0 (.bind failC
              (.ret (.ite .v0 (.some (.pair .v1 (encRandBvAtomicE (.snd (.snd .v3))))) .none)))
            (.ret .none))))
      (fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
      (Bfail + 2 ^ 26) := by
    rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam I (by omega) (trE_c (.fst .v0)) _ _ rfl]
    exact (SessOK.caseSum (Qa := fun _ _ => True)
      (Qb := fun _ r =>
        SatE (.sum BV512 (.prod BV512 BV256)) ((2, 512), ((2, 512), (1, 256))) r)
      (Be := 0)
      (fun ρ₀ hp₀ _ => by
        rcases ρ₀ with (_ | ⟨⟨tr, _⟩, _⟩)
        exact ⟨trivial, le_rfl, fun _ _ => trivial,
          fun r hr => by
            have hs : SatE (kemCoinsT ℓ Pt) ((), ((2, 512), ((2, 512), (1, 256)))) tr.2.1 := hp₀.2.1.2.1
            change tr.2.1 = .inr r at hr
            rw [hr] at hs; exact hs⟩)
      (hNoneRet (Bfail + 2 ^ 26)) hInrSum) <~ (Nat.zero_add _).le
  have hNoneCand := (liftSessReC_ite_sessOK
    (Q := fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
    hCond hCaseSumTop (hNoneRet (Bfail + 2 ^ 26))).conseq
    (B' := Bfail + 2 ^ 35 + 2 ^ 34 + 2 ^ 27) (fun _ hp => hp) (fun _ _ _ h => h)
    (by
      calc 2 ^ 35 + (Bfail + 2 ^ 26)
          = Bfail + (2 ^ 35 + 2 ^ 26) := by ac_rfl
        _ ≤ Bfail + 2 ^ 35 + 2 ^ 34 + 2 ^ 27 := by
          rw [Nat.add_assoc Bfail, Nat.add_assoc Bfail]
          exact Nat.add_le_add_left (by norm_num) Bfail)
  exact (SessOK.bind (Qb := fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
    (liftSessReE_pair_sessOK htr (liftSessReE_pair_sessOK hqB hrq)) (liftSessReC_caseOpt_sessOK
      (Q := fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
      hCand0 hNoneCand hSomeCand)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by simp only [Nat.zero_add]; exact le_rfl)


theorem nextKemCandPolyC_poly_sessOK {j : ℕ}
 [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {trE : Expr (aSessOps) Γ (kemTrackT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {rqE : Expr (aSessOps) Γ BV512}
 (htr : SOKw A (WD16 (by omega) qc) P (lReE (by omega) trE)
 (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qBE) (fun _ _ => True) 0)
 (hrq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) rqE) (fun _ rq => SatE BV512 (2, 512) rq) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lReC (by
          omega) (nextKemCandPolyC (I := withAtomicSmp I)
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) trE qBE rqE))
      (fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
      (2 ^ 40 + 2 ^ 36) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  rw [show nextKemCandPolyC (I := withAtomicSmp I) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) trE qBE rqE =
      .bind (.ret (.pair trE (.pair qBE rqE)))
        (.caseOpt (trE_cand (.fst .v0)) (.ite (.and (boolEqE (ekSideIsAE (trE_e (.fst .v0))) (.fst (.snd .v0)))
              (isHeaderReceivedV1E (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))))
            (.caseSum (trE_c (.fst .v0)) (.ret .none) (.caseSum .v0
                (.bind (honestExchangeFailsPolyC (I := withAtomicSmp I) (C := C) (K := K) (Dh := Dh)
                    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
                    .v0 (encRandBvAtomicE (.snd (.snd .v2))))
                  (.ret (.ite .v0 (.some (.pair .v1 (encRandBvAtomicE (.snd (.snd .v3))))) .none)))
                (.ret .none)))
            (.ret .none))
          (.ret (.some .v0))) from rfl]
  exact (nextKemCand_gen_sessOK hw64 hw192 hℓ A qc htr hqB hrq
    (honestExchangeFailsPolyC (I := withAtomicSmp I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) .v0 (encRandBvAtomicE (.snd (.snd .v2))))
    (fun hPRL => honestExchangeFailsPolyC_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite
      .v0 (encRandBvAtomicE (.snd (.snd .v2)))
      (sessOK_poly_pureB (B := 0) (e := .v0) hw64 h10 rfl fun ρL hpL _ => by
        rcases ρL with (_ | ⟨a, b⟩); exact hPRL (.cons a b) hpL)
      (encRandBvAtomicE_poly_sessOK hw64 hw192 A qc
        (sessOK_poly_pureB (B := 0) (e := .snd (.snd .v2)) hw64 h10 rfl fun _ _ _ => trivial)))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

/-- Compositional `SessOK` certificate for `pSet mE bE vE`. -/
theorem pSet_poly_sessOK
 (hw64 : 64 ≤ w)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {t : Ty (sSig)} {Sh : Shp t}
 {P : Env Γ → Prop}
 {mE : Expr (aSessOps) Γ (.prod t t)}
 {bE : Expr (aSessOps) Γ .bool}
 {vE : Expr (aSessOps) Γ t}
 {Bm Bb Bv : ℕ}
 (hm : SOKw A (WD16 (by omega) qc) P (lReE (by omega) mE) (fun _ m => SatE (.prod t t) (Sh, Sh) m) Bm)
 (hb : SOKw A (WD16 (by omega) qc) P (lReE (by omega) bE) (fun _ _ => True) Bb)
 (hv : SOKw A (WD16 (by omega) qc) P (lReE (by omega) vE) (fun _ v => SatE t Sh v) Bv) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (pSet mE bE vE)) (fun _ m => SatE (.prod t t) (Sh, Sh) m)
      (Bm + Bb + Bv) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [pSet]
  exact (liftSessReE_letE_sessOK (t := .prod t t) (Qb := fun _ m => SatE (.prod t t) (Sh, Sh) m)
    (liftSessReE_pair_sessOK hm (liftSessReE_pair_sessOK hb hv))
    (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun ρ' hp' _ => by
      rcases ρ' with (_ | ⟨⟨m, b, v⟩, _⟩)
      cases b
      · exact ⟨hp'.2.2.2, hp'.2.1.2⟩
      · exact ⟨hp'.2.1.1, hp'.2.2.2⟩)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

theorem stepPostKemSendE_poly_sessOK {j : ℕ}
 [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j ≤ q)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {trE : Expr (aSessOps) Γ (kemTrackT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {rqE : Expr (aSessOps) Γ BV512}
 {candE : Expr (aSessOps) Γ (.opt (.prod BV512 BV256))}
 (htr : SOKw A (WD16 (by omega) qc) P (lReE (by omega) trE)
 (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qBE) (fun _ _ => True) 0)
 (hrq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) rqE) (fun _ rq => SatE BV512 (2, 512) rq) 0)
 (hcand : SOKw A (WD16 (by omega) qc) P (lReE (by omega) candE)
 (fun _ c => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) c) 0) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (stepPostKemSendE q trE qBE rqE candE))
      (fun _ p =>
        SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.1 ∧
        SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.2)
      (2 ^ 37) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hq10 : Fits w (q + 10) := lt_of_lt_of_le (by omega) h2pow
  have hq1LeLc : q + 1 ≤ listCap q (j + 1) := by dsimp only [listCap]; rw [Nat.succ_mul]; omega
  have hncLt62 : natCap (j + 1) < 2 ^ 62 := by
    dsimp only [natCap]
    have hjm : (j + 1) * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hjm _) (by norm_num)
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  have hDomLe : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
    dsimp only [outerPrimCap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
  have hTrMono : ∀ tr, SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr →
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr :=
    fun tr h => sat_mono (sEnc) (kemTrackT ℓ Pt) _ _ tr
      (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).2 h
  let inpT : Ty (sSig) := .prod (kemTrackT ℓ Pt) (.prod .bool (.prod BV512 (.opt (.prod BV512 BV256))))
  let P0 : Env (inpT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧
      (SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) (envHd ρ₀).1 ∧ True ∧ SatE BV512 (2, 512) (envHd ρ₀).2.2.1 ∧
       SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) (envHd ρ₀).2.2.2)
  have hv1Q0 : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) (pGet (trE_st (.fst .v0)) (.fst (.snd .v0))))
      (fun _ bs => SatE (B 32) pqShp bs) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨⟨tr, qB, _, _⟩, _⟩)
      cases qB
      · exact hp₀.2.1.2.2.1.1
      · exact hp₀.2.1.2.2.1.2
  have hrq0 : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) (.fst (.snd (.snd .v0))))
      (fun _ rq => SatE BV512 (2, 512) rq) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2.1
  let braidOutT : Ty (sSig) := .prod (B 32) (.prod U64 (.prod (.opt (.prod U64 BV256)) (B 64)))
  let braidShp : Shp braidOutT := (pqShp, ((1, 64), (((1, 64), (1, 256)), pqShp)))
  have hBraid := (liftSessReE_spqrOp_nonAdd_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite
    .spqrBraidSend rfl (pqShp, (2, 512)) (D := (18 * 10 ^ 6 + 2 ^ 23) + 512)
    (Nat.add_le_add_right hDomLe 512) (liftSessReE_pair_sessOK hv1Q0 hrq0)).conseq
    (Q' := fun _ y => SatE (.prod .bool (.opt braidOutT)) ((), braidShp) y)
    (B' := 2 ^ 36)
    (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hSndBraid : SOKw A (WD16 (by omega) qc) P0 (lReE (by omega)
        (.snd (sessSpqrKemOp .spqrBraidSend (.pair (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))
          (.fst (.snd (.snd .v0)))))))
      (fun _ y => ∀ x, y = some x → SatE braidOutT braidShp x) (2 ^ 36) :=
    (liftSessReE_snd_sessOK hBraid (fun _ p h => h.2)).conseq (fun _ hp => hp)
      (fun _ y _ h x hx => by have hs := h; rw [hx] at hs; exact hs) le_rfl
  have hNoneBraid : SOKw A (WD16 (by
         omega) qc) P0 (lReE (by omega) (let tr0 := Expr.fst .v0
         let cand0 := Expr.snd (.snd (.snd .v0))
         let trCandOnly := trMk (trE_e tr0) (trE_c tr0) (trE_st tr0) (trE_sentB tr0) (trE_sendCtr tr0) cand0
         .pair trCandOnly trCandOnly))
      (fun _ p =>
        SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.1 ∧
        SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.2)
      (2 ^ 35 + 2 ^ 30) :=
    sessOK_poly_pureB hw64 h10 rfl
      fun ρ₀ hp₀ _ => by
        rcases ρ₀ with (_ | ⟨⟨tr, _, _, cand⟩, _⟩)
        have h1 := hTrMono tr hp₀.2.1
        have htrC : SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1))
            (tr.1, tr.2.1, tr.2.2.1, tr.2.2.2.1, tr.2.2.2.2.1, cand) :=
          ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, hp₀.2.2.2.2⟩
        exact ⟨htrC, htrC⟩
  let P1 : Env (braidOutT :: inpT :: Γ) → Prop := fun ρ₁ => P0 (envTl ρ₁) ∧ SatE braidOutT braidShp (envHd ρ₁)
  have hMsgEpoch : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.fst (.snd .v0)))
      (fun _ ep => SatE U64 (1, 64) ep) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.1
  have hU64Ep := u64ToNat_poly_sessOK hw64 hw192 A qc (hMsgEpoch <~T le_rfl)
  have hN1 : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega)
        (.add (.tget (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
            (.sub (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1)))
          (.nat 1)))
      (fun _ n => n ≤ natCap (j + 1) ∧ n < 2 ^ 62) (2 ^ 18) := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hU64Ep
    refine SessOK.ret A _ (fun ρ₁ hp₁ hρ₁ => ?_) (fun ρ₁ hp₁ _ => ?_) (fun ρ₁ hp₁ hρ₁ => ?_)
    · have hpGetF : exprFitsW w (sEnc)
          (pGet (trE_sendCtr (.fst (.v1 (O := aSessOps)))) (.fst (.snd .v1))) ρ₁ :=
        exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρ₁
      have hevalLe : ((Expr.tget (pGet (trE_sendCtr (.fst (.v1 (O := aSessOps)))) (.fst (.snd .v1)))
          (.sub (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1))).eval ρ₁) + 1 ≤ natCap (j + 1) := by
        rcases ρ₁ with (_ | ⟨bOut, _ | ⟨⟨tr, qB, rq, cand⟩, tl⟩⟩)
        have hctr : (pGet (trE_sendCtr (.fst (.v1 (O := aSessOps))))
            (.fst (.snd .v1))).eval (.cons bOut (.cons (t := inpT) (tr, (qB, (rq, cand))) tl))
            ((Expr.sub (O := aSessOps) (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1)).eval
              (.cons bOut (.cons (t := inpT) (tr, (qB, (rq, cand))) tl))) ≤ natCap j := by
          cases qB
          · exact hp₁.1.2.1.2.2.2.2.1.1 _
          · exact hp₁.1.2.1.2.2.2.2.1.2 _
        exact (Nat.add_le_add_right hctr 1).trans (by dsimp only [natCap]; omega)
      exact ⟨⟨hpGetF, hU64Ep.fits ρ₁ hp₁ hρ₁, lt_of_lt_of_le (by norm_num) h2pow⟩,
        lt_of_lt_of_le (by norm_num) h2pow,
        lt_of_le_of_lt hevalLe (lt_of_lt_of_le (lt_trans hncLt62 (by norm_num)) h2pow)⟩
    · have hevalLe : ((Expr.add (.tget (pGet (trE_sendCtr (.fst (.v1 (O := aSessOps)))) (.fst (.snd .v1)))
          (.sub (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1)).eval ρ₁) ≤
          natCap (j + 1) := by
        rcases ρ₁ with (_ | ⟨bOut, _ | ⟨⟨tr, qB, rq, cand⟩, tl⟩⟩)
        have hctr : (pGet (trE_sendCtr (.fst (.v1 (O := aSessOps))))
            (.fst (.snd .v1))).eval (.cons bOut (.cons (t := inpT) (tr, (qB, (rq, cand))) tl))
            ((Expr.sub (O := aSessOps) (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1)).eval
              (.cons bOut (.cons (t := inpT) (tr, (qB, (rq, cand))) tl))) ≤ natCap j := by
          cases qB
          · exact hp₁.1.2.1.2.2.2.2.1.1 _
          · exact hp₁.1.2.1.2.2.2.2.1.2 _
        exact (Nat.add_le_add_right hctr 1).trans (by dsimp only [natCap]; omega)
      exact ⟨hevalLe, lt_of_le_of_lt hevalLe hncLt62⟩
    · have hpGetW : exprWork (WD16 (by omega) qc).f
          (pGet (trE_sendCtr (.fst (.v1 (O := aSessOps)))) (.fst (.snd .v1))) ρ₁ = 0 :=
        exprWork_of_noOpArithCons _ _ (exprNoOpArithCons_of_B (M := 10) rfl) ρ₁
      have hd : exprWork (WD16 (by omega) qc).f
          (sOpPure .u64ToNat (.fst (.snd .v0))) ρ₁ ≤ 0 + 131072 := hU64Ep.dyn ρ₁ hp₁ hρ₁
      change (exprWork (WD16 (by omega) qc).f (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) ρ₁ +
          (exprWork (WD16 (by omega) qc).f (sOpPure .u64ToNat (.fst (.snd .v0))) ρ₁ + 0)) + 0 ≤ 2 ^ 18
      simp only [hpGetW, Nat.zero_add, Nat.add_zero]
      exact hd.trans (by norm_num)
  have hCtrBv := u32OfNat_poly_sessOK hw64 hw192 A qc (hN1.conseq (fun _ hp => hp) (fun _ _ _ h => h.2) le_rfl)
  have hC' := nextKemCoinsAtomicE_poly_sessOK hw64 hw192 hℓ A qc (P := P1) (cE := trE_c (.fst .v1))
    (v1QE := pGet (trE_st (.fst .v1)) (.fst (.snd .v1)))
    (rqE := .fst (.snd (.snd .v1)))
    (sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.1.2.1)
    (sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨⟨tr, qB, _, _⟩, _⟩⟩)
      cases qB
      · exact hp₁.1.2.1.2.2.1.1
      · exact hp₁.1.2.1.2.2.1.2)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.2.2.1)
  have hSt' : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega)
        (pSet (trE_st (.fst .v1)) (.fst (.snd .v1)) (.fst .v0)))
      (fun _ st => SatE (.prod (B 32) (B 32)) (pqShp, pqShp) st) 0 :=
    (pSet_poly_sessOK hw64 A qc (mE := trE_st (.fst .v1)) (bE := .fst (.snd .v1)) (vE := .fst .v0)
      (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.1.2.2.1)
      (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial)
      (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1)).conseq
      (B' := 0) (fun _ hp => hp) (fun _ _ _ h => h) le_rfl
  have hTsetCtr : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega)
        (.tset (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
          (.sub (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1))
          (.add (.tget (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
              (.sub (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1))))
      (fun _ tbl => SatE (.tbl .nat) (natCap (j + 1)) tbl) (2 ^ 19) := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hN1 hU64Ep
    refine SessOK.ret A _ (fun ρ₁ hp₁ hρ₁ => ?_) (fun ρ₁ hp₁ hρ₁ => ?_) (fun ρ₁ hp₁ hρ₁ => ?_)
    · have hN1F := hN1.fits ρ₁ hp₁ hρ₁
      exact ⟨hN1F.1.1, hN1F.1.2, hN1F⟩
    · have hn1Sat := (hN1.post ρ₁ hp₁ hρ₁ _ (pure_mem_gsupp_poly _)).1
      have h1 := hTrMono (envHd (envTl ρ₁)).1 hp₁.1.2.1
      intro idx
      by_cases hidx : idx =
          (Expr.sub (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1) : Expr (aSessOps) _ .nat).eval ρ₁
      · change (if idx = _ then _ else _) ≤ natCap (j + 1)
        simp only [hidx, ↓reduceIte]
        exact hn1Sat
      · change (if idx = _ then _ else _) ≤ natCap (j + 1)
        simp only [hidx, ↓reduceIte]
        have hpEq : (pGet (trE_sendCtr (.fst (.v1 (O := aSessOps)))) (.fst (.snd .v1))).eval ρ₁ =
            (if (envHd (envTl ρ₁)).2.1 then (envHd (envTl ρ₁)).1.2.2.2.2.1.2
             else (envHd (envTl ρ₁)).1.2.2.2.2.1.1) := by
          simp only [pGet, trE_sendCtr, Expr.eval, Expr.v1, env_get_succ_tl, env_get_zero_hd]
          rfl
        rw [hpEq]
        by_cases hqB : (envHd (envTl ρ₁)).2.1 = true
        · simp only [hqB, ↓reduceIte]; exact h1.2.2.2.2.1.2 idx
        · simp only [hqB, Bool.false_eq_true, ↓reduceIte]; exact h1.2.2.2.2.1.1 idx
    · have hpGetW : exprWork (WD16 (by omega) qc).f
          (pGet (trE_sendCtr (.fst (.v1 (O := aSessOps)))) (.fst (.snd .v1))) ρ₁ = 0 :=
        exprWork_of_noOpArithCons _ _ (exprNoOpArithCons_of_B (M := 10) rfl) ρ₁
      have hwEp : exprWork (WD16 (by omega) qc).f
          (sOpPure .u64ToNat (.fst (.snd .v0))) ρ₁ ≤ 0 + 131072 := hU64Ep.dyn ρ₁ hp₁ hρ₁
      have hwN1 : exprWork (WD16 (by
              omega) qc).f (.add (.tget (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
              (.sub (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1)) ρ₁ ≤ 2 ^ 18 :=
        hN1.dyn ρ₁ hp₁ hρ₁
      change (exprWork (WD16 (by omega) qc).f (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) ρ₁ +
          (exprWork (WD16 (by omega) qc).f (sOpPure .u64ToNat (.fst (.snd .v0))) ρ₁ + 0)) +
          exprWork (WD16 (by omega) qc).f
            (.add (.tget (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
                (.sub (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1)) ρ₁ ≤ 2 ^ 19
      simp only [hpGetW, Nat.zero_add, Nat.add_zero]
      exact (Nat.add_le_add hwEp hwN1).trans (by norm_num)
  have hSendCtr' := (pSet_poly_sessOK hw64 A qc (mE := trE_sendCtr (.fst .v1)) (bE := .fst (.snd .v1))
    (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨⟨tr, _, _, _⟩, _⟩⟩)
      exact (hTrMono tr hp₁.1.2.1).2.2.2.2.1)
    (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial)
    hTsetCtr).conseq
    (B' := 2 ^ 19) (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  have hSentB' : SOKw A (WD16 (by
          omega) qc) P1 (lReE (by omega) (.appendL (q + 1) (trE_sentB (.fst .v1))
          (.cons (.pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) (sOpPure .u32OfNat
              (.add (.tget (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
                  (.sub (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1)))) .nil)))
      (fun _ ls => SatE (.list (kemSentEntryT ℓ Pt))
        (listCap q (j + 1), (((1, 64), pqShp), (1, 32))) ls) (2 ^ 20) := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hCtrBv
    refine SessOK.ret A _ (fun ρ₁ hp₁ hρ₁ => ?_) (fun ρ₁ hp₁ hρ₁ => ?_) (fun ρ₁ hp₁ hρ₁ => ?_)
    · exact ⟨lt_of_le_of_lt (by omega) hq10, trivial, ⟨⟨trivial, trivial⟩, hCtrBv.fits ρ₁ hp₁ hρ₁⟩, trivial,
        lt_of_lt_of_le (by change 0 + 1 < 2 ^ 64; norm_num) h2pow⟩
    · have hbvSat := hCtrBv.post ρ₁ hp₁ hρ₁ _ (pure_mem_gsupp_poly _)
      rcases ρ₁ with (_ | ⟨bOut, _ | ⟨⟨tr, _, _, _⟩, _⟩⟩)
      have h1 := hTrMono tr hp₁.1.2.1
      refine ⟨(List.length_take_le (q + 1) _).trans hq1LeLc, fun e he => ?_⟩
      rcases List.mem_append.mp (List.mem_of_mem_take he) with hm | hm
      · exact h1.2.2.2.1.2 e hm
      · rcases List.mem_singleton.mp hm with rfl
        exact ⟨⟨hp₁.2.2.1, hp₁.2.2.2.2⟩, hbvSat⟩
    · have hwBv : exprWork (WD16 (by omega) qc).f
          (sOpPure .u32OfNat (.add (.tget (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
                (.sub (sOpPure .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1))) ρ₁ ≤
          2 ^ 18 + 16384 := hCtrBv.dyn ρ₁ hp₁ hρ₁
      dsimp only [trE_sentB, Expr.v0, Expr.v1, exprWork]
      simp only [Nat.zero_add, Nat.add_zero]
      exact hwBv.trans (by norm_num)
  have hTrFull : SOKw A (WD16 (by
         omega) qc) P1 (lReE (by omega) (let tr1 := Expr.fst .v1
         let q1 := Expr.fst (.snd .v1)
         let rq1 := Expr.fst (.snd (.snd .v1))
         let cand1 := Expr.snd (.snd (.snd .v1))
         let newV1 := Expr.fst .v0
         let msgEpoch := Expr.fst (.snd .v0)
         let payloadSuffix := Expr.snd (.snd (.snd .v0))
         let epIdx := Expr.sub (sOpPure .u64ToNat msgEpoch) (.nat 1)
         let ctrTblQ := pGet (trE_sendCtr tr1) q1
         let n1 := Expr.add (.tget ctrTblQ epIdx) (.nat 1)
         let ctrBv := sOpPure .u32OfNat n1
         let newEntry := Expr.pair (.pair msgEpoch payloadSuffix) ctrBv
         let sentB' := Expr.appendL (q + 1) (trE_sentB tr1) (.cons newEntry .nil)
         let sendCtr' := pSet (trE_sendCtr tr1) q1 (.tset ctrTblQ epIdx n1)
         let st' := pSet (trE_st tr1) q1 newV1
         let c' := nextKemCoinsAtomicE (trE_c tr1) (pGet (trE_st tr1) q1) rq1
         trMk (trE_e tr1) c' st' sentB' sendCtr' cand1))
      (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr)
      (2 ^ 35 + 2 ^ 22) :=
    (liftSessReE_pair_sessOK (sessOK_poly_pureB (e := trE_e (.fst .v1)) (B := 0) hw64 h10 rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨⟨tr, _, _, _⟩, _⟩⟩); exact (hTrMono tr hp₁.1.2.1).1)
      (liftSessReE_pair_sessOK hC' (liftSessReE_pair_sessOK hSt' (liftSessReE_pair_sessOK hSentB'
            (liftSessReE_pair_sessOK hSendCtr'
              (sessOK_poly_pureB (e := .snd (.snd (.snd .v1))) (B := 0) hw64 h10 rfl fun ρ₁ hp₁ _ => by
                rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.2.2.2)))))) <~ (by norm_num)
  have hTrCandOnly : SOKw A (WD16 (by
         omega) qc) P1 (lReE (by omega) (let tr1 := Expr.fst .v1
         let cand1 := Expr.snd (.snd (.snd .v1))
         trMk (trE_e tr1) (trE_c tr1) (trE_st tr1)
           (trE_sentB tr1) (trE_sendCtr tr1) cand1))
      (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨⟨tr, _, _, cand⟩, _⟩⟩)
      have h1 := hTrMono tr hp₁.1.2.1
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, hp₁.1.2.2.2.2⟩
  have hSomeBraid := (liftSessReE_pair_sessOK hTrFull hTrCandOnly).conseq
    (B' := 2 ^ 35 + 2 ^ 30) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hCaseBraid := liftSessReE_caseOpt_sessOK hSndBraid hNoneBraid hSomeBraid
  exact (liftSessReE_letE_sessOK (t := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt))
    (Qb := fun _ p =>
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.1 ∧
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.2)
    (liftSessReE_pair_sessOK htr (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hrq hcand))) hCaseBraid) <~
    (by norm_num)

/-- Public **`SessOK` certificate for `stepKemFailSendPolyC q trE qBE rqE`**
(`≤ Btr + Bq + Br + 2 ^ 40 + 2 ^ 38`). -/
theorem stepKemFailSendPolyC_poly_sessOK {j : ℕ}
 [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j ≤ q)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 (trE : Expr (aSessOps) Γ (kemTrackT ℓ Pt))
 (qBE : Expr (aSessOps) Γ .bool)
 (rqE : Expr (aSessOps) Γ BV512)
 {Btr Bq Br : ℕ}
 (htr : SOKw A (WD16 (by omega) qc) P (lReE (by omega) trE)
 (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr) Btr)
 (hqB : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qBE) (fun _ _ => True) Bq)
 (hrq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) rqE) (fun _ rq => SatE BV512 (2, 512) rq) Br) :
    SOKw A (WD16 (by omega) qc) P
      (lReC (by
          omega) (stepKemFailSendPolyC q (I := withAtomicSmp I)
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) trE qBE rqE))
      (fun _ p =>
        SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.1 ∧
        SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.2)
      (Btr + Bq + Br + 2 ^ 40 + 2 ^ 38) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [stepKemFailSendPolyC]
  rw [liftSessReC_bind, liftSessReC_bind]
  let inpT : Ty (sSig) := .prod (kemTrackT ℓ Pt) (.prod .bool BV512)
  let P0 : Env (inpT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧
      (SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) (envHd ρ₀).1 ∧ True ∧ SatE BV512 (2, 512) (envHd ρ₀).2.2)
  have hCand := nextKemCandPolyC_poly_sessOK (j := j) hw64 hw192 hPt hℓ A qc hSuite
    (P := P0) (trE := .fst .v0) (qBE := .fst (.snd .v0)) (rqE := .snd (.snd .v0))
    (sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.1)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2)
  let P1 : Env (.opt (.prod BV512 BV256) :: inpT :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) (envHd ρ₁)
  have hPost := stepPostKemSendE_poly_sessOK hw64 hw192 hPt hℓ hq32 hj A qc hSuite
    (P := P1) (trE := .fst .v1) (qBE := .fst (.snd .v1))
    (rqE := .snd (.snd .v1)) (candE := .v0)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.1)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.2.2)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2)
  have hBindCand := SessOK.bind (b := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt))
    (Qb := fun _ p =>
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.1 ∧
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.2)
    hCand hPost
  exact (SessOK.bind (b := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt))
    (Qb := fun _ p =>
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.1 ∧
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.2)
    (liftSessReE_pair_sessOK htr (liftSessReE_pair_sessOK hqB hrq)) hBindCand).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by
      calc (Btr + (Bq + Br)) + ((2 ^ 40 + 2 ^ 36) + 2 ^ 37)
          = Btr + Bq + Br + ((2 ^ 40 + 2 ^ 36) + 2 ^ 37) := by ac_rfl
        _ ≤ Btr + Bq + Br + (2 ^ 40 + 2 ^ 38) := Nat.add_le_add_left (by norm_num) (Btr + Bq + Br)
        _ = Btr + Bq + Br + 2 ^ 40 + 2 ^ 38 := by ac_rfl)


/-! ## §3. Halted `Send` (`Transmit` & `Chall`) Arm of `dfStepHaltedC` -/


private theorem envFitsW_get_sd {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {Γ : List (Ty S)} {u : Ty S} {ρ : Env Γ} (v : Var Γ u),
      EnvFitsW w enc ρ → ValFitsW w enc u (ρ.get v)
  | _ :: _, _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ _, .succ v, h => envFitsW_get_sd v h.2

omit [BitCodec Pt] [SampleableType Pt] in
private theorem liftFig8Expr_renameM_sd
 :
    ∀ {Γ Δ : List (Ty (sSig))} {a : Ty (sSig)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (aFig8Ops) Γ a),
      liftFig8Expr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (e.renameM ξ) =
        (liftFig8Expr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) e).renameM ξ
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .letE a b =>
      congrArg₂ Expr.letE (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd (liftRen ξ) b)
  | _, _, _, ξ, .not a => congrArg Expr.not (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .and a b =>
      congrArg₂ Expr.and (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd ξ b)
  | _, _, _, ξ, .ite a b c => by
      dsimp only [liftFig8Expr, Expr.renameM]
      rw [liftFig8Expr_renameM_sd ξ a, liftFig8Expr_renameM_sd ξ b, liftFig8Expr_renameM_sd ξ c]
  | _, _, _, ξ, .add a b =>
      congrArg₂ Expr.add (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd ξ b)
  | _, _, _, ξ, .sub a b =>
      congrArg₂ Expr.sub (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd ξ b)
  | _, _, _, ξ, .mulK k a => congrArg (Expr.mulK k) (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .divK k a => congrArg (Expr.divK k) (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .modK k a => congrArg (Expr.modK k) (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .eqN a b =>
      congrArg₂ Expr.eqN (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd ξ b)
  | _, _, _, ξ, .lt a b =>
      congrArg₂ Expr.lt (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd ξ b)
  | _, _, _, ξ, .pair a b =>
      congrArg₂ Expr.pair (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd ξ b)
  | _, _, _, ξ, .fst a => congrArg Expr.fst (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .snd a => congrArg Expr.snd (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .inl a => congrArg Expr.inl (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .inr a => congrArg Expr.inr (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .caseSum e l r => by
      dsimp only [liftFig8Expr, Expr.renameM]
      rw [liftFig8Expr_renameM_sd ξ e, liftFig8Expr_renameM_sd (liftRen ξ) l,
        liftFig8Expr_renameM_sd (liftRen ξ) r]
  | _, _, _, ξ, .some a => congrArg Expr.some (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .caseOpt e n s => by
      dsimp only [liftFig8Expr, Expr.renameM]
      rw [liftFig8Expr_renameM_sd ξ e, liftFig8Expr_renameM_sd ξ n, liftFig8Expr_renameM_sd (liftRen ξ) s]
  | _, _, _, ξ, .cons a b =>
      congrArg₂ Expr.cons (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd ξ b)
  | _, _, _, ξ, .len a => congrArg Expr.len (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .appendL B a b =>
      congrArg₂ (Expr.appendL B) (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd ξ b)
  | _, _, _, ξ, .take a b =>
      congrArg₂ Expr.take (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd ξ b)
  | _, _, _, ξ, .mapB B a b =>
      congrArg₂ (Expr.mapB B) (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd (liftRen ξ) b)
  | _, _, _, ξ, .findB B a b =>
      congrArg₂ (Expr.findB B) (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd (liftRen ξ) b)
  | _, _, _, ξ, .anyB B a b =>
      congrArg₂ (Expr.anyB B) (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd (liftRen ξ) b)
  | _, _, _, ξ, .foldrB B a b c => by
      dsimp only [liftFig8Expr, Expr.renameM]
      rw [liftFig8Expr_renameM_sd ξ a, liftFig8Expr_renameM_sd ξ b,
        liftFig8Expr_renameM_sd (liftRen (liftRen ξ)) c]
  | _, _, _, ξ, .tconst a => congrArg Expr.tconst (liftFig8Expr_renameM_sd ξ a)
  | _, _, _, ξ, .tget a b =>
      congrArg₂ Expr.tget (liftFig8Expr_renameM_sd ξ a) (liftFig8Expr_renameM_sd ξ b)
  | _, _, _, ξ, .tset a b c => by
      dsimp only [liftFig8Expr, Expr.renameM]
      rw [liftFig8Expr_renameM_sd ξ a, liftFig8Expr_renameM_sd ξ b, liftFig8Expr_renameM_sd ξ c]
  | _, _, _, ξ, .op o a =>
      congrArg (Expr.op (O := aSessOps) (Sum.inl (Sum.inl o))) (liftFig8Expr_renameM_sd ξ a)

private theorem runFig8WithIds_send_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {a b : Ty (sSig)} {P : Env Γ → Prop}
 {f : Expr (aFig8Ops) [a, .prod IdKey IdKey] b}
 {arg : Expr (aSessOps) Γ a}
 {Qa : a.denote → Prop} {Q : b.denote → Prop} {Barg Bf : ℕ}
 (harg : SOKw A (WD16 (by omega) qc) P (lReE (by omega) arg) (fun _ x => Qa x) Barg)
 (hf : SOKw A (WD16 (by omega) qc)
 (fun ρ₂ : Env [a, .prod IdKey IdKey] =>
 Qa (envHd ρ₂) ∧
 SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ₂)))
 (lReE (by omega) (liftFig8Expr f))
 (fun _ y => Q y) Bf) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (runFig8WithIds idA idB f arg))
      (fun _ y => Q y) (Barg + Bf + 2 ^ 20) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [runFig8WithIds, eLet]
  let ξ2 : ∀ ⦃u⦄, Var [a, .prod IdKey IdKey] u →
      Var (a :: .prod IdKey IdKey :: .prod a (.prod IdKey IdKey) :: Γ) u :=
    fun ⦃_⦄ v => match v with
      | .zero => .zero
      | .succ .zero => .succ .zero
  rw [liftFig8Expr_renameM_sd _ f]
  have hidA := idKeyAtomLitE_sessOK hw64 hw192 A qc (P := P) idA
  have hidB := idKeyAtomLitE_sessOK hw64 hw192 A qc (P := P) idB
  have hPair0 := liftSessReE_pair_sessOK harg (liftSessReE_pair_sessOK hidA hidB)
  let P1 : Env (.prod a (.prod IdKey IdKey) :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (Qa (envHd ρ₁).1 ∧ SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd ρ₁).2)
  have hSnd1 : SOKw A (WD16 (by omega) qc) P1 (lReE (by omega) (.snd .v0))
      (fun _ ids => SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) ids) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2
  let P2 : Env (.prod IdKey IdKey :: .prod a (.prod IdKey IdKey) :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd ρ₂)
  have hFst2 : SOKw A (WD16 (by omega) qc) P2 (lReE (by omega) (.fst .v1)) (fun _ x => Qa x) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.1
  let P3 : Env (a :: .prod IdKey IdKey :: .prod a (.prod IdKey IdKey) :: Γ) → Prop := fun ρ₃ =>
    P2 (envTl ρ₃) ∧ Qa (envHd ρ₃)
  have hfRen : SOKw A (WD16 (by omega) qc) P3 (lReE (by omega) ((liftFig8Expr f).renameM ξ2))
      (fun _ y => Q y) Bf := by
    rw [liftSessReE_renameM C K Dh encPt encT decT lam I (by omega) ξ2]
    exact hf.renameM ξ2 fun ρ₃ hp₃ hρ₃ => by
      rcases ρ₃ with (_ | ⟨x, _ | ⟨ids, _ | ⟨_, _⟩⟩⟩)
      exact ⟨.cons x (.cons ids .nil), ⟨hp₃.2, hp₃.1.2⟩, ⟨hρ₃.1, hρ₃.2.1, trivial⟩,
        (fun ⦃_⦄ v => match v with | .zero => rfl | .succ .zero => rfl),
        fun _ hy => hy⟩
  exact (liftSessReE_letE_sessOK (t := b) (Qb := fun _ y => Q y) hPair0
    (liftSessReE_letE_sessOK (t := b) (Qb := fun _ y => Q y) hSnd1
      (liftSessReE_letE_sessOK (t := b) (Qb := fun _ y => Q y) hFst2 hfRen))) <~
    (by
      calc Barg + (2 ^ 18 + 2 ^ 18) + (0 + (0 + Bf))
          = Barg + Bf + (2 ^ 18 + 2 ^ 18) := by ac_rfl
        _ ≤ Barg + Bf + 2 ^ 20 := Nat.add_le_add_left (by norm_num) (Barg + Bf))

private theorem appAux_poly_sessOK
 (hw64 : 64 ≤ w)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {a b : Ty (sSig)} {P : Env Γ → Prop}
 {f : Expr (aFig8Ops) [a, .prod IdKey IdKey] b}
 {arg : Expr (aFig8Ops) Γ a}
 (vAux : Var Γ (.prod IdKey IdKey))
 {Qa : a.denote → Prop} {Q : b.denote → Prop} {Barg Bf : ℕ}
 (hAux : ∀ ρ, P ρ → SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (ρ.get vAux))
 (harg : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (liftFig8Expr arg)) (fun _ x => Qa x) Barg)
 (hf : SOKw A (WD16 (by omega) qc)
 (fun ρ₂ : Env [a, .prod IdKey IdKey] =>
 Qa (envHd ρ₂) ∧
 SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ₂)))
 (lReE (by omega) (liftFig8Expr f))
 (fun _ y => Q y) Bf) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (liftFig8Expr (appAux ℓ Pt C Dh encPt encT lam f arg vAux)))
      (fun _ y => Q y) (Barg + Bf) := by
  dsimp only [appAux, liftFig8Expr]
  let ξ : ∀ ⦃u⦄, Var [a, .prod IdKey IdKey] u → Var (a :: Γ) u :=
    fun ⦃_⦄ v => match v with
      | .zero => .zero
      | .succ .zero => .succ vAux
  rw [liftFig8Expr_renameM_sd _ f]
  have hfRen : SOKw A (WD16 (by omega) qc) (fun ρ' : Env (a :: Γ) => P (envTl ρ') ∧ Qa (envHd ρ')) (lReE (by omega)
        ((liftFig8Expr f).renameM ξ))
      (fun _ y => Q y) Bf := by
    rw [liftSessReE_renameM C K Dh encPt encT decT lam I (by omega) ξ]
    exact hf.renameM ξ fun ρ' hp' hρ' => by
      rcases ρ' with (_ | ⟨x, ρ₀⟩)
      exact ⟨.cons x (.cons (ρ₀.get vAux) .nil), ⟨hp'.2, hAux ρ₀ hp'.1⟩,
        ⟨hρ'.1, envFitsW_get_sd vAux hρ'.2, trivial⟩,
        (fun ⦃_⦄ v => match v with | .zero => rfl | .succ .zero => rfl),
        fun _ hy => hy⟩
  exact liftSessReE_letE_sessOK (t := b) (Qb := fun _ y => Q y) harg hfRen

end AutoVars

section PureLitWrappers
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I

private theorem bv_valFitsW_sc {k : ℕ} (hw64 : 64 ≤ w) (hk : k ≤ 256) (v : BitVec k) :
    (BitCodec.encode v).length < 2 ^ w := by
  rw [encode_bv_length]
  exact lt_of_le_of_lt hk (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw64))

private theorem u8Lit_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (v : BitVec 8) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure (.u8Lit v) .unit)) (fun _ x => Sat (aEnc ℓ Pt) U8 (1, 8) x) (2 ^ 16) :=
  sOpPure_unit_poly_sessOK hw64 hw192 A qc (.u8Lit v) .unit (K := 2) (M := 3) (by norm_num) (by norm_num) rfl
    fun _ _ => ⟨bv_valFitsW_sc hw64 (by decide) v, le_rfl, le_rfl,
      ⟨le_rfl, by show (BitCodec.encode v).length ≤ 8; rw [encode_bv_length]⟩⟩

private theorem u32Lit_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (v : BitVec 32) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure (.u32Lit v) .unit)) (fun _ x => Sat (aEnc ℓ Pt) U32 (1, 32) x) (2 ^ 16) :=
  sOpPure_unit_poly_sessOK hw64 hw192 A qc (.u32Lit v) .unit (K := 2) (M := 3) (by norm_num) (by norm_num) rfl
    fun _ _ => ⟨bv_valFitsW_sc hw64 (by decide) v, le_rfl, le_rfl, sat_u32 v⟩

private theorem u64Lit_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (v : BitVec 64) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure (.u64Lit v) .unit)) (fun _ x => Sat (aEnc ℓ Pt) U64 (1, 64) x) (2 ^ 16) :=
  sOpPure_unit_poly_sessOK hw64 hw192 A qc (.u64Lit v) .unit (K := 2) (M := 4) (by norm_num) (by norm_num) rfl
    fun _ _ => ⟨bv_valFitsW_sc hw64 (by decide) v, le_rfl, le_rfl, sat_u64 v⟩

private theorem bv256Lit_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (v : BitVec 256) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure (.bv256Lit v) .unit)) (fun _ x => Sat (aEnc ℓ Pt) BV256 (1, 256) x) (2 ^ 16) :=
  sOpPure_unit_poly_sessOK hw64 hw192 A qc (.bv256Lit v) .unit (K := 2) (M := 4) (by norm_num) (by norm_num) rfl
    fun _ _ => ⟨bv_valFitsW_sc hw64 le_rfl v, le_rfl, le_rfl, sat_bv256 v⟩

private theorem plainDefault_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure .plainDefault .unit)) (fun _ m => Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) m) (2 ^ 27) :=
  sOpPure_unit_poly_sessOK hw64 hw192 A qc .plainDefault .unit (K := 31252) (M := 62504) (by norm_num) (by norm_num) rfl
    fun _ _ => by
      let m0 : Plain ℓ := AtomicPureOp.eval ℓ Pt .plainDefault ()
      have hdiv : ℓ / 32 ≤ 31250 := (Nat.div_le_div_right (Nat.le_of_lt hℓ)).trans (by norm_num)
      have hv : ValFitsW w (aEnc ℓ Pt) PlainT m0 := by
        change (BitCodec.encode m0).length < 2 ^ w; rw [encode_plain_len]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_of_lt hℓ))
          (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw64))
      exact ⟨hv, by change 1 + (ℓ / 32 + 1) ≤ 31252; omega,
        by change (ℓ / 32 + 2) + (1 + (ℓ / 32 + 1)) ≤ 62504; omega, ⟨le_rfl, (encode_plain_len ℓ m0).le⟩⟩

private theorem u64LeBytes_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ U64} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a) (fun _ _ => True) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure .u64LeBytes a)) (fun _ bs => bs.length = 8) (Ba + 2 ^ 16) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc .u64LeBytes (K := 3) (M := 11) (by norm_num) (by norm_num) ha
    fun _ x _ _ => by
      have hlen : (AtomicPureOp.eval ℓ Pt .u64LeBytes x).length = 8 := by simp [AtomicPureOp.eval, ReductionDsl.toLEBytes]
      have hv : ValFitsW w (aEnc ℓ Pt) (B 8) (AtomicPureOp.eval ℓ Pt .u64LeBytes x) := by
        change (aEnc ℓ Pt (.bytes 8) _).length < 2 ^ w; rw [aEnc_bytes_length, hlen]
        exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw64)
      have hio : (atomicPureOps ℓ Pt).ioW .u64LeBytes x = 3 := by
        change 1 + (((AtomicPureOp.eval ℓ Pt .u64LeBytes x).length + 31) / 32 + 1) = 3; rw [hlen]
      exact ⟨hv, hio.le, by rw [hio]; change 8 + 3 ≤ 11; decide, hlen⟩

private theorem bytesToU64Le_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ (B 8)} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a) (fun _ bs => bs.length ≤ 8) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure .bytesToU64Le a)) (fun _ y => Sat (aEnc ℓ Pt) U64 (1, 64) y) (Ba + 2 ^ 16) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc .bytesToU64Le (K := 3) (M := 11) (by norm_num) (by norm_num) ha
    fun _ bs _ hbs => by
      have hio : (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs ≤ 3 := by change ((bs.length + 31) / 32 + 1) + 1 ≤ 3; omega
      exact ⟨bv_valFitsW_sc hw64 (by decide) _, hio, by change 8 + _ ≤ 11; omega, sat_u64 _⟩

private theorem bytesAppend8_poly_sessOK {L : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hL : L ≤ 2 ^ 24)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ (.prod (B 32) (B 8))}
    {Ba : ℕ} {P_enc : Bytes → Prop}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a)
      (fun _ p => p.1.length ≤ L ∧ p.2.length ≤ 8 ∧ P_enc p.1) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sOpPure .bytesAppend8 a))
      (fun _ (out : Bytes) => ∃ x y : Bytes, out = x ++ y.take 8 ∧ x.length ≤ L ∧ P_enc x) (Ba + 2 ^ 31) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc .bytesAppend8 (K := 2 ^ 20 + 16) (M := 2 ^ 20 + 18)
    (by norm_num) (by norm_num) ha fun _ ⟨x, y⟩ _ ⟨hxL, hy8, hPx⟩ => by
      let out := x ++ y.take 8
      have houtL : out.length ≤ 2 ^ 24 + 8 := by
        dsimp only [out]; rw [List.length_append]
        exact Nat.add_le_add (hxL.trans hL) (List.length_take_le 8 y)
      have hv : ValFitsW w (aEnc ℓ Pt) (B 32) out := by
        change (aEnc ℓ Pt (.bytes 32) out).length < 2 ^ w; rw [aEnc_bytes_length]
        exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 9 houtL) 1)
          (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw64))
      have hio : (atomicPureOps ℓ Pt).ioW .bytesAppend8 (x, y) ≤ 2 ^ 20 + 16 := by
        dsimp only at hxL hy8
        change (1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1)) + ((out.length + 31) / 32 + 1) ≤ _; omega
      exact ⟨hv, hio, by change 2 + _ ≤ _; omega, x, y, rfl, hxL, hPx⟩

end PureLitWrappers


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

theorem ckaSendExpr_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc) :
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [.prod ckaStT BV256, .prod IdKey IdKey] =>
        SatE (.prod ckaStT BV256) (((1, 768), (1, 256)), (1, 256)) (envHd ρ) ∧
        SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ)))
      (lReE (by omega) (liftFig8Expr (ckaSendExpr ℓ Pt C Dh encPt encT lam)))
      (fun _ out =>
        SatE (.prod ckaStT (.prod PtT PtT))
          (((1, 768), (1, 256)), ((1, 768), (1, 768))) out)
      (2 ^ 24) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [ckaSendExpr, liftFig8Expr]
  let P₀ : Env [.prod ckaStT BV256, .prod IdKey IdKey] → Prop := fun ρ =>
    SatE (.prod ckaStT BV256) (((1, 768), (1, 256)), (1, 256)) (envHd ρ) ∧
    SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ))
  have hScrut : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (.fst (.var .zero)))
      (fun _ s =>
        (∀ p, s = .inl p → SatE PtT (1, 768) p) ∧
        (∀ k, s = .inr k → SatE BV256 (1, 256) k)) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      simp only [Expr.eval, env_get_zero_hd]
      exact ⟨fun p hp' => by
          have hs : SatE ckaStT ((1, 768), (1, 256)) (envHd ρ).1 := hp.1.1
          rw [hp'] at hs; exact hs,
        fun k hk' => by
          have hs : SatE ckaStT ((1, 768), (1, 256)) (envHd ρ).1 := hp.1.1
          rw [hk'] at hs; exact hs⟩
  have hPtBase : ∀ {Δ : List (Ty (sSig))} {Qd : Env Δ → Prop}, SOKw A (WD16 (by omega) qc) Qd (lReE (by omega)
          (sessGroupOp .ptBase .unit))
        (fun _ p => SatE PtT (1, 768) p) (2 ^ 20) := fun {Δ} {Qd} => by
    have hu : SOKw A (WD16 (by omega) qc) Qd (lReE (by omega) .unit) (fun _ u => SatE .unit () u) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
    exact (liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .ptBase () hu).conseq
      (fun _ hp => hp) (fun _ _ _ h => h.2 rfl)
      (by
        show 0 + 97 * (24 + 0) + 312 * 1024 + w + 33310 ≤ 2 ^ 20
        exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33310).trans (by norm_num))
  let PL : Env [PtT, .prod ckaStT BV256, .prod IdKey IdKey] → Prop := fun ρL =>
    P₀ (envTl ρL) ∧ SatE PtT (1, 768) (envHd ρL)
  have hx1L : SOKw A (WD16 (by omega) qc) PL (lReE (by omega) (.snd (.var (.succ .zero))))
      (fun _ x => SatE BV256 (1, 256) x) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρL hpL _ => by
      rcases ρL with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hpL.1.1.2
  have hinrX1L : SOKw A (WD16 (by omega) qc) PL (lReE (by omega) (.inr (.snd (.var (.succ .zero)))))
      (fun _ γ' => SatE ckaStT ((1, 768), (1, 256)) γ') 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρL hpL _ => by
      rcases ρL with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hpL.1.1.2
  have hv0L : SOKw A (WD16 (by omega) qc) PL (lReE (by omega) (.var .zero)) (fun _ p => SatE PtT (1, 768) p) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρL hpL _ => by
      rcases ρL with (_ | ⟨_, _⟩); exact hpL.2
  have hPubXL := (liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .ptDh
    ((1, 256), (1, 768)) (liftSessReE_pair_sessOK hx1L hPtBase)).conseq
    (Q' := fun _ p => SatE PtT (1, 768) p) (B' := 2 ^ 21)
    (fun _ hp => hp) (fun _ _ _ h => h.2 rfl) (by
      dsimp only [AtomicGroupOp.dom, BV256, PtT, tyDomBits]
      exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33310).trans (by norm_num))
  have hSecL := (liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .ptDh
    ((1, 256), (1, 768)) (liftSessReE_pair_sessOK hx1L hv0L)).conseq
    (Q' := fun _ p => SatE PtT (1, 768) p) (B' := 2 ^ 20)
    (fun _ hp => hp) (fun _ _ _ h => h.2 rfl) (by
      dsimp only [AtomicGroupOp.dom, BV256, PtT, tyDomBits]
      exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33310).trans (by norm_num))
  have hLeft := (liftSessReE_pair_sessOK hinrX1L (liftSessReE_pair_sessOK hPubXL hSecL)).conseq
    (B' := 2 ^ 22) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  let PR : Env [BV256, .prod ckaStT BV256, .prod IdKey IdKey] → Prop := fun ρR =>
    P₀ (envTl ρR) ∧ SatE BV256 (1, 256) (envHd ρR)
  have hx1R : SOKw A (WD16 (by omega) qc) PR (lReE (by omega) (.snd (.var (.succ .zero))))
      (fun _ x => SatE BV256 (1, 256) x) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρR hpR _ => by
      rcases ρR with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hpR.1.1.2
  have hinrX1R : SOKw A (WD16 (by omega) qc) PR (lReE (by omega) (.inr (.snd (.var (.succ .zero)))))
      (fun _ γ' => SatE ckaStT ((1, 768), (1, 256)) γ') 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρR hpR _ => by
      rcases ρR with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hpR.1.1.2
  have hPubXR := (liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .ptDh
    ((1, 256), (1, 768)) (liftSessReE_pair_sessOK hx1R hPtBase)).conseq
    (Q' := fun _ p => SatE PtT (1, 768) p) (B' := 2 ^ 21)
    (fun _ hp => hp) (fun _ _ _ h => h.2 rfl) (by
      dsimp only [AtomicGroupOp.dom, BV256, PtT, tyDomBits]
      exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33310).trans (by norm_num))
  have hRight := (liftSessReE_pair_sessOK hinrX1R (liftSessReE_pair_sessOK hPubXR (hPtBase (Qd := PR)))).conseq
    (B' := 2 ^ 22) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  exact (liftSessReE_caseSum_sessOK hScrut hLeft hRight).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

theorem prngUpExpr_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc) :
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] =>
        SatE (.prod BV256 PtT) ((1, 256), (1, 768)) (envHd ρ) ∧
        SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ)))
      (lReE (by omega) (liftFig8Expr (prngUpExpr ℓ Pt C Dh encPt encT lam)))
      (fun _ out => SatE (.prod BV256 BV256) ((1, 256), (1, 256)) out)
      (2 ^ 22) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [prngUpExpr, liftFig8Expr]
  let P₀ : Env [.prod BV256 PtT, .prod IdKey IdKey] → Prop := fun ρ =>
    SatE (.prod BV256 PtT) ((1, 256), (1, 768)) (envHd ρ) ∧
    SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ))
  have hv0 : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (.var .zero))
      (fun _ x => SatE (.prod BV256 PtT) ((1, 256), (1, 768)) x) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨_, _⟩); exact hp.1
  have hExt := (liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .extractPrfTag
    ((1, 256), (1, 768)) hv0).conseq (Q' := fun _ prk => SatE BV256 (1, 256) prk) (B' := 2 ^ 20)
    (fun _ hp => hp) (fun _ _ _ h => h.2 rfl) (by
      dsimp only [AtomicGroupOp.dom, BV256, PtT, tyDomBits]
      exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33310).trans (by norm_num))
  exact (liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .rootExpandPrg (1, 256) hExt).conseq
    (fun _ hp => hp) (fun _ _ _ h => h.2 rfl) (by
      dsimp only [AtomicGroupOp.dom, BV256, tyDomBits]
      exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33310).trans (by norm_num))

theorem defaultEExpr_poly_sessOK {nc : ℕ}
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI)) :
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [.unit, .prod IdKey IdKey] =>
        True ∧ SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ)))
      (lReE (by omega) (liftFig8Expr (defaultEExpr ℓ Pt C Dh encPt encT lam)))
      (fun _ out => SatE lctT (nc, ((honestBytesShp ℓ, (1, 64)), (1, 256))) out)
      (2 ^ 25) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [defaultEExpr, liftFig8Expr]
  let P₀ : Env [.unit, .prod IdKey IdKey] → Prop := fun ρ =>
    True ∧ SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ))
  have h0 : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (.nat 0)) (fun _ n => SatE .nat nc n) 0 :=
    sessOK_poly_pure hw64 h10 (Nat.zero_le _) fun _ _ _ => Nat.zero_le _
  have hNil := (bytesLit_poly_sessOK hw64 hw192 A qc 32 [] (by decide) (show 0 ≤ 64 by decide) (P := P₀)).conseq
    (Q' := fun _ bs => SatE (B 32) (honestBytesShp ℓ) bs)
    (B' := 2 ^ 24)
    (fun _ hp => hp) (fun _ (bs : Bytes) _ h => by
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero h.1
      rw [hnil]
      exact ⟨Nat.zero_le _, by rw [aEnc_bytes_length]; exact Nat.le_add_left 1 _⟩)
    le_rfl
  have hTag := u64Lit_poly_sessOK hw64 hw192 A qc 0#64 (P := P₀)
  have hSalt := bv256Lit_poly_sessOK hw64 hw192 A qc 0#256 (P := P₀)
  exact (liftSessReE_pair_sessOK h0
    (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hNil hTag) hSalt)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

theorem chainGenExpr_poly_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {ck : Expr (aFig8Ops) Γ BV256} {Bck : ℕ}
 (hck : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (liftFig8Expr ck)) (fun _ k => SatE BV256 (1, 256) k) Bck) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (liftFig8Expr (chainGenExpr ℓ Pt C Dh encPt encT lam ck)))
      (fun _ out => SatE (.prod BV256 BV256) ((1, 256), (1, 256)) out)
      (Bck + 2 ^ 26) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [chainGenExpr, liftFig8Expr]
  let P₁ : Env (BV256 :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ SatE BV256 (1, 256) (envHd ρ₁)
  have hv0 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) (.var .zero)) (fun _ k => SatE BV256 (1, 256) k) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2
  have hHmac1 : ∀ (b0 : BitVec 8), SOKw A (WD16 (by
            omega) qc) P₁ (lReE (by omega) (sessSymOp (.hmacSha256Op 1)
            (.pair (.var .zero) (sOpPure (.bytesLit 1 [b0]) .unit))))
        (fun _ k => SatE BV256 (1, 256) k) (2 ^ 25) := fun b0 => by
    have hLit := (bytesLit_poly_sessOK hw64 hw192 A qc 1 [b0] (by decide) (show 1 ≤ 64 by decide) (P := P₁)).conseq
      (Q' := fun _ bs => SatE (B 1) (1, 10) bs)
      (B' := 2 ^ 24)
      (fun _ hp => hp)
      (fun _ _ _ h => by dsimp only [List.length_cons, List.length_nil] at h; exact h.2)
      le_rfl
    have hb1 : bits (1 : ℕ) = 1 := rfl
    exact (liftSessReE_symOp_poly_sessOK hw64 hPt hℓ A qc hSuite (.hmacSha256Op 1)
      ((1, 256), (1, 10)) (liftSessReE_pair_sessOK hv0 hLit)).conseq
      (fun _ hp => hp) (fun _ _ _ h => h.2 rfl)
      (by
        dsimp only [AtomicSymOp.dom, BV256, B, tyDomBits, sessOpAnsCapLocal]
        change (0 + 2 ^ 24) + 97 * (24 + 2 * bits (1 : ℕ) + (256 + 10)) + 632 * 1024 + w + 33630 ≤ 2 ^ 25
        rw [hb1]
        exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33630).trans (by norm_num))
  exact (liftSessReE_letE_sessOK (t := .prod BV256 BV256)
    (Qb := fun _ out => SatE (.prod BV256 BV256) ((1, 256), (1, 256)) out)
    hck (liftSessReE_pair_sessOK (hHmac1 _) (hHmac1 _))) <~
    (Nat.add_le_add_left (by norm_num) Bck)

theorem aeadEncExpr_poly_sessOK {nc : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnc : nc < 2 ^ 62)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc) :
    let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
    let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), (pqShp, ((1, 256), (3, 577))))
    let argT : Ty (sSig) := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT)
    let argShp : Shp argT := ((1, 256), ((((nc, (nc, (1, 768))), lpubShp), (ℓ / 32 + 1, 8 * ℓ))))
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [argT, .prod IdKey IdKey] =>
        SatE argT argShp (envHd ρ) ∧
        SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ)))
      (lReE (by omega) (liftFig8Expr (aeadEncExpr ℓ Pt C Dh encPt encT lam)))
      (fun _ out =>
        SatE wireSaltCtT ((honestBytesShp ℓ, (1, 64)), (1, 256)) out)
      (2 ^ 37 + 2 ^ 36) := by
  intro pqShp lpubShp argT argShp
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hDomLe : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
    dsimp only [outerPrimCap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
  have hAnsLe : sessOpAnsCapLocal ℓ (.sym .signalMsgEncode) ≤ 18 * 10 ^ 6 + 2 ^ 14 := by
    dsimp only [sessOpAnsCapLocal]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
  dsimp only [aeadEncExpr, liftFig8Expr]
  let P₀ : Env [argT, .prod IdKey IdKey] → Prop := fun ρ =>
    SatE argT argShp (envHd ρ) ∧
    SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ))
  have hSeed0 : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (.fst (.var .zero)))
      (fun _ s => SatE BV256 (1, 256) s) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨_, _⟩); exact hp.1.1
  have hSaltSome0 : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega)
        (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero)))))))))
      (fun _ s => SatE (.opt BV256) (1, 256) s) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨_, _⟩); exact hp.1.2.1.2.2.2.1
  let mksT : Ty (sSig) := .prod BV256 (.prod BV256 (.prod BV128 U32))
  let mksShp : Shp mksT := ((1, 256), ((1, 256), ((1, 128), (1, 32))))
  have hMks := (liftSessReE_symOp_poly_sessOK hw64 hPt hℓ A qc hSuite .deriveMsgKeys
    ((1, 256), ((1, 32), (1, 256))) (liftSessReE_pair_sessOK hSeed0
      (liftSessReE_pair_sessOK (u32Lit_poly_sessOK hw64 hw192 A qc 0#32) hSaltSome0))).conseq
    (Q' := fun _ mks => SatE mksT mksShp mks)
    (B' := 2 ^ 24)
    (fun _ hp => hp) (fun _ _ _ h => h.2 rfl) (by
      dsimp only [AtomicSymOp.dom, BV256, U32, tyDomBits, sessOpAnsCapLocal]
      exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33630).trans (by norm_num))
  let P₁ : Env [mksT, argT, .prod IdKey IdKey] → Prop := fun ρ₁ => P₀ (envTl ρ₁) ∧ SatE mksT mksShp (envHd ρ₁)
  have hEncArg1 : SOKw A (WD16 (by
          omega) qc) P₁ (lReE (by omega) (.pair (.fst (.var .zero))
          (.pair (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.var (.succ .zero)))))))
      (fun _ x =>
        SatE (.prod BV256 (.prod BV128 PlainT))
          ((1, 256), ((1, 128), (ℓ / 32 + 1, 8 * ℓ))) x) 0 :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial, trivial⟩ fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩)
      exact ⟨hp₁.2.1, hp₁.2.2.2.1, hp₁.1.1.2.2⟩
  have hCt := (liftSessReE_symOp_poly_sessOK hw64 hPt hℓ A qc hSuite .aes256CbcEnc
    ((1, 256), ((1, 128), (ℓ / 32 + 1, 8 * ℓ))) hEncArg1).conseq (Q' := fun _ ct => SatE (B 32) pqShp ct)
    (B' := 2 ^ 34)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by
      dsimp only [AtomicSymOp.dom, BV256, BV128, PlainT, tyDomBits]
      have hdom : 24 + (256 + (128 + 8 * ℓ)) ≤ 8 * 10 ^ 6 + 408 :=
        Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
          (Nat.mul_le_mul_left 8 (Nat.le_of_lt hℓ)) 128) 256) 24
      have hans : sessOpAnsCapLocal ℓ (.sym .aes256CbcEnc) ≤ 18 * 10 ^ 6 + 2 ^ 14 := hAnsLe
      have hm := Nat.add_le_add (Nat.mul_le_mul_left 97 hdom) (Nat.mul_le_mul_left 632 hans)
      change 0 + 97 * (24 + (256 + (128 + 8 * ℓ))) +
        632 * sessOpAnsCapLocal ℓ (.sym .aes256CbcEnc) + w + 33630 ≤ 2 ^ 34
      rw [Nat.zero_add]
      exact (Nat.add_le_add_right (Nat.add_le_add hm hw192) 33630).trans (by norm_num))
  have hHdrSnd1 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega)
        (.snd (.snd (.fst (.fst (.snd (.var (.succ .zero))))))))
      (fun _ y => ∀ p, y = some p → SatE PtT (1, 768) p) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ p hp' => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨⟨_, ⟨⟨⟨_, _, T?⟩, _⟩, _⟩⟩, _⟩⟩)
      have hs := hp₁.1.1.2.1.1.2.2
      dsimp only [Expr.eval, Env.get, env_get_zero, env_get_succ] at hp'
      rw [hp'] at hs; exact hs
  have hPtEncSome : SOKw A (WD16 (by omega) qc)
      (fun ρ' : Env [PtT, mksT, argT, .prod IdKey IdKey] =>
        P₁ (envTl ρ') ∧ SatE PtT (1, 768) (envHd ρ'))
      (lReE (by omega) (sessPtEncOp .ptEncPk (.var .zero)))
      (fun _ pk => SatE PK (2, 256) pk) (2 ^ 20) := by
    have hv : SOKw A (WD16 (by omega) qc)
        (fun ρ' : Env [PtT, mksT, argT, .prod IdKey IdKey] =>
          P₁ (envTl ρ') ∧ SatE PtT (1, 768) (envHd ρ'))
        (lReE (by omega) (.var .zero))
        (fun _ p => SatE PtT (1, 768) p) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨_, _⟩); exact hp'.2
    exact (liftSessReE_ptEnc_poly_sessOK hw64 hPt hℓ A qc hSuite hv).conseq (fun _ hp => hp) (fun _ _ _ h => h)
      (by exact (Nat.add_le_add_right (Nat.zero_add w ▸ hw192) 300000).trans (by norm_num))
  have hSrk := (liftSessReE_caseOpt_sessOK hHdrSnd1
    ((pkLitE_sessOK hw64 hw192 A qc (P := P₁) dummyKey).conseq (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num : 2 ^ 18 ≤ 2 ^ 20))
    hPtEncSome).conseq (B' := 2 ^ 21) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hSubI1 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega)
        (.sub (.fst (.fst (.fst (.snd (.var (.succ .zero)))))) (.nat 1)))
      (fun _ n => n < 2 ^ 62) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
      simp only [Expr.eval, env_get_succ_tl, env_get_zero_hd]
      have hi : (envHd (envTl ρ₁)).2.1.1.1 ≤ nc := hp₁.1.1.2.1.1.1
      exact lt_of_le_of_lt ((Nat.sub_le _ 1).trans hi) hnc
  have hCtrU32 := u32OfNat_poly_sessOK hw64 hw192 A qc hSubI1
  have hPn1 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) (.fst (.snd (.fst (.snd (.var (.succ .zero)))))))
      (fun _ pn => SatE U32 (1, 32) pn) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.1.2.1.2.1
  have hSHdr := (liftSessReE_pair_sessOK (u8Lit_poly_sessOK hw64 hw192 A qc currentVersion (P := P₁))
    (liftSessReE_pair_sessOK hSrk (liftSessReE_pair_sessOK hCtrU32 hPn1))).conseq
    (B' := 2 ^ 22) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hTailSig : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega)
        (let vMks : Expr _ [mksT, argT, .prod IdKey IdKey] mksT := .var .zero
         let vArg1 : Expr _ [mksT, argT, .prod IdKey IdKey] argT := .var (.succ .zero)
         let vAux1 : Expr _ [mksT, argT, .prod IdKey IdKey] (.prod IdKey IdKey) := .var (.succ (.succ .zero))
         let ad1 := Expr.fst (.snd vArg1)
         let hdr1 := Expr.snd (.fst ad1)
         let pub1 := Expr.snd ad1
         let ids := Expr.ite (.eqN (.modK 2 (.fst hdr1)) (.nat 1)) vAux1 (.pair (.snd vAux1) (.fst vAux1))
         .pair (.fst (.snd pub1))
           (.pair (.snd (.snd (.snd pub1))) (.pair (.fst ids) (.pair (.snd ids) (.fst (.snd vMks)))))))
      (fun _ t =>
        SatE (.prod (B 32) (.prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256))))
          (pqShp, ((3, 577), ((2, 256), ((2, 256), (1, 256))))) t) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
      have hpub := hp₁.1.1.2.1.2
      have hids0 := hp₁.1.2
      simp only [Expr.eval, env_get_succ_tl, env_get_zero_hd]
      refine ⟨hpub.2.1, hpub.2.2.2, ?_⟩
      split_ifs
      · exact ⟨hids0.1, hids0.2, hp₁.2.2.1⟩
      · exact ⟨hids0.2, hids0.1, hp₁.2.2.1⟩
  have hRaw := (liftSessReE_symOp_poly_sessOK hw64 hPt hℓ A qc hSuite .signalMsgEncode
    (((1, 8), ((2, 256), ((1, 32), (1, 32)))), (pqShp, (pqShp, ((3, 577), ((2, 256), ((2, 256), (1, 256)))))))
    (liftSessReE_pair_sessOK hSHdr (liftSessReE_pair_sessOK hCt hTailSig))).conseq
    (Q' := fun _ raw => SatE (B 32) pqShp raw)
    (B' := 2 ^ 36)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by
      dsimp only [AtomicSymOp.dom, signalHdrT, U8, PK, U32, B, IdKey, BV256, tyDomBits]
      have hdom : 24 + ((8 + (256 + (32 + 32))) +
          (outerPrimCap ℓ + (outerPrimCap ℓ + ((1 + 577) + (256 + (256 + 256)))))) ≤
          2 * (18 * 10 ^ 6 + 2 ^ 23) + 1700 := by
        have hp2 := Nat.add_le_add hDomLe (Nat.add_le_add_right hDomLe ((1 + 577) + (256 + (256 + 256))))
        exact (Nat.add_le_add_left (Nat.add_le_add_left hp2 (8 + (256 + (32 + 32)))) 24).trans (by norm_num)
      change (2 ^ 22 + (2 ^ 34 + 0)) +
        97 * (24 + ((8 + (256 + (32 + 32))) +
          (outerPrimCap ℓ + (outerPrimCap ℓ + ((1 + 577) + (256 + (256 + 256))))))) +
        632 * sessOpAnsCapLocal ℓ (.sym .signalMsgEncode) + w + 33630 ≤ 2 ^ 36
      have h1 := Nat.add_le_add_left (Nat.mul_le_mul_left 97 hdom) (2 ^ 22 + (2 ^ 34 + 0))
      have h2 := Nat.add_le_add h1 (Nat.mul_le_mul_left 632 hAnsLe)
      have h3 := Nat.add_le_add h2 hw192
      exact (Nat.add_le_add_right h3 33630).trans (by norm_num))
  let P₂ : Env [B 32, mksT, argT, .prod IdKey IdKey] → Prop := fun ρ₂ =>
    P₁ (envTl ρ₂) ∧ SatE (B 32) pqShp (envHd ρ₂)
  have hRawLen : ∀ bs : Bytes, SatE (B 32) pqShp bs → bs.length ≤ 2 ^ 22 :=
    fun bs hbs => (bytes_len_le_of_sat (m := 32) hbs).trans
      ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num))
  have hvRaw : SOKw A (WD16 (by omega) qc) P₂ (lReE (by omega) (.var .zero)) (fun _ bs => bs.length ≤ 2 ^ 22) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨raw, _⟩); exact hRawLen raw hp₂.2
  have hLenRaw := bytesLen_poly_sessOK hw64 hw192 A qc 32 (by decide) (L := 2 ^ 22) (by norm_num) hvRaw
  have hNE : SOKw A (WD16 (by omega) qc) P₂ (lReE (by omega) (.sub (sOpPure (.bytesLen 32) (.var .zero)) (.nat 8)))
      (fun _ n => n < 2 ^ 60) (2 ^ 33) := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hLenRaw
    refine SessOK.ret A _ (fun ρ₂ hp₂ hρ₂ => ⟨hLenRaw.fits ρ₂ hp₂ hρ₂, lt_of_lt_of_le (by norm_num) h2pow⟩)
      (fun ρ₂ hp₂ hρ₂ => ?_)
      (fun ρ₂ hp₂ hρ₂ => by
        have hd := hLenRaw.dyn ρ₂ hp₂ hρ₂
        dsimp only [dynX] at hd
        dsimp only [exprWork]; rw [Nat.add_zero]
        exact hd.trans (by norm_num))
    have hL22 := hLenRaw.post ρ₂ hp₂ hρ₂ _ (pure_mem_gsupp_poly _)
    exact lt_of_le_of_lt ((Nat.sub_le _ 8).trans hL22) (by norm_num)
  have hPairNRaw : SOKw A (WD16 (by omega) qc) P₂ (lReE (by omega)
        (.pair (.sub (sOpPure (.bytesLen 32) (.var .zero)) (.nat 8)) (.var .zero)))
      (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2 ^ 22) (2 ^ 33) :=
    (liftSessReE_pair_sessOK hNE hvRaw).conseq (fun _ hp => hp) (fun _ _ _ h => h) (Nat.add_zero _).le
  have hSer : SOKw A (WD16 (by
          omega) qc) P₂ (lReE (by omega) (sOpPure (.bytesTake 32)
          (.pair (.sub (sOpPure (.bytesLen 32) (.var .zero)) (.nat 8)) (.var .zero))))
      (fun _ ser => SatE (B 32) (honestBytesShp ℓ) ser) (2 ^ 35) := by
    have hTake := bytesTake_poly_sessOK hw64 hw192 A qc 32 (by decide) (L := 2 ^ 22) (by norm_num) hPairNRaw
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl] at hTake ⊢
    refine SessOK.ret A _ (fun ρ₂ hp₂ hρ₂ => hTake.fits ρ₂ hp₂ hρ₂) (fun ρ₂ hp₂ _ => ?_)
      (fun ρ₂ hp₂ hρ₂ => by
        have hd := hTake.dyn ρ₂ hp₂ hρ₂; dsimp only [dynX] at hd
        exact hd.trans (by norm_num))
    rcases ρ₂ with (_ | ⟨raw, tl⟩)
    have hrawEnc : (sEnc (.bytes 32) raw).length ≤ outerPrimCap ℓ := hp₂.2.2
    rw [aEnc_bytes_length] at hrawEnc
    let d0 : ℕ := (Expr.sub (sOpPure (.bytesLen 32) (.var .zero)) (.nat 8) :
      Expr (aSessOps) _ .nat).eval (.cons raw tl)
    let ser : Bytes := raw.take d0
    have hserLe : ser.length ≤ raw.length := List.length_take_le' d0 raw
    have hserEnc : (sEnc (.bytes 32) ser).length ≤ outerPrimCap ℓ := by
      rw [aEnc_bytes_length]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hserLe) 1).trans hrawEnc
    have hseHon : outerPrimCap ℓ ≤ 9 * L_honest ℓ + 1 := by
      dsimp only [outerPrimCap, L_honest]
      have h1 : 18 * ℓ ≤ 9 * (6 * ℓ) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right ℓ (by decide)
      have h2 : 2 ^ 23 ≤ 9 * 2 ^ 22 + 1 := by norm_num
      calc 18 * ℓ + 2 ^ 23 ≤ 9 * (6 * ℓ) + (9 * 2 ^ 22 + 1) := Nat.add_le_add h1 h2
        _ = 9 * (6 * ℓ + 2 ^ 22) + 1 := by rw [Nat.left_distrib, Nat.add_assoc]
    exact sat_honestBytesShp_of_enc_le
      (sb := (ser.length + 31) / 32) (se := outerPrimCap ℓ) ⟨le_rfl, hserEnc⟩ hseHon
  have hDropRaw := (bytesDrop_poly_sessOK hw64 hw192 A qc 32 (by decide)
    (L := 2 ^ 22) (by norm_num) hPairNRaw).conseq (B' := 2 ^ 35)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hTake8 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 32 8 (by decide) (by decide)
    (L := 2 ^ 22) (by norm_num) hDropRaw).conseq
    (Q' := fun _ (bs : Bytes) => bs.length ≤ 8) (B' := 2 ^ 35 + 2 ^ 34)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hTag := (bytesToU64Le_poly_sessOK hw64 hw192 A qc hTake8).conseq
    (B' := 2 ^ 35 + 2 ^ 34 + 2 ^ 16) (fun _ hp => hp) (fun _ _ _ h => h) le_rfl
  have hSalt2 : SOKw A (WD16 (by omega) qc) P₂ (lReE (by omega)
        (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
      (fun _ s => SatE BV256 (1, 256) s) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩)
      exact hp₂.1.1.1.2.1.2.2.2.1
  have hOut2 := (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hSer hTag) hSalt2).conseq
    (B' := 2 ^ 36 + 2 ^ 35) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  exact (liftSessReE_letE_sessOK (t := wireSaltCtT)
    (Qb := fun _ out => SatE wireSaltCtT ((honestBytesShp ℓ, (1, 64)), (1, 256)) out)
    hMks
    (liftSessReE_letE_sessOK (t := wireSaltCtT)
      (Qb := fun _ out => SatE wireSaltCtT ((honestBytesShp ℓ, (1, 64)), (1, 256)) out)
      hRaw hOut2)).conseq (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)

theorem fsSendExpr_poly_sessOK {q j : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc) :
    let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
    let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), (pqShp, ((1, 256), (3, 577))))
    let fsArgT : Ty (sSig) := .prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT))
    let fsArgShp : Shp fsArgT :=
      (((1, 256), natCap j), ((natCap (j + 1), (1, 768)), (lpubShp, (ℓ / 32 + 1, 8 * ℓ))))
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [fsArgT, .prod IdKey IdKey] =>
        SatE fsArgT fsArgShp (envHd ρ) ∧
        SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ)))
      (lReE (by omega) (liftFig8Expr (fsSendExpr ℓ Pt C Dh encPt encT lam)))
      (fun _ out =>
        SatE (.prod fsSendStT lctT)
          (((1, 256), natCap (j + 1)), (natCap (j + 1), ((honestBytesShp ℓ, (1, 64)), (1, 256)))) out)
      (2 ^ 38) := by
  intro pqShp lpubShp fsArgT fsArgShp
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hncLt62 : natCap (j + 1) < 2 ^ 62 := by
    dsimp only [natCap]
    have hjm : (j + 1) * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hjm _) (by norm_num)
  dsimp only [fsSendExpr, liftFig8Expr]
  let P₀ : Env [fsArgT, .prod IdKey IdKey] → Prop := fun ρ =>
    SatE fsArgT fsArgShp (envHd ρ) ∧
    SatE (.prod IdKey IdKey) ((2, 256), (2, 256)) (envHd (envTl ρ))
  have hCk0 : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (liftFig8Expr (.fst (.fst (.var .zero)))))
      (fun _ ck => SatE BV256 (1, 256) ck) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨_, _⟩); exact hp.1.1.1
  have hChGen := chainGenExpr_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite hCk0
  let P₁ : Env [.prod BV256 BV256, fsArgT, .prod IdKey IdKey] → Prop := fun ρ₁ =>
    P₀ (envTl ρ₁) ∧ SatE (.prod BV256 BV256) ((1, 256), (1, 256)) (envHd ρ₁)
  have hncStep : natCap j + 1 ≤ natCap (j + 1) := by
    dsimp only [natCap]; rw [Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_left (by decide : 1 ≤ 25010) _
  have hI1 : ∀ ρ₁, P₁ ρ₁ → exprFitsW w (sEnc) (Expr.add (.snd (.fst (.var (.succ .zero)))) (.nat 1) :
          Expr (aSessOps)
            [.prod BV256 BV256, fsArgT, .prod IdKey IdKey] .nat) ρ₁ ∧
      (Expr.add (.snd (.fst (.var (.succ .zero)))) (.nat 1) : Expr (aSessOps)
            [.prod BV256 BV256, fsArgT, .prod IdKey IdKey] .nat).eval ρ₁ ≤
        natCap (j + 1) := fun ρ₁ hp₁ => by
    simp only [exprFitsW, Expr.eval, env_get_succ_tl, env_get_zero_hd]
    have hli : (envHd (envTl ρ₁)).1.2 ≤ natCap j := hp₁.1.1.1.2
    have hle1 : (envHd (envTl ρ₁)).1.2 + 1 ≤ natCap (j + 1) := (Nat.add_le_add_right hli 1).trans hncStep
    exact ⟨⟨trivial, lt_of_lt_of_le (by norm_num) h2pow,
      lt_of_le_of_lt hle1 (lt_of_lt_of_le (lt_trans hncLt62 (by norm_num)) h2pow)⟩, hle1⟩
  let aeadArgT : Ty (sSig) := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT)
  let aeadArgShp : Shp aeadArgT :=
    ((1, 256), ((((natCap (j + 1), (natCap (j + 1), (1, 768))), lpubShp), (ℓ / 32 + 1, 8 * ℓ))))
  let encArgF : Expr (aFig8Ops) [.prod BV256 BV256, fsArgT, .prod IdKey IdKey] aeadArgT :=
    .pair (.snd (.var .zero))
      (.pair (.pair (.pair (.add (.snd (.fst (.var (.succ .zero)))) (.nat 1)) (.fst (.snd (.var (.succ .zero)))))
        (.fst (.snd (.snd (.var (.succ .zero))))))
        (.snd (.snd (.snd (.var (.succ .zero))))))
  have hEncArg : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) (liftFig8Expr encArgF))
      (fun _ x => SatE aeadArgT aeadArgShp x) 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ⟨trivial, ⟨⟨(hI1 ρ₁ hp₁).1, trivial⟩, trivial⟩, trivial⟩)
      (fun ρ₁ hp₁ _ => ?_)
      (fun ρ₁ _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρ₁])
    have hiLe := (hI1 ρ₁ hp₁).2
    rcases ρ₁ with (_ | ⟨cg, _ | ⟨⟨_, ⟨hdr, pub, pl⟩⟩, _⟩⟩)
    exact ⟨hp₁.2.2, ⟨⟨hiLe, hp₁.1.1.2.1⟩, hp₁.1.1.2.2.1⟩, hp₁.1.1.2.2.2⟩
  have hAead := appAux_poly_sessOK hw64 A qc (f := aeadEncExpr ℓ Pt C Dh encPt encT lam)
    (arg := encArgF) (.succ (.succ .zero))
    (fun ρ₁ hp₁ => by rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _ | ⟨ids, _⟩⟩⟩); exact hp₁.1.2) hEncArg
    (aeadEncExpr_poly_sessOK hw64 hw192 hncLt62 hPt hℓ A qc hSuite)
  have hFsState : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega)
        (.pair (.fst (.var .zero)) (.add (.snd (.fst (.var (.succ .zero)))) (.nat 1))))
      (fun _ ss => SatE fsSendStT ((1, 256), natCap (j + 1)) ss) 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    exact SessOK.ret A _ (fun ρ₁ hp₁ _ => ⟨trivial, (hI1 ρ₁ hp₁).1⟩)
      (fun ρ₁ hp₁ _ => by
        have hiLe := (hI1 ρ₁ hp₁).2
        rcases ρ₁ with (_ | ⟨cg, _ | ⟨_, _⟩⟩)
        exact ⟨hp₁.2.1, hiLe⟩)
      (fun ρ₁ _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρ₁])
  have hI1Expr : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega)
        (.add (.snd (.fst (.var (.succ .zero)))) (.nat 1)))
      (fun _ i => SatE .nat (natCap (j + 1)) i) 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    exact SessOK.ret A _ (fun ρ₁ hp₁ _ => (hI1 ρ₁ hp₁).1) (fun ρ₁ hp₁ _ => (hI1 ρ₁ hp₁).2)
      (fun ρ₁ _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρ₁])
  exact (liftSessReE_letE_sessOK (t := .prod fsSendStT lctT)
    (Qb := fun _ out =>
      SatE (.prod fsSendStT lctT)
        (((1, 256), natCap (j + 1)), (natCap (j + 1), ((honestBytesShp ℓ, (1, 64)), (1, 256)))) out)
    hChGen
    (liftSessReE_pair_sessOK hFsState (liftSessReE_pair_sessOK hI1Expr hAead))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

theorem defaultMcAtomicE_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop} :
    let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
    let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), (pqShp, ((1, 256), (3, 577))))
    SOKw A (WD16 (by omega) qc) P
      (lReE (by
          omega) (defaultMcAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (fun _ out =>
        SatE (.prod (.prod lpubT PlainT) BV256)
          ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256)) out)
      (2 ^ 28) := by
  intro pqShp lpubShp
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [defaultMcAtomicE, opPure]
  have hNil := (bytesLit_poly_sessOK hw64 hw192 A qc 32 [] (by decide) (show 0 ≤ 64 by decide) (P := P)).conseq
    (Q' := fun _ bs => SatE (B 32) pqShp bs)
    (B' := 2 ^ 24)
    (fun _ hp => hp) (fun _ (bs : Bytes) _ h => by
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero h.1
      rw [hnil]
      exact ⟨Nat.zero_le _, by
        rw [aEnc_bytes_length]
        dsimp only [outerPrimCap]
        exact le_trans (by decide : 1 ≤ 2 ^ 23) (Nat.le_add_left _ _)⟩)
    le_rfl
  have hNoneAddr : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.none : Expr (aSessOps) Γ (.opt (B 32))))
      (fun _ a => SatE (.opt (B 32)) (3, 577) a) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  exact (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK
        (u32Lit_poly_sessOK hw64 hw192 A qc 0#32 (P := P))
        (liftSessReE_pair_sessOK hNil
          (liftSessReE_pair_sessOK (bv256Lit_poly_sessOK hw64 hw192 A qc _ (P := P)) hNoneAddr)))
      (plainDefault_poly_sessOK hw64 hw192 hℓ A qc (P := P)))
    (bv256Lit_poly_sessOK hw64 hw192 A qc 0#256 (P := P))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

end AutoVars

@[expose] def fig8StMidShp {ℓ : ℕ} (q j : ℕ) {Pt : Type} : Shp (fig8StT (ℓ := ℓ) (Pt := Pt)) :=
  ((), ((1, 256), (((1, 256), natCap j), (((1, 256), (natCap j, (skCap q, (natCap j, (1, 256))))),
     (((1, 768), (1, 256)), ((1, 768), natCap (j + 1)))))))


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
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

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem fig8StShp_mono_mid (q j : ℕ) :
    Shp.Le (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 (fig8StMidShp q j) := by
  have hnc : natCap j ≤ natCap (j + 1) := by dsimp only [natCap]; omega
  exact ⟨trivial, ⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, le_rfl⟩,
    ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl, le_rfl, ⟨le_rfl, le_rfl⟩⟩,
    ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩, hnc⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem fig8StMidShp_mono_succ (q j : ℕ) :
    Shp.Le (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8StMidShp q j) (keptShp q (j + 1)).1 := by
  have hnc : natCap j ≤ natCap (j + 1) := by dsimp only [natCap]; omega
  exact ⟨trivial, ⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, hnc⟩,
    ⟨⟨le_rfl, le_rfl⟩, hnc, le_rfl, hnc, ⟨le_rfl, le_rfl⟩⟩,
    ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩

private theorem sendsInPlus1_poly_sessOK
 (hw64 : 64 ≤ w)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 (pE : Expr (aSessOps) Γ .bool)
 (tE : Expr (aSessOps) Γ .nat)
 (hp : exprNoOpArithConsB 10 pE = true)
 (ht : exprNoOpArithConsB 10 tE = true)
 (htBnd : ∀ ρ, P ρ → tE.eval ρ < 2 ^ 62) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (sendsInE pE (.add tE (.nat 1))))
      (fun _ _ => True) 0 := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hnoOp : exprNoOp (sendsInE pE (.add tE (.nat 1))) = true := by
    have hp0 := exprNoOp_of_noOpArithConsB pE hp
    have ht0 := exprNoOp_of_noOpArithConsB tE ht
    dsimp only [sendsInE, Expr.v0, exprNoOp, AutoSessOuterdfSimPolyBase.noOpE]
    simp only [hp0, ht0, Bool.and_true]
  rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ (qFree_of_exprNoOp _ _ hnoOp)]
  refine SessOK.ret A _ (fun ρ hP _ => ?_) (fun _ _ _ => trivial)
    (fun ρ _ _ => by rw [exprWork_of_exprNoOp _ _ hnoOp ρ])
  have hpF := exprFitsW_of_noOpArithCons (sEnc) h10 pE (exprNoOpArithCons_of_B hp) ρ
  have htF := exprFitsW_of_noOpArithCons (sEnc) h10 tE (exprNoOpArithCons_of_B ht) ρ
  have haddF : Fits w (tE.eval ρ + 1) :=
    lt_of_lt_of_le (lt_trans (Nat.add_lt_add_right (htBnd ρ hP) 1) (by norm_num)) h2pow
  simp only [sendsInE, Expr.v0, exprFitsW]
  refine ⟨⟨hpF, htF, lt_of_lt_of_le (by norm_num) h2pow, haddF⟩, trivial, ?_⟩
  split_ifs <;>
    exact ⟨⟨lt_of_lt_of_le (by norm_num) h2pow, trivial⟩, lt_of_lt_of_le (by norm_num) h2pow⟩

theorem fig8SendStepAtomicE_none_poly_sessOK {q j : ℕ}
 [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stE : Expr (aSessOps) Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
 (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE)
 (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 st) 0) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (fig8SendStepAtomicE idA idB 0 stE .none))
      (fun _ out =>
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 out.2.1 ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) out.2.2)
      (2 ^ 39) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hncjLt61 : natCap j < 2 ^ 61 := by
    dsimp only [natCap]
    have hjm : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hjm _) (by norm_num)
  have hncjLt62 : natCap j < 2 ^ 62 := lt_trans hncjLt61 (by norm_num)
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), (pqShp, ((1, 256), (3, 577))))
  let mcT : Ty (sSig) := .prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) BV256
  let mcShp : Shp mcT := ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256))
  dsimp only [fig8SendStepAtomicE, eLet]
  have hNoneOpt : SOKw A (WD16 (by omega) qc) P (lReE (by omega) (.none : Expr (aSessOps) Γ (.opt mcT)))
      (fun _ y => ∀ x, y = some x → False) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ _ h => nomatch h
  have hMcDead : SOKw A (WD16 (by omega) qc) (fun ρ' : Env (mcT :: Γ) => P (envTl ρ') ∧ False)
      (lReE (by omega) .v0)
      (fun _ out => SatE mcT mcShp out) (2 ^ 28) :=
    sessOK_poly_pure hw64 h10 trivial fun _ hp' _ => False.elim hp'.2
  have hMc := (liftSessReE_caseOpt_sessOK hNoneOpt
    (defaultMcAtomicE_poly_sessOK hw64 hw192 hℓ A qc (P := P)) hMcDead).conseq
    (B' := 2 ^ 28) (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add _).le
  let outerT : Ty (sSig) := .prod (fig8StT (ℓ := ℓ) (Pt := Pt)) mcT
  let P₀ : Env (outerT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ (SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 (envHd ρ₀).1 ∧ SatE mcT mcShp (envHd ρ₀).2)
  have hSendsNext : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega)
        (sendsInE (f8Id (.fst .v0)) (.add (f8Tcur (.fst .v0)) (.nat 1))))
      (fun _ _ => True) 0 :=
    sendsInPlus1_poly_sessOK hw64 A qc (f8Id (.fst .v0)) (f8Tcur (.fst .v0)) rfl rfl fun ρ₀ hp₀ => by
      rcases ρ₀ with (_ | ⟨⟨st, _⟩, _⟩)
      have htc : st.2.2.2.2.2.2 ≤ natCap j := hp₀.2.1.2.2.2.2.2.2
      exact lt_of_le_of_lt htc hncjLt62
  have hS1False : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (.fst .v0))
      (fun _ s1 => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8StMidShp q j) s1)
      (2 ^ 26) :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨⟨st, _⟩, _⟩)
      exact sat_mono (sEnc) (fig8StT (ℓ := ℓ) (Pt := Pt)) _ _ st (fig8StShp_mono_mid q j) hp₀.2.1
  have hCkaArg : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (.pair (f8Gamma (.fst .v0)) (.snd (.snd .v0))))
      (fun _ x => SatE (.prod ckaStT BV256) (((1, 768), (1, 256)), (1, 256)) x) 0 :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial⟩ fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨⟨st, _⟩, _⟩)
      exact ⟨hp₀.2.1.2.2.2.2.1, hp₀.2.2.2⟩
  have hCkaCall := runFig8WithIds_send_poly_sessOK hw64 hw192 idA idB A qc hCkaArg
    (ckaSendExpr_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite)
  let ckaOutT : Ty (sSig) := .prod ckaStT (.prod PtT PtT)
  let P₀C : Env (ckaOutT :: outerT :: Γ) → Prop := fun ρC =>
    P₀ (envTl ρC) ∧ SatE ckaOutT (((1, 768), (1, 256)), ((1, 768), (1, 768))) (envHd ρC)
  have hPrngArg : SOKw A (WD16 (by omega) qc) P₀C (lReE (by omega) (.pair (f8Root (.fst .v1)) (.snd (.snd .v0))))
      (fun _ x => SatE (.prod BV256 PtT) ((1, 256), (1, 768)) x) 0 :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial⟩ fun ρC hpC _ => by
      rcases ρC with (_ | ⟨_, _ | ⟨_, _⟩⟩)
      exact ⟨hpC.1.2.1.2.1, hpC.2.2.2⟩
  have hPrngCall := runFig8WithIds_send_poly_sessOK hw64 hw192 idA idB A qc hPrngArg
    (prngUpExpr_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite)
  let P₀CP : Env (.prod BV256 BV256 :: ckaOutT :: outerT :: Γ) → Prop := fun ρP =>
    P₀C (envTl ρP) ∧ SatE (.prod BV256 BV256) ((1, 256), (1, 256)) (envHd ρP)
  have hMkS1 : SOKw A (WD16 (by omega) qc) P₀CP (lReE (by omega)
        (f8Mk (f8Id (.fst .v2)) (.fst .v0) (.some (.pair (.snd .v0) (.nat 0)))
          (f8VR (.fst .v2)) (.fst .v1) (.some (.fst (.snd .v1)))
          (.add (f8Tcur (.fst .v2)) (.nat 1))))
      (fun _ s1 => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8StMidShp q j) s1) 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ rfl]
    refine SessOK.ret A _ (fun ρP hpP _ => ?_) (fun ρP hpP _ => ?_)
      (fun ρP _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρP])
    · have htc : (envHd (envTl (envTl ρP))).1.2.2.2.2.2.2 ≤ natCap j :=
        hpP.1.1.2.1.2.2.2.2.2.2
      have htc1 : Fits w ((envHd (envTl (envTl ρP))).1.2.2.2.2.2.2 + 1) :=
        lt_of_lt_of_le (lt_trans (Nat.add_lt_add_right (lt_of_le_of_lt htc hncjLt62) 1) (by norm_num)) h2pow
      simp only [f8Mk, f8Id, f8VR, f8Tcur, Expr.v0, Expr.v1, Expr.v2,
        exprFitsW, Expr.eval, env_get_succ_tl, env_get_zero_hd]
      exact ⟨trivial, trivial, ⟨trivial, Nat.two_pow_pos w⟩, trivial, trivial, trivial,
        ⟨trivial, lt_of_lt_of_le (by norm_num) h2pow, htc1⟩⟩
    · have hncStep : natCap j + 1 ≤ natCap (j + 1) := by
        dsimp only [natCap]; rw [Nat.succ_mul, ← Nat.add_assoc]
        exact Nat.add_le_add_left (by decide : 1 ≤ 25010) _
      have htc : (envHd (envTl (envTl ρP))).1.2.2.2.2.2.2 ≤ natCap j := hpP.1.1.2.1.2.2.2.2.2.2
      have htcLe : (envHd (envTl (envTl ρP))).1.2.2.2.2.2.2 + 1 ≤ natCap (j + 1) :=
        (Nat.add_le_add_right htc 1).trans hncStep
      simp only [f8Mk, f8Id, f8VR, f8Tcur, Expr.v0, Expr.v1, Expr.v2, Expr.eval, env_get_succ_tl, env_get_zero_hd]
      exact ⟨trivial, hpP.2.1, ⟨hpP.2.2, Nat.zero_le _⟩, hpP.1.1.2.1.2.2.2.1, hpP.1.2.1, hpP.1.2.2.1, htcLe⟩
  have hS1True := (liftSessReE_letE_sessOK (t := fig8StT (ℓ := ℓ) (Pt := Pt))
    (Qb := fun _ s1 => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8StMidShp q j) s1)
    hCkaCall
    (liftSessReE_letE_sessOK (t := fig8StT (ℓ := ℓ) (Pt := Pt))
      (Qb := fun _ s1 => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8StMidShp q j) s1)
      hPrngCall hMkS1)).conseq
    (B' := 2 ^ 26) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hS1 := liftSessReE_ite_sessOK hSendsNext hS1True hS1False
  have hM0 : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (.fst (.snd .v0)))
      (fun _ m0 =>
        SatE (.prod lpubT PlainT) (lpubShp, (ℓ / 32 + 1, 8 * ℓ)) m0) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.1
  let midT : Ty (sSig) := .prod .bool (.prod (fig8StT (ℓ := ℓ) (Pt := Pt)) (.prod lpubT PlainT))
  let P₁ : Env (midT :: outerT :: Γ) → Prop := fun ρ₁ =>
    P₀ (envTl ρ₁) ∧
      (True ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8StMidShp q j) (envHd ρ₁).2.1 ∧
       SatE (.prod lpubT PlainT) (lpubShp, (ℓ / 32 + 1, 8 * ℓ)) (envHd ρ₁).2.2)
  have hSn1 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) (.fst .v0)) (fun _ _ => True) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  have hVS1 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) (f8VS (.fst (.snd .v0))))
      (fun _ y => ∀ vs, y = some vs → SatE fsSendStT ((1, 256), natCap j) vs) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ vs hvs => by
      have hs : SatE (.opt fsSendStT) ((1, 256), natCap j) (envHd ρ₁).2.1.2.2.1 := hp₁.2.2.1.2.2.1
      simp only [f8VS, Expr.v0, Expr.eval, env_get_zero_hd] at hvs
      rw [hvs] at hs; exact hs
  have hNoneVS : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega)
        (let s1 : Expr _ _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd .v0)
         let hdrClamped : Expr _ _ (fig8HdrT (ℓ := ℓ) (Pt := Pt)) :=
           .pair (.ite (.lt (f8Tcur s1) (.nat 0)) (f8Tcur s1) (.nat 0)) (f8Cur s1)
         .pair s1 (.pair hdrClamped (runFig8WithIds idA idB (defaultEExpr ℓ Pt C Dh encPt encT lam) .unit))))
      (fun _ p =>
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 p.1 ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) p.2)
      (2 ^ 38 + 2 ^ 35) := by
    have hS1Up : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) (.fst (.snd .v0)))
        (fun _ s1 => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 s1) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨_, s1, _⟩, _⟩)
        exact sat_mono (sEnc) _ _ _ s1 (fig8StMidShp_mono_succ q j) hp₁.2.2.1
    have hHdr0 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega)
          (.pair (.ite (.lt (f8Tcur (.fst (.snd .v0))) (.nat 0))
            (f8Tcur (.fst (.snd .v0))) (.nat 0)) (f8Cur (.fst (.snd .v0)))))
        (fun _ hdr => SatE fig8HdrT (natCap (j + 1), (1, 768)) hdr) 0 :=
      sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
        simp only [f8Tcur, f8Cur, Expr.v0, Expr.eval, env_get_zero_hd]
        refine ⟨?_, hp₁.2.2.1.2.2.2.2.2.1⟩
        simp only [Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.zero_le _
    have hUnit1 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) .unit) (fun _ _ => True) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
    have hDefE := runFig8WithIds_send_poly_sessOK hw64 hw192 idA idB A qc hUnit1
      (defaultEExpr_poly_sessOK (nc := natCap (j + 1)) hw64 hw192 A qc)
    exact (liftSessReE_pair_sessOK hS1Up (liftSessReE_pair_sessOK hHdr0 hDefE)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)
  let P₁V : Env (fsSendStT :: midT :: outerT :: Γ) → Prop := fun ρV =>
    P₁ (envTl ρV) ∧ SatE fsSendStT ((1, 256), natCap j) (envHd ρV)
  have hFsArg : SOKw A (WD16 (by
          omega) qc) P₁V (lReE (by omega) (.pair .v0
          (.pair (.pair (f8Tcur (.fst (.snd .v1))) (f8Cur (.fst (.snd .v1)))) (.snd (.snd .v1)))))
      (fun _ x =>
        SatE (.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)))
          (((1, 256), natCap j), ((natCap (j + 1), (1, 768)), (lpubShp, (ℓ / 32 + 1, 8 * ℓ)))) x) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρV hpV _ => by
      simp only [f8Tcur, f8Cur, Expr.v0, Expr.v1, Expr.eval, env_get_succ_tl, env_get_zero_hd]
      exact ⟨hpV.2, ⟨hpV.1.2.2.1.2.2.2.2.2.2, hpV.1.2.2.1.2.2.2.2.2.1⟩, hpV.1.2.2.2⟩
  have hFsCall := runFig8WithIds_send_poly_sessOK hw64 hw192 idA idB A qc hFsArg
    (fsSendExpr_poly_sessOK hw64 hw192 hPt hℓ hq32 hj A qc hSuite)
  let fsOutT : Ty (sSig) := .prod fsSendStT lctT
  let P₁VO : Env (fsOutT :: fsSendStT :: midT :: outerT :: Γ) → Prop := fun ρO =>
    P₁V (envTl ρO) ∧
      SatE fsOutT
        (((1, 256), natCap (j + 1)), (natCap (j + 1), ((honestBytesShp ℓ, (1, 64)), (1, 256)))) (envHd ρO)
  have hPackSome : SOKw A (WD16 (by omega) qc) P₁VO (lReE (by omega)
        (let s1Inner : Expr _ _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd .v2)
         let out : Expr _ _ fsOutT := .v0
         let tc := f8Tcur s1Inner
         .pair
           (f8Mk (f8Id s1Inner) (f8Root s1Inner) (.some (.fst out))
             (f8VR s1Inner) (f8Gamma s1Inner) (f8Cur s1Inner) tc)
           (.pair (.pair (.ite (.lt tc (.nat 0)) tc (.nat 0)) (f8Cur s1Inner)) (.snd out))))
      (fun _ p =>
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 p.1 ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) p.2) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρO hpO _ => by
      have hs1Up := sat_mono (sEnc) _ _ _ (envHd (envTl (envTl ρO))).2.1 (fig8StMidShp_mono_succ q j) hpO.1.1.2.2.1
      simp only [f8Mk, f8Id, f8Root, f8VR, f8Gamma, f8Cur, f8Tcur, Expr.v0, Expr.v2,
        Expr.eval, env_get_succ_tl, env_get_zero_hd]
      refine ⟨⟨trivial, hs1Up.2.1, hpO.2.1, hs1Up.2.2.2.1, hs1Up.2.2.2.2.1,
        hs1Up.2.2.2.2.2.1, hs1Up.2.2.2.2.2.2⟩, ⟨?_, hs1Up.2.2.2.2.2.1⟩, hpO.2.2⟩
      simp only [Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Nat.zero_le _
  have hSomeVS := (liftSessReE_letE_sessOK (t := .prod (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (Qb := fun _ p =>
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 p.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) p.2)
    hFsCall hPackSome).conseq
    (B' := 2 ^ 38 + 2 ^ 35) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  let retT : Ty (sSig) := .prod .bool (.prod (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)))
  have hInnerBody := (liftSessReE_pair_sessOK hSn1 (liftSessReE_caseOpt_sessOK hVS1 hNoneVS hSomeVS)).conseq
    (Q' := fun _ (out : retT.denote) =>
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 out.2.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) out.2.2)
    (B' := 2 ^ 38 + 2 ^ 36)
    (fun _ hp => hp) (fun _ _ _ h => h.2) (by norm_num)
  exact (liftSessReE_letE_sessOK (t := retT)
    (Qb := fun _ out =>
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 out.2.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) out.2.2)
    (liftSessReE_pair_sessOK hst hMc) (liftSessReE_letE_sessOK (t := retT)
      (Qb := fun _ out =>
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 out.2.1 ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) out.2.2)
      (liftSessReE_pair_sessOK hSendsNext (liftSessReE_pair_sessOK hS1 hM0))
      hInnerBody)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

/-- **`SessOK` certificate for `keptSendAtomicE idA idB kE`** (`≤ Bk + (2 ^ 39 + 2 ^ 30)`). -/
theorem keptSendAtomicE_poly_sessOK {q j : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {kE : Expr (aSessOps) Γ (keptT ℓ Pt)} {Bk : ℕ}
 (hk : SOKw A (WD16 (by omega) qc) P (lReE (by omega) kE) (fun _ k => SatE (keptT ℓ Pt) (keptShp q j) k) Bk) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (keptSendAtomicE idA idB kE))
      (fun _ k => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k)
      (Bk + (2 ^ 39 + 2 ^ 30)) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hncjLt61 : natCap j < 2 ^ 61 := by
    dsimp only [natCap]
    have hjm : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hjm _) (by norm_num)
  have hncjLt62 : natCap j < 2 ^ 62 := lt_trans hncjLt61 (by norm_num)
  have hKeptMono : ∀ k, SatE (keptT ℓ Pt) (keptShp q j) k →
      SatE (keptT ℓ Pt) (keptShp q (j + 1)) k := fun k hs =>
    sat_mono (sEnc) (keptT ℓ Pt) _ _ k (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).1.1.2.1.1 hs
  dsimp only [keptSendAtomicE, eLet]
  let P₀ : Env (keptT ℓ Pt :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧ SatE (keptT ℓ Pt) (keptShp q j) (envHd ρ₀)
  have hFst0 : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (.fst .v0)) (fun _ y => ∀ st, y = some st →
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 st) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ st hst => by
      rcases ρ₀ with (_ | ⟨⟨st?, _⟩, _⟩)
      have hs := hp₀.2.1
      dsimp only [Expr.eval, Expr.v0, Env.get, env_get_zero] at hst
      rw [hst] at hs; exact hs
  have hNoneBr : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) .v0)
      (fun _ k => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k)
      (2 ^ 39 + 2 ^ 30) :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨k, _⟩); exact hKeptMono k hp₀.2
  let P₁ : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: keptT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P₀ (envTl ρ₁) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 (envHd ρ₁)
  have hCond1 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))))
      (fun _ _ => True) 0 :=
    sendsInPlus1_poly_sessOK hw64 A qc (f8Id .v0) (f8Tcur .v0) rfl rfl fun ρ₁ hp₁ => by
      rcases ρ₁ with (_ | ⟨st, _⟩)
      exact lt_of_le_of_lt hp₁.2.2.2.2.2.2.2 hncjLt62
  have hTrue1 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) (.pair .none (f8VR .v0)))
      (fun _ k => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k)
      (2 ^ 39) :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨st, _⟩)
      have hstUp := sat_mono (sEnc) _ _ _ st (fig8StMidShp_mono_succ q j)
        (sat_mono (sEnc) _ _ _ st (fig8StShp_mono_mid q j) hp₁.2)
      exact ⟨trivial, hstUp.2.2.2.1⟩
  have hSt0 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) .v0)
      (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 st) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2
  have hStep := fig8SendStepAtomicE_none_poly_sessOK hw64 hw192 hPt hℓ hq32 hj idA idB     A qc hSuite hSt0
  have hSomeSt' : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega)
        (.some (.fst (.snd (fig8SendStepAtomicE idA idB 0 .v0 .none)))))
      (fun _ st? =>
        SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (keptShp q (j + 1)).1 st?)
      (2 ^ 39) :=
    (liftSessReE_some_sessOK (liftSessReE_fst_sessOK
        (t₁ := fig8StT (ℓ := ℓ) (Pt := Pt)) (t₂ := fig8CtT (ℓ := ℓ) (Pt := Pt))
        (Q₁ := fun _ st' => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 st')
        (liftSessReE_snd_sessOK (t₁ := .bool)
          (t₂ := .prod (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)))
          (Q₂ := fun _ p =>
            SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q (j + 1)).1 p.1 ∧
            SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) p.2)
          hStep fun _ _ h => h)
        fun _ _ h => h.1)).conseq
      (fun _ hp => hp) (fun _ _ _ ⟨_, hx, hs⟩ => by rw [hx]; exact hs) le_rfl
  have hVR1 : SOKw A (WD16 (by omega) qc) P₁ (lReE (by omega) (.snd .v1))
      (fun _ vr => SatE (.tbl (.opt fsRecvStT)) (keptShp q (j + 1)).2 vr) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨k, _⟩⟩)
      exact (hKeptMono k hp₁.1.2).2
  have hFalse1 := (liftSessReE_pair_sessOK hSomeSt' hVR1).conseq
    (B' := 2 ^ 39) (fun _ hp => hp) (fun _ _ _ h => h) (Nat.add_zero _).le
  have hSomeBr := (liftSessReE_ite_sessOK hCond1 hTrue1 hFalse1).conseq
    (B' := 2 ^ 39 + 2 ^ 30) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  exact (liftSessReE_letE_sessOK (t := keptT ℓ Pt) (Qb := fun _ k => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k) hk
    (liftSessReE_caseOpt_sessOK hFst0 hNoneBr hSomeBr)) <~ (Nat.add_le_add_left (Nat.zero_add _).le Bk)

/-- **`SessOK` certificate for `toWireAtomicE cE`** (`≤ Bc + 2 ^ 32`). -/
theorem toWireAtomicE_poly_sessOK {nc : ℕ}
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bc : ℕ}
 (hc : SOKw A (WD16 (by omega) qc) P (lReE (by omega) cE)
 (fun _ c =>
 SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) c ∧
 (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) Bc) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (toWireAtomicE cE))
      (fun _ w0 =>
        SatE (B 32) (honestBytesShp ℓ) w0 ∧
        (sEnc (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72)
      (Bc + 2 ^ 32) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [toWireAtomicE, eLet]
  have hPair0 := liftSessReE_fst_sessOK (t₁ := .prod (B 32) U64) (t₂ := BV256)
    (Q₁ := fun _ p =>
      (SatE (B 32) (honestBytesShp ℓ) p.1 ∧ SatE U64 (1, 64) p.2) ∧
      (sEnc (.bytes 32) p.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (liftSessReE_snd_sessOK (t₁ := .nat) (t₂ := .prod (.prod (B 32) U64) BV256)
      (Q₂ := fun _ p =>
        SatE (.prod (.prod (B 32) U64) BV256) ((honestBytesShp ℓ, (1, 64)), (1, 256)) p ∧
        (sEnc (.bytes 32) p.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
      (liftSessReE_snd_sessOK (t₁ := fig8HdrT (ℓ := ℓ) (Pt := Pt))
        (t₂ := .prod .nat (.prod (.prod (B 32) U64) BV256))
        (Q₂ := fun _ p =>
          SatE (.prod (.prod (B 32) U64) BV256) ((honestBytesShp ℓ, (1, 64)), (1, 256)) p.2 ∧
          (sEnc (.bytes 32) p.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
        hc fun _ _ h => ⟨h.1.2.2, h.2⟩)
      fun _ _ h => h)
    fun _ _ h => ⟨h.1.1, h.2⟩
  let P₀ : Env (.prod (B 32) U64 :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧
      ((SatE (B 32) (honestBytesShp ℓ) (envHd ρ₀).1 ∧ SatE U64 (1, 64) (envHd ρ₀).2) ∧
       (sEnc (.bytes 32) (envHd ρ₀).1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
  have hFst0 : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (.fst .v0))
      (fun _ (bs : Bytes) =>
        bs.length ≤ 2 ^ 24 ∧ (sEnc (.bytes 32) bs).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨⟨bs, _⟩, _⟩)
      have henc := hp₀.2.2
      have hlen24 : bs.length ≤ 2 ^ 24 := by
        have h9 := henc
        rw [aEnc_bytes_length] at h9
        have hcap : 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤ 48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 48 (Nat.le_of_lt hℓ)) _) _
        have hdiv : (48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16) / 9 ≤ 2 ^ 24 := by norm_num
        exact ((Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr
          (by rw [Nat.mul_comm]; exact (Nat.le_add_right _ 1).trans (h9.trans hcap))).trans hdiv
      exact ⟨hlen24, henc⟩
  have hSnd0 : SOKw A (WD16 (by omega) qc) P₀ (lReE (by omega) (.snd .v0)) (fun _ _ => True) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  have hLe8 := (u64LeBytes_poly_sessOK hw64 hw192 A qc hSnd0).conseq
    (Q' := fun _ (bs : Bytes) => bs.length ≤ 8) (B' := 2 ^ 16)
    (fun _ hp => hp) (fun _ _ _ h => h.le) (Nat.zero_add _).le
  have hPairApp := (liftSessReE_pair_sessOK hFst0 hLe8).conseq
    (Q' := fun _ (p : Bytes × Bytes) =>
      p.1.length ≤ 2 ^ 24 ∧ p.2.length ≤ 8 ∧
      (sEnc (.bytes 32) p.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (B' := 2 ^ 16)
    (fun _ hp => hp) (fun _ _ _ ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩) (Nat.zero_add _).le
  have hApp := (bytesAppend8_poly_sessOK (L := 2 ^ 24)
    (P_enc := fun bs => (sEnc (.bytes 32) bs).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    hw64 hw192 le_rfl A qc hPairApp).conseq
    (Q' := fun _ w0 =>
      SatE (B 32) (honestBytesShp ℓ) w0 ∧
      (sEnc (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72)
    (B' := 2 ^ 32)
    (fun _ hp => hp) (by
      rintro _ w0 _ ⟨x, y, rfl, _, hxEnc⟩
      have hwEnc : (sEnc (.bytes 32) (x ++ y.take 8)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 := by
        rw [aEnc_bytes_length, List.length_append]
        rw [aEnc_bytes_length] at hxEnc
        have ht8 := List.length_take_le 8 y
        calc 9 * (x.length + (y.take 8).length) + 1
            = (9 * x.length + 1) + 9 * (y.take 8).length := by omega
          _ ≤ (48 * ℓ + 2 ^ 25 + 2 ^ 16) + 9 * 8 := Nat.add_le_add hxEnc (Nat.mul_le_mul_left 9 ht8)
          _ = 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 := by ring
      have hHonCap : 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 ≤ 9 * L_honest ℓ + 1 := by
        dsimp only [L_honest]
        have h1 : 48 * ℓ ≤ 9 * (6 * ℓ) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right ℓ (by decide)
        have h2 : 2 ^ 25 + 2 ^ 16 + 72 ≤ 9 * 2 ^ 22 + 1 := by norm_num
        calc (48 * ℓ + 2 ^ 25 + 2 ^ 16) + 72
            = 48 * ℓ + (2 ^ 25 + 2 ^ 16 + 72) := by ring
          _ ≤ 9 * (6 * ℓ) + (9 * 2 ^ 22 + 1) := Nat.add_le_add h1 h2
          _ = 9 * (6 * ℓ + 2 ^ 22) + 1 := by rw [Nat.left_distrib, Nat.add_assoc]
      exact ⟨sat_honestBytesShp_of_enc_le (sb := ((x ++ y.take 8).length + 31) / 32)
        (se := 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72) ⟨le_rfl, hwEnc⟩ hHonCap, hwEnc⟩)
    (by norm_num)
  exact liftSessReE_letE_sessOK (t := B 32)
    (Qb := fun _ w0 =>
      SatE (B 32) (honestBytesShp ℓ) w0 ∧
      (sEnc (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72)
    hPair0 hApp

end AutoVars

/-- Intermediate game-mirror shape after `mEpMgmtE` (`epoch ≤ natCap j + 1`, `leaks` length
`≤ listCap q j + 1`, all record lists still at `(listCap q j, natCap j)`). -/
@[expose] def simMirMidShp (ℓ q j : ℕ) {Pt : Type} : Shp (simMirT ℓ Pt) :=
  let nc := natCap j
  let lc := listCap q j
  let posShp : Shp (posTy : Ty (atomicSig ℓ Pt)) := ((), (nc, nc))
  ((), ((), ((nc + 1, nc + 1), ((nc, nc), (nc + 1, ((lc, (posShp, ((ℓ / 32 + 1, 8 * ℓ), honestBytesShp ℓ))),
       ((lc, posShp), ((lc, posShp), ((nc, nc), ((lc + 1, nc + 1), (lc, ((), nc))))))))))))


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt]

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

theorem mSafeChE_fits_poly
 {O : Ops (sSig)} (hw64 : 64 ≤ w)
 {Γ : List (Ty (sSig))}
 (sE : Expr O Γ (simMirT ℓ Pt)) (pE : Expr O Γ .bool) (ρ : Env Γ)
 (hsF : exprFitsW w (sEnc) sE ρ) (hpF : exprFitsW w (sEnc) pE ρ)
 (htl : ∀ v, (sE.eval ρ).2.2.2.2.1 = some v → v < 2 ^ 62) :
    exprFitsW w (sEnc) (mSafeChE sE pE) ρ := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hpGetF : exprFitsW w (sEnc) (pGet (mEpoch sE) pE) ρ :=
    ⟨⟨hsF, hpF⟩, exprFitsW_ite_sd trivial (fun _ => trivial) (fun _ => trivial)⟩
  simp only [mSafeChE, healedByE, CryptoGames.SM.leN, mTL, Expr.v0, Expr.v1, exprFitsW, Expr.eval, env_get_zero]
  refine ⟨⟨hsF, hpGetF⟩, trivial, ?_⟩
  cases h : (sE.eval ρ).2.2.2.2.1 with
  | none => exact trivial
  | some v =>
      have hv62 := htl v h
      have hadd : Fits w (v + 3) := lt_of_lt_of_le (lt_trans (Nat.add_lt_add_right hv62 3) (by norm_num)) h2pow
      exact ⟨trivial, trivial, lt_of_lt_of_le (by norm_num) h2pow, hadd⟩

theorem mEpMgmtE_poly_sessOK {qep q j : ℕ}
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (hqep : Fits w qep)
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {ιW : Type} {W : OracleSpec ιW} {I : Iface (sSig) (unifSpec + W)}
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 (sE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simMirT ℓ Pt))
 (pE badE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
 (hsB : exprNoOpArithConsB 10 sE = true)
 (hpB : exprNoOpArithConsB 10 pE = true)
 (hbadB : exprNoOpArithConsB 10 badE = true)
 (hsSat : ∀ ρ, P ρ → SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (sE.eval ρ)) :
    SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (mEpMgmtE qep sE pE badE))
      (fun _ y => ∀ s1, y = some s1 → SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) s1)
      0 := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hncjLt61 : natCap j < 2 ^ 61 := by
    dsimp only [natCap]
    have hjm : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hjm _) (by norm_num)
  have hncjLt62 : natCap j < 2 ^ 62 := lt_trans hncjLt61 (by norm_num)
  have hlcLt63 : listCap q j + 1 < 2 ^ 64 := by
    dsimp only [listCap]
    have hqlt : q + 4 ≤ 2 ^ 31 := by omega
    have hjm : j * (q + 4) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) hqlt
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hjm 8) 1) (by norm_num)
  have hnoOp : exprNoOp (mEpMgmtE qep sE pE badE) = true := by
    have h1 := exprNoOp_of_noOpArithConsB sE hsB
    have h2 := exprNoOp_of_noOpArithConsB pE hpB
    have h3 := exprNoOp_of_noOpArithConsB badE hbadB
    dsimp only [mEpMgmtE, eLet, sendsInE, mSafeChE, healedByE, CryptoGames.SM.leN, mLeakE,
      maxOptE, maxN, pGet, pSet, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
      mMaxAcc, mLeaks, mCorrs, Expr.v0, Expr.v1, exprNoOp, AutoSessOuterdfSimPolyBase.noOpE]
    simp only [h1, h2, h3, Bool.and_true]
  rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) _ (qFree_of_exprNoOp _ _ hnoOp)]
  have hMirMonoMid : ∀ mir, SatE (simMirT ℓ Pt) (simMirShp ℓ q j) mir →
      SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) mir := fun mir hm =>
    ⟨trivial, trivial, ⟨hm.2.2.1.1.trans (Nat.le_succ _), hm.2.2.1.2.trans (Nat.le_succ _)⟩, hm.2.2.2.1,
     by cases htl : mir.2.2.2.2.1 with
        | none => exact trivial
        | some v => have hv := hm.2.2.2.2.1; rw [htl] at hv; exact hv.trans (Nat.le_succ _),
     hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1,
     ⟨hm.2.2.2.2.2.2.2.2.2.1.1.trans (Nat.le_succ _),
      fun l hl => (hm.2.2.2.2.2.2.2.2.2.1.2 l hl).trans (Nat.le_succ _)⟩,
     hm.2.2.2.2.2.2.2.2.2.2⟩
  refine SessOK.ret A _ (fun ρ hP _ => ?_) (fun ρ hP _ s1 hs1 => ?_)
    (fun ρ _ _ => by rw [exprWork_of_exprNoOp _ _ hnoOp ρ])
  · have hsF := exprFitsW_of_noOpArithCons (sEnc) h10 sE (exprNoOpArithCons_of_B hsB) ρ
    have hpF := exprFitsW_of_noOpArithCons (sEnc) h10 pE (exprNoOpArithCons_of_B hpB) ρ
    have hbadF := exprFitsW_of_noOpArithCons (sEnc) h10 badE (exprNoOpArithCons_of_B hbadB) ρ
    have hmir := hsSat ρ hP
    let s0v := sE.eval ρ
    let p0v := pE.eval ρ
    let bad0v := badE.eval ρ
    let ρ₀ := Env.cons (t := .prod (simMirT ℓ Pt) (.prod .bool .bool)) (s0v, (p0v, bad0v)) ρ
    have hepLe : (if p0v then s0v.2.2.1.2 else s0v.2.2.1.1) ≤ natCap j := by
      cases p0v; exact hmir.2.2.1.1; exact hmir.2.2.1.2
    have hepNextF : Fits w ((if p0v then s0v.2.2.1.2 else s0v.2.2.1.1) + 1) :=
      lt_of_lt_of_le (lt_trans (Nat.add_lt_add_right (lt_of_le_of_lt hepLe hncjLt62) 1) (by norm_num)) h2pow
    have hpGetEp0F : exprFitsW w (sEnc)
        (pGet (mEpoch (.fst (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))))
          (.fst (.snd .v0))) ρ₀ :=
      exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρ₀
    have hepNextExprF : exprFitsW w (sEnc)
        (.add (pGet (mEpoch (.fst (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))))
          (.fst (.snd .v0))) (.nat 1)) ρ₀ := by
      refine ⟨hpGetEp0F, lt_of_lt_of_le (by norm_num) h2pow, ?_⟩
      dsimp only [pGet, mEpoch, Expr.eval, Expr.v0, Env.get, env_get_zero]
      exact hepNextF
    have hsendsF : exprFitsW w (sEnc)
        (sendsInE (.fst (.snd (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))))
          (.add (pGet (mEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))) ρ₀ := by
      simp only [sendsInE, Expr.v0, exprFitsW]
      refine ⟨⟨trivial, hepNextExprF⟩, trivial, ?_⟩
      split_ifs <;>
        exact ⟨⟨lt_of_lt_of_le (by norm_num) h2pow, trivial⟩, lt_of_lt_of_le (by norm_num) h2pow⟩
    dsimp only [mEpMgmtE, eLet]
    refine ⟨⟨hsF, hpF, hbadF⟩, exprFitsW_ite_sd hsendsF (fun _ => ?_) (fun _ => ?_)⟩
    · refine exprFitsW_ite_sd ⟨hqep, hepNextExprF⟩ (fun _ => trivial) (fun _ => ?_)
      have hsafe0F : exprFitsW w (sEnc)
          (mSafeChE (.fst (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))) (.fst (.snd .v0))) ρ₀ :=
        mSafeChE_fits_poly hw64 (.fst .v0) (.fst (.snd .v0)) ρ₀ trivial trivial fun v hv => by
          have ht : SatE (.opt .nat) (natCap j) s0v.2.2.2.2.1 := hmir.2.2.2.2.1
          simp only [ρ₀, Expr.v0, Expr.eval, env_get_zero] at hv
          rw [hv] at ht
          exact lt_of_le_of_lt ht hncjLt62
      have hleakF : exprFitsW w (sEnc) (mLeakE (.fst (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)))
            (.add (pGet (mEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))) ρ₀ := by
        have hleaksLenF : Fits w (s0v.2.2.2.2.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt (Nat.add_le_add_right hmir.2.2.2.2.2.2.2.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
        let epN := (if p0v then s0v.2.2.1.2 else s0v.2.2.1.1) + 1
        let ρL := Env.cons (t := .prod (simMirT ℓ Pt) .nat) (s0v, epN) ρ₀
        have hmaxOptF : exprFitsW w (sEnc)
            (maxOptE (mTL (.fst (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)))) (.snd .v0)) ρL :=
          exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρL
        simp only [mLeakE, eLet, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
          mMaxAcc, mLeaks, mCorrs, Expr.v0, exprFitsW, Expr.eval, env_get_zero, ρ₀]
        exact ⟨⟨trivial, hepNextExprF⟩, hmaxOptF, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial, ⟨trivial, trivial, hleaksLenF⟩, trivial⟩
      have hiteLeakF : exprFitsW w (sEnc)
          (.ite (.and (.snd (.snd (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))))
              (.not (mSafeChE (.fst .v0) (.fst (.snd .v0)))))
            (mLeakE (.fst .v0) (.add (pGet (mEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))
            (.fst .v0)) ρ₀ :=
        exprFitsW_ite_sd ⟨trivial, hsafe0F⟩ (fun _ => hleakF) (fun _ => trivial)
      let sLeaked := (Expr.ite (.and (.snd (.snd (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))))
          (.not (mSafeChE (.fst .v0) (.fst (.snd .v0)))))
        (mLeakE (.fst .v0) (.add (pGet (mEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))
        (.fst .v0)).eval ρ₀
      have hsLeakedEp : (if p0v then sLeaked.2.2.1.2 else sLeaked.2.2.1.1) =
          (if p0v then s0v.2.2.1.2 else s0v.2.2.1.1) := by
        simp only [sLeaked, mLeakE, mMk, mEpoch, eLet, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ, ρ₀]
        split_ifs <;> rfl
      let ρ₁ := Env.cons (t := simMirT ℓ Pt) sLeaked ρ₀
      have hpGet1F : exprFitsW w (sEnc)
          (pGet (mEpoch (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))) (.fst (.snd .v1))) ρ₁ :=
        exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρ₁
      have hpSetIdx1F : exprFitsW w (sEnc)
          (pSet (mIdx (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)))
            (.fst (.snd .v1)) (.nat 0)) ρ₁ :=
        exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρ₁
      have hpSetEp1F : exprFitsW w (sEnc)
          (pSet (mEpoch (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))) (.fst (.snd .v1))
            (.add (pGet (mEpoch .v0) (.fst (.snd .v1))) (.nat 1))) ρ₁ := by
        have hadd1F : exprFitsW w (sEnc)
            (.add (pGet (mEpoch (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)))
              (.fst (.snd .v1))) (.nat 1)) ρ₁ := by
          refine ⟨hpGet1F, lt_of_lt_of_le (by norm_num) h2pow, ?_⟩
          have hpEq : (pGet (mEpoch (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)))
              (.fst (.snd .v1))).eval ρ₁ =
              (if p0v then sLeaked.2.2.1.2 else sLeaked.2.2.1.1) := by
            simp only [pGet, mEpoch, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ, ρ₁, ρ₀]
            rfl
          change Fits w ((pGet (mEpoch .v0) (.fst (.snd .v1))).eval ρ₁ + 1)
          rw [hpEq, hsLeakedEp]
          exact hepNextF
        exact ⟨⟨trivial, trivial, hadd1F⟩,
          exprFitsW_ite_sd trivial (fun _ => ⟨trivial, trivial⟩) (fun _ => ⟨trivial, trivial⟩)⟩
      exact ⟨hiteLeakF, trivial, trivial, hpSetEp1F, hpSetIdx1F,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · exact exprFitsW_ite_sd ⟨hqep, hpGetEp0F⟩ (fun _ => trivial) (fun _ => trivial)
  · have hmir := hsSat ρ hP
    let s0v := sE.eval ρ
    let p0v := pE.eval ρ
    let ρ₀ : Env (.prod (simMirT ℓ Pt) (.prod .bool .bool) :: Γ) := Env.cons (s0v, p0v, badE.eval ρ) ρ
    let v0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (.prod (simMirT ℓ Pt) (.prod .bool .bool) :: Γ)
        (.prod (simMirT ℓ Pt) (.prod .bool .bool)) := .var .zero
    simp only [mEpMgmtE, eLet, Expr.eval, Expr.v0, Expr.v1, env_get_zero] at hs1
    by_cases hsn : (sendsInE v0E.snd.fst ((pGet (mEpoch v0E.fst) v0E.snd.fst).add (Expr.nat 1))).eval ρ₀ = true
    · dsimp only [v0E, ρ₀, s0v, p0v] at hsn
      simp only [hsn, ↓reduceIte] at hs1
      by_cases hlt : qep < (pGet (mEpoch v0E.fst) v0E.snd.fst).eval ρ₀ + 1
      · dsimp only [v0E, ρ₀, s0v, p0v] at hlt
        simp only [hlt, decide_true, ↓reduceIte] at hs1
        cases hs1
      · dsimp only [v0E, ρ₀, s0v, p0v] at hlt
        simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hs1
        have hepNLe : (if p0v then s0v.2.2.1.2 else s0v.2.2.1.1) + 1 ≤ natCap j + 1 := by
          cases p0v
          · exact Nat.add_le_add_right hmir.2.2.1.1 1
          · exact Nat.add_le_add_right hmir.2.2.1.2 1
        by_cases hlk : (badE.eval ρ && !(mSafeChE v0E.fst v0E.snd.fst).eval ρ₀) = true
        · dsimp only [v0E, ρ₀, s0v, p0v] at hlk
          simp only [hlk, ↓reduceIte] at hs1
          injection hs1 with hs1'
          subst hs1'
          simp only [mLeakE, maxOptE, maxN, CryptoGames.SM.leN, mMk, mB, mWin, mEpoch, mIdx,
            mTL, mTrans, mChall, mComp, mMaxAcc, mLeaks, mCorrs, pSet, pGet, eLet, Expr.eval,
            Expr.v0, Expr.v1, env_get_zero, env_get_succ]
          refine ⟨trivial, trivial, ?_, ?_, ?_, hmir.2.2.2.2.2.1, hmir.2.2.2.2.2.2.1, hmir.2.2.2.2.2.2.2.1,
            hmir.2.2.2.2.2.2.2.2.1,
            ⟨Nat.add_le_add_right hmir.2.2.2.2.2.2.2.2.2.1.1 1, ?_⟩,
            hmir.2.2.2.2.2.2.2.2.2.2⟩
          · change SatE (.prod .nat .nat) (natCap j + 1, natCap j + 1)
              (if pE.eval ρ = true then
                ((sE.eval ρ).2.2.1.1, (if pE.eval ρ = true then (sE.eval ρ).2.2.1.2 else (sE.eval ρ).2.2.1.1) + 1)
               else
                ((if pE.eval ρ = true then (sE.eval ρ).2.2.1.2 else (sE.eval ρ).2.2.1.1) + 1, (sE.eval ρ).2.2.1.2))
            by_cases hp0 : pE.eval ρ = true
            · simp only [hp0, ↓reduceIte]
              exact ⟨hmir.2.2.1.1.trans (Nat.le_succ _), Nat.add_le_add_right hmir.2.2.1.2 1⟩
            · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
              exact ⟨Nat.add_le_add_right hmir.2.2.1.1 1, hmir.2.2.1.2.trans (Nat.le_succ _)⟩
          · change SatE (.prod .nat .nat) (natCap j, natCap j)
              (if pE.eval ρ = true then ((sE.eval ρ).2.2.2.1.1, 0) else (0, (sE.eval ρ).2.2.2.1.2))
            by_cases hp0 : pE.eval ρ = true
            · simp only [hp0, ↓reduceIte]
              exact ⟨hmir.2.2.2.1.1, Nat.zero_le _⟩
            · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
              exact ⟨Nat.zero_le _, hmir.2.2.2.1.2⟩
          · cases htl : (sE.eval ρ).2.2.2.2.1 with
            | none => exact hepNLe
            | some v =>
                have hv : v ≤ natCap j := by
                  have h : SatE (.opt .nat) (natCap j) (sE.eval ρ).2.2.2.2.1 := hmir.2.2.2.2.1
                  rw [htl] at h; exact h
                change (if (!decide ((if pE.eval ρ = true then (sE.eval ρ).2.2.1.2
                    else (sE.eval ρ).2.2.1.1) + 1 < v)) = true then
                    (if pE.eval ρ = true then (sE.eval ρ).2.2.1.2 else (sE.eval ρ).2.2.1.1) + 1
                  else v) ≤ natCap j + 1
                by_cases hcmp : (!decide ((if pE.eval ρ = true then (sE.eval ρ).2.2.1.2
                    else (sE.eval ρ).2.2.1.1) + 1 < v)) = true
                · simp only [hcmp, ↓reduceIte]; exact hepNLe
                · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]; exact hv.trans (Nat.le_succ _)
          · intro l hl
            rcases List.mem_cons.mp hl with rfl | hm
            · cases htl : (sE.eval ρ).2.2.2.2.1 with
              | none => exact hepNLe
              | some v =>
                  have hv : v ≤ natCap j := by
                    have h : SatE (.opt .nat) (natCap j) (sE.eval ρ).2.2.2.2.1 := hmir.2.2.2.2.1
                    rw [htl] at h; exact h
                  change (if (!decide ((if pE.eval ρ = true then (sE.eval ρ).2.2.1.2
                      else (sE.eval ρ).2.2.1.1) + 1 < v)) = true then
                      (if pE.eval ρ = true then (sE.eval ρ).2.2.1.2 else (sE.eval ρ).2.2.1.1) + 1
                    else v) ≤ natCap j + 1
                  by_cases hcmp : (!decide ((if pE.eval ρ = true then (sE.eval ρ).2.2.1.2
                      else (sE.eval ρ).2.2.1.1) + 1 < v)) = true
                  · simp only [hcmp, ↓reduceIte]; exact hepNLe
                  · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]; exact hv.trans (Nat.le_succ _)
            · exact (hmir.2.2.2.2.2.2.2.2.2.1.2 l hm).trans (Nat.le_succ _)
        · dsimp only [v0E, ρ₀, s0v, p0v] at hlk
          simp only [hlk, Bool.false_eq_true, ↓reduceIte] at hs1
          injection hs1 with hs1'
          subst hs1'
          simp only [mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp, mMaxAcc,
            mLeaks, mCorrs, pSet, pGet, Expr.eval, Expr.v0,
            env_get_zero, env_get_succ]
          refine ⟨trivial, trivial, ?_, ?_,
            by have hv : SatE (.opt .nat) (natCap j) s0v.2.2.2.2.1 := hmir.2.2.2.2.1
               cases htl : s0v.2.2.2.2.1 with
               | none => exact trivial
               | some v => rw [htl] at hv; exact hv.trans (Nat.le_succ _),
            hmir.2.2.2.2.2.1, hmir.2.2.2.2.2.2.1, hmir.2.2.2.2.2.2.2.1,
            hmir.2.2.2.2.2.2.2.2.1,
            ⟨hmir.2.2.2.2.2.2.2.2.2.1.1.trans (Nat.le_succ _),
             fun l hl => (hmir.2.2.2.2.2.2.2.2.2.1.2 l hl).trans (Nat.le_succ _)⟩,
            hmir.2.2.2.2.2.2.2.2.2.2⟩
          · change SatE (.prod .nat .nat) (natCap j + 1, natCap j + 1)
              (if pE.eval ρ = true then
                ((sE.eval ρ).2.2.1.1, (if pE.eval ρ = true then (sE.eval ρ).2.2.1.2 else (sE.eval ρ).2.2.1.1) + 1)
               else
                ((if pE.eval ρ = true then (sE.eval ρ).2.2.1.2 else (sE.eval ρ).2.2.1.1) + 1, (sE.eval ρ).2.2.1.2))
            by_cases hp0 : pE.eval ρ = true
            · simp only [hp0, ↓reduceIte]
              exact ⟨hmir.2.2.1.1.trans (Nat.le_succ _), Nat.add_le_add_right hmir.2.2.1.2 1⟩
            · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
              exact ⟨Nat.add_le_add_right hmir.2.2.1.1 1, hmir.2.2.1.2.trans (Nat.le_succ _)⟩
          · change SatE (.prod .nat .nat) (natCap j, natCap j)
              (if pE.eval ρ = true then ((sE.eval ρ).2.2.2.1.1, 0) else (0, (sE.eval ρ).2.2.2.1.2))
            by_cases hp0 : pE.eval ρ = true
            · simp only [hp0, ↓reduceIte]
              exact ⟨hmir.2.2.2.1.1, Nat.zero_le _⟩
            · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
              exact ⟨Nat.zero_le _, hmir.2.2.2.1.2⟩
    · dsimp only [v0E, ρ₀, s0v, p0v] at hsn
      simp only [hsn, Bool.false_eq_true, ↓reduceIte] at hs1
      by_cases hlt0 : qep < (pGet (mEpoch v0E.fst) v0E.snd.fst).eval ρ₀
      · dsimp only [v0E, ρ₀, s0v, p0v] at hlt0
        simp only [hlt0, decide_true, ↓reduceIte] at hs1
        cases hs1
      · dsimp only [v0E, ρ₀, s0v, p0v] at hlt0
        simp only [hlt0, decide_false, Bool.false_eq_true, ↓reduceIte] at hs1
        injection hs1 with hs1'
        subst hs1'
        exact hMirMonoMid s0v hmir


end AutoVars

end PolySend

end Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr
