/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr  -- proof-setup: allow-public-import dfStepHaltedC, dfSendStepHaltedC, DFQuerySuite, DFReach, smRTFitsTS, spqrSiteD1600, and shared polymorphic Corrupt/Send SOK theorems
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `SessOK` Certificates for Halted `Corrupt` & `Send` Arms of `simDeliverForge` (`Session/OuterDFSimDFSOKSend`, AR)

**Not trusted.** Proves `SessOK` at `spqrSiteD1600 (w := w) (by omega) qc` under `DFQuerySuite` for
the halted **Corrupt** (`dfPostCorrStateE_sessOK`, `dfCorrStepC_sessOK`, `dfStepHaltedC_corr_sessOK`)
and **Send** (`dfPostSendStateE_df_sessOK`, `WireSnapMkPubDFSessOK`, `dfSendStepHaltedC_sessOK`,
`dfStepHaltedC_send_sessOK`) arms of `dfStepHaltedC`, delegating shared target-polymorphic Corrupt
and Send sub-proofs to `AutoSessOuterdfSimSendCorr` and AST-walking/projection/work-bound proofs to
`Compile/AutoAbsInt/SessionWalker`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey currentVersion)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.SM (boolEq healedByE maxN maxOptE otherE pGet pSet posEpoch posIdx posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes paramsV1)
open CryptoVerification.E2E.RAM (Fig8DFG SessG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicGroupOp AtomicPureOp AtomicSort AtomicSpqrKemOp AtomicSymOp B BV128 BV256
  BV512 Comp Env Expr GhostStT IdKey Iface Ops PK PlainT PtT SMTagDF Sig Ty U8 U32 U64
  UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig bits ckaStT
  e2eSessionCodec fig8CtT fig8HdrT fig8SmIfaceDF fig8StT fsRecvStT fsSendStT ghostJoinEval
  ghostPartsT lctT liftRen lpubT partyToBool recvResultDec recvResultT signalHdrT smQT smRT
  wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessGroupOp sessPtEncOp
  sessSpqrKemOp sessSymOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemCoinsT kemSentEntryT kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfClassTH dfDrawRcOptC dfDrawRqC dfHaltedT dfRecvArgTH dfSendArgTH dfSendHaltedInpT
  dfSendStepHaltedC dfStepHaltedC stepKemFailSendPolyC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (dfFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfIdxPredU32E dfIsSomeE dfNatNeE dfOrE dfPostCorrStateE dfPostSendArgT dfPostSendStateE dfSendCorrStateT
  dfSmRCorrSomeE dfSmRNoneE dfSmRSendSomeE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (f8Cur f8Gamma f8Id f8Mk f8Root f8Tcur f8VR f8VS keptOfStAtomicE keptSendAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (compTblEmptyE compTblGetE
  compTblInsertE compTblOfListE eLet mAfterCorrFastE mChall mComp mCorrAllowedFastE mEpMgmtE
  mB mCorrs mEpoch mIdx mInWinE mLeaks mMaxAcc mMk mNoBobEpoch0E mNoSpkCorrE mRecordE mSafeChE mTL mTrans mWin revealSpkChainsE
  sOpGrp sOpPtEnc sOpPure scBase scKept scMk scSent scSnaps srecPos ssAmb ssChains ssHonest ssMir
  ssMk ssPn ssPq ssStopped ssUnackA toGhostE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (serializedPartyAddresses_len_le_36)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (mkPubAtomicC optBytesLitE toWireAtomicE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine (env_get_cons_zero env_get_cons_succ)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (u32OfNat_poly_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (bytes_len_le_of_sat
  dfQuerySuite_toPolyPrim exprFitsW_of_noOpArithCons exprNoOp exprNoOpArithCons exprNoOpArithConsB
  exprNoOpArithCons_of_B exprWork_of_exprNoOp exprWork_of_noOpArithCons liftSessReC_caseOpt_sessOK
  liftSessReC_ite_sessOK liftSessReE_caseSum_sessOK liftSessReE_not_sessOK liftSessReE_pureOp_sessOK
  pure_mem_gsupp_poly qFree_of_exprNoOp qFree_of_noOpArithCons sessOK_liftSessReE_noOpArithCons
  sessOK_poly_pure sessOK_poly_pureB)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr (keptSendAtomicE_poly_sessOK
  mAfterCorrFastE_fitsW mAfterCorrFastE_sat mEpMgmtE_poly_sessOK mSafeChE_fits_poly pSet_poly_sessOK
  revealSpkChainsE_poly_sessOK simMirMidShp stepKemFailSendPolyC_poly_sessOK toGhostE_poly_sessOK
  toWireAtomicE_poly_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfTightChalWeight)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest RawSnapsWF dfAnsShp
  fig8CrAnsShp ghostCorrPartsWideShp ghostJoinEval_wf_and_fits_wide honestBytesShp honestFig8CtShp keptShp listCap natCap outerPrimCap outerSessTS primAnsShp
  sat_ghostSt_of_wf simBaseShp simFullShp simMirShp skCap smRTFitsTS_none spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite DFReach caps_dfReachShp
  dfReachShp dfReachShp_mono dfReach_valFitsW kemTrackReachShp liftSessReC_chalQuery_sessOK
  liftSessReC_draw256_sessOK liftSessReC_draw512_sessOK liftSessReE_caseOpt_sessOK
  liftSessReE_fst_sessOK liftSessReE_grpOp_sessOK liftSessReE_ptEnc_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK
  liftSessReE_snd_sessOK liftSessReE_some_sessOK optBytesLitE_sessOK sat_honestBytesShp_of_enc_le smRTFitsTS_of_arms_lt1M)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (GhostSnapWF)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_caseSum_qFree liftSessReC_ite_qFree liftSessReE
  liftSessReE_of_qFree)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)

abbrev bytes_len_le_of_sat := @AutoSessOuterdfSimPolyBase.bytes_len_le_of_sat
abbrev liftSessReC_caseOpt_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_caseOpt_sessOK
abbrev liftSessReC_ite_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_ite_sessOK
abbrev liftSessReE_not_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_not_sessOK

private theorem exprFitsW_ite_sd {S : Sig} {O : Ops S} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} {t : Ty S}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} (hc : exprFitsW w enc c ρ)
    (ha : c.eval ρ = true → exprFitsW w enc a ρ) (hb : ¬ c.eval ρ = true → exprFitsW w enc b ρ) :
    exprFitsW w enc (.ite c a b) ρ :=
  ⟨hc, by split_ifs with h; exact ha h; exact hb h⟩

private theorem listCap_step_le {q j : ℕ} : listCap q j + q + 1 ≤ listCap q (j + 1) := by
  dsimp only [listCap]; rw [Nat.succ_mul]; omega

private theorem listCap_succ_lt64 {q j : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) :
    listCap q (j + 1) < 2 ^ 64 := by
  dsimp only [listCap]
  have hjm : (j + 1) * (q + 4) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
  exact lt_of_le_of_lt (Nat.add_le_add_right hjm 8) (by norm_num)

private theorem natCap_lt61 {q j : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) :
    natCap j < 2 ^ 61 := by
  dsimp only [natCap]
  have hjm : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
  exact lt_of_le_of_lt (Nat.add_le_add_left hjm _) (by norm_num)

private theorem natCap_step_le {j : ℕ} : natCap j + 1 ≤ natCap (j + 1) := by
  dsimp only [natCap]; rw [Nat.succ_mul]; omega

section CorruptArm

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem liftSessReC_bind_df (hw64 : 64 ≤ w)
    {A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w (by omega)))} {qc : QueryCode (dfBaseI)}
    {Γ : List (Ty (sSig))} {a b : Ty (sSig)} {P : Env Γ → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {c : Comp (aSessOps) (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ a}
    {k : Comp (aSessOps) (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (a :: Γ) b} {Ba Bk : ℕ}
    (hc : SOKw A (WD16 (by omega) qc) P (lDFC (by omega) c) Qa Ba)
    (hk : SOKw A (WD16 (by omega) qc) (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (lDFC (by omega) k) (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SOKw A (WD16 (by omega) qc) P (lDFC (by omega) (.bind c k)) Qb (Ba + Bk) :=
  SessOK.bind (b := b) (Qb := Qb) hc hk

private theorem liftSessReC_bindE_df (hw64 : 64 ≤ w)
    {A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w (by omega)))} {qc : QueryCode (dfBaseI)}
    {Γ : List (Ty (sSig))} {a b : Ty (sSig)} {P : Env Γ → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {e : Expr (aSessOps) Γ a}
    {k : Comp (aSessOps) (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (a :: Γ) b} {Ba Bk : ℕ}
    (he : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) e) Qa Ba)
    (hk : SOKw A (WD16 (by omega) qc) (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (lDFC (by omega) k) (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SOKw A (WD16 (by omega) qc) P (lDFC (by omega) (.bind (.ret e) k)) Qb (Ba + Bk) :=
  SessOK.bind (b := b) (Qb := Qb) he hk

private theorem dfPostCorrStateE_sessOK {j : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (hCapCr : capTag .cr ≤ skCap q)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stE : Expr (aSessOps) Γ (dfSendCorrStateT ℓ Pt)}
 {qE : Expr (aSessOps) Γ .bool}
 {fig8stE : Expr (aSessOps) Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
 (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
 (fun _ s =>
 SatE (dfSendCorrStateT ℓ Pt)
 (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) s ∧
 RawSnapsWF s.1.2.2.2) 0)
 (hq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qE) (fun _ _ => True) 0)
 (hf8 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) fig8stE) (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
 (fig8CrAnsShp (capTag .cr) fig8CapNat) st) 0) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (dfPostCorrStateE idA idB q stE qE fig8stE))
      (fun _ res =>
        (BitCodec.encode res.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 ∧
        (BitCodec.encode (res.1.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
        (BitCodec.encode res.1.2.2).length ≤ 2 ^ 25 + 8 ∧
        SatE (dfSendCorrStateT ℓ Pt)
          (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) res.2 ∧
        RawSnapsWF res.2.1.2.2.2)
      (2 ^ 36) := by
  have h10 : Fits w 10 := by sess_work_arith
  have hlcStep : listCap q j + q + 1 ≤ listCap q (j + 1) := listCap_step_le
  have hlcLt64 : listCap q (j + 1) < 2 ^ 64 := listCap_succ_lt64 hq32 hj
  have hncStep : natCap j ≤ natCap (j + 1) := Nat.le_of_succ_le natCap_step_le
  have hcapNatLe : fig8CapNat ≤ natCap (j + 1) := by dsimp only [fig8CapNat, natCap]; omega
  dsimp only [dfPostCorrStateE, eLet]
  let arg0T := Ty.prod (dfSendCorrStateT ℓ Pt) (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt)))
  let chPairT := Ty.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))
  let chShpJ : Shp (ghostChainT ℓ Pt) := ((2, 256), (natCap j, (natCap j, (2000, natCap j))))
  let P0 : Env (arg0T :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧
      (SatE (dfSendCorrStateT ℓ Pt) (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) (envHd ρ₁).1 ∧
       RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧
      True ∧
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) (envHd ρ₁).2.2
  have hChains : SOKw A (WD16 (by omega) qc) P0 (lDFE (by omega)
        (Expr.ite (.and (.fst (.snd .v0)) (.lt (.snd (mEpoch (ssMir (scBase (.fst (.fst .v0)))))) (.nat 1)))
          (.caseSum (f8Gamma (.snd (.snd .v0))) (ssChains (scBase (.fst (.fst .v1)))) (.pair
              (revealSpkChainsE (.fst (ssChains (scBase (.fst (.fst .v1)))))
                (sOpPtEnc .ptEncPk (sOpGrp .ptDh (.pair .v0 (sOpGrp .ptBase .unit)))))
              (.snd (ssChains (scBase (.fst (.fst .v1)))))))
          (ssChains (scBase (.fst (.fst .v0))))))
      (fun _ cs => SatE chPairT ((5, chShpJ), (5, chShpJ)) cs)
      (2 ^ 24) := by
    have hGrpBase := fun {Δ : List (Ty (sSig))} {P' : Env Δ → Prop}
        (hu : SOKw A (WD16 (by omega) qc) P' (lDFE (by omega) (.unit : Expr _ Δ .unit)) (fun _ u => SatE .unit () u) 0) =>
      (liftSessReE_grpOp_sessOK hw64 hPt hℓ capTag A qc hSuite .ptBase () hu).conseq
        (Q' := fun _ p => SatE PtT (1, 768) p) (B' := 2 ^ 21) (fun _ hp => hp) (fun _ _ _ h => h.2 rfl)
        (by dsimp only [AtomicGroupOp.dom, tyDomBits]; omega)
    have hGrpDh := fun {Δ : List (Ty (sSig))} {P' : Env Δ → Prop} {a : Expr (aSessOps) Δ (.prod BV256 PtT)} {Ba : ℕ}
        (ha : SOKw A (WD16 (by omega) qc) P' (lDFE (by omega) a) (fun _ x => SatE (.prod BV256 PtT) ((1, 256), (1, 768)) x) Ba) =>
      (liftSessReE_grpOp_sessOK hw64 hPt hℓ capTag A qc hSuite .ptDh ((1, 256), (1, 768)) ha).conseq
        (Q' := fun _ p => SatE PtT (1, 768) p) (B' := Ba + 2 ^ 21) (fun _ hp => hp) (fun _ _ _ h => h.2 rfl)
        (by dsimp only [AtomicGroupOp.dom, BV256, PtT, tyDomBits]; omega)
    have hPtEnc := fun {Δ : List (Ty (sSig))} {P' : Env Δ → Prop} {a : Expr (aSessOps) Δ PtT} {Ba : ℕ}
        (ha : SOKw A (WD16 (by omega) qc) P' (lDFE (by omega) a) (fun _ p => SatE PtT (1, 768) p) Ba) =>
      (liftSessReE_ptEnc_sessOK hw64 hPt hℓ capTag A qc hSuite ha).conseq
        (Q' := fun _ pk => SatE PK (2, 256) pk) (B' := Ba + 2 ^ 22) (fun _ hp => hp) (fun _ _ _ h => h)
        (by omega)
    have hGam : SOKw A (WD16 (by omega) qc) P0 (lDFE (by omega) (f8Gamma (.snd (.snd .v0))))
        (fun _ g => (∀ h, g = .inl h → SatE PtT (1, 768) h) ∧ (∀ x, g = .inr x → SatE BV256 (1, 256) x)) 0 :=
      sessOK_poly_pureB hw64 h10 rfl (by sess_sat_proj unfold:=[P0, f8Gamma])
    refine (liftSessReE_ite_sessOK (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial)
      (liftSessReE_caseSum_sessOK hGam
        (sessOK_poly_pureB (B := 2 ^ 24) hw64 h10 rfl (by sess_sat_proj unfold:=[P0, ssChains, scBase, chPairT, chShpJ, simFullShp, simBaseShp]))
        ((liftSessReE_pair_sessOK
            (revealSpkChainsE_poly_sessOK hw64 A qc
              (sessOK_poly_pureB (B := 0) hw64 h10 rfl (by sess_sat_proj unfold:=[P0, ssChains, scBase, chShpJ, simFullShp, simBaseShp]))
              (hPtEnc (hGrpDh (liftSessReE_pair_sessOK
                (sessOK_poly_pureB (B := 0) hw64 h10 rfl (by sess_sat_proj unfold:=[P0]))
                (hGrpBase (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial))))))
            (sessOK_poly_pureB (B := 0) hw64 h10 rfl (by sess_sat_proj unfold:=[P0, ssChains, scBase, chShpJ, simFullShp, simBaseShp]))) <~ (by omega)))
      (sessOK_poly_pureB (B := 2 ^ 24) hw64 h10 rfl (by sess_sat_proj unfold:=[P0, ssChains, scBase, chPairT, chShpJ, simFullShp, simBaseShp]))) <~ (by omega)
  let P1 : Env (chPairT :: arg0T :: Γ) → Prop := fun ρ₂ =>
    P0 (envTl ρ₂) ∧ SatE chPairT ((5, chShpJ), (5, chShpJ)) (envHd ρ₂)
  have hGhost := toGhostE_poly_sessOK hw64 hw192 hPt hℓ hq32 (Nat.le_of_lt hj) idA idB A qc
    (dfQuerySuite_toPolyPrim hPt hSuite) (capCr := capTag .cr) (P := P1)
    (sE := ssMk (ssMir (scBase (.fst (.fst .v1)))) (ssPq (scBase (.fst (.fst .v1))))
      (ssPn (scBase (.fst (.fst .v1)))) (ssUnackA (scBase (.fst (.fst .v1))))
      .nil .v0 (ssAmb (scBase (.fst (.fst .v1)))) (ssStopped (scBase (.fst (.fst .v1)))))
    (qE := .fst (.snd .v1)) (stE := .snd (.snd .v1))
    (sessOK_poly_pure hw64 h10 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ (by sess_sat_proj))
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
    (sessOK_poly_pure hw64 h10 trivial (by sess_sat_proj))
  let P2 : Env (GhostStT (ℓ := ℓ) (Pt := Pt) :: chPairT :: arg0T :: Γ) → Prop := fun ρ₃ =>
    P1 (envTl ρ₃) ∧ (GhostSnapWF (envHd ρ₃) ∧ SatE (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 25, 2 ^ 25) (envHd ρ₃))
  let postExpr : Expr (aSessOps) (GhostStT (ℓ := ℓ) (Pt := Pt) :: chPairT :: arg0T :: Γ)
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfSendCorrStateT ℓ Pt)) :=
    .pair (dfSmRCorrSomeE .v0)
      (.pair (scMk (ssMk (mAfterCorrFastE q (ssMir (scBase (.fst (.fst .v2)))) (.fst (.snd .v2)))
            (ssPq (scBase (.fst (.fst .v2)))) (ssPn (scBase (.fst (.fst .v2))))
            (ssUnackA (scBase (.fst (.fst .v2)))) (ssHonest (scBase (.fst (.fst .v2))))
            .v1 (ssAmb (scBase (.fst (.fst .v2)))) (ssStopped (scBase (.fst (.fst .v2)))))
          (pSet (scKept (.fst (.fst .v2))) (.fst (.snd .v2)) (keptOfStAtomicE (.snd (.snd .v2))))
          (scSent (.fst (.fst .v2)))
          (.cons (.pair (.fst (.snd .v2))
              (.pair (pGet (mEpoch (ssMir (scBase (.fst (.fst .v2))))) (.fst (.snd .v2))) .v0))
            (scSnaps (.fst (.fst .v2)))))
        (.snd (.fst .v2)))
  have hPost : SOKw A (WD16 (by omega) qc) P2 (lDFE (by omega) postExpr)
      (fun _ res =>
        (BitCodec.encode res.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 ∧
        (BitCodec.encode (res.1.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
        (BitCodec.encode res.1.2.2).length ≤ 2 ^ 25 + 8 ∧
        SatE (dfSendCorrStateT ℓ Pt)
          (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) res.2 ∧
        RawSnapsWF res.2.1.2.2.2) 0 := by
    have hnoOp : exprNoOp postExpr = true := rfl
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_exprNoOp _ postExpr hnoOp)]
    refine SessOK.ret A (WD16 (by omega) qc) (fun ρ₃ hp₃ _ => ?_) (fun ρ₃ hp₃ _ => ?_)
      (fun ρ₃ _ _ => Nat.le_of_eq (exprWork_of_exprNoOp _ postExpr hnoOp ρ₃))
    · rcases ρ₃ with (_ | ⟨gh, _ | ⟨cs1, _ | ⟨⟨s, qB, fig8st⟩, tail⟩⟩⟩)
      have hsnapsL : Fits w (s.1.2.2.2.length + 1) := by
        have : s.1.2.2.2.length ≤ listCap q j := hp₃.1.1.2.1.1.1.2.2.2.1
        sess_work_arith
      dsimp only [postExpr, dfSmRCorrSomeE, scMk, ssMk]
      refine ⟨⟨trivial, trivial, trivial⟩,
        ⟨⟨mAfterCorrFastE_fitsW hw64 hq32 hj _ _ _ trivial trivial hp₃.1.1.2.1.1.1.1.1,
          trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
         ⟨exprFitsW_of_noOpArithCons (sEnc) h10 _ (by unfold pSet scKept keptOfStAtomicE f8VR eLet; dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _,
          trivial,
          ⟨⟨trivial, ⟨exprFitsW_of_noOpArithCons (sEnc) h10 _ (by unfold pGet mEpoch ssMir scBase; dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _, trivial⟩⟩,
           trivial, hsnapsL⟩⟩⟩, trivial⟩
    · rcases ρ₃ with (_ | ⟨gh, _ | ⟨cs1, _ | ⟨⟨s, qB, fig8st⟩, tail⟩⟩⟩)
      have hsJ := hp₃.1.1.2.1.1
      have hraw := hp₃.1.1.2.1.2
      have hf8Sat := hp₃.1.1.2.2.2
      obtain ⟨hghWF, hghSat⟩ := hp₃.2
      have hsJ1 := sat_mono (sEnc) (dfSendCorrStateT ℓ Pt) _ _ s (dfReachShp_mono (Nat.le_succ j)).1 hsJ
      have hmirOut := mAfterCorrFastE_sat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (ssMir (scBase (.fst (.fst .v2)))) (.fst (.snd .v2))
        (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail))) hsJ.1.1.1 hsJ1.1.1.1
      have hkeptNew : SatE (keptT ℓ Pt) (keptShp q (j + 1)) (some fig8st, fig8st.2.2.2.1) := by
        have hrsLe : Shp.Le (fsRecvStT (ℓ := ℓ) (Pt := Pt))
            ((1, 256), (fig8CapNat, (capTag .cr, (fig8CapNat, (1, 256)))))
            ((1, 256), (natCap (j + 1), (skCap q, (natCap (j + 1), (1, 256))))) := by
          exact ⟨⟨le_rfl, le_rfl⟩, hcapNatLe, hCapCr, hcapNatLe, ⟨le_rfl, le_rfl⟩⟩
        have hf8Le : Shp.Le (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) (keptShp q (j + 1)).1 :=
          ⟨trivial, ⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, hcapNatLe⟩, hrsLe,
           ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩, hcapNatLe⟩
        exact ⟨sat_mono (sEnc) (fig8StT (ℓ := ℓ) (Pt := Pt)) _ _ fig8st hf8Le hf8Sat,
          fun t => sat_mono (sEnc) (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) _ _ (fig8st.2.2.2.1 t) hrsLe (hf8Sat.2.2.2.1 t)⟩
      dsimp only [envHd, envTl] at hsJ hsJ1 hghWF hghSat hraw
      have hkeptPair : SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q (j + 1), keptShp q (j + 1))
          (((pSet (scKept (.fst (.fst .v2))) (.fst (.snd .v2)) (keptOfStAtomicE (.snd (.snd .v2))) : Expr (aSessOps) _ _)).eval
            (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail)))) := by
        cases qB <;> dsimp only [pSet, scKept, keptOfStAtomicE, f8VR, eLet, Expr.eval,
            Expr.v0, Expr.v2, env_get_cons_zero, env_get_cons_succ]
        · exact ⟨hkeptNew, hsJ1.1.2.1.2⟩
        · exact ⟨hsJ1.1.2.1.1, hkeptNew⟩
      have harm0 : (BitCodec.encode (none : Option Bytes)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 := by
        have : (BitCodec.encode (none : Option Bytes)).length = 1 := rfl; omega
      have harm1 : (BitCodec.encode ((none : Option (recvResultT (ℓ := ℓ) (Pt := Pt)).denote).map recvResultDec)).length ≤ 8 * ℓ + 1024 := by
        have : (BitCodec.encode (Option.map recvResultDec (none : Option (recvResultT (ℓ := ℓ) (Pt := Pt)).denote))).length = 1 := rfl; omega
      have harm2 : (BitCodec.encode (some gh)).length ≤ 2 ^ 25 + 8 := by
        change (true :: BitCodec.encode gh).length ≤ 2 ^ 25 + 8
        simp only [List.length_cons]
        have henc : (BitCodec.encode gh).length ≤ 2 ^ 25 := hghWF.2.2.2.2; omega
      have hsnapsSat : SatE (.list (snapT ℓ Pt)) (listCap q (j + 1), ((), (natCap (j + 1), (2 ^ 25, 2 ^ 25))))
          ((qB, ((if qB then s.1.1.1.2.2.1.2 else s.1.1.1.2.2.1.1), gh)) :: s.1.2.2.2) := by
        have hsn0 : s.1.2.2.2.length ≤ listCap q j := hsJ.1.2.2.2.1
        refine ⟨by simp only [List.length_cons]; omega, fun sn hsn => ?_⟩
        rcases List.mem_cons.mp hsn with rfl | hm
        · exact ⟨trivial, by cases qB <;> [exact hsJ1.1.1.1.2.2.1.1; exact hsJ1.1.1.1.2.2.1.2], hghSat⟩
        · exact hsJ1.1.2.2.2.2 sn hm
      have hrawNew : RawSnapsWF ((qB, ((if qB then s.1.1.1.2.2.1.2 else s.1.1.1.2.2.1.1), gh)) :: s.1.2.2.2) :=
        fun sn hsn => by rcases List.mem_cons.mp hsn with rfl | hm; exact hghWF; exact hraw sn hm
      dsimp only [postExpr, dfSmRCorrSomeE, scMk, ssMk, pGet, mEpoch, ssMir, scBase, scSent,
        scSnaps, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_cons_zero, env_get_cons_succ]
      refine ⟨harm0, harm1, harm2,
        ⟨⟨⟨hmirOut, hsJ1.1.1.2.1, hsJ1.1.1.2.2.1, hsJ1.1.1.2.2.2.1, hsJ1.1.1.2.2.2.2.1, ?_,
           hsJ1.1.1.2.2.2.2.2.2.1, hsJ1.1.1.2.2.2.2.2.2.2⟩, hkeptPair, hsJ1.1.2.2.1, by cases qB <;> exact hsnapsSat⟩,
         hsJ1.2⟩, by cases qB <;> exact hrawNew⟩
      have hcs1J : SatE chPairT ((5, chShpJ), (5, chShpJ)) cs1 := hp₃.1.2
      have hchLe : Shp.Le (ghostChainT ℓ Pt) chShpJ ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1))))) :=
        ⟨⟨le_rfl, le_rfl⟩, hncStep, hncStep, le_rfl, hncStep⟩
      exact ⟨⟨hcs1J.1.1, fun c hc => sat_mono (sEnc) _ _ _ c hchLe (hcs1J.1.2 c hc)⟩,
        ⟨hcs1J.2.1, fun c hc => sat_mono (sEnc) _ _ _ c hchLe (hcs1J.2.2 c hc)⟩⟩
  exact (liftSessReE_letE_sessOK (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hq hf8))
    (liftSessReE_letE_sessOK hChains (liftSessReE_letE_sessOK hGhost hPost))) <~ (by norm_num)

/-- **`SessOK` certificate for `dfCorrStepC idA idB q stE qE`** (`≤ 2 ^ 37 + dfTightChalWeight w capTag .cr`). -/
theorem dfCorrStepC_sessOK {k : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hk0 : 0 < k) (hkq : k ≤ q)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hCapCr : capTag .cr ≤ skCap q)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (inp : (SessG ℓ).Domain)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 (stE : Expr (aSessOps) Γ (dfSendCorrStateT ℓ Pt))
 (qE : Expr (aSessOps) Γ .bool)
 (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
 (fun _ s =>
 SatE (dfSendCorrStateT ℓ Pt)
 (simFullShp ℓ q (q - k), (listCap q (q - k), honestFig8CtShp ℓ (natCap (q - k)))) s ∧
 RawSnapsWF s.1.2.2.2) 0)
 (hq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qE) (fun _ _ => True) 0) :
    SOKw A (WD16 (by omega) qc) P (lDFC (by omega) (dfCorrStepC idA idB q stE qE))
      (fun _ res =>
        smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧
        SatE (dfSendCorrStateT ℓ Pt)
          (simFullShp ℓ q (q - (k - 1)),
            (listCap q (q - (k - 1)), honestFig8CtShp ℓ (natCap (q - (k - 1))))) res.2 ∧
        RawSnapsWF res.2.1.2.2.2)
      (2 ^ 37 + dfTightChalWeight w capTag .cr) := by
  have hq10 : Fits w (q + 10) := by sess_work_arith
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  let j := q - k
  have hMonoSt : ∀ s, SatE (dfSendCorrStateT ℓ Pt)
      (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) s →
      SatE (dfSendCorrStateT ℓ Pt) (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) s :=
    fun s hs => sat_mono (sEnc) _ _ _ s (dfReachShp_mono (Nat.le_succ j)).1 hs
  dsimp only [dfCorrStepC]
  rw [liftSessReC_bind]
  let pairT := Ty.prod (dfSendCorrStateT ℓ Pt) .bool
  let Ppair : Env (pairT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧
      (SatE (dfSendCorrStateT ℓ Pt) (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) (envHd ρ₁).1 ∧
       RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧ True
  let corrGuard : Expr (aSessOps) (pairT :: Γ) .bool :=
    dfOrE (ssStopped (scBase (.fst (.fst .v0))))
      (dfOrE (mWin (ssMir (scBase (.fst (.fst .v0)))))
        (dfOrE (.not (mCorrAllowedFastE q (ssMir (scBase (.fst (.fst .v0)))) (.snd .v0)))
          (dfOrE (mInWinE (ssMir (scBase (.fst (.fst .v0)))) (.snd .v0))
            (.not (mNoSpkCorrE (ssMir (scBase (.fst (.fst .v0)))) (.snd .v0))))))
  have hGuardNoOp : exprNoOpArithCons (q + 10) corrGuard := by
    dsimp only [corrGuard, dfOrE, mCorrAllowedFastE, compTblOfListE, compTblEmptyE,
      compTblInsertE, compTblGetE, mInWinE, mNoSpkCorrE, sendsInE, pGet, pSet, boolEq, otherE,
      posSender, posEpoch, posIdx, srecPos, mChall, mTrans, mComp, mEpoch, mWin, ssMir,
      ssStopped, scBase, eLet, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial | omega
  rw [liftSessReC_ite_qFree _ _ _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpArithCons _ corrGuard hGuardNoOp)]
  refine (SessOK.bind (liftSessReE_pair_sessOK hst hq) (SessOK.ite (b := corrGuard) (Bb := 0)
    (fun ρ₁ _ _ => ⟨exprFitsW_of_noOpArithCons (sEnc) hq10 corrGuard hGuardNoOp ρ₁,
      Nat.le_of_eq (exprWork_of_noOpArithCons _ corrGuard hGuardNoOp ρ₁)⟩)
    (sessOK_poly_pureB (e := .pair dfSmRNoneE (.fst .v0)) (B := 2 ^ 37 + dfTightChalWeight w capTag .cr)
      hw64 hq10 rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨s, _⟩, _⟩); rw [hjEq]
        exact ⟨smRTFitsTS_none Pt inp, hMonoSt s hp₁.1.2.1.1, hp₁.1.2.1.2⟩)
    ?_)) <~ (by simp only [Nat.zero_add]; exact le_rfl)
  rw [liftSessReC_bind]
  have hQry := liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .cr () rfl
    (SessOK.ret (P := fun ρ₁ : Env (pairT :: Γ) => Ppair ρ₁ ∧ corrGuard.eval ρ₁ = false)
      (e := .snd .v0) (Q := fun _ ve => SatE ((fig8SmIfaceDF ℓ Pt).dom .cr) () ve) (B := 0)
      A (WD16 (by omega) qc) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
  rw [liftSessReC_caseOpt_qFree _ _ _ _ _ _ _ _ _ _ _ _ rfl]
  refine (SessOK.bind hQry (SessOK.caseOpt (e := .v0)
    (Qa := fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) st)
    (Be := 0) (Bbody := 2 ^ 36)
    (fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨v, _⟩)
      exact ⟨trivial, le_rfl, fun st hst => by
        have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (fig8CrAnsShp (capTag .cr) fig8CapNat) v := hp₂.2
        rw [show v = some st from hst] at hs; exact hs⟩)
    (sessOK_poly_pureB (e := .pair dfSmRNoneE (.fst .v1)) (B := 2 ^ 36) hw64 hq10 rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨s, _⟩, _⟩⟩); rw [hjEq]
      exact ⟨smRTFitsTS_none Pt inp, hMonoSt s hp₂.1.1.1.2.1.1, hp₂.1.1.1.2.1.2⟩)
    ((dfPostCorrStateE_sessOK hw64 hw192 hPt hℓ hq32 (by omega : j < q) idA idB capTag hCapCr A qc hSuite
        (stE := .fst .v2) (qE := .snd .v2) (fig8stE := .v0)
        (sessOK_poly_pureB hw64 hq10 rfl (by sess_sat_proj))
        (sessOK_poly_pureB hw64 hq10 rfl fun _ _ _ => trivial)
        (sessOK_poly_pureB hw64 hq10 rfl (by sess_sat_proj))).conseq
      (fun _ hp => hp)
      (fun _ res _ h => by rw [hjEq]; exact ⟨smRTFitsTS_of_arms_lt1M hℓ inp res.1 h.1 h.2.1 h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      le_rfl))) <~ (by dsimp only [tyDomBits]; omega)

/-- **`SessOK` certificate for the halted Corrupt arm of `dfStepHaltedC`** (`≤ 3 * 2 ^ 40 * (q + 2)`
when `capTag .cr ≤ 2 ^ 28 * (q + 2)`). -/
theorem dfStepHaltedC_corr_sessOK {k : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hk0 : 0 < k) (hkq : k ≤ q)
 (idA idB : IdentityKey) (qep : ℕ) (capTag : SMTagDF → ℕ)
 (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hCapCr : capTag .cr ≤ 2 ^ 28 * (q + 2))
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (inp : (SessG ℓ).Domain) :
    let sc := simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q
    let Γ_corr : List (Ty (sSig)) :=
      [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    SOKw A (WD16 (by omega) qc) (fun ρ : Env Γ_corr => DFReach ℓ q k (envHd (envTl (envTl ρ))))
      (lDFC (by
          omega) (.bind (sc.corrC (.fst (.var (.succ (.succ .zero)))) (.var .zero))
          (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero))
              (.snd (.var (.succ (.succ (.succ .zero))))))))))
      (fun _ v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (3 * 2 ^ 40 * (q + 2)) := by
  intro sc Γ_corr
  have h10 : Fits w 10 := by sess_work_arith
  have hCapSk : capTag .cr ≤ skCap q := hCapCr.trans (by dsimp only [skCap]; omega)
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  dsimp only [sc, simDeliverForgeSendCorrSpec]
  rw [liftSessReC_bind]
  refine (SessOK.bind
    (dfCorrStepC_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq idA idB capTag hcapTag hCapSk A qc hSuite inp
      (.fst (.var (.succ (.succ .zero)))) (.var .zero)
      (sessOK_poly_pureB hw64 h10 rfl (by sess_sat_proj unfold:=[DFReach]))
      (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial))
    (sessOK_poly_pureB (e := .pair (.fst (.var .zero)) (.pair (.snd (.var .zero))
        (.snd (.var (.succ (.succ (.succ .zero))))))) (B := 0)
      hw64 h10 rfl fun ρ' hp' _ => by
      rcases ρ' with (_ | ⟨⟨out, df'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨hst, _⟩⟩⟩⟩)
      exact ⟨⟨⟨hp'.2.2.1, by rw [hjEq]; exact (sat_mono (sEnc) _ _ _ hst (dfReachShp_mono (Nat.le_succ _)) hp'.1.1).2⟩,
        hp'.2.2.2⟩, hp'.2.1⟩)) <~ ?_
  change 2 ^ 37 + (9000 * capTag .cr + w + 60000) + 0 ≤ 3 * 2 ^ 40 * (q + 2)
  omega

end AutoVars

end CorruptArm

section SendArm

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem u32Lit_df_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w (by omega))))
    (qc : QueryCode (dfBaseI)) (v : BitVec 32) {Γ : List (Ty (sSig))} {P : Env Γ → Prop} :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (sOpPure (.u32Lit v) .unit))
      (fun _ x => SatE U32 (1, 32) x) (2 ^ 16) := by
  have h10 : Fits w 10 := by sess_work_arith
  exact (liftSessReE_pureOp_sessOK hw64 A qc (.u32Lit v) (Qa := fun _ _ => True) (Bp := 2 ^ 16)
    (sessOK_poly_pureB (e := .unit) (B := 0) hw64 h10 rfl fun _ _ _ => trivial) fun _ _ _ _ =>
    ⟨by change (BitCodec.encode v).length < 2 ^ w; rw [encode_bv_length]; sess_work_arith,
     by change opFitsK * w * ((1 + 1) + 1) < 2 ^ w; dsimp only [opFitsK]; sess_work_arith,
     ⟨le_rfl, by show (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩,
     by show 1600 * (1 + (1 + 1)) ≤ 2 ^ 16; norm_num⟩) <~ (Nat.zero_add _).le

private theorem u32Sub_df_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w (by omega))))
    (qc : QueryCode (dfBaseI)) {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
    {a : Expr (aSessOps) Γ (.prod U32 U32)} {Ba : ℕ}
    (ha : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) a) (fun _ _ => True) Ba) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (sOpPure .u32Sub a))
      (fun _ y => SatE U32 (1, 32) y) (Ba + 2 ^ 16) :=
  liftSessReE_pureOp_sessOK hw64 A qc .u32Sub ha fun _ x _ _ =>
    let v : BitVec 32 := AtomicPureOp.eval ℓ Pt .u32Sub x
    ⟨by change (BitCodec.encode v).length < 2 ^ w; rw [encode_bv_length]; sess_work_arith,
     by change opFitsK * w * (((1 + 1 + 1) + 1) + 1) < 2 ^ w; dsimp only [opFitsK]; sess_work_arith,
     ⟨le_rfl, by show (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩,
     by show 1600 * (1 + ((1 + 1 + 1) + 1)) ≤ 2 ^ 16; norm_num⟩

private theorem dfIdxPredU32E_df_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w (by omega))))
    (qc : QueryCode (dfBaseI)) {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
    {idxE : Expr (aSessOps) Γ .nat}
    (hidx : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) idxE) (fun _ n => n < 2 ^ 62) 0) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (dfIdxPredU32E idxE))
      (fun _ pn => SatE U32 (1, 32) pn) (2 ^ 18) := by
  have h10 : Fits w 10 := by sess_work_arith
  dsimp only [dfIdxPredU32E, eLet]
  let P₁ : Env (.nat :: Γ) → Prop := fun ρ => P (envTl ρ) ∧ envHd ρ < 2 ^ 62
  refine (liftSessReE_letE_sessOK (t := U32) (Qb := fun _ pn => SatE U32 (1, 32) pn) (Bb := 2 ^ 18) hidx ?_) <~ (by omega)
  refine (liftSessReE_ite_sessOK (P := P₁) (Bbody := 2 ^ 18)
    (sessOK_poly_pureB (e := .lt .v0 (.nat 1)) (B := 0) hw64 h10 rfl fun _ _ _ => trivial)
    ((u32Lit_df_sessOK hw64 hw192 A qc 0#32).conseq (B' := 2 ^ 18) (fun _ h => h) (fun _ _ _ h => h) (by norm_num))
    ((u32Sub_df_sessOK hw64 hw192 A qc
      ((liftSessReE_pair_sessOK
        (u32OfNat_poly_sessOK hw64 hw192 A qc (sessOK_poly_pureB (P := P₁) (e := .v0) (B := 0) hw64 h10 rfl (by sess_sat_proj)))
        (u32Lit_df_sessOK hw64 hw192 A qc 1#32)).conseq (B' := 2 ^ 17) (fun _ hp => hp) (fun _ _ _ _ => trivial) (by norm_num))).conseq
      (B' := 2 ^ 18) (fun _ h => h) (fun _ _ _ h => h) (by norm_num))).conseq
    (B' := 2 ^ 18) (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`SessOK` certificate for `dfPostSendStateE`** (`≤ 2 ^ 39 + 2 ^ 34`, stepping
`(simMirMidShp, dfSendCorrStateT j)` to `dfSendCorrStateT (j + 1)`, preserving `RawSnapsWF`,
and establishing `smRTFitsTS ℓ Pt (outerSessTS ℓ)` on the `smRT` reply). -/
theorem dfPostSendStateE_df_sessOK {q j : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (inp : (SessG ℓ).Domain)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stE : Expr (aSessOps) Γ (dfSendCorrStateT ℓ Pt)}
 {s1E : Expr (aSessOps) Γ (simMirT ℓ Pt)}
 {qE : Expr (aSessOps) Γ .bool}
 {m0E : Expr (aSessOps) Γ PlainT}
 {isChallE : Expr (aSessOps) Γ .bool}
 {pq'E : Expr (aSessOps) Γ (B 32)}
 {pnE : Expr (aSessOps) Γ U32}
 {cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
 (fun _ st =>
 SatE (dfSendCorrStateT ℓ Pt)
 (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) st ∧
 RawSnapsWF st.1.2.2.2) 0)
 (hs1 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) s1E)
 (fun _ s1 => SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) s1) 0)
 (hq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qE) (fun _ _ => True) 0)
 (hm0 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) m0E) (fun _ m0 => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m0) 0)
 (hisCh : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) isChallE) (fun _ _ => True) 0)
 (hpq' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
 (fun _ pq' => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq') 0)
 (hpn : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pnE) (fun _ pn => SatE U32 (1, 32) pn) 0)
 (hc : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) cE)
 (fun _ c =>
 SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
 (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) 0) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (dfPostSendStateE idA idB stE s1E qE m0E isChallE pq'E pnE cE))
      (fun _ out =>
        smRTFitsTS ℓ Pt (outerSessTS ℓ) inp out.1 ∧
        SatE (dfSendCorrStateT ℓ Pt)
          (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) out.2 ∧
        RawSnapsWF out.2.1.2.2.2)
      (2 ^ 39 + 2 ^ 34) := by
  have h10 : Fits w 10 := by sess_work_arith
  have hncjLt61 : natCap j < 2 ^ 61 := natCap_lt61 hq32 hj
  have hlcStep : listCap q j + 1 ≤ listCap q (j + 1) := by have := @listCap_step_le q j; omega
  have hlcMono : listCap q j ≤ listCap q (j + 1) := (Nat.le_succ _).trans hlcStep
  have hlcLt64 : listCap q (j + 1) < 2 ^ 64 := listCap_succ_lt64 hq32 hj
  have hncStep : natCap j + 1 ≤ natCap (j + 1) := natCap_step_le
  have hncMono : natCap j ≤ natCap (j + 1) := Nat.le_of_succ_le hncStep
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  dsimp only [dfPostSendStateE, eLet]
  have hArgs := liftSessReE_pair_sessOK hst
    (liftSessReE_pair_sessOK hs1 (liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK hm0
      (liftSessReE_pair_sessOK hisCh (liftSessReE_pair_sessOK hpq' (liftSessReE_pair_sessOK hpn hc))))))
  let P₀ : Env (dfPostSendArgT ℓ Pt :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧
      ((SatE (dfSendCorrStateT ℓ Pt) (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) (envHd ρ₀).1 ∧
        RawSnapsWF (envHd ρ₀).1.1.2.2.2) ∧
       SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) (envHd ρ₀).2.1 ∧ True ∧
       SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₀).2.2.2.1 ∧ True ∧
       SatE (B 32) pqShp (envHd ρ₀).2.2.2.2.2.1 ∧ SatE U32 (1, 32) (envHd ρ₀).2.2.2.2.2.2.1 ∧
       (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₀).2.2.2.2.2.2.2 ∧
        (sEnc (.bytes 32) (envHd ρ₀).2.2.2.2.2.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16))
  have hWire := (toWireAtomicE_poly_sessOK hw64 hw192 hℓ A qc
    (sessOK_poly_pureB (P := P₀) (e := .snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) hw64 h10 rfl (by sess_sat_proj))) <~ (Nat.zero_add _).le
  let P₁ : Env (B 32 :: dfPostSendArgT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P₀ (envTl ρ₁) ∧
      (SatE (B 32) (honestBytesShp ℓ) (envHd ρ₁) ∧
       (sEnc (.bytes 32) (envHd ρ₁)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72)
  have hOut0 : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega) (dfSmRSendSomeE .v0))
      (fun _ out0 => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp out0) 0 :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial, trivial⟩ fun ρ₁ hp₁ _ => by
      sess_env_peel unfold:=[dfSmRSendSomeE, P₁]
      refine smRTFitsTS_of_arms_lt1M hℓ inp _ ?_
        (by change (false :: []).length ≤ _; simp) (by change (false :: []).length ≤ _; simp)
      change (true :: BitCodec.encode _).length ≤ _
      have : (BitCodec.encode _).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 := hp₁.2.2
      simp only [List.length_cons]; omega
  have hBase' : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega)
        (let w0 : Expr _ _ (B 32) := .v0; let st1 : Expr _ _ (dfPostSendArgT ℓ Pt) := .v1
         let base1 := scBase (.fst (.fst st1)); let s1' := Expr.fst (.snd st1)
         let q1 := Expr.fst (.snd (.snd st1)); let m1 := Expr.fst (.snd (.snd (.snd st1)))
         let isCh1 := Expr.fst (.snd (.snd (.snd (.snd st1))))
         let pq'1 := Expr.fst (.snd (.snd (.snd (.snd (.snd st1)))))
         let pn1 := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd st1))))))
         let c1 := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd st1))))))
         let posE := Expr.pair q1 (.pair (pGet (mEpoch s1') q1) (.add (pGet (mIdx s1') q1) (.nat 1)))
         let recE := Expr.pair posE (.pair m1 w0)
         ssMk (mRecordE s1' q1 recE isCh1) (pSet (ssPq base1) q1 pq'1) (pSet (ssPn base1) q1 pn1)
           (ssUnackA base1) (.cons (.pair w0 c1) (ssHonest base1)) (ssChains base1) (ssAmb base1) (ssStopped base1)))
      (fun _ b' => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) b') 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ?_) (fun ρ₁ hp₁ _ => ?_)
      (fun ρ₁ _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρ₁])
    · rcases ρ₁ with (_ | ⟨w0, _ | ⟨arg, tl⟩⟩)
      have hsC0 : SatE (simFullT ℓ Pt) (simFullShp ℓ q j) arg.1.1 := hp₁.1.2.1.1.1
      have hs10 : SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) arg.2.1 := hp₁.1.2.2.1
      have hidxF : Fits w ((if arg.2.2.1 then arg.2.1.2.2.2.1.2 else arg.2.1.2.2.2.1.1) + 1) := by
        have : (if arg.2.2.1 then arg.2.1.2.2.2.1.2 else arg.2.1.2.2.2.1.1) ≤ natCap j := by
          cases arg.2.2.1 <;> [exact hs10.2.2.2.1.1; exact hs10.2.2.2.1.2]
        sess_work_arith
      have hfitL : ∀ n, n ≤ listCap q j → Fits w (n + 1) := fun n hn => by sess_work_arith
      have hsafeF : ∀ {Δ : List (Ty (sSig))} {tR : Ty (sSig)}
          (ρR : Env (.prod (simMirT ℓ Pt) (.prod .bool tR) :: Δ)),
          (Expr.fst (.v0 (O := aSessOps))).eval ρR = arg.2.1 →
          exprFitsW w (sEnc) (mSafeChE (.fst (.v0 (O := aSessOps))) (.fst (.snd .v0))) ρR := fun ρR hEq =>
        mSafeChE_fits_poly hw64 (.fst .v0) (.fst (.snd .v0)) ρR trivial trivial fun v hv => by
          have ht : SatE (.opt .nat) (natCap j + 1) arg.2.1.2.2.2.2.1 := hs10.2.2.2.2.1
          rw [hEq] at hv; rw [hv] at ht; have ht' : v ≤ natCap j + 1 := ht
          exact Nat.lt_of_le_of_lt ht' (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt hncjLt61) 1) (by norm_num : 2 ^ 61 + 1 < 2 ^ 62))
      dsimp only [ssMk, mRecordE, eLet, mMk]
      refine ⟨⟨⟨trivial, trivial, ⟨⟨trivial,
          exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) _,
          exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) _,
          by sess_work_arith, by dsimp only [pGet, mIdx, Expr.eval, Expr.v0, Expr.v1, Env.get, Ty.denote]; exact hidxF⟩,
          trivial, trivial⟩, trivial⟩,
        trivial, trivial, trivial, exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) _,
        trivial, ⟨trivial, trivial, hfitL _ hs10.2.2.2.2.2.1.1⟩,
        exprFitsW_ite_sd trivial (fun _ => ⟨trivial, trivial, hfitL _ hs10.2.2.2.2.2.2.1.1⟩) (fun _ => trivial),
        exprFitsW_ite_sd (hsafeF _ rfl) (fun _ => trivial) (fun _ => ⟨trivial, trivial, hfitL _ hs10.2.2.2.2.2.2.2.1.1⟩),
        trivial, trivial, trivial⟩,
        exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) _,
        exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) _,
        trivial, ⟨⟨trivial, trivial⟩, trivial, hfitL _ hsC0.1.2.2.2.2.1.1⟩, trivial, trivial, trivial⟩
    · rcases ρ₁ with (_ | ⟨w0, _ | ⟨⟨⟨sC, ex⟩, s1, (qB : Bool), m0, (chB : Bool), pq', pn, cV⟩, tl⟩⟩)
      have hsCUp := sat_mono (sEnc) _ _ _ sC (dfReachShp_mono (Nat.le_succ j)).1.1 hp₁.1.2.1.1.1
      have hs10 : SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) s1 := hp₁.1.2.2.1
      have hposSat : SatE (posTy : Ty (sSig)) ((), (natCap (j + 1), natCap (j + 1)))
          (qB, (if qB then s1.2.2.1.2 else s1.2.2.1.1, (if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1)) :=
        ⟨trivial, by cases qB <;> [exact hs10.2.2.1.1.trans hncStep; exact hs10.2.2.1.2.trans hncStep],
          by cases qB <;> [exact (Nat.add_le_add_right hs10.2.2.2.1.1 1).trans hncStep; exact (Nat.add_le_add_right hs10.2.2.2.1.2 1).trans hncStep]⟩
      have hposMono : ∀ p, SatE (posTy : Ty (sSig)) ((), (natCap j, natCap j)) p →
          SatE (posTy : Ty (sSig)) ((), (natCap (j + 1), natCap (j + 1))) p :=
        fun p hp => ⟨trivial, hp.2.1.trans hncMono, hp.2.2.trans hncMono⟩
      have hconsPos : ∀ (xs : List posTy.denote), SatE (.list posTy) (listCap q j, ((), (natCap j, natCap j))) xs →
          ∀ b : Bool, SatE (.list posTy) (listCap q (j + 1), ((), (natCap (j + 1), natCap (j + 1))))
            (if b = true then (qB, (if qB then s1.2.2.1.2 else s1.2.2.1.1, (if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1)) :: xs else xs) := by
        intro xs hxs b; cases b
        · exact ⟨hxs.1.trans hlcMono, fun p hp => hposMono p (hxs.2 p hp)⟩
        · exact ⟨(Nat.add_le_add_right hxs.1 1).trans hlcStep, fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hm; exact hposSat; exact hposMono p (hxs.2 p hm)⟩
      simp only [ssMk, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, scBase,
        mRecordE, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp, mMaxAcc, mLeaks, mCorrs,
        pSet, pGet, posIdx, srecPos, eLet, Expr.eval, Expr.v0, Expr.v1, Env.get]
      refine ⟨⟨trivial, trivial, ⟨hs10.2.2.1.1.trans hncStep, hs10.2.2.1.2.trans hncStep⟩,
          by cases qB <;> simp only [Bool.false_eq_true, ↓reduceIte]
             · exact ⟨(Nat.add_le_add_right hs10.2.2.2.1.1 1).trans hncStep, hs10.2.2.2.1.2.trans hncMono⟩
             · exact ⟨hs10.2.2.2.1.1.trans hncMono, (Nat.add_le_add_right hs10.2.2.2.1.2 1).trans hncStep⟩,
          by have hv : SatE (.opt .nat) (natCap j + 1) s1.2.2.2.2.1 := hs10.2.2.2.2.1
             cases htl : s1.2.2.2.2.1 with | none => exact trivial | some v => rw [htl] at hv; exact hv.trans hncStep,
          ⟨(Nat.add_le_add_right hs10.2.2.2.2.2.1.1 1).trans hlcStep, fun r hr => by
             rcases List.mem_cons.mp hr with rfl | hm
             · exact ⟨hposSat, hp₁.1.2.2.2.2.1, hp₁.2.1⟩
             · exact ⟨hposMono r.1 (hs10.2.2.2.2.2.1.2 r hm).1, (hs10.2.2.2.2.2.1.2 r hm).2⟩⟩,
          hconsPos _ hs10.2.2.2.2.2.2.1 chB,
          by cases (mSafeChE (Expr.var Var.zero).fst (Expr.var Var.zero).snd.fst).eval _
             · have h := hconsPos _ hs10.2.2.2.2.2.2.2.1 true; simp only [↓reduceIte] at h; exact h
             · have h := hconsPos _ hs10.2.2.2.2.2.2.2.1 false; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h,
          ⟨fun k => (hs10.2.2.2.2.2.2.2.2.1.1 k).trans hncMono, fun k => (hs10.2.2.2.2.2.2.2.2.1.2 k).trans hncMono⟩,
          ⟨hs10.2.2.2.2.2.2.2.2.2.1.1.trans hlcStep, fun l hl => (hs10.2.2.2.2.2.2.2.2.2.1.2 l hl).trans hncStep⟩,
          ⟨hs10.2.2.2.2.2.2.2.2.2.2.1.trans hlcMono, fun ce hce => ⟨trivial, (hs10.2.2.2.2.2.2.2.2.2.2.2 ce hce).2.trans hncMono⟩⟩⟩,
        by cases qB <;> [exact ⟨hp₁.1.2.2.2.2.2.2.1, hsCUp.1.2.1.2⟩; exact ⟨hsCUp.1.2.1.1, hp₁.1.2.2.2.2.2.2.1⟩],
        by cases qB <;> [exact ⟨hp₁.1.2.2.2.2.2.2.2.1, hsCUp.1.2.2.1.2⟩; exact ⟨hsCUp.1.2.2.1.1, hp₁.1.2.2.2.2.2.2.2.1⟩],
        trivial,
        ⟨(Nat.add_le_add_right hp₁.1.2.1.1.1.1.2.2.2.2.1.1 1).trans hlcStep, fun e he => by
           rcases List.mem_cons.mp he with rfl | hm; exact ⟨hp₁.2.1, hp₁.1.2.2.2.2.2.2.2.2.1⟩; exact hsCUp.1.2.2.2.2.1.2 e hm⟩,
        hsCUp.1.2.2.2.2.2.1, hsCUp.1.2.2.2.2.2.2.1, trivial⟩
  have hKept' := (pSet_poly_sessOK hw64 A qc (P := P₁) (mE := scKept (.fst (.fst .v1))) (bE := .fst (.snd (.snd .v1)))
    (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun ρ₁ hp₁ _ => by
      sess_env_peel unfold:=[scKept, P₁, P₀]
      exact sat_mono (sEnc) _ _ _ _ (dfReachShp_mono (Nat.le_succ j)).1.1.2.1 hp₁.1.2.1.1.1.2.1)
    (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial)
    ((keptSendAtomicE_poly_sessOK hw64 hw192 hPt hℓ hq32 hj idA idB A qc (dfQuerySuite_toPolyPrim hPt hSuite)
      (sessOK_poly_pureB (e := pGet (scKept (.fst (.fst .v1))) (.fst (.snd (.snd .v1)))) (B := 0) hw64 h10 rfl
        (by sess_sat_proj)))
      <~ (Nat.zero_add _).le))
  have hSent' : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega)
        (let st1 : Expr _ _ (dfPostSendArgT ℓ Pt) := .v1
         let sC1 := Expr.fst (.fst st1); let q1 := Expr.fst (.snd (.snd st1))
         let keptQ := pGet (scKept sC1) q1
         let arg4 : Expr _ (fsSendStT :: fig8StT :: B 32 :: dfPostSendArgT ℓ Pt :: Γ) (dfPostSendArgT ℓ Pt) :=
           .var (.succ (.succ (.succ .zero)))
         let c4 := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd arg4))))))
         .caseOpt (.fst keptQ) (scSent sC1)
           (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (scSent (.fst (.fst .v2)))
             (.caseOpt (f8VS .v0) (scSent (.fst (.fst .v2))) (.cons (.pair c4 .v0) (scSent (.fst (.fst arg4))))))))
      (fun _ sent => SatE (.list (sentEntryT ℓ Pt)) (listCap q (j + 1), (honestFig8CtShp ℓ (natCap (j + 1)), ((1, 256), natCap (j + 1)))) sent) 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ?_) (fun ρ₁ hp₁ _ => ?_)
      (fun ρ₁ _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρ₁])
    · rcases ρ₁ with (_ | ⟨w0, _ | ⟨⟨st0, s1, (qB : Bool), r0⟩, tl⟩⟩)
      have hsC0 := hp₁.1.2.1.1.1
      have hsentLenF : Fits w (st0.1.2.2.1.length + 1) := by have : st0.1.2.2.1.length ≤ listCap q j := hsC0.2.2.1.1; sess_work_arith
      refine ⟨exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) _, ?_⟩
      have hstOpt : (Expr.fst (pGet (scKept (.fst (.fst (.v1 (O := aSessOps))))) (.fst (.snd (.snd .v1))))).eval
          (.cons w0 (.cons (st0, s1, qB, r0) tl)) = (if qB = true then st0.1.2.1.2.1 else st0.1.2.1.1.1) := by
        cases qB <;> rfl
      rw [hstOpt]
      cases hstQ : (if qB = true then st0.1.2.1.2.1 else st0.1.2.1.1.1) with
      | none => exact trivial
      | some stQ =>
          have hstQSat : SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 stQ := by
            have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (keptShp q j).1 (if qB = true then st0.1.2.1.2.1 else st0.1.2.1.1.1) := by
              cases qB <;> [exact hsC0.2.1.1.1; exact hsC0.2.1.2.1]
            rw [hstQ] at hs; exact hs
          have htcF : Fits w (stQ.2.2.2.2.2.2 + 1) := by have : stQ.2.2.2.2.2.2 ≤ natCap j := hstQSat.2.2.2.2.2.2; sess_work_arith
          refine exprFitsW_ite_sd ⟨⟨trivial, trivial, by sess_work_arith, htcF⟩,
              exprFitsW_ite_sd trivial (fun _ => ⟨⟨by sess_work_arith, trivial⟩, by sess_work_arith⟩)
                (fun _ => ⟨⟨by sess_work_arith, trivial⟩, by sess_work_arith⟩)⟩
            (fun _ => trivial) (fun _ => by
              simp only [f8VS, scSent, Expr.v0, Expr.v2, exprFitsW, Expr.eval, Env.get]
              refine ⟨trivial, ?_⟩; cases stQ.2.2.1 <;> [exact trivial; exact ⟨⟨trivial, trivial⟩, trivial, hsentLenF⟩])
    · rcases ρ₁ with (_ | ⟨w0, _ | ⟨⟨st0, s1, (qB : Bool), r0⟩, tl⟩⟩)
      have hsCUp := sat_mono (sEnc) _ _ _ st0.1 (dfReachShp_mono (Nat.le_succ j)).1.1 hp₁.1.2.1.1.1
      simp only [pGet, scKept, scSent, f8VS, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get]
      have hstOptUp : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (keptShp q (j + 1)).1
          (if qB = true then st0.1.2.1.2 else st0.1.2.1.1).1 := by
        cases qB <;> [exact hsCUp.2.1.1.1; exact hsCUp.2.1.2.1]
      cases hstQ : (if qB = true then st0.1.2.1.2 else st0.1.2.1.1).1 with
      | none => exact hsCUp.2.2.1
      | some stQ =>
          rw [hstQ] at hstOptUp; dsimp only [Option.elim]
          split_ifs
          · exact hsCUp.2.2.1
          · cases hvs : stQ.2.2.1 with
            | none => exact hsCUp.2.2.1
            | some vs0 =>
                have hvsSat : SatE fsSendStT ((1, 256), natCap (j + 1)) vs0 := by
                  have : SatE (.opt fsSendStT) ((1, 256), natCap (j + 1)) stQ.2.2.1 := hstOptUp.2.2.1
                  rw [hvs] at this; exact this
                exact ⟨(Nat.add_le_add_right hp₁.1.2.1.1.1.2.2.1.1 1).trans hlcStep, fun e he => by
                  rcases List.mem_cons.mp he with rfl | hm
                  · exact ⟨hp₁.1.2.2.2.2.2.2.2.2.1, hvsSat⟩
                  · exact hsCUp.2.2.1.2 e hm⟩
  have hSnaps' : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega) (scSnaps (.fst (.fst .v1))))
      (fun _ sn => SatE (.list (snapT ℓ Pt)) (listCap q (j + 1), ((), (natCap (j + 1), (2 ^ 25, 2 ^ 25)))) sn ∧ RawSnapsWF sn) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
      sess_env_peel unfold:=[scSnaps, P₁, P₀]
      exact ⟨(sat_mono (sEnc) _ _ _ _ (dfReachShp_mono (Nat.le_succ j)).1.1 hp₁.1.2.1.1.1).2.2.2, hp₁.1.2.1.2⟩
  have hEx' : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega)
        (.cons (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))) (.snd (.fst .v1))))
      (fun _ ex' => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1))) ex') 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl]
    refine SessOK.ret A _
      (fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨w0, _ | ⟨⟨⟨sC, ex⟩, r0⟩, tl⟩⟩)
        exact ⟨trivial, trivial, by change Fits w (ex.length + 1); have : ex.length ≤ listCap q j := hp₁.1.2.1.1.2.1; sess_work_arith⟩)
      (fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨w0, _ | ⟨⟨⟨sC, ex⟩, s1, qB, m0, chB, pq', pn, cV⟩, tl⟩⟩)
        have hexUp := sat_mono (sEnc) _ _ _ ex (dfReachShp_mono (Nat.le_succ j)).1.2 hp₁.1.2.1.1.2
        exact ⟨(Nat.add_le_add_right hp₁.1.2.1.1.2.1 1).trans hlcStep, fun e he => by
          rcases List.mem_cons.mp he with rfl | hm; exact hp₁.1.2.2.2.2.2.2.2.2.1; exact hexUp.2 e hm⟩)
      (fun ρ₁ _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρ₁])
  have hBody := (liftSessReE_pair_sessOK hOut0
    (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hBase' (liftSessReE_pair_sessOK hKept' (liftSessReE_pair_sessOK hSent' hSnaps'))) hEx')).conseq
    (Q' := fun _ (out : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfSendCorrStateT ℓ Pt)).denote) =>
      smRTFitsTS ℓ Pt (outerSessTS ℓ) inp out.1 ∧
      SatE (dfSendCorrStateT ℓ Pt) (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) out.2 ∧
      RawSnapsWF out.2.1.2.2.2)
    (B' := 2 ^ 39 + 2 ^ 30) (fun _ hp => hp) (fun _ _ _ ⟨ho, ⟨hb, hk, hs, hsn, hwf⟩, hex⟩ => ⟨ho, ⟨⟨hb, hk, hs, hsn⟩, hex⟩, hwf⟩) (by omega)
  exact (liftSessReE_letE_sessOK (Qb := fun _ out => _) hArgs (liftSessReE_letE_sessOK (Qb := fun _ out => _) hWire hBody)) <~ (by norm_num)

/-- Interface contract for `OuterDFSimCryptoSOK.wireSnapMkPubAtomicC_sessOK` on `fig8SmIfaceDF ℓ Pt`,
discharged in 1 line by `(wireSnapMkPubAtomicC_sessOK hw64 hw192 hPt hℓ A qc hCrypto …).conseq`. -/
@[expose] def WireSnapMkPubDFSessOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))) : Prop :=
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))))
    {Be : ℕ}, SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 inpE)
      (fun _ p => p.1.length ≤ 3000000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) Be →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (mkPubAtomicC (fig8SmIfaceDF ℓ Pt) inpE))
      (fun _ y => ∀ out, y = some out → Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Be + 2 ^ 40)

private abbrev dfTrPairT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)
private abbrev dfPubOutT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (B 32) (lpubT (ℓ := ℓ) (Pt := Pt))
private abbrev dfSendOutT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfHaltedT ℓ Pt)

end AutoVars

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {qep : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- **`SessOK` certificate for `dfSendStepHaltedC`** (`≤ 8192 * ℓ + 2 ^ 41 + 2 ^ 40`). -/
theorem dfSendStepHaltedC_sessOK {k : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
 (hqep : Fits w qep)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w (by omega) A qc)
 (inp : (SessG ℓ).Domain)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stHaltedE : Expr (aSessOps) Γ (dfHaltedT ℓ Pt)}
 {qE : Expr (aSessOps) Γ .bool}
 {m0E : Expr (aSessOps) Γ PlainT}
 {chalE : Expr (aSessOps) Γ (.opt PlainT)}
 {rE : Expr (aSessOps) Γ (.opt BV512)}
 (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stHaltedE) (fun _ st => DFReach ℓ q k st) 0)
 (hq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qE) (fun _ _ => True) 0)
 (hm0 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) m0E) (fun _ _ => True) 0)
 (hchal : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) chalE) (fun _ _ => True) 0)
 (hr : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) rE) (fun _ _ => True) 0) :
    SOKw A (WD16 (by omega) qc) P (lDFC (by omega) (dfSendStepHaltedC idA idB qep q stHaltedE qE m0E chalE rE))
      (fun _ v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (8192 * ℓ + 2 ^ 41 + 2 ^ 40) := by
  have h10 : Fits w 10 := by sess_work_arith
  let j := q - k
  have hj : j < q := by omega
  have hjEq : q - (k - 1) = j + 1 := by omega
  have hncjLt61 : natCap j < 2 ^ 61 := natCap_lt61 hq32 hj
  have hDomLe : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by dsimp only [outerPrimCap]; omega
  have hHonCap : 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤ 9 * L_honest ℓ + 1 := by dsimp only [L_honest]; omega
  have hncGeCap : fig8CapNat ≤ natCap (j + 1) := by dsimp only [fig8CapNat, natCap]; omega
  have hAnsPost : ∀ (g : SMTagDF) (hCapG : capTag g ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
      (y : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote),
      SatE (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))
        (primAnsShp ℓ (capTag g) fig8CapNat (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))) y →
      ∀ c, y = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    rintro g hCapG y hy c rfl
    dsimp only [primAnsShp, OuterDFSimDFSOKBase.primBaseShp, fig8CtT] at hy
    have hcEnc : (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := hy.2.2.1.1.2.trans hCapG
    exact ⟨⟨⟨hy.1.1.trans hncGeCap, hy.1.2⟩, hy.2.1.trans hncGeCap,
      ⟨sat_honestBytesShp_of_enc_le hy.2.2.1.1 (hCapG.trans hHonCap), hy.2.2.1.2⟩, hy.2.2.2⟩, hcEnc⟩
  have hReachNoop : ∀ st, DFReach ℓ q k st → DFReach ℓ q (k - 1) st := fun st hR =>
    ⟨by rw [hjEq]; exact sat_mono (sEnc) _ _ _ st (dfReachShp_mono (Nat.le_succ j)) hR.1, hR.2⟩
  have hReachCand : ∀ dfSt tr', SatE (dfFullT ℓ Pt)
      (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) dfSt → RawSnapsWF dfSt.1.2.2.2 →
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr' → DFReach ℓ q (k - 1) (dfSt, tr') :=
    fun dfSt tr' hdf hwf htr' =>
      ⟨by rw [hjEq]; exact ⟨sat_mono (sEnc) _ _ _ dfSt (dfReachShp_mono (Nat.le_succ j)).1 hdf, htr'⟩, hwf⟩
  let PostOut : (dfSendOutT ℓ Pt).denote → Prop := fun v =>
    DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  dsimp only [dfSendStepHaltedC]
  -- Modular helpers for `dfDrawRqC` and `dfDrawRcOptC`
  have hDrawRqRule : ∀ {Δ} {P'} (rOpt : Expr (aSessOps) Δ (.opt BV512)), exprNoOpArithConsB 10 rOpt = true →
      SOKw A (WD16 (by omega) qc) P' (lDFC (by omega) (dfDrawRqC rOpt)) (fun _ rq => SatE BV512 (2, 512) rq) 16 := by
    intro Δ P' rOpt hrOpt; dsimp only [dfDrawRqC]
    exact (liftSessReC_caseOpt_sessOK
      (sessOK_poly_pureB (e := rOpt) (Q := fun _ y => ∀ rq, y = some rq → SatE BV512 (2, 512) rq) (B := 0) hw64 h10 hrOpt fun _ _ _ rq _ =>
        ⟨le_rfl, by change (BitCodec.encode rq).length ≤ 512; rw [encode_bv_length]⟩)
      (liftSessReC_draw512_sessOK hw64 C K Dh encPt encT decT lam A qc)
      (sessOK_poly_pureB (e := .v0) (B := 16) hw64 h10 rfl fun ρ hp _ => by rcases ρ with (_ | ⟨x, _⟩); exact hp.2)) <~ (by omega)
  have hDrawRcRule : ∀ {Δ} {P'} (rOpt : Expr (aSessOps) Δ (.opt BV512)), exprNoOpArithConsB 10 rOpt = true →
      SOKw A (WD16 (by omega) qc) P' (lDFC (by omega) (dfDrawRcOptC rOpt)) (fun _ rc => SatE (.opt BV256) (1, 256) rc) 16 := by
    intro Δ P' rOpt hrOpt; dsimp only [dfDrawRcOptC]
    refine (liftSessReC_caseOpt_sessOK
      (sessOK_poly_pureB (e := rOpt) (B := 0) hw64 h10 hrOpt fun _ _ _ _ _ => trivial)
      (sessOK_poly_pureB (e := .none) (B := 16) hw64 h10 rfl fun _ _ _ => trivial) ?_) <~ (by omega)
    rw [liftSessReC_bind]
    exact (SessOK.bind (b := .opt BV256) (Qb := fun _ rc => SatE (.opt BV256) (1, 256) rc)
      (liftSessReC_draw256_sessOK hw64 C K Dh encPt encT decT lam A qc)
      (sessOK_poly_pureB (e := .some .v0) (B := 0) hw64 h10 rfl (by sess_sat_proj))) <~ (by omega)
  -- Walk the entire `dfSendStepHaltedC` AST via `liftSessReC` combinators
  have hInp0 := (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hq
    (liftSessReE_pair_sessOK hm0 (liftSessReE_pair_sessOK hchal hr)))).conseq
    (Q' := fun _ (x : (dfSendHaltedInpT ℓ Pt).denote) => DFReach ℓ q k x.1) (B' := 0)
    (fun _ hp => hp) (fun _ _ _ h => h.1) le_rfl
  let P₀ : Env (dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧ DFReach ℓ q k (envHd ρ₀).1
  have hRetSt0 : ∀ {B0}, SOKw A (WD16 (by omega) qc) P₀ (lDFE (by omega) (.pair dfSmRNoneE (.fst .v0))) (fun _ out => PostOut out) B0 :=
    fun {_} => sessOK_poly_pureB hw64 h10 rfl fun ρ₀ hp₀ _ => by
      sess_env_peel unfold:=[PostOut]; exact ⟨hReachNoop _ hp₀.2, smRTFitsTS_none Pt inp⟩
  have hEpMgmt := mEpMgmtE_poly_sessOK hw64 hq32 hj hqep A qc (P := P₀) (ssMir (scBase (.fst (.fst (.fst .v0)))))
    (.fst (.snd .v0)) (dfIsSomeE (.snd (.snd (.snd (.snd .v0))))) rfl rfl rfl (by sess_sat_proj unfold:=[DFReach])
  let P₁ : Env (simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P₀ (envTl ρ₁) ∧ SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) (envHd ρ₁)
  have hUnsafeCh : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega)
        (.and (dfIsSomeE (.fst (.snd (.snd (.snd .v1))))) (.not (mSafeChE .v0 (.fst (.snd .v1))))))
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl]
    exact SessOK.ret A _ (fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨s1, _ | ⟨x, tl⟩⟩)
      refine ⟨by simp only [dfIsSomeE, Expr.v1, exprFitsW, Expr.eval, Env.get]; cases x.2.2.2.1 <;> exact ⟨trivial, trivial⟩,
        mSafeChE_fits_poly hw64 .v0 (.fst (.snd .v1)) (.cons s1 (.cons x tl)) trivial trivial fun v hv => by
          have ht : SatE (.opt .nat) (natCap j + 1) s1.2.2.2.2.1 := hp₁.2.2.2.2.2.1
          simp only [Expr.eval, Expr.v0, Env.get] at hv; rw [hv] at ht
          exact lt_of_le_of_lt ht (lt_trans (Nat.add_lt_add_right hncjLt61 1) (by norm_num))⟩)
      (fun _ _ _ => trivial) (fun ρ₁ _ _ => le_of_eq (exprWork_of_exprNoOp _ _ rfl ρ₁))
  let P₂ : Env (BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₂ =>
    P₁ (envTl ρ₂) ∧ SatE BV512 (2, 512) (envHd ρ₂)
  have hKemStep := (stepKemFailSendPolyC_poly_sessOK (j := j) hw64 hw192 hPt hℓ hq32 hj.le
    A qc (dfQuerySuite_toPolyPrim hPt hSuite) (P := P₂)
    (trE := .snd (.fst .v2)) (qBE := .fst (.snd .v2)) (rqE := .v0) (Btr := 0) (Bq := 0) (Br := 0)
    (sessOK_poly_pureB hw64 h10 rfl (by sess_sat_proj unfold:=[DFReach]))
    (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial)
    (sessOK_poly_pureB hw64 h10 rfl (by sess_sat_proj))) <~ (by norm_num : _ ≤ 2 ^ 40 + 2 ^ 38)
  let P₃ : Env (dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₃ =>
    P₂ (envTl ρ₃) ∧ (SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) (envHd ρ₃).1 ∧
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) (envHd ρ₃).2)
  let P₄ : Env (.opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₄ => P₃ (envTl ρ₄) ∧ SatE (.opt BV256) (1, 256) (envHd ρ₄)
  have hPn4 : SOKw A (WD16 (by omega) qc) P₄ (lDFE (by omega)
        (let inp4 : Expr _ _ (dfSendHaltedInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ .zero))))
         let b4 := scBase (.fst (.fst (.fst inp4)))
         Expr.ite (dfNatNeE (pGet (mEpoch .v3) (.fst (.snd inp4))) (pGet (mEpoch (ssMir b4)) (.fst (.snd inp4))))
           (dfIdxPredU32E (pGet (mIdx (ssMir b4)) (.fst (.snd inp4))))
           (pGet (ssPn b4) (.fst (.snd inp4))))) (fun _ pn => SatE U32 (1, 32) pn) (2 ^ 18) :=
    (liftSessReE_ite_sessOK (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial)
      (dfIdxPredU32E_df_sessOK hw64 hw192 A qc (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun ρ₄ hp₄ _ => by
        rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨st4, (q4 : Bool), r4⟩, _⟩⟩⟩⟩⟩)
        dsimp only [P₄, P₃, P₂, P₁, P₀, pGet, mIdx, ssMir, scBase, Expr.eval, Expr.v0, Env.get, envHd, envTl,
          env_get_cons_zero, env_get_cons_succ] at hp₄ ⊢
        cases q4
        · exact Nat.lt_of_le_of_lt hp₄.1.1.1.1.2.1.1.1.1.1.2.2.2.1.1 (lt_trans hncjLt61 (by norm_num : 2 ^ 61 < 2 ^ 62))
        · exact Nat.lt_of_le_of_lt hp₄.1.1.1.1.2.1.1.1.1.1.2.2.2.1.2 (lt_trans hncjLt61 (by norm_num : 2 ^ 61 < 2 ^ 62))))
      (sessOK_poly_pureB (B := 2 ^ 18) hw64 h10 rfl
        (by sess_sat_proj unfold:=[P₄, P₃, P₂, P₁, P₀, pGet, ssPn, scBase, DFReach, dfReachShp, simFullShp, simBaseShp]))) <~ (by omega)
  let P₅ : Env (U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₅ => P₄ (envTl ρ₅) ∧ SatE U32 (1, 32) (envHd ρ₅)
  have hMkPubCall : SOKw A (WD16 (by omega) qc) P₅ (lDFC (by omega)
        (let inp5 : Expr _ _ (dfSendHaltedInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
         let b5 := scBase (.fst (.fst (.fst inp5))); let q5 : Expr _ _ .bool := .fst (.snd inp5)
         mkPubAtomicC (fig8SmIfaceDF ℓ Pt) (.pair (pGet (ssPq b5) q5) (.pair .v3 (.pair .v0
           (.ite (.and (.not q5) (ssUnackA b5)) (optBytesLitE (paramsV1 C K idA idB).addrAB) .none))))))
      (fun _ y => ∀ out, y = some out → SatE (B 32) pqShp out.1 ∧ SatE lpubT lpubShp out.2) (2 ^ 20 + 2 ^ 40) := by
    have hOptLit : SOKw A (WD16 (by omega) qc) P₅ (lDFE (by omega) (optBytesLitE (paramsV1 C K idA idB).addrAB))
        (fun _ y => ∀ addr, y = some addr → addr.length ≤ 64) (2 ^ 20) := by
      have hqfLit : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
          (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
            (Γ := U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ)
            (paramsV1 C K idA idB).addrAB) = true := by cases (paramsV1 C K idA idB).addrAB <;> rfl
      rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ hqfLit]
      have hBaseLit := optBytesLitE_sessOK hw64 hw192 hPt A qc
        (Γ := U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ)
        (paramsV1 C K idA idB).addrAB (fun v hv => (serializedPartyAddresses_len_le_36 .A .B v hv).trans (by decide))
      exact SessOK.ret A _ (fun ρ₅ _ hρ₅ => hBaseLit.fits ρ₅ trivial hρ₅)
        (fun _ _ _ addr haddr => by
          rw [Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE_eval] at haddr
          exact (serializedPartyAddresses_len_le_36 .A .B addr haddr).trans (by decide))
        (fun ρ₅ _ hρ₅ => hBaseLit.dyn ρ₅ trivial hρ₅)
    refine hMkPub _ ((liftSessReE_pair_sessOK
      (sessOK_poly_pureB (Q := fun _ (b : (B 32).denote) => b.length ≤ 3000000) (B := 0) hw64 h10 rfl fun ρ₅ hp₅ _ => by
        rcases ρ₅ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨st5, (q5 : Bool), r5⟩, _⟩⟩⟩⟩⟩⟩)
        dsimp only [P₅, P₄, P₃, P₂, P₁, P₀, pGet, ssPq, scBase, Expr.eval, Expr.v0, Env.get, envHd, envTl,
          env_get_cons_zero, env_get_cons_succ] at hp₅ ⊢
        cases q5
        · exact (bytes_len_le_of_sat (m := 32) hp₅.1.1.1.1.1.2.1.1.1.1.2.1.1).trans ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num : _ ≤ 3000000))
        · exact (bytes_len_le_of_sat (m := 32) hp₅.1.1.1.1.1.2.1.1.1.1.2.1.2).trans ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num : _ ≤ 3000000)))
      (liftSessReE_pair_sessOK (sessOK_poly_pureB (e := .v3) (Q := fun _ _ => True) (B := 0) hw64 h10 rfl fun _ _ _ => trivial)
        (liftSessReE_pair_sessOK (sessOK_poly_pureB (e := .v0) (Q := fun _ _ => True) (B := 0) hw64 h10 rfl fun _ _ _ => trivial)
          (liftSessReE_ite_sessOK (Bbody := 2 ^ 20) (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial) hOptLit
            (sessOK_poly_pureB (B := 2 ^ 20) (e := (.none : Expr (aSessOps) _ (.opt (B 32))))
              hw64 h10 rfl fun _ _ _ _ h => nomatch h))))).conseq
      (B' := 2 ^ 20) (fun _ hp => hp) (fun _ _ _ ⟨h1, _, _, h4⟩ => ⟨h1, h4⟩) (by omega))
  let P₆ : Env (.opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₆ => P₅ (envTl ρ₆) ∧ (∀ out, envHd ρ₆ = some out → SatE (B 32) pqShp out.1 ∧ SatE lpubT lpubShp out.2)
  let P₇ : Env (dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₇ => P₆ (envTl ρ₇) ∧ (SatE (B 32) pqShp (envHd ρ₇).1 ∧ SatE lpubT lpubShp (envHd ρ₇).2)
  have hSendQ : SOKw A (WD16 (by omega) qc) P₇ (lDFC (by omega)
        (let inp7 : Expr _ _ (dfSendHaltedInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
         let inp7c : Expr _ (PlainT :: dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 ::
             dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) (dfSendHaltedInpT ℓ Pt) :=
           .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
         let rc7c : Expr _ _ (.opt BV256) := .var (.succ (.succ (.succ (.succ .zero))))
         .caseOpt (.fst (.snd (.snd (.snd inp7))))
           (.query (I := fig8SmIfaceDF ℓ Pt) (g := SMTagDF.tr) (.pair (.fst (.snd inp7)) (.pair (.pair (.snd .v0) (.fst (.snd (.snd inp7)))) .v3)))
           (.query (I := fig8SmIfaceDF ℓ Pt) (g := SMTagDF.ch) (.pair (.fst (.snd inp7c)) (.pair (.pair (.snd .v1) (.fst (.snd (.snd inp7c)))) (.pair (.pair (.snd .v1) .v0) rc7c))))))
      (fun _ y => ∀ c, y = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) (8192 * ℓ + 2 ^ 33) := by
    let inp7 : Expr (aSessOps) (dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt ::
          BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) (dfSendHaltedInpT ℓ Pt) :=
      .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    let inp7c : Expr (aSessOps) (PlainT :: dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 ::
          dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) (dfSendHaltedInpT ℓ Pt) :=
      .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    let rc7c : Expr (aSessOps) (PlainT :: dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 ::
          dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) (.opt BV256) :=
      .var (.succ (.succ (.succ (.succ .zero))))
    let shTr : Shp ((fig8SmIfaceDF ℓ Pt).dom .tr) := ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256)))
    let shCh : Shp ((fig8SmIfaceDF ℓ Pt).dom .ch) := ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256))))
    have hTrArg := sessOK_poly_pureB (A := A) (qc := qc) (P := P₇) (B := 0) hw64 h10
      (e := .pair (.fst (.snd inp7)) (.pair (.pair (.snd .v0) (.fst (.snd (.snd inp7)))) .v3))
      (Q := fun _ ve => SatE ((fig8SmIfaceDF ℓ Pt).dom .tr) shTr ve) rfl
      (fun ρ₇ hp₇ _ => by
        sess_env_peel unfold:=[P₇, P₆, P₅, P₄, shTr]
        exact ⟨trivial, ⟨hp₇.2.2, ⟨le_rfl, (encode_plain_len ℓ _).le⟩⟩, hp₇.1.1.1.2⟩)
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl] at hTrArg
    have hChArg := sessOK_poly_pureB (A := A) (qc := qc)
      (P := fun ρC : Env (PlainT :: _) => P₇ (envTl ρC) ∧ SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρC)) (B := 0) hw64 h10
      (e := .pair (.fst (.snd inp7c)) (.pair (.pair (.snd .v1) (.fst (.snd (.snd inp7c)))) (.pair (.pair (.snd .v1) .v0) rc7c)))
      (Q := fun _ ve => SatE ((fig8SmIfaceDF ℓ Pt).dom .ch) shCh ve) rfl
      (fun ρC hpC _ => by
        sess_env_peel unfold:=[P₇, P₆, P₅, P₄, shCh]
        exact ⟨trivial, ⟨hpC.1.2.2, ⟨le_rfl, (encode_plain_len ℓ _).le⟩⟩, ⟨hpC.1.2.2, hpC.2⟩, hpC.1.1.1.1.2⟩)
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl] at hChArg
    have hBtr : 0 + 97 * (24 + tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .tr) shTr) + dfTightChalWeight w capTag .tr ≤ 8192 * ℓ + 2 ^ 33 := by
      dsimp only [dfTightChalWeight, fig8SmIfaceDF, lpubT, PlainT, BV256, U32, B, shTr, lpubShp, tyDomBits]
      have h1 := hCapSend.1; clear * - h1 hℓ hw192; omega
    have hBch : 0 + 97 * (24 + tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .ch) shCh) + dfTightChalWeight w capTag .ch ≤ 8192 * ℓ + 2 ^ 33 := by
      dsimp only [dfTightChalWeight, fig8SmIfaceDF, lpubT, PlainT, BV256, U32, B, shCh, lpubShp, tyDomBits]
      have h2 := hCapSend.2; clear * - h2 hℓ hw192; omega
    exact (liftSessReC_caseOpt_sessOK (Qa := fun _ m1 => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m1) (Bbody := 8192 * ℓ + 2 ^ 33)
      (sessOK_poly_pureB (P := P₇) (e := .fst (.snd (.snd (.snd inp7))))
        (Q := fun _ y => ∀ m1, y = some m1 → SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m1) (B := 0) hw64 h10 rfl fun _ _ _ m1 _ => ⟨le_rfl, (encode_plain_len ℓ m1).le⟩)
      ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .tr shTr rfl hTrArg).conseq (B' := 8192 * ℓ + 2 ^ 33)
        (fun _ hp => hp) (fun _ y _ hy => hAnsPost .tr hCapSend.1 y hy) hBtr)
      ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .ch shCh rfl hChArg).conseq (B' := 8192 * ℓ + 2 ^ 33)
        (fun _ hp => hp) (fun _ y _ hy => hAnsPost .ch hCapSend.2 y hy) hBch))
      <~ (Nat.zero_add _).le
  let P₈ : Env (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 ::
      .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₈ => P₇ (envTl ρ₈) ∧ (∀ c, envHd ρ₈ = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
      (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
  let P₉ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: dfPubOutT ℓ Pt ::
      .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt ::
      dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₉ =>
    P₈ (envTl ρ₉) ∧ (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₉) ∧
      (sEnc (.bytes 32) (envHd ρ₉).2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
  let inp9 : Expr (aSessOps) (fig8CtT (ℓ := ℓ) (Pt := Pt) :: .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: dfPubOutT ℓ Pt ::
      .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt ::
      dfSendHaltedInpT ℓ Pt :: Γ) (dfSendHaltedInpT ℓ Pt) :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have hPostSend := dfPostSendStateE_df_sessOK hw64 hw192 hPt hℓ hq32 hj idA idB capTag A qc hSuite inp (P := P₉)
    (stE := .fst (.fst inp9))
    (s1E := .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (qE := .fst (.snd inp9)) (m0E := .fst (.snd (.snd inp9)))
    (isChallE := dfIsSomeE (.fst (.snd (.snd (.snd inp9)))))
    (pq'E := .fst .v2) (pnE := .var (.succ (.succ (.succ (.succ .zero))))) (cE := .v0)
    (sessOK_poly_pureB hw64 h10 rfl (by sess_sat_proj unfold:=[DFReach]))
    (sessOK_poly_pureB hw64 h10 rfl (by sess_sat_proj))
    (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial)
    (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => ⟨le_rfl, (encode_plain_len ℓ _).le⟩)
    (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial)
    (sessOK_poly_pureB hw64 h10 rfl (by sess_sat_proj))
    (sessOK_poly_pureB hw64 h10 rfl (by sess_sat_proj))
    (sessOK_poly_pureB hw64 h10 rfl (by sess_sat_proj))
  have hSomeCt := (liftSessReE_letE_sessOK (t := dfSendOutT ℓ Pt) (Qb := fun _ out => PostOut out) hPostSend
    (sessOK_poly_pureB (e := .pair (.fst .v0) (.pair (.snd .v0)
        (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (B := 0) hw64 h10 rfl fun ρ₁₀ hp₁₀ _ => by
      rcases ρ₁₀ with (_ | ⟨⟨rOut, df'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨trP, _⟩⟩⟩⟩⟩⟩⟩⟩)
      exact ⟨⟨by rw [hjEq]; exact ⟨hp₁₀.2.2.1, hp₁₀.1.1.1.1.1.1.1.2.1⟩, hp₁₀.2.2.2⟩, hp₁₀.2.1⟩)) <~ (by omega : _ ≤ 2 ^ 39 + 2 ^ 35)
  have hRetCand : ∀ {Δ} {P'} (eSt : Expr (aSessOps) Δ (dfFullT ℓ Pt)) (eTr : Expr (aSessOps) Δ (kemTrackT ℓ Pt)) {B0},
      exprNoOpArithConsB 10 eSt = true → exprNoOpArithConsB 10 eTr = true →
      (∀ ρ, P' ρ → SatE (dfFullT ℓ Pt) (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) (eSt.eval ρ) ∧
        RawSnapsWF (eSt.eval ρ).1.2.2.2 ∧ SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) (eTr.eval ρ)) →
      SOKw A (WD16 (by omega) qc) P' (lDFE (by omega) (.pair dfSmRNoneE (.pair eSt eTr))) (fun _ out => PostOut out) B0 := by
    intro Δ P' eSt eTr B0 h1e h2e hP'
    exact sessOK_poly_pure hw64 h10 ⟨⟨trivial, trivial, trivial⟩, exprNoOpArithCons_of_B h1e, exprNoOpArithCons_of_B h2e⟩ fun ρ hp _ =>
      let ⟨h1, h2, h3⟩ := hP' ρ hp; ⟨hReachCand _ _ h1 h2 h3, smRTFitsTS_none Pt inp⟩
  refine (liftSessReC_bindE_df hw64 (Qb := fun _ out => PostOut out) hInp0
    (liftSessReC_ite_sessOK (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial) hRetSt0
      (liftSessReC_caseOpt_sessOK hEpMgmt hRetSt0
        (liftSessReC_ite_sessOK hUnsafeCh
          (sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
            sess_env_peel unfold:=[PostOut]; exact ⟨hReachNoop _ hp₁.1.2, smRTFitsTS_none Pt inp⟩)
          (liftSessReC_bind_df hw64 (Qb := fun _ out => PostOut out) (hDrawRqRule _ rfl)
            (liftSessReC_bind_df hw64 (Qb := fun _ out => PostOut out) hKemStep
              (liftSessReC_ite_sessOK (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial)
                (hRetCand _ _ rfl rfl (by sess_sat_proj unfold:=[DFReach]))
                (liftSessReC_bind_df hw64 (Qb := fun _ out => PostOut out) (hDrawRcRule _ rfl)
                  (liftSessReC_bindE_df hw64 (Qb := fun _ out => PostOut out) hPn4
                    (liftSessReC_bind_df hw64 (Qb := fun _ out => PostOut out) hMkPubCall
                      (liftSessReC_caseOpt_sessOK
                        (sessOK_poly_pureB (P := P₆) (e := .v0) (Q := fun _ y => ∀ out : (dfPubOutT ℓ Pt).denote, y = some out → SatE (B 32) pqShp out.1 ∧ SatE lpubT lpubShp out.2) (B := 0) hw64 h10 rfl fun ρ hp _ out hout => by rcases ρ with (_ | ⟨_, _⟩); exact hp.2 out hout)
                        (hRetCand _ _ rfl rfl (by sess_sat_proj unfold:=[DFReach]))
                        (liftSessReC_bind_df hw64 (Qb := fun _ out => PostOut out) hSendQ
                          (liftSessReC_caseOpt_sessOK
                            (sessOK_poly_pureB (P := P₈) (e := .v0) (Q := fun _ y => ∀ c, y = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧ (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) (B := 0) hw64 h10 rfl fun ρ hp _ c hc => by rcases ρ with (_ | ⟨_, _⟩); exact hp.2 c hc)
                            (hRetCand _ _ rfl rfl (by sess_sat_proj unfold:=[DFReach]))
                            hSomeCt))))))))))))) <~ (by clear * -; omega)

/-- **`SessOK` certificate for the halted `Send` (`.inl`) arm of `dfStepHaltedC`**
(`≤ 2 ^ 19 * ℓ + 2 ^ 41 * (q + 2)`, matching `dfStepHaltedC`'s `classifySmQEH` `.inl` branch). -/
theorem dfStepHaltedC_send_sessOK {k : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
 (hqep : Fits w qep)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w (by omega) A qc)
 (inp : (SessG ℓ).Domain) :
    let Γ_send : List (Ty (sSig)) := [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    SOKw A (WD16 (by omega) qc) (fun ρ : Env Γ_send => DFReach ℓ q k (envHd (envTl ρ)))
      (lDFC (by
          omega) (dfSendStepHaltedC idA idB qep q (.var (.succ .zero)) (.fst (.var .zero))
          (.fst (.snd (.var .zero)))
          (.fst (.snd (.snd (.var .zero))))
          (.snd (.snd (.snd (.var .zero))))))
      (fun _ v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (2 ^ 19 * ℓ + 2 ^ 41 * (q + 2)) := by
  intro Γ_send
  have h10 : Fits w 10 := by sess_work_arith
  exact (dfSendStepHaltedC_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq hqep idA idB capTag
    hcapTag hCapSend A qc hSuite hMkPub inp
    (stHaltedE := .var (.succ .zero)) (qE := .fst (.var .zero)) (m0E := .fst (.snd (.var .zero)))
    (chalE := .fst (.snd (.snd (.var .zero)))) (rE := .snd (.snd (.snd (.var .zero))))
    (sessOK_poly_pureB hw64 h10 rfl (by sess_sat_proj))
    (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial)
    (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial)
    (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial)
    (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial)) <~ (by omega)

end AutoVars

end SendArm

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend
