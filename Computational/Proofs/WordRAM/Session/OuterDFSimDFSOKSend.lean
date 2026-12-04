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
and Send sub-proofs to `AutoSessOuterdfSimSendCorr`.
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
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (u32OfNat_poly_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (bytes_len_le_of_sat
  dfQuerySuite_toPolyPrim exprFitsW_of_noOpArithCons exprNoOp exprNoOpArithCons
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
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


abbrev bytes_len_le_of_sat := @AutoSessOuterdfSimPolyBase.bytes_len_le_of_sat
abbrev liftSessReC_caseOpt_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_caseOpt_sessOK
abbrev liftSessReC_ite_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_ite_sessOK
abbrev liftSessReE_not_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_not_sessOK

@[simp] private theorem env_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get Var.zero = x := rfl

@[simp] private theorem env_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get v.succ = ρ.get v := rfl

@[simp] private theorem env_get_zero_hd {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) : ρ.get Var.zero = envHd ρ := by
  cases ρ; rfl

@[simp] private theorem env_get_succ_tl {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) (v : Var Γ b) : ρ.get v.succ = (envTl ρ).get v := by
  cases ρ; rfl

private theorem exprFitsW_ite_sd {S : Sig} {O : Ops S} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} {t : Ty S}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} (hc : exprFitsW w enc c ρ)
    (ha : c.eval ρ = true → exprFitsW w enc a ρ) (hb : ¬ c.eval ρ = true → exprFitsW w enc b ρ) :
    exprFitsW w enc (.ite c a b) ρ :=
  ⟨hc, by split_ifs with h; exact ha h; exact hb h⟩

section CorruptArm


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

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
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hqFits : Fits w q := lt_of_lt_of_le (by omega) h2pow
  have hq10 : Fits w (q + 10) := lt_of_lt_of_le (by omega) h2pow
  have hjLe : j ≤ q := Nat.le_of_lt hj
  have hncStep : natCap j ≤ natCap (j + 1) := by dsimp only [natCap]; omega
  have hlcStep : listCap q j + q + 1 ≤ listCap q (j + 1) := by dsimp only [listCap]; rw [Nat.succ_mul]; omega
  have hlcLt64 : listCap q (j + 1) < 2 ^ 64 := by
    dsimp only [listCap]
    have hqlt : q + 4 ≤ 2 ^ 31 := by omega
    have hjm : (j + 1) * (q + 4) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) hqlt
    exact lt_of_le_of_lt (Nat.add_le_add_right hjm 8) (by norm_num)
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
  -- Step 1: `chainsE`
  have hChains : SOKw A (WD16 (by omega) qc) P0 (lDFE (by omega)
        (Expr.ite (.and (.fst (.snd .v0)) (.lt (.snd (mEpoch (ssMir (scBase (.fst (.fst .v0)))))) (.nat 1)))
          (.caseSum (f8Gamma (.snd (.snd .v0))) (ssChains (scBase (.fst (.fst .v1)))) (.pair
              (revealSpkChainsE (.fst (ssChains (scBase (.fst (.fst .v1)))))
                (sOpPtEnc .ptEncPk (sOpGrp .ptDh (.pair .v0 (sOpGrp .ptBase .unit)))))
              (.snd (ssChains (scBase (.fst (.fst .v1)))))))
          (ssChains (scBase (.fst (.fst .v0))))))
      (fun _ cs => SatE chPairT ((5, chShpJ), (5, chShpJ)) cs)
      (2 ^ 24) := by
    have hCond : SOKw A (WD16 (by omega) qc) P0 (lDFE (by omega)
          (.and (.fst (.snd .v0)) (.lt (.snd (mEpoch (ssMir (scBase (.fst (.fst .v0)))))) (.nat 1))))
        (fun _ _ => True) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10
        ⟨trivial, trivial, show 1 ≤ 10 by norm_num⟩ fun _ _ _ => trivial
    have hFalse : SOKw A (WD16 (by omega) qc) P0 (lDFE (by omega) (ssChains (scBase (.fst (.fst .v0)))))
        (fun _ cs => SatE chPairT ((5, chShpJ), (5, chShpJ)) cs) (2 ^ 24) :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨s, _, _⟩, _⟩)
        exact hp₁.2.1.1.1.1.2.2.2.2.2.1
    have hTrue : SOKw A (WD16 (by
            omega) qc) P0 (lDFE (by omega) (.caseSum (f8Gamma (.snd (.snd .v0)))
            (ssChains (scBase (.fst (.fst .v1))))
            (.pair (revealSpkChainsE (.fst (ssChains (scBase (.fst (.fst .v1)))))
                (sOpPtEnc .ptEncPk (sOpGrp .ptDh (.pair .v0 (sOpGrp .ptBase .unit)))))
              (.snd (ssChains (scBase (.fst (.fst .v1))))))))
        (fun _ cs => SatE chPairT ((5, chShpJ), (5, chShpJ)) cs) (2 ^ 24) := by
      have hGam : SOKw A (WD16 (by omega) qc) P0 (lDFE (by omega) (f8Gamma (.snd (.snd .v0))))
          (fun _ g =>
            (∀ h, g = .inl h → SatE PtT (1, 768) h) ∧
            (∀ x, g = .inr x → SatE BV256 (1, 256) x)) 0 :=
        sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₁ hp₁ _ => by
          rcases ρ₁ with (_ | ⟨⟨_, _, st⟩, _⟩)
          have hgs : SatE (ckaStT (ℓ := ℓ) (Pt := Pt)) ((1, 768), (1, 256)) st.2.2.2.2.1 := hp₁.2.2.2.2.2.2.2.1
          exact ⟨fun h hh => by rw [show st.2.2.2.2.1 = .inl h from hh] at hgs; exact hgs,
            fun x hx => by rw [show st.2.2.2.2.1 = .inr x from hx] at hgs; exact hgs⟩
      have hInl : SOKw A (WD16 (by omega) qc)
          (fun ρL : Env (PtT :: arg0T :: Γ) =>
            P0 (envTl ρL) ∧ SatE PtT (1, 768) (envHd ρL))
          (lDFE (by omega) (ssChains (scBase (.fst (.fst .v1)))))
          (fun _ cs => SatE chPairT ((5, chShpJ), (5, chShpJ)) cs) (2 ^ 24) :=
        sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρL hpL _ => by
          rcases ρL with (_ | ⟨_, _ | ⟨⟨s, _, _⟩, _⟩⟩)
          exact hpL.1.2.1.1.1.1.2.2.2.2.2.1
      have hInr : SOKw A (WD16 (by omega) qc)
          (fun ρR : Env (BV256 :: arg0T :: Γ) =>
            P0 (envTl ρR) ∧ SatE BV256 (1, 256) (envHd ρR))
          (lDFE (by
                omega) (.pair (revealSpkChainsE (.fst (ssChains (scBase (.fst (.fst .v1)))))
                (sOpPtEnc .ptEncPk (sOpGrp .ptDh (.pair .v0 (sOpGrp .ptBase .unit)))))
              (.snd (ssChains (scBase (.fst (.fst .v1)))))))
          (fun _ cs => SatE chPairT ((5, chShpJ), (5, chShpJ)) cs) (2 ^ 24) := by
        let PR : Env (BV256 :: arg0T :: Γ) → Prop := fun ρR => P0 (envTl ρR) ∧ SatE BV256 (1, 256) (envHd ρR)
        have hUnit : SOKw A (WD16 (by omega) qc) PR (lDFE (by omega) .unit) (fun _ u => SatE .unit () u) 0 :=
          sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial
        have hBasePt := (liftSessReE_grpOp_sessOK hw64 hPt hℓ capTag A qc hSuite .ptBase () hUnit).conseq
          (Q' := fun _ p => SatE PtT (1, 768) p) (B' := 2 ^ 21)
          (fun _ hp => hp) (fun _ _ _ h => h.2 rfl)
          (by
            dsimp only [AtomicGroupOp.dom, tyDomBits]
            have hc : 0 + 97 * (24 + 0) + 312 * 1024 + 192 + 33310 ≤ 2 ^ 21 := by norm_num
            exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33310).trans hc)
        have hX0 : SOKw A (WD16 (by omega) qc) PR (lDFE (by omega) .v0) (fun _ x => SatE BV256 (1, 256) x) 0 :=
          sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρR hpR _ => by
            rcases ρR with (_ | ⟨x, _⟩); exact hpR.2
        have hDh := (liftSessReE_grpOp_sessOK hw64 hPt hℓ capTag A qc hSuite
          .ptDh ((1, 256), (1, 768)) (liftSessReE_pair_sessOK hX0 hBasePt)).conseq
          (Q' := fun _ p => SatE PtT (1, 768) p) (B' := 2 ^ 22)
          (fun _ hp => hp)
          (fun _ _ _ h => h.2 rfl)
          (by
            dsimp only [AtomicGroupOp.dom, BV256, PtT, tyDomBits]
            have hc : (0 + 2 ^ 21) + 97 * (24 + (256 + 768)) + 312 * 1024 + 192 + 33310 ≤ 2 ^ 22 := by norm_num
            exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33310).trans hc)
        have hPk := (liftSessReE_ptEnc_sessOK hw64 hPt hℓ capTag A qc hSuite hDh).conseq
          (Q' := fun _ pk => SatE PK (2, 256) pk) (B' := 2 ^ 23)
          (fun _ hp => hp) (fun _ _ _ h => h)
          (by
            have hc : 2 ^ 22 + 192 + 300000 ≤ 2 ^ 23 := by norm_num
            exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 300000).trans hc)
        have hCsA : SOKw A (WD16 (by omega) qc) PR (lDFE (by omega) (.fst (ssChains (scBase (.fst (.fst .v1))))))
            (fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, chShpJ) cs) 0 :=
          sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρR hpR _ => by
            rcases ρR with (_ | ⟨_, _ | ⟨⟨s, _, _⟩, _⟩⟩)
            exact hpR.1.2.1.1.1.1.2.2.2.2.2.1.1
        have hCsB : SOKw A (WD16 (by omega) qc) PR (lDFE (by omega) (.snd (ssChains (scBase (.fst (.fst .v1))))))
            (fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, chShpJ) cs) 0 :=
          sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρR hpR _ => by
            rcases ρR with (_ | ⟨_, _ | ⟨⟨s, _, _⟩, _⟩⟩)
            exact hpR.1.2.1.1.1.1.2.2.2.2.2.1.2
        exact (liftSessReE_pair_sessOK (revealSpkChainsE_poly_sessOK hw64 A qc hCsA hPk) hCsB).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)
      exact (liftSessReE_caseSum_sessOK hGam hInl hInr) <~ (Nat.zero_add _).le
    exact (liftSessReE_ite_sessOK hCond hTrue hFalse) <~ (Nat.zero_add _).le
  -- Step 2: `toGhostE` on `baseForGhost`
  let P1 : Env (chPairT :: arg0T :: Γ) → Prop := fun ρ₂ =>
    P0 (envTl ρ₂) ∧ SatE chPairT ((5, chShpJ), (5, chShpJ)) (envHd ρ₂)
  have hBaseForGhost : SOKw A (WD16 (by omega) qc) P1 (lDFE (by omega)
        (ssMk (ssMir (scBase (.fst (.fst .v1)))) (ssPq (scBase (.fst (.fst .v1))))
          (ssPn (scBase (.fst (.fst .v1)))) (ssUnackA (scBase (.fst (.fst .v1))))
          .nil .v0 (ssAmb (scBase (.fst (.fst .v1)))) (ssStopped (scBase (.fst (.fst .v1))))))
      (fun _ b => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) b) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨cs1, _ | ⟨⟨s, _, _⟩, _⟩⟩)
        have hb := hp₂.1.2.1.1.1.1
        exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
          ⟨Nat.zero_le _, fun _ h => by cases h⟩, hp₂.2, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩
  have hQ1 : SOKw A (WD16 (by omega) qc) P1 (lDFE (by omega) (.fst (.snd .v1))) (fun _ _ => True) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial
  have hF8_1 : SOKw A (WD16 (by omega) qc) P1 (lDFE (by omega) (.snd (.snd .v1)))
      (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) st) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _, st⟩, _⟩⟩); exact hp₂.1.2.2.2
  have hGhost := toGhostE_poly_sessOK hw64 hw192 hPt hℓ hq32 hjLe idA idB A qc (dfQuerySuite_toPolyPrim hPt hSuite)
    hBaseForGhost hQ1 hF8_1
  -- Step 3: pure op-free post-corrupt state assembly (`mAfterCorrFastE`, `keptOfStAtomicE`, `snaps'`)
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
      have hsJ := hp₃.1.1.2.1.1
      have hmir := hsJ.1.1.1
      have hmAfterFit : exprFitsW (O := aSessOps) w (sEnc)
          (mAfterCorrFastE q (ssMir (scBase (.fst (.fst .v2)))) (.fst (.snd .v2)))
          (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail))) :=
        mAfterCorrFastE_fitsW hw64 hq32 hj (ssMir (scBase (.fst (.fst .v2)))) (.fst (.snd .v2))
          (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail)))
          trivial trivial hmir
      have hsnaps0 : s.1.2.2.2.length ≤ listCap q j := hsJ.1.2.2.2.1
      have hsnapsL : s.1.2.2.2.length + 1 < 2 ^ w :=
        lt_of_le_of_lt (by omega : s.1.2.2.2.length + 1 ≤ listCap q (j + 1)) (lt_of_lt_of_le hlcLt64 h2pow)
      dsimp only [postExpr, dfSmRCorrSomeE, scMk, ssMk]
      refine ⟨⟨trivial, trivial, trivial⟩,
        ⟨⟨hmAfterFit, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
         ⟨exprFitsW_of_noOpArithCons (sEnc) h10 (pSet (scKept (.fst (.fst .v2))) (.fst (.snd .v2))
             (keptOfStAtomicE (O' := aSessOps) (.snd (.snd .v2))))
           (by
             unfold pSet scKept keptOfStAtomicE f8VR eLet
             dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _,
          trivial,
          ⟨⟨trivial, ⟨exprFitsW_of_noOpArithCons (sEnc) h10
              (pGet (mEpoch (ssMir (scBase (.fst (.fst .v2))))) (.fst (.snd .v2)))
              (by
                unfold pGet mEpoch ssMir scBase
                dsimp only [exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | exact trivial) _, trivial⟩⟩,
           trivial, hsnapsL⟩⟩⟩, trivial⟩
    · rcases ρ₃ with (_ | ⟨gh, _ | ⟨cs1, _ | ⟨⟨s, qB, fig8st⟩, tail⟩⟩⟩)
      have hsJ := hp₃.1.1.2.1.1
      have hraw := hp₃.1.1.2.1.2
      have hf8Sat := hp₃.1.1.2.2.2
      obtain ⟨hghWF, hghSat⟩ := hp₃.2
      have harm0 : (BitCodec.encode (none : Option Bytes)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 := by
        have : (BitCodec.encode (none : Option Bytes)).length = 1 := rfl; omega
      have harm1 : (BitCodec.encode
          ((none : Option (recvResultT (ℓ := ℓ) (Pt := Pt)).denote).map recvResultDec)).length ≤
          8 * ℓ + 1024 := by
        have : (BitCodec.encode (Option.map recvResultDec
          (none : Option (recvResultT (ℓ := ℓ) (Pt := Pt)).denote))).length = 1 := rfl; omega
      have harm2 : (BitCodec.encode (some gh)).length ≤ 2 ^ 25 + 8 := by
        change (true :: BitCodec.encode gh).length ≤ 2 ^ 25 + 8
        simp only [List.length_cons]
        have henc : (BitCodec.encode gh).length ≤ 2 ^ 25 := hghWF.2.2.2.2
        omega
      have hsJ1 : SatE (dfSendCorrStateT ℓ Pt)
          (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) s :=
        sat_mono (sEnc) (dfSendCorrStateT ℓ Pt) (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j)))
          (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) s
          (dfReachShp_mono (Nat.le_succ j)).1 hsJ
      have hfull1 := hsJ1.1
      have hex1 := hsJ1.2
      have hmirJ : SatE (simMirT ℓ Pt) (simMirShp ℓ q j) s.1.1.1 := hsJ.1.1.1
      have hmir1 : SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1)) s.1.1.1 := hfull1.1.1
      let mir := s.1.1.1
      have hmirOut : SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1)) ((mAfterCorrFastE (O' := aSessOps)
              q (ssMir (scBase (.fst (.fst .v2)))) (.fst (.snd .v2))).eval
            (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail)))) :=
        mAfterCorrFastE_sat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam)
          (ssMir (scBase (.fst (.fst .v2)))) (.fst (.snd .v2))
          (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail)))
          hmirJ hmir1
      -- `cs1` widened from `j` to `j + 1`
      have hcs1J : SatE chPairT ((5, chShpJ), (5, chShpJ)) cs1 := hp₃.1.2
      have hcs1Sat : SatE chPairT ((5, ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1)))))),
           (5, ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1))))))) cs1 := by
        have hchLe : Shp.Le (ghostChainT ℓ Pt) chShpJ
            ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1))))) :=
          ⟨⟨le_rfl, le_rfl⟩, hncStep, hncStep, le_rfl, hncStep⟩
        refine ⟨⟨hcs1J.1.1, fun c hc => sat_mono (sEnc) (ghostChainT ℓ Pt) chShpJ
          ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1))))) c hchLe
          (hcs1J.1.2 c hc)⟩,
          ⟨hcs1J.2.1, fun c hc => sat_mono (sEnc) (ghostChainT ℓ Pt) chShpJ
            ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1))))) c hchLe
            (hcs1J.2.2 c hc)⟩⟩
      -- `keptOfStAtomicE fig8st` satisfies `keptShp q (j + 1)`
      have hkeptNew : SatE (keptT ℓ Pt) (keptShp q (j + 1)) (some fig8st, fig8st.2.2.2.1) := by
        have hrsLe : Shp.Le (fsRecvStT (ℓ := ℓ) (Pt := Pt))
            ((1, 256), (fig8CapNat, (capTag .cr, (fig8CapNat, (1, 256)))))
            ((1, 256), (natCap (j + 1), (skCap q, (natCap (j + 1), (1, 256))))) :=
          ⟨⟨le_rfl, le_rfl⟩, hcapNatLe, hCapCr, hcapNatLe, ⟨le_rfl, le_rfl⟩⟩
        have hf8Le : Shp.Le (fig8StT (ℓ := ℓ) (Pt := Pt))
            (fig8CrAnsShp (capTag .cr) fig8CapNat) (keptShp q (j + 1)).1 :=
          ⟨trivial, ⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, hcapNatLe⟩, hrsLe,
           ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩, hcapNatLe⟩
        exact ⟨sat_mono (sEnc) (fig8StT (ℓ := ℓ) (Pt := Pt))
            (fig8CrAnsShp (capTag .cr) fig8CapNat) (keptShp q (j + 1)).1 fig8st hf8Le hf8Sat,
          fun t => sat_mono (sEnc) (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt)))
            ((1, 256), (fig8CapNat, (capTag .cr, (fig8CapNat, (1, 256)))))
            ((1, 256), (natCap (j + 1), (skCap q, (natCap (j + 1), (1, 256)))))
            (fig8st.2.2.2.1 t) hrsLe (hf8Sat.2.2.2.1 t)⟩
      have hkeptPair : SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q (j + 1), keptShp q (j + 1))
          (((pSet (scKept (.fst (.fst .v2))) (.fst (.snd .v2)) (keptOfStAtomicE (.snd (.snd .v2))) :
                Expr (aSessOps) _ _)).eval
            (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail)))) := by
        cases qB <;> dsimp only [pSet, scKept, keptOfStAtomicE, f8VR, eLet, Expr.eval,
            Expr.v0, Expr.v2, env_get_zero, env_get_succ]
        · exact ⟨hkeptNew, hfull1.2.1.2⟩
        · exact ⟨hfull1.2.1.1, hkeptNew⟩
      have hsnapsSat : SatE (.list (snapT ℓ Pt)) (listCap q (j + 1), ((), (natCap (j + 1), (2 ^ 25, 2 ^ 25))))
          ((qB, ((if qB then mir.2.2.1.2 else mir.2.2.1.1), gh)) :: s.1.2.2.2) := by
        have hsn0 : s.1.2.2.2.length ≤ listCap q j := hsJ.1.2.2.2.1
        refine ⟨by dsimp only; simp only [List.length_cons]; omega, ?_⟩
        intro sn hsn
        rcases List.mem_cons.mp hsn with rfl | hm
        · refine ⟨trivial, ?_, hghSat⟩
          cases qB
          · exact hmir1.2.2.1.1
          · exact hmir1.2.2.1.2
        · exact hfull1.2.2.2.2 sn hm
      have hrawNew : RawSnapsWF ((qB, ((if qB then mir.2.2.1.2 else mir.2.2.1.1), gh)) :: s.1.2.2.2) := by
        intro sn hsn
        rcases List.mem_cons.mp hsn with rfl | hm
        · exact hghWF
        · exact hraw sn hm
      dsimp only [postExpr, dfSmRCorrSomeE, scMk, ssMk, pGet, mEpoch, ssMir, scBase, scSent,
        scSnaps, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
      refine ⟨harm0, harm1, harm2, ⟨⟨?_, hkeptPair, hfull1.2.2.1, ?_⟩, hex1⟩, ?_⟩
      · exact ⟨hmirOut, hfull1.1.2.1, hfull1.1.2.2.1, hfull1.1.2.2.2.1,
          hfull1.1.2.2.2.2.1, hcs1Sat, hfull1.1.2.2.2.2.2.2.1, hfull1.1.2.2.2.2.2.2.2⟩
      · cases qB <;> exact hsnapsSat
      · cases qB <;> exact hrawNew
  exact (liftSessReE_letE_sessOK (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hq hf8))
    (liftSessReE_letE_sessOK hChains (liftSessReE_letE_sessOK hGhost hPost))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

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
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hq10 : Fits w (q + 10) := lt_of_lt_of_le (by omega) h2pow
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  have hjLt : q - k < q := by omega
  let j := q - k
  have hMonoSt : ∀ s : (dfSendCorrStateT ℓ Pt).denote, SatE (dfSendCorrStateT ℓ Pt)
        (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) s →
      SatE (dfSendCorrStateT ℓ Pt)
        (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) s :=
    fun s hs =>
      sat_mono (sEnc) (dfSendCorrStateT ℓ Pt) (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j)))
        (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) s
        (dfReachShp_mono (Nat.le_succ j)).1 hs
  dsimp only [dfCorrStepC]
  rw [liftSessReC_bind]
  let pairT := Ty.prod (dfSendCorrStateT ℓ Pt) .bool
  let Ppair : Env (pairT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧
      (SatE (dfSendCorrStateT ℓ Pt) (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) (envHd ρ₁).1 ∧
       RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧
      True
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
  have hTrueBr : SOKw A (WD16 (by omega) qc) (fun ρ₁ => Ppair ρ₁ ∧ corrGuard.eval ρ₁ = true) (lDFE (by omega)
        (.pair dfSmRNoneE (.fst .v0)))
      (fun _ res =>
        smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧
        SatE (dfSendCorrStateT ℓ Pt)
          (simFullShp ℓ q (q - (k - 1)),
            (listCap q (q - (k - 1)), honestFig8CtShp ℓ (natCap (q - (k - 1))))) res.2 ∧
        RawSnapsWF res.2.1.2.2.2)
      (2 ^ 37 + dfTightChalWeight w capTag .cr) :=
    sessOK_liftSessReE_noOpArithCons A _ _ hq10 ⟨⟨trivial, trivial, trivial⟩, trivial⟩
      fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨s, _⟩, _⟩)
        rw [hjEq]
        exact ⟨smRTFitsTS_none Pt inp, hMonoSt s hp₁.1.2.1.1, hp₁.1.2.1.2⟩
  have hFalseBr : SOKw A (WD16 (by omega) qc) (fun ρ₁ => Ppair ρ₁ ∧ corrGuard.eval ρ₁ = false) (lDFC (by omega)
        (.bind (.query (I := fig8SmIfaceDF ℓ Pt) (g := SMTagDF.cr) (.snd .v0)) (.caseOpt .v0
            (.ret (.pair dfSmRNoneE (.fst .v1)))
            (.ret (dfPostCorrStateE idA idB q (.fst .v2) (.snd .v2) .v0)))))
      (fun _ res =>
        smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧
        SatE (dfSendCorrStateT ℓ Pt)
          (simFullShp ℓ q (q - (k - 1)),
            (listCap q (q - (k - 1)), honestFig8CtShp ℓ (natCap (q - (k - 1))))) res.2 ∧
        RawSnapsWF res.2.1.2.2.2)
      (2 ^ 37 + dfTightChalWeight w capTag .cr) := by
    rw [liftSessReC_bind]
    have hQryArg : SOKw A (WD16 (by omega) qc) (fun ρ₁ : Env (pairT :: Γ) => Ppair ρ₁ ∧ corrGuard.eval ρ₁ = false)
        (.ret (.snd .v0))
        (fun _ ve => SatE ((fig8SmIfaceDF ℓ Pt).dom .cr) () ve) 0 :=
      SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    have hQry := liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .cr () rfl hQryArg
    rw [liftSessReC_caseOpt_qFree _ _ _ _ _ _ _ _ _ _ _ _ rfl]
    let outStT := Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfSendCorrStateT ℓ Pt)
    let Qcorr : outStT.denote → Prop := fun res =>
      smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧
      SatE (dfSendCorrStateT ℓ Pt)
        (simFullShp ℓ q (q - (k - 1)), (listCap q (q - (k - 1)), honestFig8CtShp ℓ (natCap (q - (k - 1))))) res.2 ∧
      RawSnapsWF res.2.1.2.2.2
    let Popt : Env (.opt (fig8StT (ℓ := ℓ) (Pt := Pt)) :: pairT :: Γ) → Prop := fun ρ₂ =>
      (Ppair (envTl ρ₂) ∧ corrGuard.eval (envTl ρ₂) = false) ∧
        SatE ((fig8SmIfaceDF ℓ Pt).cod .cr)
          (dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
            (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr .cr))) (envHd ρ₂)
    have hNoneCr : SOKw A (WD16 (by omega) qc) (fun ρ₂ => Popt ρ₂ ∧ (Expr.v0 (O := aSessOps)).eval ρ₂ = none)
        (lDFE (by omega) (.pair dfSmRNoneE (.fst .v1)))
        (fun _ res => Qcorr res)
        (2 ^ 36) :=
      sessOK_liftSessReE_noOpArithCons A _ _ hq10 ⟨⟨trivial, trivial, trivial⟩, trivial⟩
        fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨s, _⟩, _⟩⟩)
          dsimp only [Qcorr]
          rw [hjEq]
          exact ⟨smRTFitsTS_none Pt inp, hMonoSt s hp₂.1.1.1.2.1.1, hp₂.1.1.1.2.1.2⟩
    let Psome : Env (fig8StT (ℓ := ℓ) (Pt := Pt) ::
        .opt (fig8StT (ℓ := ℓ) (Pt := Pt)) :: pairT :: Γ) → Prop := fun ρ₃ =>
      Popt (envTl ρ₃) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) (envHd ρ₃)
    have hSt2 : SOKw A (WD16 (by omega) qc) Psome (lDFE (by omega) (.fst .v2))
        (fun _ s =>
          SatE (dfSendCorrStateT ℓ Pt) (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) s ∧
          RawSnapsWF s.1.2.2.2) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ hq10 trivial fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨⟨s, _⟩, _⟩⟩⟩)
        exact hp₃.1.1.1.2.1
    have hQ2 : SOKw A (WD16 (by omega) qc) Psome (lDFE (by omega) (.snd .v2)) (fun _ _ => True) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ hq10 trivial fun _ _ _ => trivial
    have hF8_0 : SOKw A (WD16 (by omega) qc) Psome (lDFE (by omega) .v0)
        (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) st) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ hq10 trivial fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨st, _⟩); exact hp₃.2
    have hSomeCr := (dfPostCorrStateE_sessOK hw64 hw192 hPt hℓ hq32 hjLt idA idB capTag hCapCr
      A qc hSuite hSt2 hQ2 hF8_0).conseq
      (Q' := fun (_ : Env _) (res : outStT.denote) => Qcorr res)
      (fun _ hp => hp)
      (fun _ (res : outStT.denote) _ h => by
        dsimp only [Qcorr]
        rw [hjEq]
        exact ⟨smRTFitsTS_of_arms_lt1M hℓ inp res.1 h.1 h.2.1 h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      le_rfl
    refine (SessOK.bind hQry (SessOK.caseOpt (e := .v0) (Qa := fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
          (fig8CrAnsShp (capTag .cr) fig8CapNat) st)
        (Q := fun _ res => Qcorr res)
        (Be := 0) (Bbody := 2 ^ 36)
        (fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨v, _⟩)
          exact ⟨trivial, le_rfl, fun st hst => by
            have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (fig8CrAnsShp (capTag .cr) fig8CapNat) v := hp₂.2
            rw [show v = some st from hst] at hs
            exact hs⟩)
        hNoneCr hSomeCr)) <~ ?_
    dsimp only [tyDomBits]
    have hc : 97 * (24 + 1) + 2 ^ 36 ≤ 2 ^ 37 := by norm_num
    simp only [Nat.zero_add]
    rw [Nat.add_assoc, Nat.add_comm (dfTightChalWeight w capTag .cr) (2 ^ 36), ← Nat.add_assoc]
    exact Nat.add_le_add_right hc _
  exact (SessOK.bind (liftSessReE_pair_sessOK hst hq) (SessOK.ite (b := corrGuard) (Bb := 0)
      (fun ρ₁ _ _ => ⟨exprFitsW_of_noOpArithCons (sEnc) hq10 corrGuard hGuardNoOp ρ₁,
        Nat.le_of_eq (exprWork_of_noOpArithCons _ corrGuard hGuardNoOp ρ₁)⟩)
      hTrueBr hFalseBr)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by simp)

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
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hCapSk : capTag .cr ≤ skCap q := hCapCr.trans (by dsimp only [skCap]; omega)
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  dsimp only [sc, simDeliverForgeSendCorrSpec]
  rw [liftSessReC_bind]
  have hSt : SOKw A (WD16 (by omega) qc) (fun ρ : Env Γ_corr => DFReach ℓ q k (envHd (envTl (envTl ρ))))
      (lDFE (by omega) (.fst (.var (.succ (.succ .zero)))))
      (fun _ s =>
        SatE (dfSendCorrStateT ℓ Pt)
          (simFullShp ℓ q (q - k), (listCap q (q - k), honestFig8CtShp ℓ (natCap (q - k)))) s ∧
        RawSnapsWF s.1.2.2.2) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ hp _ => by
      dsimp only [Γ_corr] at ρ hp
      rcases ρ with (_ | ⟨_, _ | ⟨_, _ | ⟨hst, _⟩⟩⟩)
      exact ⟨hp.1.1, hp.2⟩
  have hQ : SOKw A (WD16 (by omega) qc) (fun ρ : Env Γ_corr => DFReach ℓ q k (envHd (envTl (envTl ρ))))
      (lDFE (by omega) (.var .zero))
      (fun _ _ => True) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial
  have hCorr := dfCorrStepC_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq idA idB capTag hcapTag hCapSk
    A qc hSuite inp _ _ hSt hQ
  have hPack : SOKw A (WD16 (by omega) qc)
      (fun ρ' : Env (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
          (dfSendCorrStateT ℓ Pt) :: Γ_corr) =>
        DFReach ℓ q k (envHd (envTl (envTl (envTl ρ')))) ∧
        smRTFitsTS ℓ Pt (outerSessTS ℓ) inp (envHd ρ').1 ∧
        SatE (dfSendCorrStateT ℓ Pt)
          (simFullShp ℓ q (q - (k - 1)),
            (listCap q (q - (k - 1)), honestFig8CtShp ℓ (natCap (q - (k - 1))))) (envHd ρ').2 ∧
        RawSnapsWF (envHd ρ').2.1.2.2.2)
      (lDFE (by
            omega) (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero))
            (.snd (.var (.succ (.succ (.succ .zero))))))))
      (fun _ v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨trivial, trivial, trivial⟩ fun ρ' hp' _ => by
      dsimp only [Γ_corr] at ρ' hp'
      rcases ρ' with (_ | ⟨⟨out, df'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨hst, _⟩⟩⟩⟩)
      have htrMono : SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - (k - 1))) hst.2 := by
        rw [hjEq]
        exact (sat_mono (sEnc) (dfHaltedT ℓ Pt) (dfReachShp ℓ q (q - k))
          (dfReachShp ℓ q ((q - k) + 1)) hst (dfReachShp_mono (Nat.le_succ _)) hp'.1.1).2
      exact ⟨⟨⟨hp'.2.2.1, htrMono⟩, hp'.2.2.2⟩, hp'.2.1⟩
  refine (SessOK.bind hCorr hPack) <~ ?_
  have hdfCr : dfTightChalWeight w capTag .cr = 9000 * capTag .cr + w + 60000 := rfl
  rw [Nat.add_zero, hdfCr]
  have hm1 : 9000 * capTag .cr ≤ (9000 * 2 ^ 28) * (q + 2) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 9000 hCapCr
  have hm2 : w + 60000 ≤ 192 + 60000 := Nat.add_le_add_right hw192 60000
  have hc2 : 2 ^ 37 + (192 + 60000) ≤ 2 ^ 38 := by norm_num
  have hc3 : 2 ^ 38 + 9000 * 2 ^ 28 ≤ 3 * 2 ^ 40 := by norm_num
  have h1 : 2 ^ 37 + (9000 * capTag .cr + w + 60000) ≤ (2 ^ 37 + (192 + 60000)) + (9000 * 2 ^ 28) * (q + 2) := by
    rw [Nat.add_assoc (9000 * capTag .cr), Nat.add_comm (9000 * capTag .cr), ← Nat.add_assoc (2 ^ 37)]
    exact Nat.add_le_add (Nat.add_le_add_left hm2 (2 ^ 37)) hm1
  have hq2pos : 1 ≤ q + 2 := Nat.succ_le_succ (Nat.zero_le (q + 1))
  have h2 : (2 ^ 37 + (192 + 60000)) + (9000 * 2 ^ 28) * (q + 2) ≤ 2 ^ 38 * (q + 2) + (9000 * 2 ^ 28) * (q + 2) :=
    Nat.add_le_add (hc2.trans ((Nat.mul_one (2 ^ 38)).symm.le.trans (Nat.mul_le_mul_left (2 ^ 38) hq2pos))) le_rfl
  have h3 : 2 ^ 38 * (q + 2) + (9000 * 2 ^ 28) * (q + 2) ≤ (3 * 2 ^ 40) * (q + 2) :=
    ((Nat.add_mul (2 ^ 38) (9000 * 2 ^ 28) (q + 2)).symm.le).trans (Nat.mul_le_mul_right (q + 2) hc3)
  exact h1.trans (h2.trans h3)

end AutoVars

end CorruptArm

section SendArm


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem u32Lit_df_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (v : BitVec 32) {Γ : List (Ty (sSig))} {P : Env Γ → Prop} :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (sOpPure (.u32Lit v) .unit))
      (fun _ x => SatE U32 (1, 32) x) (2 ^ 16) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hu : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) .unit) (fun _ _ => True) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
  exact (liftSessReE_pureOp_sessOK hw64 A qc (.u32Lit v) (Bp := 2 ^ 16) hu fun _ _ _ _ => by
    have hv : ValFitsW w (sEnc) U32 v := by
      change (BitCodec.encode v).length < 2 ^ w
      rw [encode_bv_length]
      exact lt_of_lt_of_le (by norm_num) h2pow
    have hio : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.u32Lit v) () + 1)) := by
      change opFitsK * w * ((1 + 1) + 1) < 2 ^ w
      dsimp only [opFitsK]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 16 hw192))
        (lt_of_lt_of_le (by norm_num) h2pow)
    exact ⟨hv, hio, ⟨le_rfl, by show (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩,
      by show 1600 * (1 + (1 + 1)) ≤ 2 ^ 16; norm_num⟩) <~ (Nat.zero_add _).le


private theorem u32Sub_df_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (.prod U32 U32)} {Ba : ℕ}
 (ha : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) a) (fun _ _ => True) Ba) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (sOpPure .u32Sub a))
      (fun _ y => SatE U32 (1, 32) y) (Ba + 2 ^ 16) :=
  liftSessReE_pureOp_sessOK hw64 A qc .u32Sub ha fun _ x _ _ => by
    have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
    let v : BitVec 32 := AtomicPureOp.eval ℓ Pt .u32Sub x
    have hv : ValFitsW w (sEnc) U32 v := by
      change (BitCodec.encode v).length < 2 ^ w
      rw [encode_bv_length]
      exact lt_of_lt_of_le (by norm_num) h2pow
    have hio : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u32Sub x + 1)) := by
      change opFitsK * w * (((1 + 1 + 1) + 1) + 1) < 2 ^ w
      dsimp only [opFitsK]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left 16 hw192))
        (lt_of_lt_of_le (by norm_num) h2pow)
    exact ⟨hv, hio, ⟨le_rfl, by show (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩,
      by show 1600 * (1 + ((1 + 1 + 1) + 1)) ≤ 2 ^ 16; norm_num⟩


private theorem dfIdxPredU32E_df_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {idxE : Expr (aSessOps) Γ .nat}
 (hidx : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) idxE) (fun _ n => n < 2 ^ 62) 0) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (dfIdxPredU32E idxE))
      (fun _ pn => SatE U32 (1, 32) pn) (2 ^ 18) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [dfIdxPredU32E, eLet]
  let P₀ : Env (.nat :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧ envHd ρ₀ < 2 ^ 62
  have hLt0 : SOKw A (WD16 (by omega) qc) P₀ (lDFE (by omega) (.lt .v0 (.nat 1))) (fun _ _ => True) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial
  have hv0 : SOKw A (WD16 (by omega) qc) P₀ (lDFE (by omega) .v0) (fun _ n => n < 2 ^ 62) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2
  have hTrue0 := (u32Lit_df_sessOK hw64 hw192 A qc 0#32 (P := P₀)).conseq
    (B' := 2 ^ 18) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hPairSub := (liftSessReE_pair_sessOK (u32OfNat_poly_sessOK hw64 hw192 A qc hv0)
    (u32Lit_df_sessOK hw64 hw192 A qc 1#32 (P := P₀))).conseq
    (Q' := fun _ _ => True) (B' := 16384 + 2 ^ 16)
    (fun _ hp => hp) (fun _ _ _ _ => trivial) (by norm_num)
  have hFalse0 := (u32Sub_df_sessOK hw64 hw192 A qc hPairSub).conseq
    (B' := 2 ^ 18) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hIte0 := (liftSessReE_ite_sessOK hLt0 hTrue0 hFalse0).conseq
    (B' := 2 ^ 18) (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add _).le
  exact (liftSessReE_letE_sessOK (t := U32)
    (Qb := fun _ pn => SatE U32 (1, 32) pn) hidx hIte0) <~ (Nat.zero_add _).le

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
  have hlcStep : listCap q j + 1 ≤ listCap q (j + 1) := by dsimp only [listCap]; rw [Nat.succ_mul]; omega
  have hlcMono : listCap q j ≤ listCap q (j + 1) := (Nat.le_succ _).trans hlcStep
  have hncStep : natCap j + 1 ≤ natCap (j + 1) := by
    dsimp only [natCap]; rw [Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_left (by decide : 1 ≤ 25010) _
  have hncMono : natCap j ≤ natCap (j + 1) := (Nat.le_succ _).trans hncStep
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  dsimp only [dfPostSendStateE, eLet]
  have hArgs := liftSessReE_pair_sessOK hst
    (liftSessReE_pair_sessOK hs1 (liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK hm0
          (liftSessReE_pair_sessOK hisCh (liftSessReE_pair_sessOK hpq' (liftSessReE_pair_sessOK hpn hc))))))
  let P₀ : Env (dfPostSendArgT ℓ Pt :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧
      ((SatE (dfSendCorrStateT ℓ Pt) (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) (envHd ρ₀).1 ∧
        RawSnapsWF (envHd ρ₀).1.1.2.2.2) ∧
       SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) (envHd ρ₀).2.1 ∧
       True ∧
       SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₀).2.2.2.1 ∧
       True ∧
       SatE (B 32) pqShp (envHd ρ₀).2.2.2.2.2.1 ∧
       SatE U32 (1, 32) (envHd ρ₀).2.2.2.2.2.2.1 ∧
       (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₀).2.2.2.2.2.2.2 ∧
        (sEnc (.bytes 32) (envHd ρ₀).2.2.2.2.2.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16))
  have hc0 : SOKw A (WD16 (by omega) qc) P₀ (lDFE (by omega) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))
      (fun _ c =>
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      simp only [Expr.v0, Expr.eval, env_get_zero_hd]; exact hp₀.2.2.2.2.2.2.2.2
  have hWire := (toWireAtomicE_poly_sessOK hw64 hw192 hℓ A qc hc0).conseq
    (B' := 2 ^ 32) (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add _).le
  let P₁ : Env (B 32 :: dfPostSendArgT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P₀ (envTl ρ₁) ∧
      (SatE (B 32) (honestBytesShp ℓ) (envHd ρ₁) ∧
       (sEnc (.bytes 32) (envHd ρ₁)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72)
  have hOut0 : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega) (dfSmRSendSomeE .v0))
      (fun _ out0 => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp out0) 0 :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial, trivial⟩ fun ρ₁ hp₁ _ => by
      simp only [dfSmRSendSomeE, Expr.v0, Expr.eval, env_get_zero_hd]
      refine smRTFitsTS_of_arms_lt1M hℓ inp (some (envHd ρ₁), (none, none)) ?_ ?_ ?_
      · change (true :: BitCodec.encode (envHd ρ₁)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17
        rw [List.length_cons]
        have hae : (BitCodec.encode (envHd ρ₁)).length = (sEnc (.bytes 32) (envHd ρ₁)).length := rfl
        rw [hae]
        exact (Nat.add_le_add_right hp₁.2.2 1).trans
          (by
            calc 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 + 1
                = (48 * ℓ + 2 ^ 25) + (2 ^ 16 + 73) := by ring
              _ ≤ (48 * ℓ + 2 ^ 25) + 2 ^ 17 :=
                  Nat.add_le_add_left (by norm_num) _)
      · have hlen1 : (BitCodec.encode (Option.map recvResultDec
            (none : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote))).length = 1 := rfl
        dsimp only; rw [hlen1]; exact le_trans (by decide : 1 ≤ 1024) (Nat.le_add_left _ _)
      · have hlen1 : (BitCodec.encode (none : Option (GhostState Bytes))).length = 1 := rfl
        dsimp only; rw [hlen1]; decide
  have hBase' : SOKw A (WD16 (by
         omega) qc) P₁ (lDFE (by omega) (let w0 : Expr _ _ (B 32) := .v0
         let st1 : Expr _ _ (dfPostSendArgT ℓ Pt) := .v1
         let base1 := scBase (.fst (.fst st1))
         let s1' := Expr.fst (.snd st1)
         let q1 := Expr.fst (.snd (.snd st1))
         let m1 := Expr.fst (.snd (.snd (.snd st1)))
         let isCh1 := Expr.fst (.snd (.snd (.snd (.snd st1))))
         let pq'1 := Expr.fst (.snd (.snd (.snd (.snd (.snd st1)))))
         let pn1 := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd st1))))))
         let c1 := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd st1))))))
         let posE := Expr.pair q1 (.pair (pGet (mEpoch s1') q1) (.add (pGet (mIdx s1') q1) (.nat 1)))
         let recE := Expr.pair posE (.pair m1 w0)
         let mir' := mRecordE s1' q1 recE isCh1
         ssMk mir' (pSet (ssPq base1) q1 pq'1) (pSet (ssPn base1) q1 pn1)
           (ssUnackA base1) (.cons (.pair w0 c1) (ssHonest base1))
           (ssChains base1) (ssAmb base1) (ssStopped base1)))
      (fun _ b' => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) b') 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ?_) (fun ρ₁ hp₁ _ => ?_)
      (fun ρ₁ _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρ₁])
    · rcases ρ₁ with (_ | ⟨w0, _ | ⟨arg, tl⟩⟩)
      let sC := arg.1.1
      let s1 := arg.2.1
      let qB := arg.2.2.1
      let m0 := arg.2.2.2.1
      let chB := arg.2.2.2.2.1
      have hsC0 := hp₁.1.2.1.1.1
      have hs10 := hp₁.1.2.2.1
      have hidxF : Fits w ((if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1) := by
        have hi : (if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) ≤ natCap j := by
          cases qB
          · exact hs10.2.2.2.1.1
          · exact hs10.2.2.2.1.2
        exact lt_of_lt_of_le (lt_trans (Nat.add_lt_add_right (lt_of_le_of_lt hi hncjLt62) 1) (by norm_num)) h2pow
      let ρA := Env.cons (t := B 32) w0 (.cons (t := dfPostSendArgT ℓ Pt) arg tl)
      have hpGetEpF : exprFitsW w (sEnc) (pGet (mEpoch (.fst (.snd (.v1 (O := aSessOps)))))
            (.fst (.snd (.snd .v1)))) ρA :=
        exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρA
      have hpGetIdxF : exprFitsW w (sEnc) (pGet (mIdx (.fst (.snd (.v1 (O := aSessOps)))))
            (.fst (.snd (.snd .v1)))) ρA :=
        exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρA
      have hposF : exprFitsW w (sEnc) (.pair (.fst (.snd (.snd (.v1 (O := aSessOps)))))
            (.pair (pGet (mEpoch (.fst (.snd .v1))) (.fst (.snd (.snd .v1))))
              (.add (pGet (mIdx (.fst (.snd .v1))) (.fst (.snd (.snd .v1)))) (.nat 1)))) ρA := by
        refine ⟨trivial, hpGetEpF, hpGetIdxF, lt_of_lt_of_le (by norm_num) h2pow, ?_⟩
        simp only [ρA, pGet, mIdx, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
        exact hidxF
      have hmirF : exprFitsW w (sEnc) (mRecordE (.fst (.snd (.v1 (O := aSessOps)))) (.fst (.snd (.snd .v1)))
            (.pair (.pair (.fst (.snd (.snd .v1)))
              (.pair (pGet (mEpoch (.fst (.snd .v1))) (.fst (.snd (.snd .v1))))
                (.add (pGet (mIdx (.fst (.snd .v1))) (.fst (.snd (.snd .v1)))) (.nat 1))))
              (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))
            (.fst (.snd (.snd (.snd (.snd .v1)))))) ρA := by
        let recVal := ((qB, (if qB then s1.2.2.1.2 else s1.2.2.1.1,
            (if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1)), (m0, w0))
        let ρRec := Env.cons (t := .prod (simMirT ℓ Pt) (.prod .bool (.prod (simRecT ℓ Pt) .bool)))
          (s1, (qB, (recVal, chB))) ρA
        have hpSetIdxF : exprFitsW w (sEnc) (pSet (mIdx (.fst (.v0 (O := aSessOps))))
              (.fst (.snd .v0)) (posIdx (srecPos (.fst (.snd (.snd .v0)))))) ρRec :=
          exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρRec
        have htrLenF : Fits w (s1.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt (Nat.add_le_add_right hs10.2.2.2.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
        have hchLenF : Fits w (s1.2.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt (Nat.add_le_add_right hs10.2.2.2.2.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
        have hcpLenF : Fits w (s1.2.2.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt (Nat.add_le_add_right hs10.2.2.2.2.2.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
        have hsafeF : exprFitsW w (sEnc) (mSafeChE (.fst (.v0 (O := aSessOps))) (.fst (.snd .v0))) ρRec :=
          mSafeChE_fits_poly hw64 (.fst .v0) (.fst (.snd .v0)) ρRec trivial trivial fun v hv => by
            have ht : SatE (.opt .nat) (natCap j + 1) s1.2.2.2.2.1 := hs10.2.2.2.2.1
            simp only [ρRec, Expr.v0, Expr.eval, env_get_zero] at hv
            rw [hv] at ht
            exact lt_of_le_of_lt ht
              (lt_trans (Nat.add_lt_add_right hncjLt61 1) (by norm_num : 2 ^ 61 + 1 < 2 ^ 62))
        dsimp only [mRecordE, eLet, mMk]
        refine ⟨⟨trivial, trivial, ⟨hposF, trivial, trivial⟩, trivial⟩,
          trivial, trivial, trivial, hpSetIdxF, trivial,
          ⟨trivial, trivial, htrLenF⟩,
          exprFitsW_ite_sd trivial (fun _ => ⟨trivial, trivial, hchLenF⟩) (fun _ => trivial),
          exprFitsW_ite_sd hsafeF (fun _ => trivial) (fun _ => ⟨trivial, trivial, hcpLenF⟩),
          trivial, trivial, trivial⟩
      have hhonLenF : Fits w (sC.1.2.2.2.2.1.length + 1) :=
        lt_of_le_of_lt (Nat.add_le_add_right hsC0.1.2.2.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
      have hpSetPqF : exprFitsW w (sEnc) (pSet (ssPq (scBase (.fst (.fst (.v1 (O := aSessOps))))))
            (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))) ρA :=
        exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρA
      have hpSetPnF : exprFitsW w (sEnc) (pSet (ssPn (scBase (.fst (.fst (.v1 (O := aSessOps))))))
            (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))) ρA :=
        exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρA
      exact ⟨hmirF, hpSetPqF, hpSetPnF, trivial, ⟨⟨trivial, trivial⟩, trivial, hhonLenF⟩,
        trivial, trivial, trivial⟩
    · rcases ρ₁ with (_ | ⟨w0, _ | ⟨⟨⟨sC, ex⟩, s1, (qB : Bool), m0, (chB : Bool), pq', pn, cV⟩, tl⟩⟩)
      have hsCUp := sat_mono (sEnc) (simFullT ℓ Pt) (simFullShp ℓ q j) (simFullShp ℓ q (j + 1)) sC
        (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).1.1
        hp₁.1.2.1.1.1
      have hs10 : SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) s1 := hp₁.1.2.2.1
      have hw0Sat : SatE (B 32) (honestBytesShp ℓ) w0 := hp₁.2.1
      have hpqSat : SatE (B 32) pqShp pq' := hp₁.1.2.2.2.2.2.2.1
      have hpnSat : SatE U32 (1, 32) pn := hp₁.1.2.2.2.2.2.2.2.1
      have hcVSat : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt))
          (honestFig8CtShp ℓ (natCap (j + 1))) cV := hp₁.1.2.2.2.2.2.2.2.2.1
      have hposSat : SatE (posTy : Ty (sSig)) ((), (natCap (j + 1), natCap (j + 1)))
          (qB, (if qB then s1.2.2.1.2 else s1.2.2.1.1,
            (if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1)) := by
        refine ⟨trivial, ?_, ?_⟩
        · cases qB
          · exact hs10.2.2.1.1.trans hncStep
          · exact hs10.2.2.1.2.trans hncStep
        · cases qB
          · exact (Nat.add_le_add_right hs10.2.2.2.1.1 1).trans hncStep
          · exact (Nat.add_le_add_right hs10.2.2.2.1.2 1).trans hncStep
      have hrecSat : SatE (simRecT ℓ Pt)
          (((), (natCap (j + 1), natCap (j + 1))), ((ℓ / 32 + 1, 8 * ℓ), honestBytesShp ℓ))
          ((qB, (if qB then s1.2.2.1.2 else s1.2.2.1.1, (if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1)),
           (m0, w0)) :=
        ⟨hposSat, hp₁.1.2.2.2.2.1, hw0Sat⟩
      have hposMono : ∀ p, SatE (posTy : Ty (sSig)) ((), (natCap j, natCap j)) p →
          SatE (posTy : Ty (sSig)) ((), (natCap (j + 1), natCap (j + 1))) p :=
        fun p hp => ⟨trivial, hp.2.1.trans hncMono, hp.2.2.trans hncMono⟩
      simp only [ssMk, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, scBase,
        mRecordE, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
        mMaxAcc, mLeaks, mCorrs, pSet, pGet, posIdx, srecPos, eLet, Expr.eval,
        Expr.v0, Expr.v1, env_get_zero, env_get_succ]
      have hPq'Sat : SatE (.prod (B 32) (B 32)) (pqShp, pqShp)
          (if qB = true then (sC.1.2.1.1, pq') else (pq', sC.1.2.1.2)) := by
        cases qB
        · exact ⟨hpqSat, hsCUp.1.2.1.2⟩
        · exact ⟨hsCUp.1.2.1.1, hpqSat⟩
      have hPn'Sat : SatE (.prod U32 U32) ((1, 32), (1, 32))
          (if qB = true then (sC.1.2.2.1.1, pn) else (pn, sC.1.2.2.1.2)) := by
        cases qB
        · exact ⟨hpnSat, hsCUp.1.2.2.1.2⟩
        · exact ⟨hsCUp.1.2.2.1.1, hpnSat⟩
      have hHon'Sat : SatE (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))
          (listCap q (j + 1), (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap (j + 1))))
          ((w0, cV) :: sC.1.2.2.2.2.1) := by
        refine ⟨(Nat.add_le_add_right hp₁.1.2.1.1.1.1.2.2.2.2.1.1 1).trans hlcStep, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hm
        · exact ⟨hw0Sat, hcVSat⟩
        · exact hsCUp.1.2.2.2.2.1.2 e hm
      refine ⟨?_, hPq'Sat, hPn'Sat, trivial, hHon'Sat, hsCUp.1.2.2.2.2.2.1, hsCUp.1.2.2.2.2.2.2.1, trivial⟩
      refine ⟨trivial, trivial, ⟨hs10.2.2.1.1.trans hncStep, hs10.2.2.1.2.trans hncStep⟩, ?_,
        by have hv : SatE (.opt .nat) (natCap j + 1) s1.2.2.2.2.1 := hs10.2.2.2.2.1
           cases htl : s1.2.2.2.2.1 with
           | none => exact trivial
           | some v => rw [htl] at hv; exact hv.trans hncStep,
        ⟨(Nat.add_le_add_right hs10.2.2.2.2.2.1.1 1).trans hlcStep, fun r hr => by
           rcases List.mem_cons.mp hr with rfl | hm
           · exact hrecSat
           · have hrm := hs10.2.2.2.2.2.1.2 r hm
             exact ⟨hposMono r.1 hrm.1, hrm.2⟩⟩,
        ?_, ?_,
        ⟨fun k => (hs10.2.2.2.2.2.2.2.2.1.1 k).trans hncMono, fun k => (hs10.2.2.2.2.2.2.2.2.1.2 k).trans hncMono⟩,
        ⟨hs10.2.2.2.2.2.2.2.2.2.1.1.trans hlcStep, fun l hl => (hs10.2.2.2.2.2.2.2.2.2.1.2 l hl).trans hncStep⟩,
        ⟨hs10.2.2.2.2.2.2.2.2.2.2.1.trans hlcMono,
         fun ce hce => ⟨trivial, (hs10.2.2.2.2.2.2.2.2.2.2.2 ce hce).2.trans hncMono⟩⟩⟩
      · cases qB
        · exact ⟨(Nat.add_le_add_right hs10.2.2.2.1.1 1).trans hncStep, hs10.2.2.2.1.2.trans hncMono⟩
        · exact ⟨hs10.2.2.2.1.1.trans hncMono, (Nat.add_le_add_right hs10.2.2.2.1.2 1).trans hncStep⟩
      · cases chB
        · exact ⟨hs10.2.2.2.2.2.2.1.1.trans hlcMono, fun p hp => hposMono p (hs10.2.2.2.2.2.2.1.2 p hp)⟩
        · exact ⟨(Nat.add_le_add_right hs10.2.2.2.2.2.2.1.1 1).trans hlcStep, fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hm
            · exact hposSat
            · exact hposMono p (hs10.2.2.2.2.2.2.1.2 p hm)⟩
      · let ρRec : Env (.prod (simMirT ℓ Pt)
            (.prod .bool (.prod (simRecT ℓ Pt) .bool)) :: B 32 :: dfPostSendArgT ℓ Pt :: Γ) :=
          Env.cons
            (s1, qB, ((qB, if qB = true then s1.2.2.1.2 else s1.2.2.1.1,
                  (if qB = true then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1),
                m0, w0),
              chB)
            (Env.cons (t := B 32) w0
              (Env.cons (t := dfPostSendArgT ℓ Pt) ((sC, ex), s1, qB, m0, chB, pq', pn, cV) tl))
        let v0Rec : Expr (aSessOps) (.prod (simMirT ℓ Pt) (.prod .bool (.prod (simRecT ℓ Pt) .bool)) ::
              B 32 :: dfPostSendArgT ℓ Pt :: Γ)
            (.prod (simMirT ℓ Pt) (.prod .bool (.prod (simRecT ℓ Pt) .bool))) := .var .zero
        change SatE (.list posTy) (listCap q (j + 1), ((), (natCap (j + 1), natCap (j + 1))))
            (if (mSafeChE v0Rec.fst v0Rec.snd.fst).eval ρRec = true then
              s1.2.2.2.2.2.2.2.1
            else
              (qB, if qB = true then s1.2.2.1.2 else s1.2.2.1.1,
                  (if qB = true then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1) ::
                s1.2.2.2.2.2.2.2.1)
        by_cases hsc : (mSafeChE v0Rec.fst v0Rec.snd.fst).eval ρRec = true
        · simp only [hsc, ↓reduceIte]
          exact ⟨hs10.2.2.2.2.2.2.2.1.1.trans hlcMono, fun p hp => hposMono p (hs10.2.2.2.2.2.2.2.1.2 p hp)⟩
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(Nat.add_le_add_right hs10.2.2.2.2.2.2.2.1.1 1).trans hlcStep, fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hm
            · exact hposSat
            · exact hposMono p (hs10.2.2.2.2.2.2.2.1.2 p hm)⟩
  have hKeptQ : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega)
        (pGet (scKept (.fst (.fst .v1))) (.fst (.snd (.snd .v1)))))
      (fun _ k => SatE (keptT ℓ Pt) (keptShp q j) k) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
      simp only [pGet, scKept, Expr.v0, Expr.v1, Expr.eval, env_get_succ_tl, env_get_zero_hd]
      split_ifs
      · exact hp₁.1.2.1.1.1.2.1.2
      · exact hp₁.1.2.1.1.1.2.1.1
  have hKeptVal := (keptSendAtomicE_poly_sessOK hw64 hw192 hPt hℓ hq32 hj idA idB
    A qc (dfQuerySuite_toPolyPrim hPt hSuite) hKeptQ).conseq
    (B' := 2 ^ 39 + 2 ^ 30) (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add _).le
  have hKept' := (pSet_poly_sessOK hw64 A qc (mE := scKept (.fst (.fst .v1))) (bE := .fst (.snd (.snd .v1)))
    (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun ρ₁ hp₁ _ => by
      simp only [scKept, Expr.v1, Expr.eval, env_get_succ_tl, env_get_zero_hd]
      exact sat_mono (sEnc) (.prod (keptT ℓ Pt) (keptT ℓ Pt)) _ _ (envHd (envTl ρ₁)).1.1.2.1
        (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).1.1.2.1
        hp₁.1.2.1.1.1.2.1)
    (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial)
    hKeptVal).conseq
    (B' := 2 ^ 39 + 2 ^ 30) (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  have hSent' : SOKw A (WD16 (by
         omega) qc) P₁ (lDFE (by omega) (let st1 : Expr _ _ (dfPostSendArgT ℓ Pt) := .v1
         let sC1 := Expr.fst (.fst st1)
         let q1 := Expr.fst (.snd (.snd st1))
         let keptQ := pGet (scKept sC1) q1
         let arg4 : Expr _ (fsSendStT :: fig8StT :: B 32 :: dfPostSendArgT ℓ Pt :: Γ) (dfPostSendArgT ℓ Pt) :=
           .var (.succ (.succ (.succ .zero)))
         let c4 := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd arg4))))))
         .caseOpt (.fst keptQ) (scSent sC1)
           (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (scSent (.fst (.fst .v2))) (.caseOpt (f8VS .v0)
               (scSent (.fst (.fst .v2)))
               (.cons (.pair c4 .v0) (scSent (.fst (.fst arg4))))))))
      (fun _ sent =>
        SatE (.list (sentEntryT ℓ Pt))
          (listCap q (j + 1), (honestFig8CtShp ℓ (natCap (j + 1)), ((1, 256), natCap (j + 1))))
          sent) 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ?_) (fun ρ₁ hp₁ _ => ?_)
      (fun ρ₁ _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρ₁])
    · rcases ρ₁ with (_ | ⟨w0, _ | ⟨⟨st0, s1, (qB : Bool), r0⟩, tl⟩⟩)
      have hsC0 := hp₁.1.2.1.1.1
      have hsentLenF : Fits w (st0.1.2.2.1.length + 1) :=
        lt_of_le_of_lt (Nat.add_le_add_right hsC0.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
      let ρA := Env.cons (t := B 32) w0 (.cons (t := dfPostSendArgT ℓ Pt) (st0, s1, qB, r0) tl)
      have hpGetKeptFstF : exprFitsW w (sEnc) (.fst (pGet (scKept (.fst (.fst (.v1 (O := aSessOps)))))
            (.fst (.snd (.snd .v1))))) ρA :=
        exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B rfl) ρA
      have hstOpt : (Expr.fst (pGet (scKept (.fst (.fst (.v1 (O := aSessOps)))))
          (.fst (.snd (.snd .v1))))).eval ρA =
          (if qB then st0.1.2.1.2.1 else st0.1.2.1.1.1) := by
        cases qB <;> rfl
      refine ⟨hpGetKeptFstF, ?_⟩
      rw [hstOpt]
      cases hstQ : (if qB then st0.1.2.1.2.1 else st0.1.2.1.1.1) with
      | none => exact trivial
      | some stQ =>
          have hstQSat : SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 stQ := by
            cases qB
            · simp only [Bool.false_eq_true, ↓reduceIte] at hstQ
              have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (keptShp q j).1 st0.1.2.1.1.1 := hsC0.2.1.1.1
              rw [hstQ] at hs; exact hs
            · simp only [↓reduceIte] at hstQ
              have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (keptShp q j).1 st0.1.2.1.2.1 := hsC0.2.1.2.1
              rw [hstQ] at hs; exact hs
          have htcF : Fits w (stQ.2.2.2.2.2.2 + 1) :=
            lt_of_lt_of_le (lt_trans (Nat.add_lt_add_right
              (lt_of_le_of_lt hstQSat.2.2.2.2.2.2 hncjLt62) 1) (by norm_num)) h2pow
          have hsendsF : exprFitsW w (sEnc) (sendsInE (f8Id (.v0 (O := aSessOps))) (.add (f8Tcur .v0) (.nat 1)))
              (.cons stQ ρA) :=
            ⟨⟨trivial, trivial, lt_of_lt_of_le (by norm_num) h2pow, htcF⟩, exprFitsW_ite_sd trivial
               (fun _ => ⟨⟨lt_of_lt_of_le (by norm_num) h2pow, trivial⟩, lt_of_lt_of_le (by norm_num) h2pow⟩)
               (fun _ => ⟨⟨lt_of_lt_of_le (by norm_num) h2pow, trivial⟩, lt_of_lt_of_le (by norm_num) h2pow⟩)⟩
          refine exprFitsW_ite_sd hsendsF (fun _ => trivial) (fun _ => ?_)
          simp only [f8VS, scSent, Expr.v0, Expr.v2, exprFitsW, Expr.eval, env_get_zero, env_get_succ]
          refine ⟨trivial, ?_⟩
          cases stQ.2.2.1
          · exact trivial
          · exact ⟨⟨trivial, trivial⟩, trivial, hsentLenF⟩
    · rcases ρ₁ with (_ | ⟨w0, _ | ⟨⟨st0, s1, (qB : Bool), r0⟩, tl⟩⟩)
      have hsCUp := sat_mono (sEnc) (simFullT ℓ Pt) (simFullShp ℓ q j) (simFullShp ℓ q (j + 1)) st0.1
        (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).1.1
        hp₁.1.2.1.1.1
      have hcVSat := hp₁.1.2.2.2.2.2.2.2.2.1
      simp only [pGet, scKept, scSent, f8VS, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
      cases qB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hstQ : st0.1.2.1.1.1 with
        | none => exact hsCUp.2.2.1
        | some stQ =>
            have hstQUp : SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
                (keptShp q (j + 1)).1 stQ := by
              have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt)))
                  (keptShp q (j + 1)).1 st0.1.2.1.1.1 := hsCUp.2.1.1.1
              rw [hstQ] at hs; exact hs
            simp only
            split_ifs
            · exact hsCUp.2.2.1
            · cases hvs : stQ.2.2.1 with
              | none => exact hsCUp.2.2.1
              | some vs0 =>
                  have hvsSat : SatE fsSendStT ((1, 256), natCap (j + 1)) vs0 := by
                    have hs : SatE (.opt fsSendStT) ((1, 256), natCap (j + 1)) stQ.2.2.1 := hstQUp.2.2.1
                    rw [hvs] at hs; exact hs
                  refine ⟨(Nat.add_le_add_right hp₁.1.2.1.1.1.2.2.1.1 1).trans hlcStep, fun e he => ?_⟩
                  rcases List.mem_cons.mp he with rfl | hm
                  · exact ⟨hcVSat, hvsSat⟩
                  · exact hsCUp.2.2.1.2 e hm
      · simp only [↓reduceIte]
        cases hstQ : st0.1.2.1.2.1 with
        | none => exact hsCUp.2.2.1
        | some stQ =>
            have hstQUp : SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
                (keptShp q (j + 1)).1 stQ := by
              have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt)))
                  (keptShp q (j + 1)).1 st0.1.2.1.2.1 := hsCUp.2.1.2.1
              rw [hstQ] at hs; exact hs
            simp only
            split_ifs
            · exact hsCUp.2.2.1
            · cases hvs : stQ.2.2.1 with
              | none => exact hsCUp.2.2.1
              | some vs0 =>
                  have hvsSat : SatE fsSendStT ((1, 256), natCap (j + 1)) vs0 := by
                    have hs : SatE (.opt fsSendStT) ((1, 256), natCap (j + 1)) stQ.2.2.1 := hstQUp.2.2.1
                    rw [hvs] at hs; exact hs
                  refine ⟨(Nat.add_le_add_right hp₁.1.2.1.1.1.2.2.1.1 1).trans hlcStep, fun e he => ?_⟩
                  rcases List.mem_cons.mp he with rfl | hm
                  · exact ⟨hcVSat, hvsSat⟩
                  · exact hsCUp.2.2.1.2 e hm
  have hSnaps' : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega) (scSnaps (.fst (.fst .v1))))
      (fun _ sn =>
        SatE (.list (snapT ℓ Pt)) (listCap q (j + 1), ((), (natCap (j + 1), (2 ^ 25, 2 ^ 25)))) sn ∧
        RawSnapsWF sn) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
      simp only [scSnaps, Expr.v1, Expr.eval, env_get_succ_tl, env_get_zero_hd]
      have hsCUp := sat_mono (sEnc) (simFullT ℓ Pt) (simFullShp ℓ q j)
        (simFullShp ℓ q (j + 1)) (envHd (envTl ρ₁)).1.1
        (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).1.1
        hp₁.1.2.1.1.1
      exact ⟨hsCUp.2.2.2, hp₁.1.2.1.2⟩
  have hEx' : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega)
        (.cons (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))) (.snd (.fst .v1))))
      (fun _ ex' =>
        SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))
          (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1))) ex') 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl]
    refine SessOK.ret A _
      (fun ρ₁ hp₁ _ => by
        simp only [Expr.v1, exprFitsW, Expr.eval, env_get_succ_tl, env_get_zero_hd]
        exact ⟨trivial, trivial, lt_of_le_of_lt (Nat.add_le_add_right hp₁.1.2.1.1.2.1 1)
            (lt_of_lt_of_le hlcLt63 h2pow)⟩)
      (fun ρ₁ hp₁ _ => by
        simp only [Expr.v1, Expr.eval, env_get_succ_tl, env_get_zero_hd]
        have hexUp := sat_mono (sEnc) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) _ _ (envHd (envTl ρ₁)).1.2
          (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).1.2
          hp₁.1.2.1.1.2
        refine ⟨(Nat.add_le_add_right hp₁.1.2.1.1.2.1 1).trans hlcStep, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hm
        · exact hp₁.1.2.2.2.2.2.2.2.2.1
        · exact hexUp.2 e hm)
      (fun ρ₁ _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρ₁])
  have hSC' := (liftSessReE_pair_sessOK hBase'
    (liftSessReE_pair_sessOK hKept' (liftSessReE_pair_sessOK hSent' hSnaps'))).conseq
    (Q' := fun _ (sC' : (simFullT ℓ Pt).denote) =>
      SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) sC' ∧
      RawSnapsWF sC'.2.2.2)
    (B' := 2 ^ 39 + 2 ^ 30)
    (fun _ hp => hp) (fun _ _ _ ⟨hb, hk, hs, hsn, hwf⟩ => ⟨⟨hb, hk, hs, hsn⟩, hwf⟩) (by omega)
  have hBody := (liftSessReE_pair_sessOK hOut0 (liftSessReE_pair_sessOK hSC' hEx')).conseq
    (Q' := fun _ (out : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
        (dfSendCorrStateT ℓ Pt)).denote) =>
      smRTFitsTS ℓ Pt (outerSessTS ℓ) inp out.1 ∧
      SatE (dfSendCorrStateT ℓ Pt)
        (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) out.2 ∧
      RawSnapsWF out.2.1.2.2.2)
    (B' := 2 ^ 39 + 2 ^ 30)
    (fun _ hp => hp) (fun _ _ _ ⟨ho, ⟨hsC, hwf⟩, hex⟩ => ⟨ho, ⟨hsC, hex⟩, hwf⟩) (by omega)
  exact (liftSessReE_letE_sessOK
    (t := .prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfSendCorrStateT ℓ Pt))
    (Qb := fun _ out =>
      smRTFitsTS ℓ Pt (outerSessTS ℓ) inp out.1 ∧
      SatE (dfSendCorrStateT ℓ Pt)
        (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) out.2 ∧
      RawSnapsWF out.2.1.2.2.2)
    hArgs
    (liftSessReE_letE_sessOK
      (t := .prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfSendCorrStateT ℓ Pt))
      (Qb := fun _ out =>
        smRTFitsTS ℓ Pt (outerSessTS ℓ) inp out.1 ∧
        SatE (dfSendCorrStateT ℓ Pt)
          (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1)))) out.2 ∧
        RawSnapsWF out.2.1.2.2.2)
      hWire hBody)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

private theorem liftSessReC_bind_sessOK
 (hw64 : 64 ≤ w)
 {A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega)))}
 {qc : QueryCode
 (dfBaseI)}
 {Γ : List (Ty (sSig))} {a b : Ty (sSig)}
 {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
 {c : Comp (aSessOps)
 (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ a}
 {k : Comp (aSessOps)
 (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (a :: Γ) b}
 {Ba Bk : ℕ}
 (hc : SOKw A (WD16 (by omega) qc) P (lDFC (by omega) c) Qa Ba)
 (hk : SOKw A (WD16 (by omega) qc) (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (lDFC (by omega) k)
 (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SOKw A (WD16 (by omega) qc) P (lDFC (by omega) (.bind c k)) Qb (Ba + Bk) :=
  SessOK.bind (b := b) (Qb := Qb) hc hk

private theorem liftSessReC_bindE_sessOK
 (hw64 : 64 ≤ w)
 {A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega)))}
 {qc : QueryCode
 (dfBaseI)}
 {Γ : List (Ty (sSig))} {a b : Ty (sSig)}
 {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
 {e : Expr (aSessOps) Γ a}
 {k : Comp (aSessOps)
 (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (a :: Γ) b}
 {Ba Bk : ℕ}
 (he : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) e) Qa Ba)
 (hk : SOKw A (WD16 (by omega) qc) (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (lDFC (by omega) k)
 (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SOKw A (WD16 (by omega) qc) P (lDFC (by omega) (.bind (.ret e) k)) Qb (Ba + Bk) :=
  SessOK.bind (b := b) (Qb := Qb) he hk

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
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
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
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  let j := q - k
  have hj : j < q := by dsimp only [j]; omega
  have hjEq : q - (k - 1) = j + 1 := by dsimp only [j]; omega
  have hncjLt61 : natCap j < 2 ^ 61 := by
    dsimp only [natCap]
    have hjm : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hjm _) (by norm_num)
  have hncjLt62 : natCap j < 2 ^ 62 := lt_trans hncjLt61 (by norm_num)
  have hDomLe : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
    dsimp only [outerPrimCap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
  have hHonCap : 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤ 9 * L_honest ℓ + 1 := by
    dsimp only [L_honest]
    have h1 : 48 * ℓ ≤ 9 * (6 * ℓ) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right ℓ (by decide)
    have h2 : 2 ^ 25 + 2 ^ 16 ≤ 9 * 2 ^ 22 + 1 := by norm_num
    calc 48 * ℓ + 2 ^ 25 + 2 ^ 16 = 48 * ℓ + (2 ^ 25 + 2 ^ 16) := by ring
      _ ≤ 9 * (6 * ℓ) + (9 * 2 ^ 22 + 1) := Nat.add_le_add h1 h2
      _ = 9 * (6 * ℓ + 2 ^ 22) + 1 := by rw [Nat.left_distrib, Nat.add_assoc]
  have hncGeCap : fig8CapNat ≤ natCap (j + 1) := by
    dsimp only [fig8CapNat, natCap]; exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  have hAnsPostTr : ∀ (y : ((fig8SmIfaceDF ℓ Pt).cod .tr).denote), SatE ((fig8SmIfaceDF ℓ Pt).cod .tr)
          (dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
            (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr .tr))) y →
        ∀ c, y = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
          (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    rintro y hy c rfl
    dsimp only [dfAnsShp, primAnsShp, fig8SmIfaceDF] at hy
    have hcEnc : (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := hy.2.2.1.1.2.trans hCapSend.1
    exact ⟨⟨⟨hy.1.1.trans hncGeCap, hy.1.2⟩, hy.2.1.trans hncGeCap, ⟨sat_honestBytesShp_of_enc_le
        (sb := (capTag .tr / 9 + 1)) (se := 48 * ℓ + 2 ^ 25 + 2 ^ 16)
        ⟨hy.2.2.1.1.1, hcEnc⟩ hHonCap, hy.2.2.1.2⟩, hy.2.2.2⟩, hcEnc⟩
  have hAnsPostCh : ∀ (y : ((fig8SmIfaceDF ℓ Pt).cod .ch).denote), SatE ((fig8SmIfaceDF ℓ Pt).cod .ch)
          (dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
            (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr .ch))) y →
        ∀ c, y = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
          (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    rintro y hy c rfl
    dsimp only [dfAnsShp, primAnsShp, fig8SmIfaceDF] at hy
    have hcEnc : (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := hy.2.2.1.1.2.trans hCapSend.2
    exact ⟨⟨⟨hy.1.1.trans hncGeCap, hy.1.2⟩, hy.2.1.trans hncGeCap, ⟨sat_honestBytesShp_of_enc_le
        (sb := (capTag .ch / 9 + 1)) (se := 48 * ℓ + 2 ^ 25 + 2 ^ 16)
        ⟨hy.2.2.1.1.1, hcEnc⟩ hHonCap, hy.2.2.1.2⟩, hy.2.2.2⟩, hcEnc⟩
  have hReachNoop : ∀ st : (dfHaltedT ℓ Pt).denote, DFReach ℓ q k st → DFReach ℓ q (k - 1) st :=
    fun st hR =>
      ⟨by rw [hjEq]
          exact sat_mono (sEnc) _ (dfReachShp ℓ q j) (dfReachShp ℓ q (j + 1)) st
            (dfReachShp_mono (Nat.le_succ j)) hR.1,
       hR.2⟩
  have hReachCand : ∀ (dfSt : (dfFullT ℓ Pt).denote) (tr' : (kemTrackT ℓ Pt).denote), SatE (dfFullT ℓ Pt)
        (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))) dfSt →
      RawSnapsWF dfSt.1.2.2.2 →
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr' →
      DFReach ℓ q (k - 1) (dfSt, tr') := fun dfSt tr' hdf hwf htr' =>
    ⟨by rw [hjEq]
        exact ⟨sat_mono (sEnc) _ _ _ dfSt
          (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).1 hdf, htr'⟩,
     hwf⟩
  let PostOut : (dfSendOutT ℓ Pt).denote → Prop := fun v =>
    DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1
  dsimp only [dfSendStepHaltedC]
  have hInp0 := (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hq
      (liftSessReE_pair_sessOK hm0 (liftSessReE_pair_sessOK hchal hr)))).conseq
    (Q' := fun _ (x : (dfSendHaltedInpT ℓ Pt).denote) => DFReach ℓ q k x.1)
    (B' := 0) (fun _ hp => hp) (fun _ _ _ h => h.1) le_rfl
  let P₀ : Env (dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧ DFReach ℓ q k (envHd ρ₀).1
  have hGuard0 : SOKw A (WD16 (by omega) qc) P₀ (lDFE (by omega)
        (dfOrE (ssStopped (scBase (.fst (.fst (.fst .v0)))))
          (dfOrE (mWin (ssMir (scBase (.fst (.fst (.fst .v0))))))
            (.not (mNoBobEpoch0E (ssMir (scBase (.fst (.fst (.fst .v0))))) (.fst (.snd .v0)))))))
      (fun _ _ => True) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial
  have hRetSt0 : ∀ (B0 : ℕ), SOKw A (WD16 (by omega) qc) P₀ (lDFE (by omega) (.pair dfSmRNoneE (.fst .v0)))
        (fun _ out => PostOut out) B0 := fun B0 =>
    sessOK_poly_pure hw64 h10 ⟨⟨trivial, trivial, trivial⟩, trivial⟩ fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨x, _⟩)
      exact ⟨hReachNoop x.1 hp₀.2, smRTFitsTS_none Pt inp⟩
  have hEpMgmt := mEpMgmtE_poly_sessOK hw64 hq32 hj hqep A qc (P := P₀) (ssMir (scBase (.fst (.fst (.fst .v0)))))
    (.fst (.snd .v0)) (dfIsSomeE (.snd (.snd (.snd (.snd .v0)))))
    rfl rfl rfl
    fun ρ₀ hp₀ => by
      rcases ρ₀ with (_ | ⟨x, _⟩)
      exact hp₀.2.1.1.1.1.1
  let P₁ : Env (simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P₀ (envTl ρ₁) ∧ SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) (envHd ρ₁)
  have hUnsafeCh : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega)
        (.and (dfIsSomeE (.fst (.snd (.snd (.snd .v1))))) (.not (mSafeChE .v0 (.fst (.snd .v1))))))
      (fun _ _ => True) 0 := by
    let uChE : Expr (aSessOps) (simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) .bool :=
      .and (dfIsSomeE (.fst (.snd (.snd (.snd .v1))))) (.not (mSafeChE .v0 (.fst (.snd .v1))))
    have hno : exprNoOp uChE = true := rfl
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) uChE
      (qFree_of_exprNoOp _ uChE hno)]
    exact SessOK.ret A _
      (fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨s1, _ | ⟨x, tl⟩⟩)
        refine ⟨by
            simp only [dfIsSomeE, Expr.v1, exprFitsW, Expr.eval, env_get_zero, env_get_succ]
            cases x.2.2.2.1 <;> exact ⟨trivial, trivial⟩,
          mSafeChE_fits_poly hw64 .v0 (.fst (.snd .v1)) (.cons s1 (.cons x tl))
            trivial trivial fun v hv => by
              have ht : SatE (.opt .nat) (natCap j + 1) s1.2.2.2.2.1 := hp₁.2.2.2.2.2.1
              simp only [Expr.eval, Expr.v0, env_get_zero] at hv
              rw [hv] at ht
              exact lt_of_le_of_lt ht
                (lt_trans (Nat.add_lt_add_right hncjLt61 1) (by norm_num : 2 ^ 61 + 1 < 2 ^ 62))⟩)
      (fun _ _ _ => trivial)
      (fun ρ₁ _ _ => le_of_eq (exprWork_of_exprNoOp _ uChE hno ρ₁))
  have hRetSt1 : ∀ (B0 : ℕ), SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega) (.pair dfSmRNoneE (.fst .v1)))
        (fun _ out => PostOut out) B0 := fun B0 =>
    sessOK_poly_pure hw64 h10 ⟨⟨trivial, trivial, trivial⟩, trivial⟩ fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨x, _⟩⟩)
      exact ⟨hReachNoop x.1 hp₁.1.2, smRTFitsTS_none Pt inp⟩
  have hDrawRq : SOKw A (WD16 (by omega) qc) P₁ (lDFC (by omega) (dfDrawRqC (.snd (.snd (.snd (.snd .v1))))))
      (fun _ rq => SatE BV512 (2, 512) rq) 16 := by
    dsimp only [dfDrawRqC]
    have hrOpt1 : SOKw A (WD16 (by omega) qc) P₁ (lDFE (by omega) (.snd (.snd (.snd (.snd .v1)))))
        (fun _ y => ∀ rq : BitVec 512, y = some rq → SatE BV512 (2, 512) rq) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ rq _ =>
        ⟨le_rfl, by show (BitCodec.encode rq).length ≤ 512; rw [encode_bv_length]⟩
    have hSomeRq : SOKw A (WD16 (by omega) qc)
        (fun ρ' : Env (BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) =>
          P₁ (envTl ρ') ∧ SatE BV512 (2, 512) (envHd ρ'))
        (lDFE (by omega) .v0)
        (fun _ rq => SatE BV512 (2, 512) rq) 16 :=
      sessOK_poly_pure hw64 h10 trivial fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨_, _⟩); exact hp'.2
    exact (liftSessReC_caseOpt_sessOK hrOpt1 (liftSessReC_draw512_sessOK hw64 C K Dh encPt encT decT lam A qc)
      hSomeRq) <~ (Nat.zero_add _).le
  let P₂ : Env (BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₂ =>
    P₁ (envTl ρ₂) ∧ SatE BV512 (2, 512) (envHd ρ₂)
  have hKemStep := (stepKemFailSendPolyC_poly_sessOK (j := j) hw64 hw192 hPt hℓ hq32 hj.le
    A qc (dfQuerySuite_toPolyPrim hPt hSuite) (P := P₂)
    (trE := .snd (.fst .v2)) (qBE := .fst (.snd .v2)) (rqE := .v0)
    (Btr := 0) (Bq := 0) (Br := 0)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₂ hp₂ _ => by
      simp only [Expr.v2, Expr.eval, env_get_succ_tl, env_get_zero_hd]
      exact hp₂.1.1.2.1.2)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₂ hp₂ _ => by
      simp only [Expr.v0, Expr.eval, env_get_zero_hd]; exact hp₂.2)).conseq
    (B' := 2 ^ 40 + 2 ^ 38) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  let P₃ : Env (dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₃ =>
    P₂ (envTl ρ₃) ∧
      (SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) (envHd ρ₃).1 ∧
       SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) (envHd ρ₃).2)
  have hIsCand : SOKw A (WD16 (by omega) qc) P₃ (lDFE (by omega) (dfIsSomeE (trE_cand (.fst .v0))))
      (fun _ _ => True) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial
  have hRetCandHit : ∀ (B0 : ℕ), SOKw A (WD16 (by omega) qc) P₃ (lDFE (by omega)
          (.pair dfSmRNoneE (.pair (.fst (.fst .v3)) (.snd .v0))))
        (fun _ out => PostOut out) B0 := fun B0 =>
    sessOK_poly_pure hw64 h10 ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩ fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨trP, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩)
      exact ⟨hReachCand x.1.1 trP.2 hp₃.1.1.1.2.1.1 hp₃.1.1.1.2.2 hp₃.2.2, smRTFitsTS_none Pt inp⟩
  have hDrawRc : SOKw A (WD16 (by omega) qc) P₃ (lDFC (by omega) (dfDrawRcOptC (.snd (.snd (.snd (.snd .v3))))))
      (fun _ rc => SatE (.opt BV256) (1, 256) rc) 16 := by
    dsimp only [dfDrawRcOptC]
    have hrOpt3 : SOKw A (WD16 (by omega) qc) P₃ (lDFE (by omega) (.snd (.snd (.snd (.snd .v3)))))
        (fun _ y => ∀ x : BitVec 512, y = some x → True) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ _ _ => trivial
    have hNoneRc : SOKw A (WD16 (by omega) qc) P₃ (lDFE (by omega) .none)
        (fun _ rc => SatE (.opt BV256) (1, 256) rc) 16 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
    let P₃S : Env (BV512 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop :=
      fun ρ' => P₃ (envTl ρ') ∧ True
    have hSomeRc : SOKw A (WD16 (by omega) qc) P₃S (lDFC (by omega)
          (.bind (Comp.sample (I := fig8SmIfaceDF ℓ Pt) (UniformSamplerTag.base .bv256) .unit) (.ret (.some .v0))))
        (fun _ rc => SatE (.opt BV256) (1, 256) rc) 16 := by
      rw [liftSessReC_bind]
      have hSome0 : SOKw A (WD16 (by omega) qc)
          (fun ρ'' : Env (BV256 :: BV512 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt ::
              dfSendHaltedInpT ℓ Pt :: Γ) =>
            P₃S (envTl ρ'') ∧ SatE BV256 (1, 256) (envHd ρ''))
          (lDFE (by omega) (.some .v0))
          (fun _ rc => SatE (.opt BV256) (1, 256) rc) 0 :=
        sessOK_poly_pure hw64 h10 trivial fun ρ'' hp'' _ => by
          rcases ρ'' with (_ | ⟨_, _⟩); exact hp''.2
      exact (SessOK.bind (b := .opt BV256) (Qb := fun _ rc => SatE (.opt BV256) (1, 256) rc)
        (liftSessReC_draw256_sessOK hw64 C K Dh encPt encT decT lam A qc)
        hSome0) <~ (Nat.add_zero _).le
    exact (liftSessReC_caseOpt_sessOK hrOpt3 hNoneRc hSomeRc) <~ (Nat.zero_add _).le
  let P₄ : Env (.opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₄ => P₃ (envTl ρ₄) ∧ SatE (.opt BV256) (1, 256) (envHd ρ₄)
  have hPn4 : SOKw A (WD16 (by
           omega) qc) P₄ (lDFE (by omega)
        (let inp4 : Expr _ _ (dfSendHaltedInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ .zero))))
         let b4 := scBase (.fst (.fst (.fst inp4)))
         let mir4 := ssMir b4
         let q4 : Expr _ _ .bool := .fst (.snd inp4)
         Expr.ite (dfNatNeE (pGet (mEpoch .v3) q4) (pGet (mEpoch mir4) q4)) (dfIdxPredU32E (pGet (mIdx mir4) q4))
           (pGet (ssPn b4) q4)))
      (fun _ pn => SatE U32 (1, 32) pn) (2 ^ 18) := by
    let inp4 : Expr (aSessOps)
        (.opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ)
        (dfSendHaltedInpT ℓ Pt) :=
      .var (.succ (.succ (.succ (.succ .zero))))
    have hCondPn : SOKw A (WD16 (by
            omega) qc) P₄ (lDFE (by omega) (dfNatNeE (pGet (mEpoch .v3) (.fst (.snd inp4)))
            (pGet (mEpoch (ssMir (scBase (.fst (.fst (.fst inp4)))))) (.fst (.snd inp4)))))
        (fun _ _ => True) 0 :=
      sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial
    have hIdxPn : SOKw A (WD16 (by omega) qc) P₄ (lDFE (by omega)
          (pGet (mIdx (ssMir (scBase (.fst (.fst (.fst inp4)))))) (.fst (.snd inp4))))
        (fun _ n => n < 2 ^ 62) 0 :=
      sessOK_poly_pureB hw64 h10 rfl fun ρ₄ hp₄ _ => by
        rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨st, qB, _⟩, _⟩⟩⟩⟩⟩)
        have hi : (if qB then st.1.1.1.1.2.2.2.1.2 else st.1.1.1.1.2.2.2.1.1) ≤ natCap j := by
          cases qB
          · exact hp₄.1.1.1.1.2.1.1.1.1.1.2.2.2.1.1
          · exact hp₄.1.1.1.1.2.1.1.1.1.1.2.2.2.1.2
        simp only [pGet, mIdx, ssMir, scBase, inp4, Expr.eval, env_get_zero, env_get_succ]
        exact lt_of_le_of_lt hi hncjLt62
    have hTruePn := dfIdxPredU32E_df_sessOK hw64 hw192 A qc hIdxPn
    have hFalsePn : SOKw A (WD16 (by omega) qc) P₄ (lDFE (by omega)
          (pGet (ssPn (scBase (.fst (.fst (.fst inp4))))) (.fst (.snd inp4))))
        (fun _ pn => SatE U32 (1, 32) pn) (2 ^ 18) :=
      sessOK_poly_pureB hw64 h10 rfl fun ρ₄ hp₄ _ => by
        rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨st, qB, _⟩, _⟩⟩⟩⟩⟩)
        cases qB
        · exact hp₄.1.1.1.1.2.1.1.1.1.2.2.1.1
        · exact hp₄.1.1.1.1.2.1.1.1.1.2.2.1.2
    exact (liftSessReE_ite_sessOK hCondPn hTruePn hFalsePn) <~ (Nat.zero_add _).le
  let P₅ : Env (U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt ::
      dfSendHaltedInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₅ => P₄ (envTl ρ₅) ∧ SatE U32 (1, 32) (envHd ρ₅)
  have hMkPubCall : SOKw A (WD16 (by
           omega) qc) P₅ (lDFC (by omega)
        (let inp5 : Expr _ _ (dfSendHaltedInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
         let b5 := scBase (.fst (.fst (.fst inp5)))
         let q5 : Expr _ _ .bool := .fst (.snd inp5)
         let addr5 := Expr.ite (.and (.not q5) (ssUnackA b5)) (optBytesLitE (paramsV1 C K idA idB).addrAB) .none
         mkPubAtomicC (fig8SmIfaceDF ℓ Pt)
           (.pair (pGet (ssPq b5) q5) (.pair .v3 (.pair .v0 addr5)))))
      (fun _ y => ∀ out, y = some out → SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (2 ^ 20 + 2 ^ 40) := by
    let inp5 : Expr (aSessOps) (U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt ::
          dfSendHaltedInpT ℓ Pt :: Γ)
        (dfSendHaltedInpT ℓ Pt) :=
      .var (.succ (.succ (.succ (.succ (.succ .zero)))))
    have hPq5 : SOKw A (WD16 (by omega) qc) P₅ (lDFE (by omega)
          (pGet (ssPq (scBase (.fst (.fst (.fst inp5))))) (.fst (.snd inp5))))
        (fun _ pq => pq.length ≤ 3000000) 0 :=
      sessOK_poly_pureB hw64 h10 rfl fun ρ₅ hp₅ _ => by
        rcases ρ₅ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨st, qB, _⟩, _⟩⟩⟩⟩⟩⟩)
        cases qB
        · exact (bytes_len_le_of_sat (m := 32) hp₅.1.1.1.1.1.2.1.1.1.1.2.1.1).trans
            ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num))
        · exact (bytes_len_le_of_sat (m := 32) hp₅.1.1.1.1.1.2.1.1.1.1.2.1.2).trans
            ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num))
    have hRq5 : SOKw A (WD16 (by omega) qc) P₅ (lDFE (by omega) .v3) (fun _ _ => True) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
    have hPn5 : SOKw A (WD16 (by omega) qc) P₅ (lDFE (by omega) .v0) (fun _ _ => True) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
    have hOptLit : SOKw A (WD16 (by omega) qc) P₅ (lDFE (by omega) (optBytesLitE (paramsV1 C K idA idB).addrAB))
        (fun _ y => ∀ addr, y = some addr → addr.length ≤ 64) (2 ^ 20) := by
      have hqfLit : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
          (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
            (Γ := U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ)
            (paramsV1 C K idA idB).addrAB) = true := by
        cases (paramsV1 C K idA idB).addrAB <;> rfl
      rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ hqfLit]
      have hBaseLit := optBytesLitE_sessOK hw64 hw192 hPt A qc
        (Γ := U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ)
        (paramsV1 C K idA idB).addrAB
        (fun v hv => (serializedPartyAddresses_len_le_36 .A .B v hv).trans (by decide))
      exact SessOK.ret A _ (fun ρ₅ _ hρ₅ => hBaseLit.fits ρ₅ trivial hρ₅)
        (fun ρ₅ _ _ addr haddr => by
          rw [Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE_eval] at haddr
          exact (serializedPartyAddresses_len_le_36 .A .B addr haddr).trans (by decide))
        (fun ρ₅ _ hρ₅ => hBaseLit.dyn ρ₅ trivial hρ₅)
    have hAddr5 : SOKw A (WD16 (by omega) qc) P₅ (lDFE (by omega)
          (.ite (.and (.not (.fst (.snd inp5))) (ssUnackA (scBase (.fst (.fst (.fst inp5))))))
            (optBytesLitE (paramsV1 C K idA idB).addrAB) .none))
        (fun _ y => ∀ addr, y = some addr → addr.length ≤ 64) (2 ^ 20) :=
      (liftSessReE_ite_sessOK (sessOK_poly_pureB (B := 0) hw64 h10 rfl fun _ _ _ => trivial) hOptLit
        (sessOK_poly_pureB (B := 2 ^ 20) (e := (.none : Expr (aSessOps) _ (.opt (B 32))))
          (Q := fun _ (y : Option Bytes) => ∀ addr, y = some addr → addr.length ≤ 64)
          hw64 h10 rfl fun _ _ _ _ h => nomatch h)) <~ (Nat.zero_add _).le
    have hArg5 := (liftSessReE_pair_sessOK hPq5
      (liftSessReE_pair_sessOK hRq5 (liftSessReE_pair_sessOK hPn5 hAddr5))).conseq
      (Q' := fun _ (p : Bytes × BitVec 512 × BitVec 32 × Option Bytes) =>
        p.1.length ≤ 3000000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64)
      (B' := 2 ^ 20)
      (fun _ hp => hp)
      (fun _ _ _ ⟨h1, _, _, h4⟩ => ⟨h1, h4⟩)
      (by omega)
    exact hMkPub _ hArg5
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  let P₆ : Env (.opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt ::
      dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₆ =>
    P₅ (envTl ρ₆) ∧ (∀ out, envHd ρ₆ = some out → SatE (B 32) pqShp out.1 ∧ SatE lpubT lpubShp out.2)
  have hPubOpt6 : SOKw A (WD16 (by omega) qc) P₆ (lDFE (by omega) .v0) (fun _ y => ∀ out, y = some out →
        SatE (B 32) pqShp out.1 ∧ SatE lpubT lpubShp out.2) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₆ hp₆ _ => by
      rcases ρ₆ with (_ | ⟨_, _⟩); exact hp₆.2
  have hNonePub : SOKw A (WD16 (by
           omega) qc) P₆ (lDFE (by omega)
        (let inp6 : Expr _ _ (dfSendHaltedInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
         .pair dfSmRNoneE (.pair (.fst (.fst inp6)) (.snd .v3))))
      (fun _ out => PostOut out)
      (8192 * ℓ + 2 ^ 33 + (2 ^ 39 + 2 ^ 35)) :=
    sessOK_poly_pure hw64 h10 ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩ fun ρ₆ hp₆ _ => by
      rcases ρ₆ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨trP, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩⟩⟩)
      exact ⟨hReachCand x.1.1 trP.2 hp₆.1.1.1.1.1.1.2.1.1 hp₆.1.1.1.1.1.1.2.2
        hp₆.1.1.1.2.2, smRTFitsTS_none Pt inp⟩
  let P₇ : Env (dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt ::
      dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₇ =>
    P₆ (envTl ρ₇) ∧ (SatE (B 32) pqShp (envHd ρ₇).1 ∧ SatE lpubT lpubShp (envHd ρ₇).2)
  have hSendQ : SOKw A (WD16 (by
           omega) qc) P₇ (lDFC (by omega)
        (let inp7 : Expr _ _ (dfSendHaltedInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
         let inp7c : Expr _ (PlainT :: dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 ::
             dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ)
             (dfSendHaltedInpT ℓ Pt) :=
           .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
         let rc7c : Expr _ _ (.opt BV256) := .var (.succ (.succ (.succ (.succ .zero))))
         .caseOpt (.fst (.snd (.snd (.snd inp7))))
           (.query (I := fig8SmIfaceDF ℓ Pt) (g := SMTagDF.tr) (.pair (.fst (.snd inp7))
               (.pair (.pair (.snd .v0) (.fst (.snd (.snd inp7)))) .v3)))
           (.query (I := fig8SmIfaceDF ℓ Pt) (g := SMTagDF.ch) (.pair (.fst (.snd inp7c))
               (.pair (.pair (.snd .v1) (.fst (.snd (.snd inp7c)))) (.pair (.pair (.snd .v1) .v0) rc7c))))))
      (fun _ y => ∀ c, y = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
      (8192 * ℓ + 2 ^ 33) := by
    let inp7 : Expr (aSessOps) (dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt ::
          BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ)
        (dfSendHaltedInpT ℓ Pt) :=
      .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    have hChal7 : SOKw A (WD16 (by omega) qc) P₇ (lDFE (by omega) (.fst (.snd (.snd (.snd inp7)))))
        (fun _ y => ∀ m1, y = some m1 → SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m1) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ m1 _ => ⟨le_rfl, (encode_plain_len ℓ m1).le⟩
    let shTr : Shp ((fig8SmIfaceDF ℓ Pt).dom .tr) := ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256)))
    have hTrArg : SOKw A (WD16 (by
          omega) qc) P₇ (.ret (.pair (.fst (.snd inp7))
          (.pair (.pair (.snd .v0) (.fst (.snd (.snd inp7)))) .v3)))
        (fun _ ve => SatE ((fig8SmIfaceDF ℓ Pt).dom .tr) shTr ve) 0 := by
      have hp := sessOK_poly_pure (A := A) (qc := qc) (P := P₇) (B := 0) hw64 h10
        (e := .pair (.fst (.snd inp7)) (.pair (.pair (.snd .v0) (.fst (.snd (.snd inp7)))) .v3))
        (Q := fun _ ve => SatE ((fig8SmIfaceDF ℓ Pt).dom .tr) shTr ve)
        ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
        (fun ρ₇ hp₇ _ => by
          rcases ρ₇ with (_ | ⟨pub0, _ | ⟨_, _ | ⟨_, _ | ⟨rc0, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩⟩⟩⟩)
          exact ⟨trivial, ⟨hp₇.2.2, ⟨le_rfl, (encode_plain_len ℓ x.2.2.1).le⟩⟩, hp₇.1.1.1.2⟩)
      rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl] at hp
      exact hp
    have hTrQ := (liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .tr shTr rfl hTrArg).conseq
      (Q' := fun _ y => ∀ c, y = some c →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
      (B' := 8192 * ℓ + 2 ^ 33)
      (fun _ hp => hp)
      (fun _ y _ hy => hAnsPostTr y hy)
      (by
        have hwgt : dfTightChalWeight w capTag .tr = 68 * capTag .tr + w + 6000 := rfl
        have hdb : tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .tr) shTr = 1989 + 8 * ℓ := by
          dsimp only [fig8SmIfaceDF, lpubT, PlainT, BV256, U32, B, shTr, lpubShp, tyDomBits]
          ring
        rw [hwgt, hdb, Nat.zero_add]
        have h1 : 97 * (24 + (1989 + 8 * ℓ)) ≤ 1024 * ℓ + 2 ^ 20 := by
          have ha : 97 * (24 + (1989 + 8 * ℓ)) = 776 * ℓ + 195261 := by ring
          rw [ha]
          exact Nat.add_le_add (Nat.mul_le_mul_right ℓ (by norm_num)) (by norm_num)
        have h2 : 68 * capTag .tr + w + 6000 ≤ 4096 * ℓ + 2 ^ 32 := by
          have hc1 : 68 * capTag .tr ≤ 68 * (48 * ℓ) + 68 * (2 ^ 25 + 2 ^ 16) := by
            rw [← Nat.left_distrib, ← Nat.add_assoc]
            exact Nat.mul_le_mul_left 68 hCapSend.1
          have hc2 : 68 * (48 * ℓ) ≤ 4096 * ℓ := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right ℓ (by norm_num)
          have hc3 : 68 * (2 ^ 25 + 2 ^ 16) + 192 + 6000 ≤ 2 ^ 32 := by norm_num
          calc 68 * capTag .tr + w + 6000
              ≤ (4096 * ℓ + 68 * (2 ^ 25 + 2 ^ 16)) + 192 + 6000 :=
                Nat.add_le_add_right (Nat.add_le_add (hc1.trans (Nat.add_le_add_right hc2 _)) hw192) 6000
            _ = 4096 * ℓ + (68 * (2 ^ 25 + 2 ^ 16) + 192 + 6000) := by omega
            _ ≤ 4096 * ℓ + 2 ^ 32 := Nat.add_le_add_left hc3 _
        calc 97 * (24 + (1989 + 8 * ℓ)) + (68 * capTag .tr + w + 6000)
            ≤ (1024 * ℓ + 2 ^ 20) + (4096 * ℓ + 2 ^ 32) := Nat.add_le_add h1 h2
          _ = (1024 + 4096) * ℓ + (2 ^ 20 + 2 ^ 32) := by rw [Nat.right_distrib]; omega
          _ ≤ 8192 * ℓ + 2 ^ 33 :=
              Nat.add_le_add (Nat.mul_le_mul_right ℓ (by norm_num)) (by norm_num))
    let P₇C : Env (PlainT :: dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 ::
        dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρC =>
      P₇ (envTl ρC) ∧ SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρC)
    let inp7c : Expr (aSessOps) (PlainT :: dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 ::
          dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ)
        (dfSendHaltedInpT ℓ Pt) :=
      .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    let rc7c : Expr (aSessOps) (PlainT :: dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 ::
          dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ)
        (.opt BV256) :=
      .var (.succ (.succ (.succ (.succ .zero))))
    let shCh : Shp ((fig8SmIfaceDF ℓ Pt).dom .ch) :=
      ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256))))
    have hChArg : SOKw A (WD16 (by
          omega) qc) P₇C (.ret (.pair (.fst (.snd inp7c))
          (.pair (.pair (.snd .v1) (.fst (.snd (.snd inp7c)))) (.pair (.pair (.snd .v1) .v0) rc7c))))
        (fun _ ve => SatE ((fig8SmIfaceDF ℓ Pt).dom .ch) shCh ve) 0 := by
      have hp := sessOK_poly_pure (A := A) (qc := qc) (P := P₇C) (B := 0) hw64 h10
        (e := .pair (.fst (.snd inp7c)) (.pair (.pair (.snd .v1) (.fst (.snd (.snd inp7c))))
            (.pair (.pair (.snd .v1) .v0) rc7c)))
        (Q := fun _ ve => SatE ((fig8SmIfaceDF ℓ Pt).dom .ch) shCh ve)
        ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
        (fun ρC hpC _ => by
          rcases ρC with (_ | ⟨m1, _ | ⟨pub0, _ | ⟨_, _ | ⟨_, _ | ⟨rc0, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
          exact ⟨trivial, ⟨hpC.1.2.2, ⟨le_rfl, (encode_plain_len ℓ x.2.2.1).le⟩⟩,
            ⟨hpC.1.2.2, hpC.2⟩, hpC.1.1.1.1.2⟩)
      rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) _ rfl] at hp
      exact hp
    have hChQ := (liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .ch shCh rfl hChArg).conseq
      (Q' := fun _ y => ∀ c, y = some c →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
      (B' := 8192 * ℓ + 2 ^ 33)
      (fun _ hp => hp)
      (fun _ y _ hy => hAnsPostCh y hy)
      (by
        have hwgt : dfTightChalWeight w capTag .ch = 68 * capTag .ch + w + 6000 := rfl
        have hdb : tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .ch) shCh = 3720 + 16 * ℓ := by
          dsimp only [fig8SmIfaceDF, lpubT, PlainT, BV256, U32, B, shCh, lpubShp, tyDomBits]
          ring
        rw [hwgt, hdb, Nat.zero_add]
        have h1 : 97 * (24 + (3720 + 16 * ℓ)) ≤ 2048 * ℓ + 2 ^ 20 := by
          have ha : 97 * (24 + (3720 + 16 * ℓ)) = 1552 * ℓ + 363168 := by ring
          rw [ha]
          exact Nat.add_le_add (Nat.mul_le_mul_right ℓ (by norm_num)) (by norm_num)
        have h2 : 68 * capTag .ch + w + 6000 ≤ 4096 * ℓ + 2 ^ 32 := by
          have hc1 : 68 * capTag .ch ≤ 68 * (48 * ℓ) + 68 * (2 ^ 25 + 2 ^ 16) := by
            rw [← Nat.left_distrib, ← Nat.add_assoc]
            exact Nat.mul_le_mul_left 68 hCapSend.2
          have hc2 : 68 * (48 * ℓ) ≤ 4096 * ℓ := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right ℓ (by norm_num)
          have hc3 : 68 * (2 ^ 25 + 2 ^ 16) + 192 + 6000 ≤ 2 ^ 32 := by norm_num
          calc 68 * capTag .ch + w + 6000
              ≤ (4096 * ℓ + 68 * (2 ^ 25 + 2 ^ 16)) + 192 + 6000 :=
                Nat.add_le_add_right (Nat.add_le_add (hc1.trans (Nat.add_le_add_right hc2 _)) hw192) 6000
            _ = 4096 * ℓ + (68 * (2 ^ 25 + 2 ^ 16) + 192 + 6000) := by omega
            _ ≤ 4096 * ℓ + 2 ^ 32 := Nat.add_le_add_left hc3 _
        calc 97 * (24 + (3720 + 16 * ℓ)) + (68 * capTag .ch + w + 6000)
            ≤ (2048 * ℓ + 2 ^ 20) + (4096 * ℓ + 2 ^ 32) := Nat.add_le_add h1 h2
          _ = (2048 + 4096) * ℓ + (2 ^ 20 + 2 ^ 32) := by rw [Nat.right_distrib]; omega
          _ ≤ 8192 * ℓ + 2 ^ 33 :=
              Nat.add_le_add (Nat.mul_le_mul_right ℓ (by norm_num)) (by norm_num))
    exact (liftSessReC_caseOpt_sessOK hChal7 hTrQ hChQ) <~ (Nat.zero_add _).le
  let P₈ : Env (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 ::
      .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₈ => P₇ (envTl ρ₈) ∧
      (∀ c, envHd ρ₈ = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
  have hCtOpt8 : SOKw A (WD16 (by omega) qc) P₈ (lDFE (by omega) .v0) (fun _ y => ∀ c, y = some c →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₈ hp₈ _ => by
      rcases ρ₈ with (_ | ⟨_, _⟩); exact hp₈.2
  have hNoneCt : SOKw A (WD16 (by omega) qc) P₈ (lDFE (by omega)
        (let trPair8 : Expr _ _ (dfTrPairT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
         let inp8 : Expr _ _ (dfSendHaltedInpT ℓ Pt) :=
           .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
         .pair dfSmRNoneE (.pair (.fst (.fst inp8)) (.snd trPair8))))
      (fun _ out => PostOut out)
      (2 ^ 39 + 2 ^ 35) :=
    sessOK_poly_pure hw64 h10 ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩ fun ρ₈ hp₈ _ => by
      rcases ρ₈ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨trP, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
      exact ⟨hReachCand x.1.1 trP.2 hp₈.1.1.1.1.1.1.1.1.2.1.1 hp₈.1.1.1.1.1.1.1.1.2.2
        hp₈.1.1.1.1.1.2.2, smRTFitsTS_none Pt inp⟩
  let P₉ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: dfPubOutT ℓ Pt ::
      .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt ::
      dfSendHaltedInpT ℓ Pt :: Γ) → Prop := fun ρ₉ =>
    P₈ (envTl ρ₉) ∧
      (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₉) ∧
       (sEnc (.bytes 32) (envHd ρ₉).2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
  let inp9 : Expr (aSessOps)
      (fig8CtT (ℓ := ℓ) (Pt := Pt) :: .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: dfPubOutT ℓ Pt ::
        .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt :: BV512 :: simMirT ℓ Pt ::
        dfSendHaltedInpT ℓ Pt :: Γ)
      (dfSendHaltedInpT ℓ Pt) :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have hPostSend := dfPostSendStateE_df_sessOK hw64 hw192 hPt hℓ hq32 hj idA idB capTag A qc hSuite inp (P := P₉)
    (stE := .fst (.fst inp9))
    (s1E := .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (qE := .fst (.snd inp9))
    (m0E := .fst (.snd (.snd inp9)))
    (isChallE := dfIsSomeE (.fst (.snd (.snd (.snd inp9)))))
    (pq'E := .fst .v2)
    (pnE := .var (.succ (.succ (.succ (.succ .zero)))))
    (cE := .v0)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₉ hp₉ _ => by
      simp only [inp9, Expr.eval, env_get_succ_tl, env_get_zero_hd]
      exact ⟨hp₉.1.1.1.1.1.1.1.1.1.2.1.1, hp₉.1.1.1.1.1.1.1.1.1.2.2⟩)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₉ hp₉ _ => by
      simp only [Expr.eval, env_get_succ_tl, env_get_zero_hd]
      exact hp₉.1.1.1.1.1.1.1.1.2)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₉ _ _ => by
      simp only [inp9, Expr.eval, env_get_succ_tl, env_get_zero_hd]
      exact ⟨le_rfl, (encode_plain_len ℓ _).le⟩)
    (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₉ hp₉ _ => by
      simp only [Expr.v2, Expr.eval, env_get_succ_tl, env_get_zero_hd]
      exact hp₉.1.1.2.1)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₉ hp₉ _ => by
      simp only [Expr.eval, env_get_succ_tl, env_get_zero_hd]
      exact hp₉.1.1.1.1.2)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₉ hp₉ _ => by
      simp only [Expr.v0, Expr.eval, env_get_zero_hd]; exact hp₉.2)
  have hPackFinal : SOKw A (WD16 (by omega) qc)
      (fun ρ₁₀ : Env (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
          (dfFullT ℓ Pt) :: fig8CtT (ℓ := ℓ) (Pt := Pt) :: .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) ::
          dfPubOutT ℓ Pt :: .opt (dfPubOutT ℓ Pt) :: U32 :: .opt BV256 :: dfTrPairT ℓ Pt ::
          BV512 :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) =>
        P₉ (envTl ρ₁₀) ∧
          (smRTFitsTS ℓ Pt (outerSessTS ℓ) inp (envHd ρ₁₀).1 ∧ SatE (dfSendCorrStateT ℓ Pt)
             (simFullShp ℓ q (j + 1), (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1))))
             (envHd ρ₁₀).2 ∧
           RawSnapsWF (envHd ρ₁₀).2.1.2.2.2))
      (lDFE (by
            omega) (.pair (.fst .v0) (.pair (.snd .v0)
            (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (fun _ out => PostOut out) 0 :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial, trivial⟩ fun ρ₁₀ hp₁₀ _ => by
      rcases ρ₁₀ with (_ | ⟨⟨rOut, df'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨trP, _⟩⟩⟩⟩⟩⟩⟩⟩)
      exact ⟨⟨by rw [hjEq]; exact ⟨hp₁₀.2.2.1, hp₁₀.1.1.1.1.1.1.1.2.1⟩, hp₁₀.2.2.2⟩, hp₁₀.2.1⟩
  have hSomeCt := (liftSessReE_letE_sessOK (t := dfSendOutT ℓ Pt) (Qb := fun _ out => PostOut out)
    hPostSend hPackFinal).conseq
    (B' := 2 ^ 39 + 2 ^ 35) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hCaseCt := (liftSessReC_caseOpt_sessOK hCtOpt8 hNoneCt hSomeCt).conseq (B' := 2 ^ 39 + 2 ^ 35)
    (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add _).le
  have hSomePub := liftSessReC_bind_sessOK hw64 (b := dfSendOutT ℓ Pt) (Qb := fun _ out => PostOut out)
    hSendQ hCaseCt
  have hCasePub := (liftSessReC_caseOpt_sessOK hPubOpt6 hNonePub hSomePub).conseq
    (B' := 8192 * ℓ + 2 ^ 33 + (2 ^ 39 + 2 ^ 35))
    (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add _).le
  have hAfterPn := liftSessReC_bind_sessOK hw64 (b := dfSendOutT ℓ Pt) (Qb := fun _ out => PostOut out)
    hMkPubCall hCasePub
  have hAfterRc := liftSessReC_bindE_sessOK hw64 (b := dfSendOutT ℓ Pt) (Qb := fun _ out => PostOut out)
    hPn4 hAfterPn
  have hCandFalse := liftSessReC_bind_sessOK hw64 (b := dfSendOutT ℓ Pt) (Qb := fun _ out => PostOut out)
    hDrawRc hAfterRc
  have hAfterKem := (liftSessReC_ite_sessOK hIsCand
    (hRetCandHit (16 + (2 ^ 18 + ((2 ^ 20 + 2 ^ 40) + (8192 * ℓ + 2 ^ 33 + (2 ^ 39 + 2 ^ 35))))))
    hCandFalse).conseq
    (B' := 8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36)
    (fun _ hp => hp) (fun _ _ _ h => h) (by
      calc 0 + (16 + (2 ^ 18 + ((2 ^ 20 + 2 ^ 40) + (8192 * ℓ + 2 ^ 33 + (2 ^ 39 + 2 ^ 35)))))
          = 8192 * ℓ + (16 + 2 ^ 18 + 2 ^ 20 + 2 ^ 40 + 2 ^ 33 + 2 ^ 39 + 2 ^ 35) := by ring
        _ ≤ 8192 * ℓ + (2 ^ 40 + 2 ^ 39 + 2 ^ 36) := Nat.add_le_add_left (by norm_num) (8192 * ℓ)
        _ = 8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36 := by ring)
  have hAfterRq := liftSessReC_bind_sessOK hw64 (b := dfSendOutT ℓ Pt) (Qb := fun _ out => PostOut out)
    hKemStep hAfterKem
  have hSafeFalse := liftSessReC_bind_sessOK hw64 (b := dfSendOutT ℓ Pt) (Qb := fun _ out => PostOut out)
    hDrawRq hAfterRq
  have hSomeEp := liftSessReC_ite_sessOK hUnsafeCh
    (hRetSt1 (16 + ((2 ^ 40 + 2 ^ 38) + (8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36)))) hSafeFalse
  have hCaseEp := liftSessReC_caseOpt_sessOK hEpMgmt
    (hRetSt0 (0 + (16 + ((2 ^ 40 + 2 ^ 38) + (8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36))))) hSomeEp
  have hTopIte := liftSessReC_ite_sessOK hGuard0
    (hRetSt0 (0 + (0 + (16 + ((2 ^ 40 + 2 ^ 38) + (8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36)))))) hCaseEp
  exact (liftSessReC_bindE_sessOK hw64 (b := dfSendOutT ℓ Pt) (Qb := fun _ out => PostOut out) hInp0 hTopIte) <~
    (by
      calc 0 + (0 + (0 + (0 + (16 + ((2 ^ 40 + 2 ^ 38) + (8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36))))))
          = 8192 * ℓ + (16 + 2 ^ 40 + 2 ^ 38 + 2 ^ 40 + 2 ^ 39 + 2 ^ 36) := by ring
        _ ≤ 8192 * ℓ + (2 ^ 41 + 2 ^ 40) := Nat.add_le_add_left (by norm_num) (8192 * ℓ)
        _ = 8192 * ℓ + 2 ^ 41 + 2 ^ 40 := by ring)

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
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  refine (dfSendStepHaltedC_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq hqep idA idB capTag
    hcapTag hCapSend A qc hSuite hMkPub inp
    (P := fun ρ : Env Γ_send => DFReach ℓ q k (envHd (envTl ρ)))
    (stHaltedE := .var (.succ .zero))
    (qE := .fst (.var .zero))
    (m0E := .fst (.snd (.var .zero)))
    (chalE := .fst (.snd (.snd (.var .zero))))
    (rE := .snd (.snd (.snd (.var .zero))))
    (sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      simp only [Expr.eval, env_get_succ_tl, env_get_zero_hd]; exact hp)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)) <~ ?_
  have h1 : 8192 * ℓ ≤ 2 ^ 19 * ℓ := Nat.mul_le_mul_right ℓ (by norm_num)
  have h2 : 2 ^ 41 + 2 ^ 40 ≤ 2 ^ 41 * (q + 2) :=
    le_trans (by norm_num : 2 ^ 41 + 2 ^ 40 ≤ 2 ^ 41 * 2) (Nat.mul_le_mul_left (2 ^ 41) (Nat.le_add_left 2 q))
  calc 8192 * ℓ + 2 ^ 41 + 2 ^ 40
      = 8192 * ℓ + (2 ^ 41 + 2 ^ 40) := by ring
    _ ≤ 2 ^ 19 * ℓ + 2 ^ 41 * (q + 2) := Nat.add_le_add h1 h2



end AutoVars

end SendArm

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend
