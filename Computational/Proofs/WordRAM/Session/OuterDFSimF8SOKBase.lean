/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simHaltedT, simFig8HaltedInitC, and simFig8HaltedFinishC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux  -- proof-setup: allow-public-import PolyPrimQuerySuite and polyPrimWeightBound_opCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.ChallSimQueryCerts  -- proof-setup: allow-public-import f8TightChalWeight and fig8ChalAnsA_at appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit  -- proof-setup: allow-public-import simFullShp, kemTrackReachShp, RawSnapsWF, liftSessReC, and outerSessXI/outerSessXF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap, f8SessQueryCodeAll_opCap, and sessOpAnsCap appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# `F8QuerySuite`, `F8Reach`, Fast `SessOK` Combinators, Static Size/Cost, & `init`/`finish` `SessOK` (`OuterDFSimF8SOKBase`)

**Not trusted.** Foundation `SessOK` module for `SESS-ODF-1` (`#51` — `simFig8` on `Fig8G Pt ℓ`),
mirroring `OuterDFSimDFSOKBase` + `OuterDFSimDFSOKInit` onto `fig8SmIface ℓ Pt` / `SMTag`:

* **§1 `f8AnsShp`, `f8QueryWeightBound_opCap`, `F8QuerySuite`, & `f8SessQueryCodeAll_opCap_suite`**:
  defines `f8AnsShp`, `caps_f8AnsShp`, `sat_f8AnsShp_of_ansA`, `f8QueryWeightBound`,
  `f8QueryWeightBound_opCap`, `F8QuerySuite`, the concrete `f8SessQueryCodeAll_opCap_suite`
  instance, and `sessSpqrTight_f8_of_aComp`.
* **§2 Fast `SessOK` Combinators on `fig8SmIface ℓ Pt`**:
  `liftSessReE_{spqrOp,symOp,grpOp,ptEnc,ptDec,curveOp}_f8_sessOK` and
  `liftSessReC_{chalQuery,draw256,draw512}_f8_sessOK`.
* **§3 `f8ReachShp`, `F8Reach`, `caps_f8ReachShp`, `f8Reach_valFitsW`, & Step Monotonicity**:
  `f8ReachShp`, `F8Reach` (`F8HaltedReach`), `caps_f8ReachShp`, `f8Reach_valFitsW`,
  `f8ReachShp_mono`, `f8Reach_step_noop`, and `f8Reach_mono_step`.
* **§4 Static `size ≤ 2 ^ 25` & `cost ≤ 2 ^ 28 * (q + 2)` + `init`/`finish` `SessOK`**:
  `simFig8Clamped_size_le`, `simFig8Clamped_cost_le`, `simFig8InitHaltedC_sessOK`, and
  `simFig8FinishHaltedC_sessOK`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (isSomeE orE pGet)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSession (ratchetCostBudget ratchetCostBudget_pos)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp
  BV256 BV512 B Comp CostedReduction Env Expr GhostStT Iface Ops PK PlainT PtT SMTag Sig Ty U32
  U64 UniformSamplerTag Var atomicCurveCheckOps atomicPureOps atomicSessionOps atomicSig bits
  fig8CtOfV fig8CtT fig8SmIface fig8StOfV fig8StT fsRecvStT lpubOfV lpubT reductionSizeBudget
  smQT smRT smRrDec smRrT)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessCurveOp sessGroupOp
  sessPtDecOp sessPtEncOp sessPureOp sessSpqrKemOp sessSymOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  findRevHonestIdxE_cost kemOnDeliverPostAtomicE kemOnDeliverPostAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initSimCAtomicE initV1BraidStAtomicE kemCoinsT kemSentEntryT kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost (initKemTrackAtomicE_cost
  initSimCAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost
  (stepKemFailSendAtomicC_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (mkPubAtomicC mkPubAtomicC_cost
  serializedPartyAddresses_len_le_36)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (callSub2C extractHaltedRecvOptE
  haltedSendInpT isHaltedSendOrChallE liftCoinToFig8C simFig8HaltedFinishC simFig8HaltedInitC
  simFig8HaltedRawStepC simFig8HaltedSendHookC simFig8HaltedStepSendC simFig8RedProgHalted
  simFig8RedProgHaltedReal simFig8RedProgHalted_gRedBounded simHaltedStepDispatchC simHaltedT
  stepKemFailSendFig8C)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT initSimCE
  initSimMirE keptT keptUnknownE sentEntryT simBaseT simFullT simMirT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (bits_le_of_lt_pow cost_eLet
  cost_mEpMgmtE cost_mNoBobEpoch0E cost_mSafeChE cost_sOpPure eLet mEpMgmtE mEpoch mIdx
  mNoBobEpoch0E mSafeChE mWin scBase ssHonest ssMir ssPn ssStopped)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (simFig8StepCorrC
  simFig8StepCorrC_cost)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C recvHookInpT
  recvHookOfBranchesC recvHookOfBranchesC_cost recvOutT wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE
  scPostSendAtomicE_cost simSendQueryC simSendQueryC_cost unpackSendQE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (optBytesLitE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (curveTbl fig8Tbl fsTbl grpTbl ptDecTbl
  ptEncTbl sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat Shp aComp sat_mono
  valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm grpCod_layEnc
  sLay_fig8Ct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc spqrCod_adm
  spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  fig8SmChalPrefix fig8SmChalSer fig8SmChalSer_bits_inr fig8SmDom_tyFlat
  grpOpDomSer grpOpDomSer_bits prefixedFlatSer prefixedFlatSer_bits
  ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits regQ_ge13 samplePtDomSer
  samplePtDomSer_bits sessDomSer sessDomTy sessDom_tyFlat sessOpFlat sessOpTagBits
  sessOpTagBits_eq spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer symOpDomSer_bits
  tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (initV1BraidSt_poly_sessOK
  spqrV1Init_poly_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (PolyPrimQuerySuite exprWork_pureOp_step liftSessReE_curveOp_poly_sessOK liftSessReE_grpOp_poly_sessOK liftSessReE_ptEnc_poly_sessOK liftSessReE_spqrOp_poly_sessOK liftSessReE_symOp_poly_sessOK polyPrimWeightBound_opCap pure_mem_gsupp_poly)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8ChalQC_tight_XQ_le
  f8TightChalWeight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fig8ChalAnsA_at
  fig8Cod_adm_ne_cr)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtSamp isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessBaseWireBij sessPtIface sessReSampFn
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8AnsFwd fig8SmWireBij fig8ToQ)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (RawSnapsWF caps_primAnsShp
  cr_vr_list_len_le_encode dom_noTbl_of_primTag_poly primHmacTagExtraPoly prim_cod_adm_and_noNat_poly
  toQ_prim_encode_len_le_poly toQ_samplePt_encode_len_le_poly
  fig8CrAnsShp honestBytesShp honestFig8CtShp keptShp layEnc_len_le_tyDomBits listCap
  mkSessQueryCodeAll_cap_prim_XQ_le_exact natCap outerPrimCap outerSessXF outerSessXI primAnsShp
  sat_primAnsShp_of_layEnc simFullShp simMirShp spqrSiteD1600 tagQuerySlope tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (caps_dfReachShp dfReachShp_mono isFixedShpTy kemTrackReachShp liftSessReE_caseOpt_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK liftSessReE_snd_sessOK optBytesLitE_ok pureOp_siteD1600_le sat_primAnsShp_of_isFixedShpTy sessOpAnsCapLocal tightSessOpHooks)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (cWork liftSessReC liftSessReC_bind
  liftSessReC_query_qFree liftSessReE liftSessReE_of_qFree sessOK_of_aComp sessOpCw1600
  sessOpCw1600_le_of_gate wComp)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length natLeavesLt_of_layNoNatTag
  sessGateHooks sessGateHooks_sound)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8ChalQC_tight35 f8SessQueryCodeAll_opCap
  fig8ChalAnsA_opCap mkSessQueryCodeAll_opCap sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. `f8AnsShp`, `f8QueryWeightBound_opCap`, `F8QuerySuite`, & `f8SessQueryCodeAll_opCap_suite` -/

section QuerySuiteAndHooks

/-- Per-tag answer shape table on `sessBaseIface … (fig8SmIface ℓ Pt)`. -/
@[expose] def f8AnsShp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capPrim : ℕ) (capTag : SMTag → ℕ) (capNat : ℕ) :
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag) →
      Shp ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).cod g)
  | .inl g₁ =>
      primAnsShp ℓ capPrim 0
        ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).cod (.inl g₁))
  | .inr (.inl g₂) =>
      primAnsShp ℓ capPrim 0
        ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).cod (.inr (.inl g₂)))
  | .inr (.inr .cr) => fig8CrAnsShp (capTag .cr) capNat
  | .inr (.inr g₀) =>
      primAnsShp ℓ (capTag g₀) capNat ((fig8SmIface ℓ Pt).cod g₀)


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto}
  {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "f8BaseI" => sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sEnc" => aEnc ℓ Pt

theorem caps_f8AnsShp {capPrim capNat : ℕ}
 (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hcapPrim : Fits w capPrim)
 (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
 (g : (f8BaseI).Tag) :
    Caps w _ (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) capPrim capTag capNat g) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  rcases g with g₁ | (g₂ | g₀)
  · exact caps_primAnsShp hw64 hℓ hcapPrim (Nat.two_pow_pos w) _
  · exact caps_primAnsShp hw64 hℓ hcapPrim (Nat.two_pow_pos w) _
  · cases g₀ with
    | cr =>
        have h256 : Fits w 256 := lt_of_lt_of_le (by decide) h2pow
        have h768 : Fits w 768 := lt_of_lt_of_le (by decide) h2pow
        exact ⟨trivial, ⟨h256, ⟨⟨h256, hcapNat⟩, ⟨⟨h256, ⟨hcapNat, ⟨hcapTag .cr, ⟨hcapNat, h256⟩⟩⟩⟩,
           ⟨⟨h768, h256⟩, ⟨h768, hcapNat⟩⟩⟩⟩⟩⟩
    | tr | ch | dl | ij =>
        exact caps_primAnsShp hw64 hℓ (hcapTag _) hcapNat _

/-- Every `fig8ChalAnsA_at` answer satisfies `Sat (aEnc ℓ Pt) _ (f8AnsShp capPrim capTag capNat g) y`. -/
theorem sat_f8AnsShp_of_ansA {capPrim capNat : ℕ} [BitCodec Pt] [Inhabited Pt]
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
 (capTag : SMTag → ℕ)
 (g : (f8BaseI).Tag)
 (x : ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g).denote)
 (y : ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).cod g).denote)
 (hy : fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
 (lam := lam) w capPrim capTag capNat g x y) :
    SatE _
      (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) capPrim capTag capNat g) y := by
  rcases g with g₁ | (g₂ | g₀)
  · obtain ⟨ha, hlenEq, hnl⟩ := prim_cod_adm_and_noNat_poly (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) g₁ x y
    exact sat_primAnsShp_of_layEnc hPt _ ha y (hlenEq.trans_le hy) hnl
  · rcases g₂ with ⟨s, h⟩
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact ⟨le_rfl, hPt y⟩
  · by_cases hcr : g₀ = .cr
    · subst hcr
      obtain ⟨hlen, _, hnl, htrunc⟩ := hy
      cases y with
      | none => exact trivial
      | some st =>
          rcases st with ⟨idB, rk, vs?, vrTbl, γv, cur?, tc⟩
          dsimp only [NatLeavesLt] at hnl
          obtain ⟨-, -, hvsNl, hvrNl, -, -, htcNl⟩ := hnl
          have hstLen : (BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt)
              (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))).length ≤ capTag .cr := by
            change (true :: BitCodec.encode (fig8StOfV
              (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))).length ≤ capTag .cr at hlen
            simp only [List.length_cons] at hlen
            omega
          refine ⟨trivial, ⟨⟨le_rfl, by change (BitCodec.encode rk).length ≤ 256; rw [encode_bv_length]⟩,
            ⟨?_, ⟨?_, ⟨?_, ⟨?_, Nat.lt_succ_iff.mp htcNl⟩⟩⟩⟩⟩⟩
          · cases vs? with
            | none => exact trivial
            | some vs =>
                dsimp only [NatLeavesLt] at hvsNl
                exact ⟨⟨le_rfl, by change (BitCodec.encode vs.1).length ≤ 256; rw [encode_bv_length]⟩,
                  Nat.lt_succ_iff.mp hvsNl.2⟩
          · intro k
            change SatE (.opt fsRecvStT) ((1, 256), (capNat, (capTag .cr, (capNat, (1, 256))))) (vrTbl k)
            by_cases hktc : k ≤ tc
            · cases hvk : vrTbl k with
              | none => exact trivial
              | some rs =>
                  have hvrk := hvrNl k
                  rw [hvk] at hvrk
                  have hskLen : rs.2.2.length ≤ capTag .cr := by
                    have h1 := cr_vr_list_len_le_encode
                      (fig8StOfV (ℓ := ℓ) (Pt := Pt) (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))
                      hktc (rs := ReductionDsl.fsRecvStOfV rs)
                      (by simp [fig8StOfV, hvk])
                    have hmap : (ReductionDsl.fsRecvStOfV rs).skippedKeys.length = rs.2.2.length := by
                      rcases rs with ⟨ck, li, sk⟩; simp [ReductionDsl.fsRecvStOfV]
                    omega
                  exact ⟨⟨le_rfl, by change (BitCodec.encode rs.1).length ≤ 256; rw [encode_bv_length]⟩,
                    ⟨Nat.lt_succ_iff.mp hvrk.2.1, ⟨hskLen, fun p hp =>
                      ⟨Nat.lt_succ_iff.mp (hvrk.2.2 p hp).1,
                       ⟨le_rfl, by change (BitCodec.encode p.2).length ≤ 256; rw [encode_bv_length]⟩⟩⟩⟩⟩
            · have hnone : (fig8StOfV (ℓ := ℓ) (Pt := Pt)
                  (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))).vR k = none :=
                htrunc _ rfl k (by dsimp only [fig8StOfV]; omega)
              dsimp only [fig8StOfV] at hnone
              cases hvk : vrTbl k with
              | none => exact trivial
              | some rs => rw [hvk] at hnone; cases hnone
          · cases γv with
            | inl p => exact ⟨le_rfl, hPt p⟩
            | inr kv =>
                exact ⟨le_rfl, by change (BitCodec.encode kv).length ≤ 256; rw [encode_bv_length]⟩
          · cases cur? with
            | none => exact trivial
            | some p => exact ⟨le_rfl, hPt p⟩
    · have ha := fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hcr
      let x' : ((fig8SmIface ℓ Pt).dom g₀).denote := x
      let y' : ((fig8SmIface ℓ Pt).cod g₀).denote := y
      have hlay : (layEnc (sEnc)
          (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ ha)) y').length ≤ capTag g₀ := by
        rw [sLayPt_layEnc_eq_sLay]
        have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
            layEnc (sEnc) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl _ rfl)) p =
              BitCodec.encode (lpubOfV p.1, p.2) := by
          rintro ⟨pv, m⟩
          rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]
          rfl
        cases g₀ with
        | cr => exact absurd rfl hcr
        | tr | ch =>
            have hlen : (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ) (.inr (fig8ToQ ℓ Pt _ x'))
                (fig8AnsFwd ℓ Pt _ x' y')).length ≤ capTag _ := hy.1
            have heq := sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) (adm_noTbl fig8CtT rfl) fig8CtOfV
              (sLay_fig8Ct_layEnc (adm_noTbl fig8CtT rfl)) y'
            rwa [heq]
        | dl | ij =>
            have hlen : (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ) (.inr (fig8ToQ ℓ Pt _ x'))
                (fig8AnsFwd ℓ Pt _ x' y')).length ≤ capTag _ := hy.1
            have heq := sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT))
              (adm_noTbl (smRrT (.prod lpubT PlainT)) rfl)
              (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
              (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt)
                (msgT := .prod lpubT PlainT) (adm_noTbl (smRrT (.prod lpubT PlainT)) rfl)
                (fun p => (lpubOfV p.1, p.2)) hlpub) y'
            rwa [heq]
      have hnl : NatLeavesLt (capNat + 1) ((fig8SmIface ℓ Pt).cod g₀) y' := by
        cases g₀ with
        | cr => exact absurd rfl hcr
        | tr | ch | dl | ij => exact hy.2.2
      have hsat := sat_primAnsShp_of_layEnc hPt ((fig8SmIface ℓ Pt).cod g₀) ha y' hlay hnl
      cases g₀ with
      | cr => exact absurd rfl hcr
      | tr | ch | dl | ij => exact hsat

end AutoVars

/-- Extra wire-tag bit allowance for parametric `.hmacSha256Op m` on `Fig8G Pt ℓ`. -/
@[expose] def tagHmacBitsF8 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op m))))), _⟩ => 2 * bits m.1
  | _ => 0

private theorem toQ_encode_len_le_tyDomBits_f8 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g))
    (x : ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g).denote)
    (hx : Sat (aEnc ℓ Pt) _ sh x) : (BitCodec.encode ((sessBaseWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) (fig8SmWireBij ℓ Pt)).toQ g x)).length ≤
      24 + tagHmacBitsF8 g + tyDomBits _ sh := by
  rcases g with g₁ | (g₂ | g₀)
  · have hq := toQ_prim_encode_len_le_poly (fig8SmWireBij ℓ Pt) g₁ _ x
      (layEnc_len_le_tyDomBits _ (dom_noTbl_of_primTag_poly g₁) sh x hx)
    have htag : primHmacTagExtraPoly g₁ = tagHmacBitsF8 (.inl g₁) := by
      rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
      · exact nomatch h
      all_goals (try cases o) <;> rfl
    rwa [htag] at hq
  · exact toQ_samplePt_encode_len_le_poly (fig8SmWireBij ℓ Pt) g₂ sh x hx
  · let x' : ((fig8SmIface ℓ Pt).dom g₀).denote := x
    let sh' : Shp ((fig8SmIface ℓ Pt).dom g₀) := sh
    have hlay' := layEnc_len_le_tyDomBits ((fig8SmIface ℓ Pt).dom g₀)
      (tyFlat_noTbl _ (fig8SmDom_tyFlat g₀)) sh' x' hx
    have hb := fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x'
    have hl : ((fig8SmChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] g₀).bits x').length ≤
        24 + (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).dom g₀)
            (tyFlat_noTbl _ (fig8SmDom_tyFlat g₀))) x').length := by
      rw [fig8SmChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
      have htag : ([true] ++ fig8SmChalPrefix g₀).length ≤ 24 := by cases g₀ <;> decide
      exact Nat.add_le_add_right htag _
    change (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x') :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤ 24 + 0 + tyDomBits _ sh'
    rw [← hb]
    exact hl.trans (by omega)

/-- Exact shape-driven `XQ + 6` bound for `f8SessQueryCodeAll` at tag `g` and domain shape `sh`. -/
@[expose] def f8QueryWeightBound {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (w capPrim : ℕ) (capTag : SMTag → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g)) : ℕ :=
  let tb := tyDomBits ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g) sh
  let hb := tagHmacBitsF8 g
  match g with
  | .inr (.inr g₀) => 97 * (24 + hb + tb) + f8TightChalWeight w capTag g₀
  | .inl ⟨.inr .spqrChainAddEpoch, h⟩ =>
      let K_cod := sLayPtK ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt)).cod (.inl ⟨.inr .spqrChainAddEpoch, h⟩))
      4097 * (24 + hb + tb) + (K_cod + 2) * capPrim + K_cod + w + 33000
  | g' =>
      let K_cod := sLayPtK ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).cod g')
      97 * (24 + hb + tb) + (K_cod + 2) * capPrim + K_cod + w + 33000

/-- Shape-driven `XQ + 6` bound for `f8SessQueryCodeAll_opCap` at `(sessOpAnsCap ℓ, capTag)`. -/
@[expose] def f8QueryWeightBound_opCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (capTag : SMTag → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g)) : ℕ :=
  f8QueryWeightBound w
    (match sessOpOfBaseTag g with
     | some o => sessOpAnsCap ℓ o
     | none => 0)
    capTag g sh

/-- Parametric `(A, qc)` query suite on `sessBaseIface … (fig8SmIface ℓ Pt)` for `#51` (`simFig8`). -/
structure F8QuerySuite {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) : Prop where
  ans_at : ∀ g x y, A g x y →
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w (outerPrimCap ℓ) capTag fig8CapNat g x y
  xq_le : ∀ g sh x, Sat (aEnc ℓ Pt) _ sh x →
    qc.XQ g x + 6 ≤ f8QueryWeightBound_opCap w capTag g sh

private theorem f8QueryWeightBound_prim_ne_add {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w capPrim : ℕ) (capTag : SMTag → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g))
    (hprim : ∀ g₀, g ≠ .inr (.inr g₀)) (hadd : ∀ h, g ≠ .inl ⟨.inr .spqrChainAddEpoch, h⟩) :
    let K_cod := sLayPtK ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).cod g)
    f8QueryWeightBound w capPrim capTag g sh =
      97 * (24 + tagHmacBitsF8 g + tyDomBits ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt)).dom g) sh) +
        (K_cod + 2) * capPrim + K_cod + w + 33000 := by
  intro K_cod
  rcases g with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩ | (g₂ | g₀)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases o <;> first | exact (hadd h rfl).elim | rfl
  · rfl
  · exact (hprim g₀ rfl).elim

private theorem sessOpAnsCap_le_outerPrimCap (ℓ : ℕ) (o : SessOp) : sessOpAnsCap ℓ o ≤ outerPrimCap ℓ := by
  have h14 : (2 : ℕ) ^ 14 ≤ 2 ^ 23 := by norm_num
  have h10 : (1024 : ℕ) ≤ 2 ^ 23 := by norm_num
  cases o with
  | sym s =>
      cases s <;> dsimp only [sessOpAnsCap, outerPrimCap] <;>
        first
          | exact Nat.add_le_add_left h14 _
          | exact h10.trans (Nat.le_add_left _ _)
  | spqr s =>
      cases s with
      | spqrChainNextKey =>
          dsimp only [sessOpAnsCap, outerPrimCap]
          exact h10.trans (Nat.le_add_left _ _)
      | _ =>
          dsimp only [sessOpAnsCap, outerPrimCap]
          exact Nat.le_add_left _ _
  | grp _ | curve _ | ptEnc | ptDec | samplePt =>
      dsimp only [sessOpAnsCap, outerPrimCap]
      exact h10.trans (Nat.le_add_left _ _)

/-- Concrete `F8QuerySuite` instance for `(fig8ChalAnsA_opCap, f8SessQueryCodeAll_opCap)`. -/
theorem f8SessQueryCodeAll_opCap_suite {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTag → ℕ) :
    F8QuerySuite (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 capTag
      (fig8ChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) where
  ans_at g x y hy := by
    rcases g with g₁ | (g₂ | g₀)
    · dsimp only [fig8ChalAnsA_opCap, sessAnsPred_opCap] at hy
      cases h : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) (.inl g₁) with
      | none =>
          rw [h] at hy
          exact le_trans hy (Nat.zero_le _)
      | some o =>
          rw [h] at hy
          exact le_trans hy (sessOpAnsCap_le_outerPrimCap ℓ o)
    · rcases g₂ with ⟨s, hs⟩
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact le_trans hy (sessOpAnsCap_le_outerPrimCap ℓ .samplePt)
    · cases g₀ <;> exact hy
  xq_le g sh x hx := by
    have hqlen := toQ_encode_len_le_tyDomBits_f8 g sh x hx
    let capAt := match sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g with
      | some o => sessOpAnsCap ℓ o
      | none => 0
    by_cases hchal : ∃ g₀, g = .inr (.inr g₀)
    · obtain ⟨g₀, rfl⟩ := hchal
      have hc := f8ChalQC_tight_XQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fig8CapNat) hw0 hw192 capTag g₀ x
      have hqEq : (BitCodec.encode ((sessBaseWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
            (fig8SmIface ℓ Pt) (fig8SmWireBij ℓ Pt)).toQ (.inr (.inr g₀)) x)).length =
          (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ g₀ x) :
            (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length := rfl
      rw [hqEq] at hqlen
      change (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag fig8CapNat).XQ g₀ x + 6 ≤
        97 * (24 + tagHmacBitsF8 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (.inr (.inr g₀)) +
          tyDomBits ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
            (fig8SmIface ℓ Pt)).dom (.inr (.inr g₀))) sh) + f8TightChalWeight w capTag g₀
      have hm := Nat.mul_le_mul_left 97 hqlen
      omega
    · have hprim : ∀ g₀, g ≠ .inr (.inr g₀) := fun g₀ hg => hchal ⟨g₀, hg⟩
      have hp := mkSessQueryCodeAll_cap_prim_XQ_le_exact (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := capAt)
        (fig8SmWireBij ℓ Pt) hw0 (f8ChalQC_tight35 w hw0 capTag fig8CapNat) g hprim x
      change (mkSessQueryCodeAll_cap (fig8SmWireBij ℓ Pt) w hw0 capAt
          (f8ChalQC_tight35 w hw0 capTag fig8CapNat)).XQ g x + 6 ≤
        tagQuerySlope g * (BitCodec.encode ((sessBaseWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
            (fig8SmIface ℓ Pt) (fig8SmWireBij ℓ Pt)).toQ g x)).length +
          (sLayPtK ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
            (fig8SmIface ℓ Pt)).cod g) + 2) * capAt +
          sLayPtK ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
            (fig8SmIface ℓ Pt)).cod g) + w + 33000 at hp
      by_cases hadd : ∃ h, g = .inl ⟨.inr .spqrChainAddEpoch, h⟩
      · obtain ⟨h, rfl⟩ := hadd
        have hSlopeAdd : tagQuerySlope (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt)
            (.inl ⟨.inr .spqrChainAddEpoch, h⟩) = 4097 := rfl
        rw [hSlopeAdd] at hp
        change (mkSessQueryCodeAll_cap (fig8SmWireBij ℓ Pt) w hw0 capAt
            (f8ChalQC_tight35 w hw0 capTag fig8CapNat)).XQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x + 6 ≤
          4097 * (24 + tagHmacBitsF8 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (.inl ⟨.inr .spqrChainAddEpoch, h⟩) +
            tyDomBits ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
              (fig8SmIface ℓ Pt)).dom (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) sh) +
            (sLayPtK ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
              (fig8SmIface ℓ Pt)).cod (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) + 2) * capAt +
            sLayPtK ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
              (fig8SmIface ℓ Pt)).cod (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) + w + 33000
        have hm := Nat.mul_le_mul_left 4097 hqlen
        omega
      · have hadd' : ∀ h, g ≠ .inl ⟨.inr .spqrChainAddEpoch, h⟩ := fun h hg => hadd ⟨h, hg⟩
        have hslope : tagQuerySlope g = 97 := by
          rcases g with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩ | (g₂ | g₀)
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · cases o <;> first | exact (hadd' h rfl).elim | rfl
          · rfl
          · exact (hprim g₀ rfl).elim
        rw [hslope] at hp
        dsimp only [f8QueryWeightBound_opCap]
        rw [f8QueryWeightBound_prim_ne_add w capAt capTag g sh hprim hadd']
        change (mkSessQueryCodeAll_cap (fig8SmWireBij ℓ Pt) w hw0 capAt
            (f8ChalQC_tight35 w hw0 capTag fig8CapNat)).XQ g x + 6 ≤ _
        have hm := Nat.mul_le_mul_left 97 hqlen
        omega

end QuerySuiteAndHooks

/-! ## §2. Fast `SessOK` Combinators on `fig8SmIface ℓ Pt` -/

section FastCombinators


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Direct `SessOK.sample` certificate for `Comp.sample (.base .bv256) .unit` on `fig8SmIface ℓ Pt`. -/
theorem liftSessReC_draw256_f8_sessOK
 (hw64 : 64 ≤ w)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop} :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (Comp.sample (I := fig8SmIface ℓ Pt) (.base .bv256) .unit))
      (fun _ k => SatE BV256 (1, 256) k) 16 := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let O_sess := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))
  dsimp only [liftSessReC, reSampC, dropSamplePtC, dropSamplePtSamp, liftC, liftE, ptStbl, qFree]
  exact (SessOK.sample (w := w) (enc := sEnc) (O := O_sess) (I := J_re) (W := WD16 (by omega) qc)
    (UniformSamplerTag.base .bv256) .unit (Be := 0) (Bs := 6)
    (fun _ _ _ => ⟨by trivial, le_rfl, le_rfl⟩) (fun _ _ _ y _ => by
      let y' : BitVec 256 := y
      have hlen : (BitCodec.encode y').length = 256 := encode_bv_length y'
      exact ⟨lt_of_lt_of_le (by show (BitCodec.encode y').length < 2 ^ 64; rw [hlen]; decide) h2pow,
        ⟨le_rfl, by show (BitCodec.encode y').length ≤ 256; rw [hlen]⟩⟩)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by decide)

/-- Direct `SessOK.sample` certificate for `Comp.sample (.base .bv512) .unit` on `fig8SmIface ℓ Pt`. -/
theorem liftSessReC_draw512_f8_sessOK
 (hw64 : 64 ≤ w)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop} :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (Comp.sample (I := fig8SmIface ℓ Pt) (.base .bv512) .unit))
      (fun _ k => SatE BV512 (2, 512) k) 16 := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let O_sess := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))
  dsimp only [liftSessReC, reSampC, dropSamplePtC, dropSamplePtSamp, liftC, liftE, ptStbl, qFree]
  exact (SessOK.sample (w := w) (enc := sEnc) (O := O_sess) (I := J_re) (W := WD16 (by omega) qc)
    (UniformSamplerTag.base .bv512) .unit (Be := 0) (Bs := 6)
    (fun _ _ _ => ⟨by trivial, le_rfl, le_rfl⟩) (fun _ _ _ y _ => by
      let y' : BitVec 512 := y
      have hlen : (BitCodec.encode y').length = 512 := encode_bv_length y'
      exact ⟨lt_of_lt_of_le (by show (BitCodec.encode y').length < 2 ^ 64; rw [hlen]; decide) h2pow,
        ⟨le_rfl, by show (BitCodec.encode y').length ≤ 512; rw [hlen]⟩⟩)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by decide)

private theorem fits_outerPrimCap_local (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) : Fits w (outerPrimCap ℓ) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h1 : 18 * ℓ < 18 * 10 ^ 6 := Nat.mul_lt_mul_of_pos_left hℓ (by decide)
  have h2 : 18 * 10 ^ 6 + 2 ^ 23 < 2 ^ 64 := by norm_num
  show outerPrimCap ℓ < 2 ^ w
  dsimp only [outerPrimCap]
  exact lt_of_lt_of_le (lt_trans (Nat.add_lt_add_right h1 _) h2) h2pow

end AutoVars


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "f8BaseI" => sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "lF8E" => liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] in
theorem polyPrimWeightBound_opCap_eq_f8
 (w : ℕ) (capTag : SMTag → ℕ)
 (g₁ : { o // (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam o).isSome = true })
 (sh : Shp ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom (.inl g₁))) :
    f8QueryWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w capTag (.inl g₁) sh =
    polyPrimWeightBound_opCap (I := fig8SmIface ℓ Pt) w g₁ sh := by
  rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
  · exact nomatch h
  · cases o; rfl
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o; rfl
  · cases o <;> rfl
  · cases o <;> rfl

/-- Project `F8QuerySuite` onto the target-polymorphic `PolyPrimQuerySuite` interface. -/
theorem f8QuerySuite_toPolyPrim {w : ℕ} [Inhabited Pt]
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 {hw0 : 0 < w} {capTag : SMTag → ℕ}
 {A : AnsPred (reSampI (f8BaseI)
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
 {qc : QueryCode
 (f8BaseI)}
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc) :
    PolyPrimQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 A qc where
  ans_prim g₁ x y hy :=
    sat_f8AnsShp_of_ansA (fun p => (hPt p).trans (by decide)) capTag (.inl g₁) x y (hSuite.ans_at (.inl g₁) x y hy)
  xq_prim g₁ sh x hx := by
    rw [← polyPrimWeightBound_opCap_eq_f8 w capTag g₁ sh]
    exact hSuite.xq_le (.inl g₁) sh x hx

/-- Fast `SessOK` combinator for any `sessGroupOp o a` on `fig8SmIface ℓ Pt`. -/
theorem liftSessReE_grpOp_f8_sessOK {w : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTag → ℕ)
 (A : AnsPred (reSampI (f8BaseI) (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (o : AtomicGroupOp) (sh : Shp (o.dom ℓ Pt))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (o.dom ℓ Pt)}
 {Ba : ℕ}
 (ha : SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lF8E (by omega) a)
 (fun _ va => SatE (o.dom ℓ Pt) sh va) Ba) :
    SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lF8E (by omega) (sessGroupOp o a))
      (fun _ y =>
        SatE (o.cod ℓ Pt) (primAnsShp ℓ (outerPrimCap ℓ) 0 (o.cod ℓ Pt)) y ∧
          (isFixedShpTy (o.cod ℓ Pt) = true → SatE (o.cod ℓ Pt) (primAnsShp ℓ 0 0 (o.cod ℓ Pt)) y))
      (Ba + 97 * (24 + tyDomBits (o.dom ℓ Pt) sh) + 312 * 1024 + w + 33310) :=
  liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc (f8QuerySuite_toPolyPrim hPt hSuite) o sh ha

/-- Fast `SessOK` combinator for `sessPtEncOp .ptEncPk a` on `fig8SmIface ℓ Pt`. -/
theorem liftSessReE_ptEnc_f8_sessOK {w : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTag → ℕ)
 (A : AnsPred (reSampI (f8BaseI) (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ PtT}
 {Ba : ℕ}
 (ha : SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lF8E (by omega) a)
 (fun _ va => SatE PtT (1, 768) va) Ba) :
    SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lF8E (by omega) (sessPtEncOp .ptEncPk a))
      (fun _ y => SatE PK (2, 256) y)
      (Ba + w + 300000) :=
  liftSessReE_ptEnc_poly_sessOK hw64 hPt hℓ A qc (f8QuerySuite_toPolyPrim hPt hSuite) ha

/-- Fast `SessOK` combinator for challenger queries `Comp.query g₀ e` (`g₀ : SMTag`, `qFree e`). -/
theorem liftSessReC_chalQuery_f8_sessOK {w : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (A : AnsPred (reSampI (f8BaseI) (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (g₀ : SMTag) (sh : Shp ((fig8SmIface ℓ Pt).dom g₀))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {e : Expr (aSessOps) Γ ((fig8SmIface ℓ Pt).dom g₀)}
 {Be : ℕ}
 (hqf : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) e = true)
 (he : SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (.ret e)
 (fun _ ve => SatE ((fig8SmIface ℓ Pt).dom g₀) sh ve) Be) :
    SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (Comp.query (I := fig8SmIface ℓ Pt) g₀ e))
      (fun _ y =>
        SatE ((fig8SmIface ℓ Pt).cod g₀)
          (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
            (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr g₀))) y)
      (Be + 97 * (24 + tyDomBits ((fig8SmIface ℓ Pt).dom g₀) sh) +
        f8TightChalWeight w capTag g₀) := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hpq : Fits w (outerPrimCap ℓ) := fits_outerPrimCap_local hw64 hℓ
  have hcapNat : Fits w fig8CapNat :=
    lt_of_lt_of_le (by show fig8CapNat < 2 ^ 64; dsimp only [fig8CapNat]; norm_num) h2pow
  have hcaps := caps_f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw64 hℓ hpq capTag hcapTag hcapNat (.inr (.inr g₀))
  rw [liftSessReC_query_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) g₀ e hqf]
  exact (SessOK.query (W := spqrSiteD1600 (w := w) (by omega) qc) (.inr (.inr g₀)) e (Be := Be)
    (Bq := 97 * (24 + tyDomBits ((fig8SmIface ℓ Pt).dom g₀) sh) + f8TightChalWeight w capTag g₀)
    (fun ρ hp hρ => by
      have hsv := he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_poly _)
      have hxq := hSuite.xq_le (.inr (.inr g₀)) sh (e.eval ρ) hsv
      change qc.XQ (.inr (.inr g₀)) (e.eval ρ) + 6 ≤
        97 * (24 + 0 + tyDomBits ((fig8SmIface ℓ Pt).dom g₀) sh) + f8TightChalWeight w capTag g₀ at hxq
      refine ⟨he.fits ρ hp hρ, he.dyn ρ hp hρ, ?_⟩
      change qc.XQ (.inr (.inr g₀)) (e.eval ρ) + 6 ≤ _
      omega)
    (fun ρ _ _ y hy => by
      have hsat := sat_f8AnsShp_of_ansA hPt768 capTag (.inr (.inr g₀)) (e.eval ρ) y
        (hSuite.ans_at (.inr (.inr g₀)) (e.eval ρ) y hy)
      exact ⟨valFitsW_of_sat (sEnc) w _ _ y hcaps hsat, hsat⟩)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

end AutoVars

end FastCombinators

/-! ## §3. `f8ReachShp`, `F8Reach`, `caps_f8ReachShp`, `f8Reach_valFitsW`, & Step Monotonicity -/

section F8ReachSection

/-- Step-indexed shape of `simHaltedT ℓ Pt = .prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)` after
`j = q - k` handled queries. -/
@[expose] def f8ReachShp (ℓ q j : ℕ) {Pt : Type} :
    Shp (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)) :=
  (simFullShp ℓ q j, kemTrackReachShp ℓ q j)

/-- Step-indexed reachable-state invariant for `(v1SessionRedsHaltedClamped …).simFig8`
(`k ≤ q` remaining queries). -/
@[expose] def F8Reach (ℓ q : ℕ) {Pt : Type} [BitCodec Pt]
    (k : ℕ) (s : (Ty.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)) (f8ReachShp ℓ q (q - k)) s ∧
    RawSnapsWF s.1.2.2.2

theorem caps_f8ReachShp {ℓ w q j : ℕ} {Pt : Type}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j ≤ q) :
    Caps w (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)) (f8ReachShp ℓ q j) :=
  let h := caps_dfReachShp (Pt := Pt) hw64 hℓ hq32 hj
  ⟨h.1.1, h.2⟩

theorem f8Reach_valFitsW {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {s : (Ty.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)).denote} (_hk : k ≤ q) (hR : F8Reach ℓ q k s) :
    ValFitsW w (aEnc ℓ Pt) (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)) s :=
  valFitsW_of_sat (aEnc ℓ Pt) w (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt))
    (f8ReachShp ℓ q (q - k)) s (caps_f8ReachShp hw64 hℓ hq32 (Nat.sub_le q k)) hR.1

theorem f8ReachShp_mono {ℓ q j₁ j₂ : ℕ} {Pt : Type} (hj : j₁ ≤ j₂) :
    Shp.Le (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt)) (f8ReachShp ℓ q j₁) (f8ReachShp ℓ q j₂) :=
  let h := dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) hj
  ⟨h.1.1, h.2⟩

end F8ReachSection

/-! ## §4. Static `size ≤ 2 ^ 25` & `cost ≤ 2 ^ 28 * (q + 2)` + `init`/`finish` `SessOK` -/

section StaticAndInitFinish

theorem simFig8Clamped_size_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simFig8).size ≤ 2 ^ 25 := by
  rw [v1SessionRedsHaltedClamped_simFig8_eq]
  set qep' := min qep (q + 4)
  have hqep : qep' ≤ q + 10 := (Nat.min_le_right qep (q + 4)).trans (by omega)
  have hsz := (simFig8RedProgHalted_gRedBounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep' q hqep).2.1
  have h232 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have hq1 : q + 1 < 2 ^ 31 := by
    have h231 : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
    linarith
  have hsq : (q + 1) ^ 2 < 2 ^ 62 := by
    have h231 : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
    have h262 : (2 : ℕ) ^ 62 = 4611686018427387904 := by norm_num
    nlinarith
  have hqepLt : qep' + 1 < 2 ^ 32 := by
    have := Nat.min_le_right qep (q + 4)
    linarith
  have hbqep : bits (qep' + 1) ≤ 32 := bits_le_of_lt_pow (by decide) hqepLt
  have hrcb : ratchetCostBudget q (qep' + 1) < 2 ^ 89 := by
    unfold ratchetCostBudget
    have hmfj : maxForwardJumps = 25000 := rfl
    rw [hmfj]
    have hm1 : 25000 + bits (qep' + 1) < 2 ^ 15 := by
      have : (2 : ℕ) ^ 15 = 32768 := by norm_num
      linarith
    have hm2 : (q + 1) ^ 2 * (25000 + bits (qep' + 1)) < 2 ^ 62 * 2 ^ 15 := Nat.mul_lt_mul_of_lt_of_lt hsq hm1
    have hm3 : 2 ^ 12 * ((q + 1) ^ 2 * (25000 + bits (qep' + 1))) < 2 ^ 12 * (2 ^ 62 * 2 ^ 15) :=
      Nat.mul_lt_mul_of_pos_left hm2 (by norm_num)
    rw [← Nat.mul_assoc] at hm3
    have hp89 : (2 : ℕ) ^ 12 * (2 ^ 62 * 2 ^ 15) = 2 ^ 89 := by norm_num
    rwa [hp89] at hm3
  have hbrcb : bits (ratchetCostBudget q (qep' + 1)) ≤ 89 := bits_le_of_lt_pow (by decide) hrcb
  have hred : reductionSizeBudget = 2 ^ 24 := rfl
  rw [hred] at hsz
  have hc25 : 2 ^ 24 + 2 ^ 12 * 89 ≤ (2 : ℕ) ^ 25 := by norm_num
  exact hsz.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ 12) hbrcb) _).trans hc25)

private theorem liftCoinToFig8C_cost_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O' : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (c : Comp O' (ReductionDsl.coinOnlyIface ℓ Pt) Γ τ) : (liftCoinToFig8C c).cost = c.cost := by
  induction c with
  | query g _ => nomatch g
  | sample _ _ => rfl
  | _ => simp [liftCoinToFig8C, Comp.cost, *]

private theorem callSub2C_cost_local {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι}
    {I' : Iface S T} {Γ : List (Ty S)} {A B_ty R : Ty S}
    (c : Comp O' I' [A, B_ty] R) (aE : Expr O' Γ A) (bE : Expr O' Γ B_ty) :
    (callSub2C c aE bE).cost = bE.cost + aE.cost + c.cost + 4 := by
  simp only [callSub2C, Comp.wkTop2, Comp.cost, Comp.renameM_cost, Expr.renameM_cost]; omega

private theorem simFig8HaltedInitC_cost_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 4100 := by
  let Γ0 : List (Ty (atomicSig ℓ Pt)) := [BV256, .unit]
  have h1 := initSimCAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (Γ := Γ0) .v0
  have h2 := initKemTrackAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (Γ := Γ0) .v0
  dsimp only [simFig8HaltedInitC, ReductionDsl.AtomicUnifBase.sort, Γ0] at h1 h2 ⊢
  generalize initSimCAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ = e1 at h1 ⊢
  generalize initKemTrackAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ = e2 at h2 ⊢
  dsimp only [Comp.sample, fig8SmIface, ReductionDsl.atomicSamplers,
    ReductionDsl.unifSamplers, ReductionDsl.AtomicUnifBase.cost,
    Expr.v0, Comp.cost, Expr.cost] at h1 h2 ⊢
  linarith


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem simFig8HaltedSendHookC_cost_local
 (idA idB : IdentityKey) (qep q : ℕ)
 {Γ : List (Ty (sSig))}
 (stE : Expr (aSessOps) Γ (simHaltedT ℓ Pt))
 (qBE : Expr (aSessOps) Γ .bool)
 (m0E : Expr (aSessOps) Γ PlainT)
 (chalE : Expr (aSessOps) Γ (.opt PlainT))
 (rE : Expr (aSessOps) Γ (.opt BV512)) :
    (simFig8HaltedSendHookC idA idB qep q stE qBE m0E chalE rE).cost ≤
      stE.cost + qBE.cost + m0E.cost + chalE.cost + rE.cost +
        16 * (ℓ / 32) + 4 * q + 2 * bits qep + 18000000 := by
  let AOps := aSessOps
  let Γ1 := haltedSendInpT ℓ Pt :: Γ; let Γ2 := simMirT ℓ Pt :: Γ1
  let Γ3 := BV512 (ℓ := ℓ) (Pt := Pt) :: Γ2
  let Γ4 := Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt) :: Γ3
  let Γ5 := Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt)) :: Γ4
  let Γ6 := U32 (ℓ := ℓ) (Pt := Pt) :: Γ5
  let Γ7 := Ty.opt (.prod (B 32) (lpubT (ℓ := ℓ) (Pt := Pt))) :: Γ6
  let Γ8 := Ty.prod (B 32) (lpubT (ℓ := ℓ) (Pt := Pt)) :: Γ7
  let Γ9 := Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: Γ8
  let Γ10 := fig8CtT (ℓ := ℓ) (Pt := Pt) :: Γ9
  have hnb := cost_mNoBobEpoch0E (ℓ := ℓ) (Pt := Pt) (O' := AOps) (Γ := Γ1)
    (ssMir (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))
  have hep := cost_mEpMgmtE (ℓ := ℓ) (Pt := Pt) (O' := AOps) (Γ := Γ1) qep
    (ssMir (scBase (.fst (.fst .v0)))) (.fst (.snd .v0)) (isSomeE (.snd (.snd (.snd (.snd .v0)))))
  have hsf := cost_mSafeChE (ℓ := ℓ) (Pt := Pt) (O' := AOps) (Γ := Γ2) .v0 (.fst (.snd .v1))
  have hkf : (stepKemFailSendFig8C (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) q (Γ := Γ3)
      (.snd (.fst .v2)) (.fst (.snd .v2)) .v0).cost ≤
      (Expr.snd (.fst (.v2 : Expr AOps Γ3 _))).cost + (Expr.fst (.snd (.v2 : Expr AOps Γ3 _))).cost +
        (Expr.v0 : Expr AOps Γ3 _).cost + 4 * q + 15180000 := by
    unfold stepKemFailSendFig8C; rw [liftCoinToFig8C_cost_local]
    exact stepKemFailSendAtomicC_cost q (.snd (.fst .v2)) (.fst (.snd .v2)) .v0
  let v5 : Expr AOps Γ6 (haltedSendInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
  have hmk := mkPubAtomicC_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB (Γ := Γ6)
    (scBase (.fst (.fst v5))) (.fst (.snd v5)) .v3 .v0
  let v7 : Expr AOps Γ8 (haltedSendInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have hsq := simSendQueryC_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := Γ8)
    (.fst (.snd v7)) (.snd .v0) (.fst (.snd (.snd v7))) (.fst (.snd (.snd (.snd v7)))) .v3
  let v4_pn : Expr AOps Γ10 U32 := .var (.succ (.succ (.succ (.succ .zero))))
  let v8_s1 : Expr AOps Γ10 (simMirT ℓ Pt) :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  let v9 : Expr AOps Γ10 (haltedSendInpT ℓ Pt) :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have hps := scPostSendAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) idA idB (Γ := Γ10) (.fst (.fst v9)) v8_s1 (.fst (.snd v9))
    (.fst (.snd (.snd v9))) (isSomeE (.fst (.snd (.snd (.snd v9))))) (.fst .v2) v4_pn .v0
  have hb1 : bits 1 = 1 := rfl
  dsimp only [simFig8HaltedSendHookC, ReductionDsl.AtomicUnifBase.sort]
  dsimp only [AOps, Γ1, Γ2, Γ3, Γ4, Γ5, Γ6, Γ7, Γ8, Γ9, Γ10, haltedSendInpT,
    v5, v7, v4_pn, v8_s1, v9] at hnb hep hsf hkf hmk hsq hps ⊢
  generalize mNoBobEpoch0E (ℓ := ℓ) (Pt := Pt) (O' := _) _ _ = enb at hnb ⊢
  generalize mEpMgmtE (ℓ := ℓ) (Pt := Pt) (O' := _) qep _ _ _ = eep at hep ⊢
  generalize mSafeChE (ℓ := ℓ) (Pt := Pt) (O' := _) _ _ = esf at hsf ⊢
  generalize stepKemFailSendFig8C (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q _ _ _ = ckf at hkf ⊢
  generalize mkPubAtomicC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB _ _ _ _ = cmk at hmk ⊢
  generalize simSendQueryC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ _ _ _ _ = csq at hsq ⊢
  generalize scPostSendAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) idA idB _ _ _ _ _ _ _ _ = eps at hps ⊢
  dsimp only [Comp.sample, fig8SmIface, ReductionDsl.atomicSamplers,
    ReductionDsl.unifSamplers, ReductionDsl.AtomicUnifBase.cost,
    Comp.cost, Expr.cost, cost_eLet, cost_sOpPure, AtomicPureOp.cost, trE_cand,
    orE, isSomeE, CryptoGames.SM.pGet, scBase, ssMir, ssStopped, ssPn, mWin, mEpoch, mIdx,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hnb hep hsf hkf hmk hsq hps ⊢
  simp only [hb1] at hnb hep hsf hkf hmk hsq hps ⊢
  omega

private theorem simFig8HaltedStepSendC_cost_local
 (idA idB : IdentityKey) (qep q : ℕ) :
    (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q).cost ≤
      16 * (ℓ / 32) + 4 * q + 2 * bits qep + 18000100 := by
  let Γu : List (Ty (sSig)) :=
    Ty.prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512))) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  have hh := simFig8HaltedSendHookC_cost_local (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q (Γ := Γu)
    .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
  dsimp only [simFig8HaltedStepSendC]
  generalize simFig8HaltedSendHookC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) idA idB qep q (Γ := Γu) _ _ _ _ _ = ch at hh ⊢
  dsimp only [unpackSendQE, Comp.cost, Expr.cost, Expr.v0, Expr.v1] at hh ⊢
  simp only [Nat.reduceAdd, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte] at hh ⊢
  have hc : (18000018 : ℕ) ≤ 18000100 := by norm_num
  linarith

private theorem simHaltedStepDispatchC_cost_local
 {ι : Type} {T : OracleSpec ι} {I' : Iface (sSig) T}
 (q : ℕ)
 (cSend : Comp (aSessOps) I' [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
 (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)))
 (cCorr : Comp (aSessOps) I' [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
 (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
 (cRecv : Comp (aSessOps) I' [recvHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    (simHaltedStepDispatchC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) q cSend cCorr cRecv).cost ≤
      max (max cSend.cost cCorr.cost) cRecv.cost + 152 * q + 8400 := by
  let Γr : List (Ty (sSig)) := Ty.prod .bool (.prod (B 32) .bool) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γj := Ty.opt .nat :: Γr; let Γo := recvOutT ℓ Pt :: Γj
  have hf := findRevHonestIdxE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q (Γ := Γr)
    (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0))
  have hk := kemOnDeliverPostAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q (Γ := Γo) (.fst .v2) .v1 (.fst .v0) (.snd .v3)
  dsimp only [simHaltedStepDispatchC]
  generalize findRevHonestIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q (Γ := Γr) _ _ _ = ef at hf ⊢
  generalize kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q (Γ := Γo) _ _ _ _ = ek at hk ⊢
  simp only [extractHaltedRecvOptE, isHaltedSendOrChallE, callSub1C, wkTop1Comp,
    callSub2C_cost_local, Comp.cost, Comp.renameM_cost, Expr.cost, scBase, ssHonest,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hf hk ⊢
  omega

end AutoVars

private theorem simFig8HaltedRawStepC_cost_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).cost ≤
      199000000 + 100000000 * q + 4096 * bits (qep + 1) := by
  unfold simFig8HaltedRawStepC
  let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
    idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
  have h0 := simHaltedStepDispatchC_cost_local (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q
    (simFig8HaltedStepSendC idA idB qep q) (simFig8StepCorrC idA idB q)
    (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp)
  have hS := simFig8HaltedStepSendC_cost_local (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q
  have hC := simFig8StepCorrC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q hℓ
  have hR := recvHookOfBranchesC_cost C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp
  have hN := newSpec.hcost hℓ
  have hSm := sameSpec.hcost hℓ
  have hbqep : bits qep ≤ bits (qep + 1) := bits_mono (Nat.le_succ qep)
  have hℓ32 : ℓ / 32 ≤ 31250 := by
    have : 10 ^ 6 / 32 = (31250 : ℕ) := by norm_num
    exact (Nat.div_le_div_right (Nat.le_of_lt hℓ)).trans this.le
  have hSendB : (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q).cost +
      152 * q + 8400 ≤ 199000000 + 100000000 * q + 4096 * bits (qep + 1) := by
    have hc1 : 16 * 31250 + 18000100 + 8400 ≤ (199000000 : ℕ) := by norm_num
    linarith
  have hCorrB : (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q).cost +
      152 * q + 8400 ≤ 199000000 + 100000000 * q + 4096 * bits (qep + 1) := by
    have hc2 : 2000100 + 8400 ≤ (199000000 : ℕ) := by norm_num
    have hc3 : 25100000 + 152 ≤ (100000000 : ℕ) := by norm_num
    linarith
  have hRecvB : (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q
      sameSpec.comp newSpec.comp).cost + 152 * q + 8400 ≤
      199000000 + 100000000 * q + 4096 * bits (qep + 1) := by
    have hmaxNS : max newSpec.comp.cost sameSpec.comp.cost ≤ 25000005 + 20000000 * q + 128 * bits (qep + 1) := by
      have hcN : (24010005 : ℕ) ≤ 25000005 := by norm_num
      exact max_le (by linarith) hSm
    have hc4 : 25000005 + 2 * 31250 + 131220000 + 8400 ≤ (199000000 : ℕ) := by norm_num
    have hc5 : 20000000 + 500 + 152 ≤ (100000000 : ℕ) := by norm_num
    linarith
  exact h0.trans (by
    rw [Nat.add_assoc, ← max_add_add_right, ← max_add_add_right]
    exact max_le (max_le (by rw [← Nat.add_assoc]; exact hSendB) (by rw [← Nat.add_assoc]; exact hCorrB))
      (by rw [← Nat.add_assoc]; exact hRecvB))

theorem simFig8Clamped_cost_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8
    R.init.cost ≤ 2 ^ 28 * (q + 2) ∧ R.handle.cost ≤ 2 ^ 28 * (q + 2) ∧
      R.finish.cost ≤ 2 ^ 28 * (q + 2) := by
  intro R
  dsimp only [R]
  rw [v1SessionRedsHaltedClamped_simFig8_eq]
  have he28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  by_cases hℓ : ℓ < 10 ^ 6
  · have hEq : simFig8RedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (min qep (q + 4)) q =
      simFig8RedProgHaltedReal (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (min qep (q + 4)) q := by
      unfold simFig8RedProgHalted; simp only [hℓ, ↓reduceIte]
    rw [hEq]
    have hi := simFig8HaltedInitC_cost_le_local (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hf : (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 4 := by
      dsimp only [simFig8HaltedFinishC, Comp.cost, Expr.cost]; omega
    set qep' := min qep (q + 4)
    have hqepLt : qep' + 1 < 2 ^ 32 := by
      have hle : qep' ≤ q + 4 := Nat.min_le_right qep (q + 4)
      have : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
      linarith
    have hbqep : bits (qep' + 1) ≤ 32 := bits_le_of_lt_pow (by decide) hqepLt
    have hs := simFig8HaltedRawStepC_cost_local C K idA idB Dh encPt encT decT lam qep' q hℓ
    dsimp only [simFig8RedProgHaltedReal]
    rw [he28]
    have hi0 : (4100 : ℕ) ≤ 268435456 * 2 := by norm_num
    have hcStep : 199000000 + 100000000 * q + 4096 * 32 ≤ 268435456 * (q + 2) := by
      have h0 : 199000000 + 4096 * 32 ≤ (268435456 : ℕ) * 2 := by norm_num
      have h1 : (100000000 : ℕ) ≤ 268435456 := by norm_num
      linarith
    exact ⟨by linarith, (hs.trans (by linarith)).trans hcStep, by linarith⟩
  · have hEq : simFig8RedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (min qep (q + 4)) q =
      dummyBoolSessionRed (fig8SmIface ℓ Pt) .unit := by
      unfold simFig8RedProgHalted; simp only [hℓ, ↓reduceIte]
    rw [hEq, he28]
    dsimp only [dummyBoolSessionRed, Comp.cost, Expr.cost]
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem initSimCAtomicE_f8_sessOK {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (capTag : SMTag → ℕ)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (initSimCAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) .v0))
      (fun _ s => Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q 0) s ∧ s.2.2.2 = [])
      (4 * 10 ^ 9 + 2 ^ 20) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  have hVar : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.var .zero))
      (fun _ k => Sat (aEnc ℓ Pt) BV256 (1, 256) k) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with (_ | ⟨k, _⟩); exact hp)
      (fun _ _ _ => le_rfl)
  dsimp only [initSimCAtomicE, initSimCE, eLet, Expr.v0]
  have hpqA : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (sessSpqrKemOp .spqrV1InitOp (.pair (.bool true) (.var .zero))))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) pqShp y) (2 * 10 ^ 9) :=
    (spqrV1Init_poly_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam A qc (f8QuerySuite_toPolyPrim hPt hSuite)
      (Γ := [BV256, .unit]) true).conseq (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl
  have hpqB : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (sessSpqrKemOp .spqrV1InitOp (.pair (.bool false) (.var .zero))))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) pqShp y) (2 * 10 ^ 9) :=
    (spqrV1Init_poly_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam A qc (f8QuerySuite_toPolyPrim hPt hSuite)
      (Γ := [BV256, .unit]) false).conseq (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl
  have hpqAB := liftSessReE_pair_sessOK hpqA hpqB
  have hMir : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) initSimMirE)
      (fun _ m => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q 0) m) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun _ _ _ => ?_) (fun _ _ _ => ?_) (fun _ _ _ => le_rfl)
    · dsimp only [initSimMirE, exprFitsW]; repeat' first | refine ⟨?_, ?_⟩ | trivial | exact Nat.two_pow_pos w
    · dsimp only [initSimMirE, Expr.eval, simMirShp, natCap, listCap, Sat]
      repeat' first
        | refine ⟨?_, ?_⟩
        | trivial
        | exact Nat.zero_le _
        | (intro i; exact Nat.zero_le _)
        | (intro _ h; cases h)
  let zero32E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      [BV256, BV256, .unit] U32 := sessPureOp (.u32Lit 0) .unit
  let initChainAE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      [BV256, BV256, .unit] (ghostChainT ℓ Pt) :=
    .pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))
  let restBaseE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, BV256, .unit]
      (.prod (.prod U32 U32) (.prod .bool (.prod (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))
            (.prod (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))) (.prod .nat .bool))))) :=
    .pair (.pair zero32E zero32E)
      (.pair (.bool true) (.pair .nil (.pair (.pair (.cons initChainAE .nil) .nil)
        (.pair (.nat 0) (.bool false)))))
  have hRestBase : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) restBaseE)
      (fun _ r =>
        Sat (aEnc ℓ Pt) _
          (((1, 32), (1, 32)), ((), ((listCap q 0, (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap 0))),
            (((5, ((2, 256), (natCap 0, (natCap 0, (2000, natCap 0))))),
              (5, ((2, 256), (natCap 0, (natCap 0, (2000, natCap 0)))))),
             (natCap 0, ()))))) r)
      (2 ^ 20) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun _ _ _ => ?_) (fun _ _ _ => ?_) (fun ρ _ _ => ?_)
    · have hm32 : 16 * w * ((atomicPureOps ℓ Pt).ioW (.u32Lit 0) () + 1) < 2 ^ 64 := by
        have : (atomicPureOps ℓ Pt).ioW (.u32Lit 0) () = 2 := rfl
        rw [this]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 16 hw192)) (by norm_num)
      have hv0 : ValFitsW w (aEnc ℓ Pt) U32 0#32 :=
        lt_of_lt_of_le (by show (BitCodec.encode (0#32)).length < 2 ^ 64; rw [encode_bv_length]; norm_num) h2pow
      exact ⟨⟨⟨trivial, hv0, lt_of_lt_of_le hm32 h2pow⟩, ⟨trivial, hv0, lt_of_lt_of_le hm32 h2pow⟩⟩,
        trivial, trivial, ⟨⟨⟨trivial, ⟨Nat.two_pow_pos w, Nat.two_pow_pos w, trivial⟩⟩,
          trivial, lt_of_lt_of_le (by change 0 + 1 < 2 ^ 64; decide) h2pow⟩, trivial⟩,
        Nat.two_pow_pos w, trivial⟩
    · dsimp only [restBaseE, zero32E, initChainAE, sessPureOp, Expr.eval, Sat, listCap, natCap]
      refine ⟨⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩, trivial, ⟨Nat.zero_le _, fun _ h => by cases h⟩,
        ⟨⟨by simp only [List.length_singleton]; decide, ?_⟩, Nat.zero_le _, fun _ h => by cases h⟩,
        Nat.zero_le _, trivial⟩
      · change (BitCodec.encode (0 : BitVec 32)).length ≤ 32; rw [encode_bv_length]
      · change (BitCodec.encode (0 : BitVec 32)).length ≤ 32; rw [encode_bv_length]
      · intro c hc
        rcases List.mem_singleton.mp hc with rfl
        exact ⟨trivial, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩
    · have h1 := pureOp_siteD1600_le hw64 qc (.u32Lit 0) ()
      have hc1 : (atomicPureOps ℓ Pt).cost (.u32Lit 0) = 1 := rfl
      have hio1 : (atomicPureOps ℓ Pt).ioW (.u32Lit 0) () = 2 := rfl
      rw [hc1, hio1] at h1
      have heq_w : exprWork (spqrSiteD1600 (w := w) (by omega) qc).f restBaseE ρ =
          (0 + (spqrSiteD1600 (w := w) (by omega) qc).f (.inl (.inl (.inl (.inl (.u32Lit 0))))) () +
           (0 + (spqrSiteD1600 (w := w) (by omega) qc).f (.inl (.inl (.inl (.inl (.u32Lit 0))))) ())) +
          (0 + (0 + ((0 + ((0 + (0 + (0 + 0))) + 0) + 0) + (0 + 0)))) := by
        dsimp only [restBaseE, zero32E, initChainAE, sessPureOp]
        generalize (spqrSiteD1600 (w := w) (by omega) qc).f = wf
        rfl
      rw [heq_w]
      have hc20 : 1600 * (1 + 2) + 1600 * (1 + 2) ≤ (2 : ℕ) ^ 20 := by norm_num
      linarith
  have hBaseE := liftSessReE_pair_sessOK hMir (liftSessReE_pair_sessOK hpqAB hRestBase)
  let restFullE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, BV256, .unit]
      (.prod (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (.prod (.list (sentEntryT ℓ Pt)) (.list (snapT ℓ Pt)))) :=
    .pair (.pair keptUnknownE keptUnknownE) (.pair .nil .nil)
  have hRestFull : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) restFullE)
      (fun _ r =>
        Sat (aEnc ℓ Pt)
          (.prod (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (.prod (.list (sentEntryT ℓ Pt)) (.list (snapT ℓ Pt))))
          ((keptShp q 0, keptShp q 0), ((listCap q 0, (honestFig8CtShp ℓ (natCap 0), ((1, 256), natCap 0))),
            (listCap q 0, ((), (natCap 0, (2 ^ 25, 2 ^ 25)))))) r ∧
          r.2.2 = [])
      0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun _ _ _ => ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial, trivial⟩)
      (fun _ _ _ => ⟨?_, rfl⟩)
      (fun _ _ _ => le_rfl)
    refine ⟨⟨⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ h => by cases h⟩,
      ⟨Nat.zero_le _, fun _ h => by cases h⟩⟩
  have hBodySim : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ' : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ')) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ'))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.pair (.pair initSimMirE
            (.pair (.pair (sessSpqrKemOp .spqrV1InitOp (.pair (.bool true) (.var .zero)))
                (sessSpqrKemOp .spqrV1InitOp (.pair (.bool false) (.var .zero))))
              restBaseE))
          restFullE))
      (fun _ s => Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q 0) s ∧ s.2.2.2 = [])
      (4 * 10 ^ 9 + 2 ^ 20) :=
    (liftSessReE_pair_sessOK hBaseE hRestFull).conseq (fun _ hp => hp) (fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
      (by norm_num)
  exact (liftSessReE_letE_sessOK
    (Qb := fun _ s => Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q 0) s ∧ s.2.2.2 = [])
    hVar hBodySim).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

private theorem initKemTrackAtomicE_f8_sessOK {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (capTag : SMTag → ℕ)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) .v0))
      (fun _ tr => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q 0) tr)
      (6 * 10 ^ 9) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  have hVar : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.var .zero))
      (fun _ k => Sat (aEnc ℓ Pt) BV256 (1, 256) k) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with (_ | ⟨k, _⟩); exact hp)
      (fun _ _ _ => le_rfl)
  dsimp only [initKemTrackAtomicE, eLet, Expr.v0]
  have hv1A : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) true (.var .zero)))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) pqShp y) (25 * 10 ^ 8 + 2 ^ 20) :=
    (initV1BraidSt_poly_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam A qc
      (f8QuerySuite_toPolyPrim hPt hSuite) (Γ := [BV256, .unit]) true).conseq
      (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl
  have hv1B : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) false (.var .zero)))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) pqShp y) (25 * 10 ^ 8 + 2 ^ 20) :=
    (initV1BraidSt_poly_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam A qc
      (f8QuerySuite_toPolyPrim hPt hSuite) (Γ := [BV256, .unit]) false).conseq
      (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl
  have hv1AB := liftSessReE_pair_sessOK hv1A hv1B
  let e1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, BV256, .unit] _ :=
    sessPureOp (.u64Lit 1#64) .unit
  have he1 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) e1E)
      (fun _ u => Sat (aEnc ℓ Pt) U64 (1, 64) u) (2 ^ 20) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun _ _ _ => ?_) (fun _ _ _ => ?_) (fun ρ _ _ => ?_)
    · have hm64 : 16 * w * ((atomicPureOps ℓ Pt).ioW (.u64Lit 1#64) () + 1) < 2 ^ 64 := by
        have : (atomicPureOps ℓ Pt).ioW (.u64Lit 1#64) () = 2 := rfl
        rw [this]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 16 hw192)) (by norm_num)
      have hv64 : ValFitsW w (aEnc ℓ Pt) U64 1#64 :=
        lt_of_lt_of_le (by show (BitCodec.encode (1#64)).length < 2 ^ 64; rw [encode_bv_length]; norm_num) h2pow
      exact ⟨trivial, hv64, lt_of_lt_of_le hm64 h2pow⟩
    · exact ⟨le_rfl, by change (BitCodec.encode (1#64)).length ≤ 64; rw [encode_bv_length]⟩
    · have h1 := exprWork_pureOp_step hw64 qc (.u64Lit 1#64) .unit ρ
      have hc1 : (atomicPureOps ℓ Pt).cost (.u64Lit 1#64) = 2 := rfl
      have hio1 : (atomicPureOps ℓ Pt).ioW (.u64Lit 1#64)
          ((Expr.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _).eval ρ) =
          2 := rfl
      have hw0_u : exprWork (spqrSiteD1600 (w := w) (by omega) qc).f
          (Expr.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _) ρ = 0 := rfl
      rw [hw0_u, hc1, hio1] at h1
      dsimp only [e1E]
      exact h1.trans (by norm_num)
  let c0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, BV256, .unit]
      (kemCoinsT ℓ Pt) := .inl .unit
  have hc0 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) c0E)
      (fun _ c => Sat (aEnc ℓ Pt) (kemCoinsT ℓ Pt)
        ((), ((2, 512), ((2, 512), (1, 256)))) c) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
  let restTrE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, BV256, .unit]
      (.prod (.list (kemSentEntryT ℓ Pt)) (.prod (.prod (.tbl .nat) (.tbl .nat)) (.opt (.prod BV512 BV256)))) :=
    .pair .nil (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0))) .none)
  have hRestTr : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, BV256, .unit] =>
        Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) restTrE)
      (fun _ r =>
        Sat (aEnc ℓ Pt) _
          ((listCap q 0, (((1, 64), pqShp), (1, 32))),
           ((natCap 0, natCap 0), ((2, 512), (1, 256)))) r) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun _ _ _ => ⟨trivial, ⟨Nat.two_pow_pos w, Nat.two_pow_pos w⟩, trivial⟩)
      (fun _ _ _ => ⟨⟨Nat.zero_le _, fun _ h => by cases h⟩,
        ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, trivial⟩)
      (fun _ _ _ => le_rfl)
  have hBody := liftSessReE_pair_sessOK he1 (liftSessReE_pair_sessOK hc0 (liftSessReE_pair_sessOK hv1AB hRestTr))
  exact (liftSessReE_letE_sessOK (Qb := fun _ tr => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q 0) tr)
    hVar hBody).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

/-- **`SessOK` certificate for `simFig8HaltedInitC`** (`xInit ≤ outerSessXI ℓ`,
establishing `F8Reach ℓ q q v.2`). -/
theorem simFig8InitHaltedC_sessOK {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (capTag : SMTag → ℕ)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) (fun _ => True)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (simFig8HaltedInitC C K Dh encPt encT decT lam))
      (fun _ v => F8Reach ℓ q q v.2)
      (outerSessXI ℓ) := by
  dsimp only [simFig8HaltedInitC]
  rw [liftSessReC_bind]
  have hDraw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) (fun _ : Env [.unit] => True)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (Comp.sample (I := fig8SmIface ℓ Pt) (.base .bv256) .unit))
      (fun _ k => Sat (aEnc ℓ Pt) BV256 (1, 256) k)
      16 :=
    liftSessReC_draw256_f8_sessOK hw64 C K Dh encPt encT decT lam A qc
  have hSimC := initSimCAtomicE_f8_sessOK (q := q) hw64 hw192 hPt hℓ C K Dh encPt encT decT lam capTag A qc hSuite
  have hTr := initKemTrackAtomicE_f8_sessOK (q := q) hw64 hw192 hPt hℓ C K Dh encPt encT decT lam
    capTag A qc hSuite
  have hUnit : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.unit : Expr _ [BV256, .unit] .unit))
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
  refine (SessOK.bind hDraw ((liftSessReE_pair_sessOK hUnit (liftSessReE_pair_sessOK hSimC hTr)).conseq
      (fun _ hp => hp.2)
      (fun _ v _ hpost => ?_)
      le_rfl)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) ?_
  · have hsub0 : q - q = 0 := Nat.sub_self q
    dsimp only [F8Reach]
    rw [hsub0]
    refine ⟨⟨hpost.2.1.1, hpost.2.2⟩, ?_⟩
    change RawSnapsWF v.2.1.2.2.2
    rw [hpost.2.1.2]
    intro _ hm; cases hm
  · dsimp only [outerSessXI]
    exact (by
      norm_num :
      16 + (0 + ((4 * 10 ^ 9 + 2 ^ 20) + 6 * 10 ^ 9)) ≤ 2 ^ 36).trans
      (Nat.le_add_left (2 ^ 36) (2 ^ 20 * ℓ))

/-- **`SessOK` certificate for `simFig8HaltedFinishC`** (`xFin ≤ outerSessXF`). -/
theorem simFig8FinishHaltedC_sessOK {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) {hw0 : 0 < w}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) (fun ρ => F8Reach ℓ q k (envHd ρ))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedFinishC C K Dh encPt encT decT lam))
      (fun _ _ => True)
      outerSessXF :=
  SessOK.ret A (spqrSiteD1600 (w := w) hw0 qc)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _)

end StaticAndInitFinish

end Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase
