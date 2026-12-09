/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfHaltedT, dfRecvArgTH, dfRecvHookC, smRRecvPackEH, wkTop1CompH, findRevHonestIdxE, and kemOnDeliverPostAtomicE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import fig8DFAnsCap and sessQueryMaxF8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess and RAMWordWindow appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import DFReach, L_inj, and liftSessReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe -- proof-setup: allow-public-import HonestSerLeDF appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import dfChalAnsA_opCap and sessOpAnsCap appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Challenger Query-Domain Fit (`compQFit`) for `simDeliverForge` Receive & `.df` Probe Arms (`OuterDFSimQFitDFRecv`)

**Not trusted** (`Computational/Proofs/` only, `0` bytes changed in `Computational/Specifications/`,
`std3` kernel axioms only, `0` option raises, `0` `ramWireMax`).

Proves challenger query-domain fit
(`compQFit A (sessChalQDom … (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)) …`) for the halted
`simDeliverForge` receive / `.df`-probe arm (`Deliver` `.dl`, `Inject` `.ij`, and `DeliverForge`
probe `.df` in `dfStepHaltedC`) under `HonestSerLeDF` and `9 * w.length + 1 ≤ n` for `#22`
(`BankedSessionSpecs` / `OuterDFSimQueryDom`), together with 4 closed `0`-hypothesis non-vacuous
`X25519Pt` Regime A / Regime B witnesses:

1. **§1 Static `.query`-Freedom, Zero-Unfolding Casts, & `liftSessReC` `compQFit` Combinators**:
   * Discharges `.query`-free subtrees (`parseRecvAtomicC`, `fwdEvalCKSC`, `fwdOnAcceptC`) and
     lifted expressions (`liftSessReE`) via `OuterDFSimQFitLift.compQFit_liftSessReC_of_queriesIn`
     with zero-unfolding interface/width-proof transport (`queriesIn_to_withAtomicSmp_df`,
     `parseRecv_df_lift_eq`, `sessOK_hw_transport`).
   * Provides `compQFit_renameM`, `liftSessReC_ite_qfit_uncond`, `liftSessReC_caseOpt_qfit`,
     `wkTop1CompH_qfit`, and `singletonWk_renComp_qfit`.
2. **§2 Challenger Query Encoding Bounds (`qd_dl_ij_df_of_wireFig8CtShp`, `qd_df_probe_of_wireFig8CtShp`)**:
   * Bounds `.dl` / `.ij` query encodings by `9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n` and `.df`
     two-ciphertext probe encodings by `18 * W_cap + 2800 ≤ sessQueryMaxF8 ℓ n` under
     `9 * W_cap + 1 ≤ n` (`0` `ramWireMax`).
3. **§3 Tight Ciphertext-Length Lemmas & Receive Subtree `compQFit` Walk (`dfStepHaltedC_recv_qfit`)**:
   * `fwdHonestCE_ser_le` (tightens honest lookup `c0` from `L_honest ℓ` to `w.length ≤ W_cap` via
     `HonestSerLeBase` + `bytesEq 32 32`),
   * `sameWireFig8AtomicE_ser_eq_sessOK` (extracts `c0.2.2.1.1 = c'.2.2.1.1` on `.findB` hit inside
     `fwdProbeC`, tightening `ex`-matched `c0` to `W_cap`),
   * `fwdProbeC_qfit` → `fwdResyncC_qfit` + `fwdAnswerC_qfit` → `fwdEvictC_qfit` + `fwdHookC_qfit`
     → `fwdRecvSameC_qfit` + `fwdRecvNewC_qfit` → `fwdRecvDispatchC_qfit_of_branches`
     → `dfRecvHookC_qfit` → `dfStepHaltedC_recv_qfit`.
4. **§4 Four Closed `0`-Hypothesis Non-Vacuous `X25519Pt` Regime A / Regime B Witnesses**:
   * `outerDFSimQFitDFRecv_witness_regimeA_w64` (`w = 64, n = 2 ^ 20, ℓ = 1024, qep = 142, q = 138`),
   * `outerDFSimQFitDFRecv_witness_regimeA_lmax` (`w = 64, n = 2 ^ 20, ℓ = 999999, qep = 142, q = 138`),
   * `outerDFSimQFitDFRecv_witness_regimeB_w192_n130` (`w = 192, n = 2 ^ 130, ℓ = 1024, qep = 2 ^ 30 + 4, q = 2 ^ 30`),
   * `outerDFSimQFitDFRecv_witness_regimeB_lmax` (`w = 192, n = 2 ^ 130, ℓ = 999999, qep = 2 ^ 30 + 4, q = 2 ^ 30`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFRecv

open OracleComp OracleSpec
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.SM (pGet)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
  spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.Abstract (sessionWireMin)
open CryptoVerification.E2E.RAM (Fig8DFG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ramQueryIOK ramTime ramTime0
  ramTimeK)
open _root_.ReductionDsl (AtomicPureOp B BV256 Comp Env Expr GhostStT Iface Ops PK PlainT PtT
  SMTagDF Sig Ty U64 Var atomicPureOps atomicSessionOps atomicSig bits e2eSessionCodec fig8CtT
  fig8HdrT fig8SmIfaceDF lctT liftRen smQT smRT wireSaltCtT)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (emptyE2EIface liftCompEmpty
  renComp spqrRecvAtomicC wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT dfRecvArgTH
  smRRecvPackEH wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfFwdEvictInT
  dfFwdInT dfRecvInT dfRecvNewInT dfRecvOutT dfRecvSameInT dfStepT fwdAnswerC fwdEvalCKSC
  fwdEvictC fwdHonestCE fwdHookC fwdMkCE fwdOnAcceptC fwdProbeC fwdRecvDispatchC fwdRecvNewC
  fwdRecvSameC fwdResyncC fwdScAmbE singletonWk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  kDecOutT knownSeedBAtomicFastC knownSeedDecryptAtomicFastC parseOutT parseRecvAtomicC
  parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (sameWireFig8AtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT simBaseT
  simFullT simMirT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (bits_le_of_lt_pow eLet
  eraseFirstNatC findChainIdxE getChainDE ghostAcceptC mEpoch modifyChainAcceptC sOpPure scBase
  ssChains ssHonest ssMir ssPq)
open Computational.Proofs.ReductionDsl.Fig8Atomic (opPure)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij liftC qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmDFChalPrefix fig8SmDFChalSer
  fig8SmDFChalSer_bits_inr fig8SmDFDom_tyFlat prefixedFlatSer_bits regQ_ge13 tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_bytes_of_le)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8DFToQ fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCodeAll_tight)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  dfCryptoQuerySuite_opCap parseRecvAtomicC_pw_sessOK pq_len_le_3600000_of_sat_pqShp
  regimeB_ramWidthOK_w192_n2pow130)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF
  dfSessQueryCodeAll_tight_XQ_le_of_sat honestFig8CtShp layEnc_len_le_tyDomBits listCap natCap
  outerPrimCap outerSessXS spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite DFReach
  dfReach_valFitsW liftSessReE_fst_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK
  liftSessReE_snd_sessOK pureOp_siteD1600_le sessOpAnsCapLocal sessOpOfBaseTagLocal)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_ite_qFree liftSessReC_query_qFree liftSessReC_renameM
  liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv (fwdScAmbE_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (exprFitsW_of_noGrowE exprWork_of_noOpE fits_of_le_outerSessXS len_le_of_sat_bytes32 liftSessReE_and_sessOK liftSessReE_findB_sessOK natCap_mono noGrowE noOpE noOpE_of_noGrowE qFree_of_noOpE renComp_eq_renameM sat_bv256 sat_bytes32_of_len_le sat_optPt sat_u32 sat_u64 wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv (bytesEq_honest_ioFits bytesEq_honest_work_le findChainIdxE_sessOK getChainDE_sessOK ghostChainShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase (dfStepShp findRevHonestIdxE_df_sessOK fwdHonestCE_df_sessOK fwdMkCE_pred_sessOK noGrow_sessOK optPtEqAtomicE_df_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeBase HonestSerLeDF
  honestSerLe_mem honestSerLe_nil)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift (CQF cap_dl_ij_of_wireLen
  compQFit_congr compQFit_liftSessReC_of_queriesIn compQFit_renameM dropSamplePtC_eq_loc
  dropSamplePtC_renameM_loc env_liftRen liftSessReC_bind_qfit liftSessReC_bind_sessOK_qfit
  liftSessReC_bind_uncond_qfit liftSessReC_caseOpt_qFree_qfit liftSessReC_caseOpt_qfit
  liftSessReC_ite_qfit_uncond liftSessReC_qfit_of_queriesIn_false liftSessReC_ret_bind_qFree_qfit
  liftSessReE_qfit noSamp_renameM_loc queriesIn_false_candFinishIterC
  queriesIn_false_chainSeedIterC queriesIn_false_ghostAcceptC
  queriesIn_false_knownSeedDecryptAtomicFastC queriesIn_false_liftCompEmpty
  queriesIn_false_modifyChainAcceptC queriesIn_false_parseRecvAtomicC queriesIn_false_renComp
  queriesIn_false_spqrRecvAtomicC reSampC_renameM_loc sessOK_qFree_with_eq wkTop1CompH_qfit)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  sessAnsPred_opCap sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)

/-! ## §1. Static `.query`-Freedom, Zero-Unfolding Casts, & `liftSessReC` `compQFit` Combinators -/

section Combinators

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {S : Sig}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfQd" => sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt)
local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem fits64 {n : ℕ} (hw64 : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw64)

private theorem sessOK_hw_transport {Bcost : ℕ} {hw1 hw0 : 0 < w}
    {A : AnsPred (reSampI sBaseI (sReFn hw0))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    {e : Expr aSessOps Γ t} (h : SOKw A (WD16 hw1 qc) P (lReE hw1 e) Q Bcost) :
    SOKw A (WD16 hw0 qc) P (lReE hw0 e) Q Bcost := by
  cases Subsingleton.elim hw1 hw0; exact h

private theorem dfQuerySuite_hw_transport [Inhabited Pt] {hw0 hw1 : 0 < w} {capTag : SMTagDF → ℕ}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {qc : QueryCode dfBaseI}
    (h : DFQuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc) :
    DFQuerySuite C K Dh encPt encT decT lam w hw1 capTag A qc := by
  cases Subsingleton.elim hw0 hw1; exact h

private theorem cryptoQuerySuite_hw_transport {hw0 hw1 : 0 < w}
    {A : AnsPred (reSampI sBaseI (sReFn hw0))} {qc : QueryCode sBaseI}
    (h : CryptoQuerySuite C K Dh encPt encT decT lam I w hw0 A qc) :
    CryptoQuerySuite C K Dh encPt encT decT lam I w hw1 A qc := by
  cases Subsingleton.elim hw0 hw1; exact h

private theorem pGet_eval {O : Ops S} {Γ : List (Ty S)} {a : Ty S}
    (mE : Expr O Γ (.prod a a)) (qE : Expr O Γ .bool) (ρ : Env Γ) :
    (pGet mE qE).eval ρ = if qE.eval ρ = true then (mE.eval ρ).2 else (mE.eval ρ).1 := rfl

private theorem noGrowE_pair {O : Ops S} {Γ : List (Ty S)} {a b : Ty S}
    {x : Expr O Γ a} {y : Expr O Γ b} (hx : noGrowE x = true) (hy : noGrowE y = true) :
    noGrowE (.pair x y) = true := by
  change (noGrowE x && noGrowE y) = true; rw [hx, hy]; rfl

private theorem liftSessReC_df_qfit_of_queriesIn_false {N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) {Γ : List (Ty sSig)} {t : Ty sSig}
    (cm : Comp aSessOps (fig8SmIfaceDF ℓ Pt) Γ t)
    (hno : QueriesIn (I := fig8SmIfaceDF ℓ Pt) (fun _ => False) cm) (ρ : Env Γ) :
    CQF A (dfQd N) (lDFC hw0 cm) ρ :=
  ⟨liftSessReC_qfit_of_queriesIn_false (fig8SmDFWireBij ℓ Pt) A cm hno ρ⟩

private theorem liftSessReE_df_qfit {N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) {Γ : List (Ty sSig)} {t : Ty sSig}
    (e : Expr aSessOps Γ t) (ρ : Env Γ) :
    CQF A (dfQd N) (lDFC hw0 (Comp.ret (I := fig8SmIfaceDF ℓ Pt) e)) ρ :=
  ⟨compQFit_congr (congrArg (lDFC hw0) (rfl : (Comp.ret (I := fig8SmIfaceDF ℓ Pt) e : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) = Comp.ret e))
    (liftSessReE_qfit (fig8SmDFWireBij ℓ Pt) A e ρ)⟩

private theorem liftSessReC_df_bind_uncond_qfit {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {Γ : List (Ty sSig)} {a t : Ty sSig}
    {c : Comp aSessOps (fig8SmIfaceDF ℓ Pt) Γ a} {k : Comp aSessOps (fig8SmIfaceDF ℓ Pt) (a :: Γ) t} {ρ : Env Γ}
    (hc : CQF A (dfQd N) (lDFC hw0 c) ρ) (hk : ∀ x : a.denote, CQF A (dfQd N) (lDFC hw0 k) (.cons x ρ)) :
    CQF A (dfQd N) (lDFC hw0 (Comp.bind (I := fig8SmIfaceDF ℓ Pt) c k)) ρ :=
  ⟨compQFit_congr (congrArg (lDFC hw0) (rfl : (Comp.bind (I := fig8SmIfaceDF ℓ Pt) c k : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) = Comp.bind c k))
    (liftSessReC_bind_uncond_qfit (fig8SmDFWireBij ℓ Pt) hc.out (fun x => (hk x).out))⟩

private theorem liftSessReC_df_bind_sessOK_qfit {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {WD : SiteD aSessOps (reSampI dfBaseI (dfReFn hw0))}
    {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Bc : ℕ}
    {c : Comp aSessOps (fig8SmIfaceDF ℓ Pt) Γ a} {k : Comp aSessOps (fig8SmIfaceDF ℓ Pt) (a :: Γ) t}
    (hc_ok : SOKw A WD P (lDFC hw0 c) Qa Bc) {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ)
    (hc_qf : CQF A (dfQd N) (lDFC hw0 c) ρ)
    (hk : ∀ x : a.denote, Qa ρ x → ValFitsW w sEnc a x → CQF A (dfQd N) (lDFC hw0 k) (.cons x ρ)) :
    CQF A (dfQd N) (lDFC hw0 (Comp.bind (I := fig8SmIfaceDF ℓ Pt) c k)) ρ :=
  ⟨compQFit_congr (congrArg (lDFC hw0) (rfl : (Comp.bind (I := fig8SmIfaceDF ℓ Pt) c k : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) = Comp.bind c k))
    (liftSessReC_bind_sessOK_qfit (fig8SmDFWireBij ℓ Pt) hc_ok hp hρ hc_qf.out (fun x hq hv => (hk x hq hv).out))⟩

private theorem liftSessReC_df_bind_ret_sessOK_qfit {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {WD : SiteD aSessOps (reSampI dfBaseI (dfReFn hw0))}
    {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Bc : ℕ}
    {e : Expr aSessOps Γ a} {k : Comp aSessOps (fig8SmIfaceDF ℓ Pt) (a :: Γ) t}
    (he_ok : SOKw A WD P (lDFE hw0 e) Qa Bc) {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ)
    (hk : ∀ x : a.denote, Qa ρ x → ValFitsW w sEnc a x → CQF A (dfQd N) (lDFC hw0 k) (.cons x ρ)) :
    CQF A (dfQd N) (lDFC hw0 (Comp.bind (I := fig8SmIfaceDF ℓ Pt) (Comp.ret (I := fig8SmIfaceDF ℓ Pt) e) k)) ρ := by
  have hret : lDFC hw0 (Comp.ret (I := fig8SmIfaceDF ℓ Pt) e) = lDFE hw0 e :=
    congrArg (lDFC hw0) (rfl : (Comp.ret (I := fig8SmIfaceDF ℓ Pt) e : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ a) = Comp.ret (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) e)
  exact liftSessReC_df_bind_sessOK_qfit (hret.symm ▸ he_ok) hp hρ (liftSessReE_df_qfit A e ρ) hk

private theorem liftSessReC_df_ret_bind_qFree_qfit {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {Γ : List (Ty sSig)} {a t : Ty sSig}
    {e : Expr aSessOps Γ a} {k : Comp aSessOps (fig8SmIfaceDF ℓ Pt) (a :: Γ) t}
    (hqf : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) e = true) {ρ : Env Γ}
    (hk : CQF A (dfQd N) (lDFC hw0 k) (.cons (e.eval ρ) ρ)) :
    CQF A (dfQd N) (lDFC hw0 (Comp.bind (I := fig8SmIfaceDF ℓ Pt) (Comp.ret (I := fig8SmIfaceDF ℓ Pt) e) k)) ρ :=
  ⟨compQFit_congr (congrArg (lDFC hw0) (rfl : (Comp.bind (I := fig8SmIfaceDF ℓ Pt) (Comp.ret (I := fig8SmIfaceDF ℓ Pt) e) k : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) = Comp.bind (Comp.ret e) k))
    (liftSessReC_ret_bind_qFree_qfit (fig8SmDFWireBij ℓ Pt) hqf hk.out)⟩

private theorem liftSessReC_df_caseOpt_qFree_qfit {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {Γ : List (Ty sSig)} {a t : Ty sSig}
    {e : Expr aSessOps Γ (.opt a)} {n : Comp aSessOps (fig8SmIfaceDF ℓ Pt) Γ t}
    {s : Comp aSessOps (fig8SmIfaceDF ℓ Pt) (a :: Γ) t}
    (hqf : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) e = true) {ρ : Env Γ}
    (hn : e.eval ρ = none → CQF A (dfQd N) (lDFC hw0 n) ρ)
    (hs : ∀ x, e.eval ρ = some x → CQF A (dfQd N) (lDFC hw0 s) (.cons x ρ)) :
    CQF A (dfQd N) (lDFC hw0 (Comp.caseOpt (I := fig8SmIfaceDF ℓ Pt) e n s)) ρ :=
  ⟨compQFit_congr (congrArg (lDFC hw0) (rfl : (Comp.caseOpt (I := fig8SmIfaceDF ℓ Pt) e n s : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) = Comp.caseOpt e n s))
    (liftSessReC_caseOpt_qFree_qfit (fig8SmDFWireBij ℓ Pt) hqf (fun h => (hn h).out) (fun x h => (hs x h).out))⟩

private theorem liftSessReC_df_ite_qfit_uncond {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {Γ : List (Ty sSig)} {t : Ty sSig}
    {b : Expr aSessOps Γ .bool} {c d : Comp aSessOps (fig8SmIfaceDF ℓ Pt) Γ t} {ρ : Env Γ}
    (hc : CQF A (dfQd N) (lDFC hw0 c) ρ) (hd : CQF A (dfQd N) (lDFC hw0 d) ρ) :
    CQF A (dfQd N) (lDFC hw0 (Comp.ite (I := fig8SmIfaceDF ℓ Pt) b c d)) ρ :=
  ⟨compQFit_congr (congrArg (lDFC hw0) (rfl : (Comp.ite (I := fig8SmIfaceDF ℓ Pt) b c d : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) = Comp.ite b c d))
    (liftSessReC_ite_qfit_uncond (fig8SmDFWireBij ℓ Pt) hc.out hd.out)⟩

private theorem liftSessReC_df_caseOpt_qfit {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {WD : SiteD aSessOps (reSampI dfBaseI (dfReFn hw0))}
    {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr aSessOps Γ (.opt a)} {n : Comp aSessOps (fig8SmIfaceDF ℓ Pt) Γ t}
    {s : Comp aSessOps (fig8SmIfaceDF ℓ Pt) (a :: Γ) t} {Qa : Env Γ → a.denote → Prop} {Be : ℕ}
    (he : SOKw A WD P (lDFE hw0 e) (fun ρ y => ∀ x, y = some x → Qa ρ x) Be)
    (hn : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → CQF A (dfQd N) (lDFC hw0 n) ρ)
    (hs : ∀ ρ', P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ') → EnvFitsW w sEnc ρ' → CQF A (dfQd N) (lDFC hw0 s) ρ')
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    CQF A (dfQd N) (lDFC hw0 (Comp.caseOpt (I := fig8SmIfaceDF ℓ Pt) e n s)) ρ :=
  ⟨compQFit_congr (congrArg (lDFC hw0) (rfl : (Comp.caseOpt (I := fig8SmIfaceDF ℓ Pt) e n s : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) = Comp.caseOpt e n s))
    (liftSessReC_caseOpt_qfit (fig8SmDFWireBij ℓ Pt) he (fun ρ hp hρ => (hn ρ hp hρ).out) (fun ρ' hp' hρ' => (hs ρ' hp' hρ').out) hp hρ)⟩

private theorem wkTop1CompH_df_on_withAtomicSmp_qfit {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {WD : SiteD aSessOps (reSampI dfBaseI (dfReFn hw0))}
    {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop} {Pa : a.denote → Prop} {Barg : ℕ}
    {c : Comp aSessOps (fig8SmIfaceDF ℓ Pt) [a] t} {argE : Expr aSessOps Γ a}
    (harg : SOKw A WD P (lDFE hw0 argE) (fun _ va => Pa va) Barg)
    (hc : ∀ ρ₀ : Env [a], Pa (envHd ρ₀) → EnvFitsW w sEnc ρ₀ → CQF A (dfQd N) (lDFC hw0 c) ρ₀)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    compQFit A (dfQd N) (lDFC hw0 (.bind (.ret argE) (wkTop1CompH c))) ρ :=
  compQFit_congr (congrArg (fun wkc => lDFC hw0 (.bind (.ret argE) wkc))
      (rfl : (wkTop1CompH (Γ := Γ) c : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (a :: Γ) t) = wkTop1CompH (Γ := Γ) (c : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) [a] t)))
    (wkTop1CompH_qfit (fig8SmDFWireBij ℓ Pt) harg (fun ρ₀ hpa hρ₀ => (hc ρ₀ hpa hρ₀).out) hp hρ)

private theorem singletonWk_renComp_df_qfit {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {WD : SiteD aSessOps (reSampI dfBaseI (dfReFn hw0))}
    {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop} {Pa : a.denote → Prop} {Barg : ℕ}
    {c : Comp aSessOps (fig8SmIfaceDF ℓ Pt) [a] t} {argE : Expr aSessOps Γ a}
    (harg : SOKw A WD P (lDFE hw0 argE) (fun _ va => Pa va) Barg)
    (hc : ∀ ρ₀ : Env [a], Pa (envHd ρ₀) → EnvFitsW w sEnc ρ₀ → CQF A (dfQd N) (lDFC hw0 c) ρ₀)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    CQF A (dfQd N) (lDFC hw0 (Comp.bind (I := fig8SmIfaceDF ℓ Pt) (Comp.ret (I := fig8SmIfaceDF ℓ Pt) argE) (renComp singletonWk c))) ρ := by
  let cW : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) [a] t := c
  have heq : renComp (Γ₂ := a :: Γ) singletonWk cW = wkTop1CompH cW := by
    rw [renComp_eq_renameM]; dsimp only [wkTop1CompH]; congr 1; funext u v; cases v with | zero => rfl | succ v' => exact nomatch v'
  exact ⟨compQFit_congr ((congrArg (lDFC hw0) (rfl : (Comp.bind (I := fig8SmIfaceDF ℓ Pt) (Comp.ret (I := fig8SmIfaceDF ℓ Pt) argE) (renComp singletonWk c) : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) = Comp.bind (Comp.ret argE) (renComp singletonWk cW))).trans
      (congrArg (fun rc => lDFC hw0 (.bind (.ret argE) rc)) heq))
    (wkTop1CompH_qfit (fig8SmDFWireBij ℓ Pt) harg (fun ρ₀ hpa hρ₀ => (hc ρ₀ hpa hρ₀).out) hp hρ)⟩

end AutoVars
end Combinators

section ChalQueryEncodingBound
section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sEnc" => aEnc ℓ Pt

private theorem qd_df_of_sat {N : ℕ} (g₀ : SMTagDF) (htag : ([true] ++ fig8SmDFChalPrefix g₀).length ≤ 24)
    (sh : Shp ((fig8SmIfaceDF ℓ Pt).dom g₀)) (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote)
    (hsat : SatE ((fig8SmIfaceDF ℓ Pt).dom g₀) sh x) (htb : 24 + tyDomBits ((fig8SmIfaceDF ℓ Pt).dom g₀) sh ≤ N) :
    sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (fig8SmDFWireBij ℓ Pt) N (.inr (.inr g₀)) x := by
  have hlay := layEnc_len_le_tyDomBits ((fig8SmIfaceDF ℓ Pt).dom g₀) (tyFlat_noTbl _ (fig8SmDFDom_tyFlat g₀)) sh x hsat
  have hb := fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x
  have hl : ((fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] g₀).bits x).length ≤
      24 + (layEnc sEnc (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).dom g₀) (tyFlat_noTbl _ (fig8SmDFDom_tyFlat g₀))) x).length := by
    rw [fig8SmDFChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
    exact Nat.add_le_add_right htag _
  have hinr : (BitCodec.encode (fig8DFToQ ℓ Pt g₀ x)).length ≤
      (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length := by
    change _ ≤ (true :: BitCodec.encode (fig8DFToQ ℓ Pt g₀ x)).length; simp only [List.length_cons]; omega
  dsimp only [sessChalQDom, fig8SmDFWireBij]; rw [← hb] at hinr
  exact ((hinr.trans hl).trans (Nat.add_le_add_left hlay 24)).trans htb

private theorem qd_dl_ij_df_of_wireFig8CtShp {W_cap nc N : ℕ} (hnc : nc < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N)
    {g₀ : SMTagDF} (hg : g₀ = .dl ∨ g₀ = .ij) (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote)
    (hx : match g₀, x with | .dl, (_, c) => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c | .ij, (_, c) => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c | _, _ => False) :
    sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (fig8SmDFWireBij ℓ Pt) N (.inr (.inr g₀)) x := by
  have hbnc : bits nc ≤ 62 := bits_le_of_lt_pow (by decide : 0 < 62) hnc
  rcases hg with rfl | rfl <;> exact qd_df_of_sat _ (by decide) ((), wireFig8CtShp W_cap nc) x ⟨trivial, hx⟩
    ((by dsimp only [fig8SmIfaceDF, fig8CtT, fig8HdrT, lctT, wireSaltCtT, wireFig8CtShp, wireBytesShp, PtT, B, U64, BV256, tyDomBits]; linarith : _ ≤ 9 * W_cap + 1400).trans hCap)

private theorem qd_df_probe_of_wireFig8CtShp {W_cap nc₁ nc₂ N : ℕ}
    (hnc₁ : nc₁ < 2 ^ 62) (hnc₂ : nc₂ < 2 ^ 62) (hCap : 18 * W_cap + 2800 ≤ N)
    (x : ((fig8SmIfaceDF ℓ Pt).dom .df).denote)
    (hx₁ : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc₁) x.2.1)
    (hx₂ : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc₂) x.2.2) :
    sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (fig8SmDFWireBij ℓ Pt) N (.inr (.inr .df)) x := by
  have hbnc₁ : bits nc₁ ≤ 62 := bits_le_of_lt_pow (by decide : 0 < 62) hnc₁
  have hbnc₂ : bits nc₂ ≤ 62 := bits_le_of_lt_pow (by decide : 0 < 62) hnc₂
  exact qd_df_of_sat .df (by decide) ((), (wireFig8CtShp W_cap nc₁, wireFig8CtShp W_cap nc₂)) x ⟨trivial, hx₁, hx₂⟩
    ((by dsimp only [fig8SmIfaceDF, fig8CtT, fig8HdrT, lctT, wireSaltCtT, wireFig8CtShp, wireBytesShp, PtT, B, U64, BV256, tyDomBits]; linarith : _ ≤ 18 * W_cap + 2800).trans hCap)

private theorem cap_df_probe_of_wireLen {n W_cap : ℕ} (h9 : 9 * W_cap + 1 ≤ n) :
    18 * W_cap + 2800 ≤ sessQueryMaxF8 ℓ n := by dsimp only [sessQueryMaxF8]; omega

end AutoVars
end ChalQueryEncodingBound

/-! ## §3. Tight Ciphertext-Length Lemmas & Receive Subtree `compQFit` Walk -/

section RecvSubtreeWalk

private theorem sessOpAnsCapLocal_eq (ℓ : ℕ) (o : SessOp) : sessOpAnsCapLocal ℓ o = sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _ <;> try (cases o <;> rfl)
  all_goals rfl

private theorem sessOpOfBaseTagLocal_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    sessOpOfBaseTagLocal g = sessOpOfBaseTag g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · rfl
  · rfl

private theorem dfQuerySuite_opCap_loc {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTagDF → ℕ) :
    DFQuerySuite (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 capTag
      (dfChalAnsA_opCap (ℓ := ℓ) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) where
  ans_at g x y hy := by
    rcases g with g₁ | (g₂ | g₀)
    · dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap] at hy
      cases h : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
      | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
      | some o => rw [h] at hy; exact le_trans hy (sessOpAnsCap_le_primCap ℓ o)
    · exact le_trans hy (sessOpAnsCap_le_primCap ℓ .samplePt)
    · exact hy
  xq_le g sh x hx := by
    have hcapEq : (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) =
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0) := by
      rw [sessOpOfBaseTagLocal_eq g]; cases sessOpOfBaseTag g with | none => rfl | some o => exact (sessOpAnsCapLocal_eq ℓ o).symm
    have hxqEq : (dfSessQueryCodeAll_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat).XQ g x =
        (dfSessQueryCodeAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0) capTag fig8CapNat).XQ g x := by
      change (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0)
          (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight w hw0 capTag fig8CapNat)).XQ g x =
        (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          (Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift.dfChalQC_tight w hw0 capTag fig8CapNat)).XQ g x
      rw [hcapEq]; rfl
    rw [hxqEq]; exact dfSessQueryCodeAll_tight_XQ_le_of_sat hw0 hw192 capTag g sh x hx

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {qep : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfQd" => sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem liftSessReC_df_query_qFree_qfit {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {Γ : List (Ty sSig)} {g₀ : SMTagDF}
    {e : Expr aSessOps Γ ((fig8SmIfaceDF ℓ Pt).dom g₀)}
    (hqf : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) e = true)
    {ρ : Env Γ} {v : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote} (hev : e.eval ρ = v) (hqd : dfQd N (.inr (.inr g₀)) v) :
    CQF A (dfQd N) (lDFC hw0 (Comp.query (I := fig8SmIfaceDF ℓ Pt) g₀ e)) ρ := by
  rw [← hev] at hqd
  have hqEq : (Comp.query (I := fig8SmIfaceDF ℓ Pt) g₀ e : Comp aSessOps (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ ((fig8SmIfaceDF ℓ Pt).cod g₀)) =
      Comp.query (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) g₀ e := rfl
  exact ⟨compQFit_congr ((congrArg (lDFC hw0) hqEq).trans
    (liftSessReC_query_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 g₀ e hqf)) hqd⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem fwdHonestCE_ser_le {Lq : ℕ} {Γ : List (Ty sSig)}
    {sE : Expr aSessOps Γ (simBaseT ℓ Pt)} {qBE : Expr aSessOps Γ .bool} {wE : Expr aSessOps Γ (B 32)}
    {ρ : Env Γ} {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hc0 : (fwdHonestCE C K Dh encPt encT decT lam Lq sE qBE wE).eval ρ = some c0)
    (hHon : HonestSerLeBase (ℓ := ℓ) (Pt := Pt) (sE.eval ρ)) : c0.2.2.1.1.length ≤ (wE.eval ρ).length := by
  dsimp only [fwdHonestCE, eLet, ssHonest, Expr.v0, Expr.v1, Expr.eval, Env.get] at hc0
  rcases hf : List.find? _ (List.take Lq ((Env.cons (t := .prod (simBaseT ℓ Pt) (.prod .bool (B 32)))
      (sE.eval ρ, (qBE.eval ρ, wE.eval ρ)) ρ).get Var.zero).1.2.2.2.2.1) with _ | wc
  · rw [hf] at hc0; exact nomatch hc0
  · rw [hf] at hc0; injection hc0 with hc0'; rw [← hc0']
    have hpred := List.find?_some hf
    exact honestSerLe_mem hHon (List.mem_of_mem_take (List.mem_of_find?_eq_some hf)) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpred).1)

private theorem addOne_sessOK {j : ℕ} {hw0 : 0 < w} (hw64 : 64 ≤ w) (hncFit : Fits w (natCap (j + 1)))
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {qc : QueryCode dfBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (epE : Expr aSessOps Γ .nat) (hng : noGrowE epE = true)
    (hle : ∀ ρ, P ρ → epE.eval ρ ≤ natCap j) :
    SOKw A (WD16 hw0 qc) P (lDFE hw0 (.add epE (.nat 1))) (fun _ ep => ep ≤ natCap (j + 1)) 0 := by
  have hncStep : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  have hnoAdd : noOpE (.add epE (.nat 1)) = true := by dsimp only [noOpE]; rw [noOpE_of_noGrowE epE hng]; rfl
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hnoAdd)]
  exact SessOK.ret A _
    (fun ρ hp _ => ⟨exprFitsW_of_noGrowE w sEnc epE hng ρ, fits64 hw64 (by norm_num), fits_mono ((Nat.add_le_add_right (hle ρ hp) 1).trans hncStep) hncFit⟩)
    (fun ρ hp _ => (Nat.add_le_add_right (hle ρ hp) 1).trans hncStep)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ (.add epE (.nat 1)) hnoAdd ρ))

private theorem sameWireFig8AtomicE_ser_eq_sessOK [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) {hw0 : 0 < w}
    (capTag : SMTagDF → ℕ) (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc)
    (W_cap : ℕ) (hWio : Fits w (100 * W_cap + 2 ^ 30)) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {c1 c2 : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))} (f1 : Env Γ → Bytes) (targetSer : Bytes)
    (hc1 : SOKw A (WD16 hw0 qc) P (lDFE hw0 c1) (fun ρ v => v.2.2.1.1.length ≤ L_honest ℓ ∧ v.2.2.1.1 = f1 ρ) 0)
    (hc2 : SOKw A (WD16 hw0 qc) P (lDFE hw0 c2) (fun _ v => v.2.2.1.1.length ≤ W_cap ∧ v.2.2.1.1 = targetSer) 0) :
    SOKw A (WD16 hw0 qc) P (lDFE hw0 (sameWireFig8AtomicE c1 c2)) (fun ρ b => b = true → f1 ρ = targetSer) (150 * ℓ + 2 ^ 28) := by
  let IDF := fig8SmIfaceDF ℓ Pt
  dsimp only [sameWireFig8AtomicE, opPure, eLet]
  let tTop := Ty.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ ((envHd ρ₁).1.2.2.1.1.length ≤ L_honest ℓ ∧ (envHd ρ₁).1.2.2.1.1 = f1 (envTl ρ₁)) ∧
      ((envHd ρ₁).2.2.2.1.1.length ≤ W_cap ∧ (envHd ρ₁).2.2.2.1.1 = targetSer)
  let xE : Expr aSessOps (tTop :: Γ) fig8CtT := .fst .v0
  let yE : Expr aSessOps (tTop :: Γ) fig8CtT := .snd .v0
  have hbytesEq : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam IDF hw0
        (sOpPure (.bytesEq 32 32) (.pair (.fst (.fst (.snd (.snd xE)))) (.fst (.fst (.snd (.snd yE)))))))
      (fun ρ₁ b => b = true → f1 (envTl ρ₁) = targetSer) (150 * ℓ + 2 ^ 27) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _
      (fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _⟩, _⟩); exact ⟨⟨trivial, trivial⟩, trivial, bytesEq_honest_ioFits Pt hw192 hℓ hWio hp₁.2.1.1 hp₁.2.2.1⟩)
      (fun ρ₁ hp₁ _ hb => by rcases ρ₁ with (_ | ⟨⟨c1v, c2v⟩, _⟩); rw [← hp₁.2.1.2, ← hp₁.2.2.2]; exact beq_iff_eq.mp hb)
      (fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _⟩, _⟩); rw [show (WD16 hw0 qc).f = (WD16 (by omega) qc).f by congr]; exact (Nat.zero_add _).trans_le (bytesEq_honest_work_le hw64 qc hp₁.2.1.1))
  have hu64Eq : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam IDF hw0
        (sOpPure .u64Eq (.pair (.snd (.fst (.snd (.snd xE)))) (.snd (.fst (.snd (.snd yE))))))) (fun _ _ => True) 10000 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, fits64 hw64 (by change opFitsK * w * (4 + 1) < 2 ^ 64; dsimp only [opFitsK]; omega)⟩) (fun _ _ _ => trivial)
      (fun ρ₁ _ _ => by rcases ρ₁ with (_ | ⟨⟨c1v, c2v⟩, _⟩); rw [show (WD16 hw0 qc).f = (WD16 (by omega) qc).f by congr]; exact (Nat.zero_add _).trans_le ((pureOp_siteD1600_le hw64 qc .u64Eq (c1v.2.2.1.2, c2v.2.2.1.2)).trans (by change 1600 * (2 + 4) ≤ 10000; norm_num)))
  have hbody := (liftSessReE_and_sessOK (noGrow_sessOK (P := P1) (Q := fun _ _ => True) (.eqN (.fst (.fst xE)) (.fst (.fst yE))) rfl (fun _ _ _ => trivial))
    (liftSessReE_and_sessOK (sessOK_hw_transport (hw0 := hw0) (optPtEqAtomicE_df_sessOK hw64 hw192 hPt hℓ capTag A qc (dfQuerySuite_hw_transport hSuite) (P := P1) (noGrow_sessOK (.snd (.fst xE)) rfl (fun _ _ _ => trivial)) (noGrow_sessOK (.snd (.fst yE)) rfl (fun _ _ _ => trivial))))
      (liftSessReE_and_sessOK (noGrow_sessOK (P := P1) (Q := fun _ _ => True) (.eqN (.fst (.snd xE)) (.fst (.snd yE))) rfl (fun _ _ _ => trivial))
        (liftSessReE_and_sessOK hbytesEq hu64Eq)))).conseq
    (Q' := fun ρ₁ b => b = true → f1 (envTl ρ₁) = targetSer) (fun _ h => h)
    (fun _ _ _ ⟨_, _, hv1, _, ⟨_, _, hv2, _, ⟨_, _, hv3, _, ⟨_, _, hv4, hb4, _⟩⟩⟩⟩ hb => by
      rw [hv1] at hb; have h1 := (Bool.and_eq_true_iff.mp hb).2; rw [hv2] at h1; have h2 := (Bool.and_eq_true_iff.mp h1).2
      rw [hv3] at h2; have h3 := (Bool.and_eq_true_iff.mp h2).2; rw [hv4] at h3; exact hb4 (Bool.and_eq_true_iff.mp h3).1) le_rfl
  exact (liftSessReE_letE_sessOK (Qb := fun ρ b => b = true → f1 ρ = targetSer) (liftSessReE_pair_sessOK hc1 hc2) hbody).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Replaces the serialized-prefix length cap `L` by `W_cap` inside `wireFig8CtShp` at symbolic `L`
(avoiding kernel reduction of `2 ^ 22` inside `L_honest ℓ`). -/
private theorem wireFig8CtShp_replace_ser {L W_cap nc : ℕ}
    {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (h : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp L nc) c0)
    (hlen : c0.2.2.1.1.length ≤ W_cap) :
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c0 := by
  rcases c0 with ⟨hdr, ep, ⟨bs, u64⟩, bv⟩
  obtain ⟨hhdr, hep, ⟨_, hu64⟩, hbv⟩ := h
  exact And.intro hhdr
    (And.intro hep (And.intro (And.intro (sat_bytes32_of_len_le (ℓ := ℓ) (Pt := Pt) hlen) hu64) hbv))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem wireFig8CtShp_of_honest_and_ser_le {W_cap nc : ℕ} {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (h : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) c0) (hlen : c0.2.2.1.1.length ≤ W_cap) :
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c0 :=
  wireFig8CtShp_replace_ser (L := L_honest ℓ) h hlen

private theorem fwdProbeC_qfit {W_cap Lq j N : ℕ} [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) {hw0 : 0 < w}
    (capTag : SMTagDF → ℕ) (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc)
    (hLq : Fits w Lq) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62) (hCapDf : 18 * W_cap + 2800 ≤ N)
    {Γ : List (Ty sSig)} (qBE : Expr aSessOps Γ .bool) (c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (exE : Expr aSessOps Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))) (hngQ : noGrowE qBE = true) (hngC : noGrowE c'E = true) (hngEx : noGrowE exE = true)
    {ρ : Env Γ} (hρ : EnvFitsW w sEnc ρ)
    (hc' : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (c'E.eval ρ))
    (hex : SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) (exE.eval ρ)) :
    CQF A (dfQd N) (lDFC hw0 (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE)) ρ := by
  let IDF := fig8SmIfaceDF ℓ Pt
  have hnc : natCap j < 2 ^ 62 := lt_of_le_of_lt (natCap_mono (Nat.le_succ j)) hnc1
  let tupT := Ty.prod .bool (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))))
  dsimp only [fwdProbeC]
  refine liftSessReC_df_bind_ret_sessOK_qfit (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := fun ρ' => ρ' = ρ)
    (Q := fun _ tv => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) tv.2.1 ∧
      SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) tv.2.2)
    (.pair qBE (.pair c'E exE)) (noGrowE_pair hngQ (noGrowE_pair hngC hngEx)) fun _ hp' _ => hp' ▸ ⟨hc', hex⟩)
    rfl hρ fun tv ⟨hc'v, hexv⟩ htvFit => ?_
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (envHd ρ₁).2.1 ∧
    (envHd ρ₁).2.1.2.2.1.1 = tv.2.1.2.2.1.1 ∧ SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) (envHd ρ₁).2.2
  have hfind := (liftSessReE_findB_sessOK Lq Lq hLq
    (noGrow_sessOK (P := P1) (.snd (.snd .v0)) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨List.length_take_le Lq _, fun c0 hc0 => hp₁.2.2.2 c0 (List.mem_of_mem_take hc0)⟩)
    (sameWireFig8AtomicE_ser_eq_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite W_cap hW100 (P := fun ρf => P1 (envTl ρf) ∧ SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρf))
      (c1 := .v0) (c2 := .fst (.snd .v1)) (fun ρf => (envHd ρf).2.2.1.1) tv.2.1.2.2.1.1
      (noGrow_sessOK _ rfl fun ρf hpf _ => by rcases ρf with (_ | ⟨_, _⟩); exact ⟨len_le_of_sat_bytes32 hpf.2.2.2.1.1, rfl⟩)
      (noGrow_sessOK _ rfl fun ρf hpf _ => by rcases ρf with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨len_le_of_sat_bytes32 hpf.1.1.2.2.1.1, hpf.1.2.1⟩))).conseq
    (B' := Lq * (150 * ℓ + 2 ^ 28)) (Q' := fun (_ : Env (tupT :: Γ)) res => ∀ c0, res = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0)
    (fun _ h => h) (fun _ _ _ h c0 hc0 => let ⟨hhon0, hserEq⟩ := h c0 hc0; wireFig8CtShp_of_honest_and_ser_le hhon0 (hserEq rfl ▸ len_le_of_sat_bytes32 hc'v.2.2.1.1)) (Nat.zero_add _).le
  refine liftSessReC_df_caseOpt_qfit hfind (fun ρ' _ _ => liftSessReE_df_qfit A _ ρ') (fun ρ₂ hp₂ _ => ?_) ⟨hc'v, rfl, hexv⟩ ⟨htvFit, hρ⟩
  rcases ρ₂ with (_ | ⟨c0, _ | ⟨⟨qBv, c'v', _⟩, _⟩⟩)
  exact liftSessReC_df_bind_uncond_qfit (liftSessReC_df_query_qFree_qfit rfl rfl (qd_df_probe_of_wireFig8CtShp hnc hnc1 hCapDf (qBv, (c0, c'v')) hp₂.2 hp₂.1.1)) (fun _ => liftSessReE_df_qfit A _ _)

private theorem fwdResyncC_qfit {W_cap Lq T j N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (idA idB : IdentityKey) (hnc : natCap j < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N)
    {Γ : List (Ty sSig)} (stE : Expr aSessOps Γ (dfStepT ℓ Pt)) (qBE : Expr aSessOps Γ .bool) (wE : Expr aSessOps Γ (B 32))
    (ci?E : Expr aSessOps Γ (.opt .nat)) (pkE : Expr aSessOps Γ PK) (pq'E : Expr aSessOps Γ (B 32))
    (cE : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (rE : Expr aSessOps Γ (.opt (kDecOutT ℓ Pt)))
    (hqfTup : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) (.pair stE (.pair qBE (.pair wE (.pair ci?E (.pair pkE (.pair pq'E (.pair cE rE))))))) = true)
    (ρ : Env Γ) (hc0 : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) (cE.eval ρ)) :
    CQF A (dfQd N) (lDFC hw0 (fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE)) ρ := by
  dsimp only [fwdResyncC]
  exact liftSessReC_df_ret_bind_qFree_qfit hqfTup
    (liftSessReC_df_caseOpt_qFree_qfit rfl (fun _ => liftSessReE_df_qfit A _ _) fun _ _ =>
      liftSessReC_df_bind_uncond_qfit
        (liftSessReC_df_query_qFree_qfit rfl rfl (qd_dl_ij_df_of_wireFig8CtShp hnc hCap (Or.inl rfl) (qBE.eval ρ, cE.eval ρ) hc0))
        fun _ => liftSessReC_df_qfit_of_queriesIn_false A _ (by
          dsimp only [QueriesIn]
          exact ⟨trivial, trivial, ⟨trivial, ⟨⟨queriesIn_false_ghostAcceptC (fig8SmIfaceDF ℓ Pt) _ _, trivial⟩,
            queriesIn_false_modifyChainAcceptC (fig8SmIfaceDF ℓ Pt) _ _ _⟩, trivial⟩, trivial⟩) _)

private theorem fwdAnswerC_qfit {W_cap Lq T j N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (idA idB : IdentityKey) (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N)
    {Γ : List (Ty sSig)} (stE : Expr aSessOps Γ (dfStepT ℓ Pt)) (qBE : Expr aSessOps Γ .bool) (wE : Expr aSessOps Γ (B 32))
    (isDelE : Expr aSessOps Γ .bool) (ci?E : Expr aSessOps Γ (.opt .nat)) (pkE : Expr aSessOps Γ PK)
    (pq'E : Expr aSessOps Γ (B 32)) (c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hqfTup : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E (.pair pkE (.pair pq'E c'E))))))) = true)
    (ρ : Env Γ) (hc' : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (c'E.eval ρ)) :
    CQF A (dfQd N) (lDFC hw0 (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E)) ρ := by
  dsimp only [fwdAnswerC]
  exact liftSessReC_df_ret_bind_qFree_qfit hqfTup
    (liftSessReC_df_bind_uncond_qfit
      (liftSessReC_df_ite_qfit_uncond
        (liftSessReC_df_query_qFree_qfit rfl rfl (qd_dl_ij_df_of_wireFig8CtShp hnc1 hCap (Or.inl rfl) (qBE.eval ρ, c'E.eval ρ) hc'))
        (liftSessReC_df_query_qFree_qfit rfl rfl (qd_dl_ij_df_of_wireFig8CtShp hnc1 hCap (Or.inr rfl) (qBE.eval ρ, c'E.eval ρ) hc')))
      fun _ => liftSessReC_df_qfit_of_queriesIn_false A _ (by
        dsimp only [QueriesIn]
        exact ⟨trivial, trivial, ⟨trivial, ⟨⟨queriesIn_false_ghostAcceptC (fig8SmIfaceDF ℓ Pt) _ _, trivial⟩,
          queriesIn_false_modifyChainAcceptC (fig8SmIfaceDF ℓ Pt) _ _ _⟩, trivial⟩, trivial⟩) _)

private theorem fwdEvictC_qfit {W_cap j N : ℕ} [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) {hw0 : 0 < w}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc)
    (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62)
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {Binp : ℕ}
    (stE : Expr aSessOps Γ (dfStepT ℓ Pt)) (qBE : Expr aSessOps Γ .bool) (wE : Expr aSessOps Γ (B 32))
    (isDelE : Expr aSessOps Γ .bool) (pkE : Expr aSessOps Γ PK) (pq'E : Expr aSessOps Γ (B 32))
    (c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hinp : SOKw A (WD16 hw0 qc) P (lDFE hw0 (t := dfFwdEvictInT ℓ Pt) (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair pkE (.pair pq'E c'E)))))))
      (fun _ x => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) x.1.2 ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) x.2.2.2.2.2.2) Binp)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    CQF A (dfQd N) (lDFC hw0 (fwdEvictC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E)) ρ := by
  dsimp only [fwdEvictC]
  refine liftSessReC_df_bind_ret_sessOK_qfit hinp hp hρ fun x ⟨hex, hc'⟩ hxFit => ?_
  refine liftSessReC_df_ite_qfit_uncond ?_ (fwdAnswerC_qfit A idA idB hnc1 hCapDlIj _ _ _ _ _ _ _ _ rfl (.cons x ρ) hc')
  exact liftSessReC_df_bind_uncond_qfit
    (fwdProbeC_qfit hw64 hw192 hPt hℓ capTag A qc hSuite hqFit hW100 hnc1 hCapDf (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) (.snd (.fst .v0)) rfl rfl rfl ⟨hxFit, hρ⟩ hc' hex)
    (fun _ => liftSessReE_df_qfit A _ _)

private theorem fwdHookC_qfit {W_cap j N : ℕ} [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) {hw0 : 0 < w}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc)
    (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62)
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {Binp : ℕ}
    (stE : Expr aSessOps Γ (dfStepT ℓ Pt)) (qBE : Expr aSessOps Γ .bool) (wE : Expr aSessOps Γ (B 32))
    (isDelE : Expr aSessOps Γ .bool) (ci?E : Expr aSessOps Γ (.opt .nat)) (pkE : Expr aSessOps Γ PK)
    (pq'E : Expr aSessOps Γ (B 32)) (honestCE : Expr aSessOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hinp : SOKw A (WD16 hw0 qc) P (lDFE hw0 (t := dfFwdInT ℓ Pt) (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E (.pair pkE (.pair pq'E (.pair honestCE c'E)))))))))
      (fun _ x => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) x.1.2 ∧
        (∀ c0, x.2.2.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) x.2.2.2.2.2.2.2.2) Binp)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    CQF A (dfQd N) (lDFC hw0 (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E honestCE c'E)) ρ := by
  have hnc : natCap j < 2 ^ 62 := lt_of_le_of_lt (natCap_mono (Nat.le_succ j)) hnc1
  dsimp only [fwdHookC]
  refine liftSessReC_df_bind_ret_sessOK_qfit hinp hp hρ fun x ⟨hex, hhon, hc'⟩ hxFit => ?_
  let ρ₁ : Env (dfFwdInT ℓ Pt :: Γ) := .cons x ρ
  refine liftSessReC_df_caseOpt_qFree_qfit rfl (fun _ => fwdAnswerC_qfit A idA idB hnc1 hCapDlIj _ _ _ _ _ _ _ _ rfl ρ₁ hc') fun c0 hc0Eq => ?_
  have hc0Fit : ValFitsW w sEnc (fig8CtT (ℓ := ℓ) (Pt := Pt)) c0 := by have h := hxFit.2.2.2.2.2.2.2.1; rw [show x.2.2.2.2.2.2.2.1 = some c0 from hc0Eq] at h; exact h
  let ρ₂ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: dfFwdInT ℓ Pt :: Γ) := .cons c0 ρ₁
  refine liftSessReC_df_ite_qfit_uncond ?_ (fwdAnswerC_qfit A idA idB hnc1 hCapDlIj _ _ _ _ _ _ _ _ rfl ρ₂ hc')
  refine liftSessReC_df_bind_uncond_qfit
    (liftSessReC_df_qfit_of_queriesIn_false A _ (by dsimp only [QueriesIn]; exact ⟨trivial, queriesIn_false_knownSeedDecryptAtomicFastC idA idB (fig8SmIfaceDF ℓ Pt) _ _ _ _ _, trivial⟩) ρ₂)
    fun res => liftSessReC_df_caseOpt_qFree_qfit rfl
      (fun hnone => by
        have hresNone : res = none := hnone; subst hresNone
        exact liftSessReC_df_bind_uncond_qfit
          (fwdProbeC_qfit hw64 hw192 hPt hℓ capTag A qc hSuite hqFit hW100 hnc1 hCapDf (.fst (.snd .v2))
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) (.snd (.fst .v2)) rfl rfl rfl ⟨trivial, hc0Fit, hxFit, hρ⟩ hc' hex)
          (fun _ => liftSessReE_df_qfit A _ _))
      (fun inner _ => fwdResyncC_qfit A idA idB hnc hCapDlIj _ _ _ _ _ _ _ _ rfl (.cons inner (.cons res ρ₂)) (hhon c0 hc0Eq))

private theorem fwdRecvSameC_qfit {W_cap j N : ℕ} [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) {hw0 : 0 < w}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc)
    (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62)
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N) {ρ₀ : Env [dfRecvSameInT ℓ Pt]}
    (hp₀ : let x := envHd ρ₀; SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ x.2.2.1.length ≤ W_cap ∧
      x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    CQF A (dfQd N) (lDFC hw0 (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q)) ρ₀ := by
  let IDF := fig8SmIfaceDF ℓ Pt
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  rcases ρ₀ with (_ | ⟨x0, _ | _⟩); dsimp only [envHd] at hp₀
  let ρ₀ : Env [dfRecvSameInT ℓ Pt] := .cons x0 .nil
  dsimp only [fwdRecvSameC]
  refine liftSessReC_df_ite_qfit_uncond (liftSessReE_df_qfit A _ ρ₀) ?_
  let P1 : Env [dfRecvSameInT ℓ Pt] → Prop := fun ρ' => ρ' = ρ₀
  have hg0 := sessOK_hw_transport (hw0 := hw0) (getChainDE_sessOK hw64 (natCap j) (P := P1)
    (sessOK_hw_transport (noGrow_sessOK (W := Fig8DFG Pt ℓ) (I := IDF) (A := A) (WD := WD16 hw0 qc) (P := P1)
      (Q := fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) cs)
      (pGet (ssChains (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) rfl fun ρ' hp' _ => by
        rw [hp', pGet_eval]
        change SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j))
          (if (x0.2.1 : Bool) = true then x0.1.1.1.2.2.2.2.2.1.2 else x0.1.1.1.2.2.2.2.2.1.1)
        by_cases hb : (x0.2.1 : Bool) = true
        · simp only [hb, ↓reduceIte]; exact hp₀.1.1.1.2.2.2.2.2.1.2
        · simp only [hb]; exact hp₀.1.1.1.2.2.2.2.2.1.1))
    (noGrow_sessOK (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl (fun _ _ _ => trivial)))
  have hc'0 := sessOK_hw_transport (hw0 := hw0) (fwdMkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 (P := P1)
    (Qc := fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c')
    (Qt := fun _ t => t ≤ natCap (j + 1)) (QT := fun _ T? => SatE (.opt PtT) (1, 768) T?)
    (Qlct := fun _ lct => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ W_cap)
    (noGrow_sessOK (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ' hp' _ c hc => by
      rw [hp'] at hc; have hs0 := hp₀.2.2.2.2 c hc; exact ⟨⟨hs0.1.1.trans hncLe, hs0.1.2⟩, hs0.2.1.trans hncLe, hs0.2.2⟩)
    (sessOK_hw_transport ((liftSessReE_fst_sessOK (Q₁ := fun _ t => t ≤ natCap (j + 1))
      (liftSessReE_snd_sessOK (Q₂ := fun _ (p : (Ty.prod .nat (.prod .nat (.list .nat))).denote) => p.1 ≤ natCap (j + 1))
        (hg0.conseq (B' := 0) (fun _ h => h) (fun _ _ _ h => h) le_rfl) (fun _ _ hg => hg.2.1.trans hncLe))
      (fun _ _ hp => hp)).conseq (B' := 0) (fun _ h => h) (fun _ _ _ h => h) le_rfl))
    (noGrow_sessOK (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl fun _ _ _ => sat_optPt hPt _)
    (noGrow_sessOK (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl fun ρ' hp' _ => by rw [hp']; exact ⟨hp₀.2.2.1, hp₀.2.2.2.1.trans hp₀.2.1⟩)
    (fun _ _ _ _ _ ht hT ⟨hl1, hl2⟩ => ⟨⟨ht, hT⟩, hl1, ⟨sat_bytes32_of_len_le hl2, sat_u64 _⟩, sat_bv256 _⟩))
  have hz := fun {t : Ty sSig} (e : Expr aSessOps _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (W := Fig8DFG Pt ℓ) (I := IDF) (A := A) (WD := WD16 hw0 qc) (P := P1) (Q := fun ρ' v => v = e.eval ρ') e hng (fun _ _ _ => rfl)
  have hfwdInp := (liftSessReE_pair_sessOK (hz (.fst .v0) rfl) (liftSessReE_pair_sessOK (hz (.fst (.snd .v0)) rfl)
      (liftSessReE_pair_sessOK (hz (.fst (.snd (.snd .v0))) rfl)
        (liftSessReE_pair_sessOK (hz (.fst (.snd (.snd (.snd .v0)))) rfl) (liftSessReE_pair_sessOK (hz (.some (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) rfl)
            (liftSessReE_pair_sessOK (hz (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))) rfl)
              (liftSessReE_pair_sessOK (hz (.fst (.fst (.snd (.snd (.snd (.snd .v0)))))) rfl)
                (liftSessReE_pair_sessOK (hz (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl) hc'0)))))))).conseq
    (Q' := fun _ (y : (dfFwdInT ℓ Pt).denote) => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) y.1.2 ∧
      (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) y.2.2.2.2.2.2.2.2)
    (fun _ h => h) (fun ρ' _ hp' ⟨hstEq, _, _, _, _, _, _, hhonEq, hcWire⟩ => by rw [hp'] at hstEq hhonEq; exact ⟨hstEq ▸ hp₀.1.2, fun c0 hc0 => hp₀.2.2.2.2 c0 (hhonEq.symm.trans hc0), hcWire⟩) le_rfl
  exact fwdHookC_qfit hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hqFit hW100 hnc1 hCapDlIj hCapDf _ _ _ _ _ _ _ _ _ hfwdInp rfl hρ₀

private theorem fwdRecvNewC_qfit {W_cap j N : ℕ} [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) {hw0 : 0 < w}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc)
    (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hnc1 : natCap (j + 1) < 2 ^ 62) (hncFit : Fits w (natCap (j + 1)))
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N) {ρ₀ : Env [dfRecvNewInT ℓ Pt]}
    (hp₀ : let x := envHd ρ₀; SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ RawSnapsWF x.1.1.2.2.2 ∧
      x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    CQF A (dfQd N) (lDFC hw0 (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q)) ρ₀ := by
  let IDF := fig8SmIfaceDF ℓ Pt
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  rcases ρ₀ with (_ | ⟨x0, _ | _⟩); dsimp only [envHd] at hp₀
  let ρ₀ : Env [dfRecvNewInT ℓ Pt] := .cons x0 .nil
  dsimp only [fwdRecvNewC]
  refine liftSessReC_df_ite_qfit_uncond (liftSessReE_df_qfit A _ ρ₀) (liftSessReC_df_ite_qfit_uncond (liftSessReE_df_qfit A _ ρ₀)
    (liftSessReC_df_ite_qfit_uncond (liftSessReE_df_qfit A _ ρ₀) (liftSessReC_df_caseOpt_qFree_qfit rfl (fun _ => liftSessReE_df_qfit A _ ρ₀) fun T hTEq => ?_)))
  have hTFit : ValFitsW w sEnc (PtT (ℓ := ℓ) (Pt := Pt)) T := by have h := hρ₀.1.2.2.2.2.1.2.2.2.1; rw [show x0.2.2.2.2.1.2.2.2.1 = some T from hTEq] at h; exact h
  let ρT : Env (PtT (ℓ := ℓ) (Pt := Pt) :: [dfRecvNewInT ℓ Pt]) := .cons T ρ₀
  let PT : Env (PtT (ℓ := ℓ) (Pt := Pt) :: [dfRecvNewInT ℓ Pt]) → Prop := fun ρ' => ρ' = ρT
  have hstAmb : SOKw A (WD16 hw0 qc) PT (liftSessReE C K Dh encPt encT decT lam IDF hw0
        (.pair (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst .v1)) (.fst (.snd .v1))) (.snd (.fst .v1))))
      (fun _ st' => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) st'.2) 0 :=
    (liftSessReE_pair_sessOK (sessOK_hw_transport (hw0 := hw0) (fwdScAmbE_sessOK (A := A) (qc := qc) hw64 q j hncFit (P := PT)
        (noGrow_sessOK (.fst (.fst .v1)) rfl fun ρ' hp' _ => by rw [hp']; exact ⟨hp₀.1.1, hp₀.2.1⟩) (noGrow_sessOK (.fst (.snd .v1)) rfl (fun _ _ _ => trivial))))
      (noGrow_sessOK (P := PT) (.snd (.fst .v1)) rfl fun ρ' hp' _ => by rw [hp']; exact hp₀.1.2)).conseq (fun _ h => h) (fun _ _ _ ⟨_, h⟩ => h) (by omega)
  have hnextEp : SOKw A (WD16 hw0 qc) PT (liftSessReE C K Dh encPt encT decT lam IDF hw0
        (.add (pGet (mEpoch (ssMir (scBase (.fst (.fst .v1))))) (.fst (.snd .v1))) (.nat 1))) (fun _ ep => ep ≤ natCap (j + 1)) 0 :=
    addOne_sessOK hw64 hncFit (pGet (mEpoch (ssMir (scBase (.fst (.fst .v1))))) (.fst (.snd .v1))) rfl fun ρ' hp' => by
      rw [hp', pGet_eval]
      change (if (x0.2.1 : Bool) = true then x0.1.1.1.1.2.2.1.2 else x0.1.1.1.1.2.2.1.1) ≤ natCap j
      by_cases hb : (x0.2.1 : Bool) = true
      · simp only [hb, ↓reduceIte]; exact hp₀.1.1.1.1.2.2.1.2
      · simp only [hb]; exact hp₀.1.1.1.1.2.2.1.1
  have hevC : SOKw A (WD16 hw0 qc) PT (liftSessReE C K Dh encPt encT decT lam IDF hw0
        (.pair (.pair (.add (pGet (mEpoch (ssMir (scBase (.fst (.fst .v1))))) (.fst (.snd .v1))) (.nat 1)) (.some .v0))
          (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1)))))))))))
      (fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c') 0 :=
    (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hnextEp (noGrow_sessOK (.some .v0) rfl (fun _ _ _ => sat_optPt hPt _)))
      (noGrow_sessOK (P := PT) (Q := fun _ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ W_cap)
        (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))) rfl fun ρ' hp' _ => by rw [hp']; exact ⟨hp₀.2.2.2.1, hp₀.2.2.2.2.1.trans hp₀.2.2.1⟩)).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨hep, hT⟩, hl1, hl2⟩ => ⟨⟨hep, hT⟩, hl1, ⟨sat_bytes32_of_len_le hl2, sat_u64 _⟩, sat_bv256 _⟩) (by omega)
  have hmkC := sessOK_hw_transport (hw0 := hw0) (fwdMkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 (P := PT)
    (Qc := fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c')
    (Qt := fun _ t => t ≤ natCap (j + 1)) (QT := fun _ T? => SatE (.opt PtT) (1, 768) T?)
    (Qlct := fun _ lct => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ W_cap)
    (noGrow_sessOK (.snd (.snd (.snd (.snd (.snd .v1))))) rfl fun ρ' hp' _ c hc => by
      rw [hp'] at hc; have hs0 := hp₀.2.2.2.2.2 c hc; exact ⟨⟨hs0.1.1.trans hncLe, hs0.1.2⟩, hs0.2.1.trans hncLe, hs0.2.2⟩)
    (sessOK_hw_transport hnextEp) (noGrow_sessOK (.some .v0) rfl (fun _ _ _ => sat_optPt hPt _))
    (noGrow_sessOK (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))) rfl fun ρ' hp' _ => by rw [hp']; exact ⟨hp₀.2.2.2.1, hp₀.2.2.2.2.1.trans hp₀.2.2.1⟩)
    (fun _ _ _ _ _ ht hT ⟨hl1, hl2⟩ => ⟨⟨ht, hT⟩, hl1, ⟨sat_bytes32_of_len_le hl2, sat_u64 _⟩, sat_bv256 _⟩))
  have hzT := fun {t : Ty sSig} (e : Expr aSessOps _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (W := Fig8DFG Pt ℓ) (I := IDF) (A := A) (WD := WD16 hw0 qc) (P := PT) (Q := fun ρ' v => v = e.eval ρ') e hng (fun _ _ _ => rfl)
  have hevInp := (liftSessReE_pair_sessOK hstAmb (liftSessReE_pair_sessOK (hzT (.fst (.snd .v1)) rfl)
      (liftSessReE_pair_sessOK (hzT (.fst (.snd (.snd .v1))) rfl)
        (liftSessReE_pair_sessOK (hzT (.fst (.snd (.snd (.snd .v1)))) rfl) (liftSessReE_pair_sessOK
            (hzT (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1)))))))) rfl)
            (liftSessReE_pair_sessOK (hzT (.fst (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl) hevC)))))).conseq
    (Q' := fun _ (y : (dfFwdEvictInT ℓ Pt).denote) => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) y.1.2 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) y.2.2.2.2.2.2)
    (fun _ h => h) (fun _ _ _ ⟨hexS, _, _, _, _, _, hcS⟩ => ⟨hexS, hcS⟩) le_rfl
  have hhookInp := (liftSessReE_pair_sessOK hstAmb (liftSessReE_pair_sessOK (hzT (.fst (.snd .v1)) rfl)
      (liftSessReE_pair_sessOK (hzT (.fst (.snd (.snd .v1))) rfl)
        (liftSessReE_pair_sessOK (hzT (.fst (.snd (.snd (.snd .v1)))) rfl) (liftSessReE_pair_sessOK (hzT .none rfl)
            (liftSessReE_pair_sessOK (hzT (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1)))))))) rfl)
              (liftSessReE_pair_sessOK (hzT (.fst (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl)
                (liftSessReE_pair_sessOK (hzT (.snd (.snd (.snd (.snd (.snd .v1))))) rfl) hmkC)))))))).conseq
    (Q' := fun _ (y : (dfFwdInT ℓ Pt).denote) => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) y.1.2 ∧
      (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) y.2.2.2.2.2.2.2.2)
    (fun _ h => h) (fun ρ' _ hp' ⟨hexS, _, _, _, _, _, _, hhonEq, hcS⟩ => by rw [hp'] at hhonEq; exact ⟨hexS, fun c0 hc0 => hp₀.2.2.2.2.2 c0 (hhonEq.symm.trans hc0), hcS⟩) le_rfl
  exact liftSessReC_df_ite_qfit_uncond
    (fwdEvictC_qfit hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hqFit hW100 hnc1 hCapDlIj hCapDf _ _ _ _ _ _ _ hevInp rfl ⟨hTFit, hρ₀⟩)
    (fwdHookC_qfit hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hqFit hW100 hnc1 hCapDlIj hCapDf _ _ _ _ _ _ _ _ _ hhookInp rfl ⟨hTFit, hρ₀⟩)

private theorem parseRecv_df_lift_eq (hw0 : 0 < w) {Γ : List (Ty sSig)} (idA idB : IdentityKey) (Bc : ℕ)
    (qBE : Expr aSessOps Γ .bool) (pqE wE : Expr aSessOps Γ (B 32)) :
    lDFC hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) idA idB Bc qBE pqE wE) =
    lDFC hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIfaceDF ℓ Pt) idA idB Bc qBE pqE wE) :=
  congrArg (lDFC hw0) (eq_of_heq (@Eq.rec _ (withAtomicSmp (fig8SmIfaceDF ℓ Pt))
    (fun J _ => HEq (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) idA idB Bc qBE pqE wE)
      (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) J idA idB Bc qBE pqE wE))
    HEq.rfl (fig8SmIfaceDF ℓ Pt) rfl))

private theorem sessOK_parseRecv_df {Bparse : ℕ} {hw1 hw0 : 0 < w}
    {A : AnsPred (reSampI dfBaseI (dfReFn hw0))} {qc : QueryCode dfBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {Q : Env Γ → (Ty.opt (parseOutT ℓ Pt)).denote → Prop}
    {idA idB : IdentityKey} {Bc : ℕ} {qBE : Expr aSessOps Γ .bool} {pqE wE : Expr aSessOps Γ (B 32)}
    (h : SOKw A (WD16 hw1 qc) P (lDFC hw1 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) idA idB Bc qBE pqE wE)) Q Bparse) :
    SOKw A (WD16 hw0 qc) P (lDFC hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIfaceDF ℓ Pt) idA idB Bc qBE pqE wE)) Q Bparse := by
  cases Subsingleton.elim hw1 hw0; exact (parseRecv_df_lift_eq hw1 idA idB Bc qBE pqE wE) ▸ h

private theorem parseRecv_df_qfit {N : ℕ} {hw0 : 0 < w} (A : AnsPred (reSampI dfBaseI (dfReFn hw0)))
    {Γ : List (Ty sSig)} (idA idB : IdentityKey) (Bc : ℕ) (qBE : Expr aSessOps Γ .bool) (pqE wE : Expr aSessOps Γ (B 32)) (ρ : Env Γ) :
    CQF A (dfQd N) (lDFC hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIfaceDF ℓ Pt) idA idB Bc qBE pqE wE)) ρ :=
  ⟨compQFit_congr (parseRecv_df_lift_eq hw0 idA idB Bc qBE pqE wE).symm
    (liftSessReC_qfit_of_queriesIn_false (fig8SmDFWireBij ℓ Pt) A _ (queriesIn_false_parseRecvAtomicC (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) idA idB Bc qBE pqE wE) ρ)⟩

private theorem fwdRecvDispatchC_qfit_of_branches {W_cap j N : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) {hw0 : 0 < w}
    (idA idB : IdentityKey) (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 A qc)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (newBranchC : Comp aSessOps (fig8SmIfaceDF ℓ Pt) [dfRecvNewInT ℓ Pt] (dfRecvOutT ℓ Pt))
    (sameBranchC : Comp aSessOps (fig8SmIfaceDF ℓ Pt) [dfRecvSameInT ℓ Pt] (dfRecvOutT ℓ Pt))
    (hnew : ∀ ρn : Env [dfRecvNewInT ℓ Pt], (let x := envHd ρn; SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧
      RawSnapsWF x.1.1.2.2.2 ∧ x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
      x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0)) →
      EnvFitsW w sEnc ρn → CQF A (dfQd N) (lDFC hw0 newBranchC) ρn)
    (hsame : ∀ ρs : Env [dfRecvSameInT ℓ Pt], (let x := envHd ρs; SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧
      x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
      x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0)) →
      EnvFitsW w sEnc ρs → CQF A (dfQd N) (lDFC hw0 sameBranchC) ρs)
    {ρ₀ : Env [dfRecvInT ℓ Pt]}
    (hp₀ : SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) (envHd ρ₀).1 ∧ RawSnapsWF (envHd ρ₀).1.1.2.2.2 ∧
      HonestSerLeBase (ℓ := ℓ) (Pt := Pt) (envHd ρ₀).1.1.1 ∧ (envHd ρ₀).2.2.1.length ≤ W_cap)
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    CQF A (dfQd N) (lDFC hw0 (fwdRecvDispatchC C K idA idB Dh encPt encT decT lam q newBranchC sameBranchC)) ρ₀ := by
  let IDF := fig8SmIfaceDF ℓ Pt
  rcases ρ₀ with (_ | ⟨inp0, _ | _⟩); dsimp only [envHd] at hp₀
  let ρ₀ : Env [dfRecvInT ℓ Pt] := .cons inp0 .nil
  have hqFit : Fits w q := fits64 hw64 (by clear * - hq32; omega)
  have h232nc : 2 ^ 32 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by omega) hWio
  dsimp only [fwdRecvDispatchC]
  refine liftSessReC_df_ite_qfit_uncond (liftSessReE_df_qfit A _ ρ₀) ?_
  have hparseCall := sessOK_parseRecv_df (hw0 := hw0) (parseRecvAtomicC_pw_sessOK hw64 hw192 hPt hℓ hWio A qc (cryptoQuerySuite_hw_transport hCrypto) idA idB (2 ^ 32) (by norm_num)
    (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) rfl fun ρ' hp' _ => by
      rw [hp', pGet_eval]; refine pq_len_le_3600000_of_sat_pqShp (Pt := Pt) hℓ _ ?_
      change SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
        (if (inp0.2.1 : Bool) = true then inp0.1.1.1.2.1.2 else inp0.1.1.1.2.1.1)
      by_cases hb : (inp0.2.1 : Bool) = true
      · simp only [hb, ↓reduceIte]; exact hp₀.1.1.1.2.1.2
      · simp only [hb]; exact hp₀.1.1.1.2.1.1)
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) (.fst (.snd (.snd .v0))) rfl fun ρ' hp' _ => ⟨by rw [hp']; exact hp₀.2.2.2, rfl⟩))
  refine liftSessReC_df_bind_sessOK_qfit hparseCall rfl hρ₀ (parseRecv_df_qfit A idA idB (2 ^ 32) _ _ _ ρ₀) fun parseOpt hparsePost hparseFit => ?_
  let ρ₁ : Env [.opt (parseOutT ℓ Pt), dfRecvInT ℓ Pt] := .cons parseOpt ρ₀
  refine liftSessReC_df_caseOpt_qFree_qfit rfl (fun _ => liftSessReE_df_qfit A _ ρ₁) fun parsed hpOpt => ?_
  have hparsedFit : ValFitsW w sEnc (parseOutT ℓ Pt) parsed := by rw [show parseOpt = some parsed from hpOpt] at hparseFit; exact hparseFit
  have hpInfo := hparsePost parsed hpOpt
  rcases hpInfo.2.2.2.2.2 with ⟨w0, hwEq, hlen8, _⟩
  have hlctLen : parsed.2.2.2.2.2.1.1.length ≤ inp0.2.2.1.length := by rw [show inp0.2.2.1 = w0 from hwEq]; exact le_trans (Nat.le_add_right _ 8) hlen8
  let Γ₂ : List (Ty sSig) := [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), dfRecvInT ℓ Pt]
  let ρ₂ : Env Γ₂ := .cons parsed ρ₁
  have hfindCi := (sessOK_hw_transport (hw0 := hw0) (findChainIdxE_sessOK (I := IDF) (A := A) (qc := qc) hw64 hw192 (P := fun ρ' => ρ' = ρ₂)
    (csE := pGet (ssChains (scBase (.fst (.fst .v2)))) (.fst (.snd .v2))) (rkE := .fst (.snd (.snd .v0)))
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial)) (noGrow_sessOK _ rfl (fun _ _ _ => trivial)))).conseq
    (Q' := fun _ (opt : (Ty.opt .nat).denote) => ∀ x : ℕ, opt = some x → True) (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  have hhonNew := (sessOK_qFree_with_eq (W := Fig8DFG Pt ℓ) rfl (sessOK_hw_transport (hw0 := hw0)
    (fwdHonestCE_df_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100 (P := fun ρn => ρn = ρ₂)
      (noGrow_sessOK (scBase (.fst (.fst .v2))) rfl fun ρn hpn _ => by rw [hpn]; exact hp₀.1.1.1)
      (noGrow_sessOK (.fst (.snd .v2)) rfl (fun _ _ _ => trivial))
      (noGrow_sessOK (.fst (.snd (.snd .v2))) rfl fun ρn hpn _ => by rw [hpn]; exact hp₀.2.2.2)))).conseq
    (Q' := fun _ opt => ∀ c0, opt = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0)
    (fun _ h => h) (fun ρn _ hpn ⟨hhonPost, hhonEq⟩ c0 hc0 => by
      rcases hpn with rfl
      exact wireFig8CtShp_of_honest_and_ser_le (hhonPost c0 hc0) ((fwdHonestCE_ser_le (hhonEq.symm.trans hc0) hp₀.2.2.1).trans hp₀.2.2.2)) le_rfl
  have hzNew := fun {t : Ty sSig} (e : Expr aSessOps Γ₂ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (W := Fig8DFG Pt ℓ) (I := IDF) (A := A) (WD := WD16 hw0 qc) (P := fun ρn => ρn = ρ₂) (Q := fun ρn v => v = e.eval ρn) e hng (fun _ _ _ => rfl)
  have hnewArg := (liftSessReE_pair_sessOK (hzNew (.fst .v2) rfl) (liftSessReE_pair_sessOK (hzNew (.fst (.snd .v2)) rfl)
    (liftSessReE_pair_sessOK (hzNew (.fst (.snd (.snd .v2))) rfl) (liftSessReE_pair_sessOK (hzNew (.snd (.snd (.snd .v2))) rfl)
      (liftSessReE_pair_sessOK (hzNew .v0 rfl) hhonNew))))).conseq
    (Q' := fun _ (x : (dfRecvNewInT ℓ Pt).denote) => SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ RawSnapsWF x.1.1.2.2.2 ∧
      x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (fun _ h => h) (fun ρn _ hpn ⟨hstEq, _, hwEq', _, hparEq, hhonSat⟩ => by
      rw [hpn] at hstEq hwEq' hparEq; rw [hstEq, hwEq', hparEq]; exact ⟨hp₀.1, hp₀.2.1, hp₀.2.2.2, hpInfo.2.2.2.2.1.trans h232nc, hlctLen, hhonSat⟩) le_rfl
  let Psame : Env (.nat :: Γ₂) → Prop := fun ρs => envTl ρs = ρ₂
  have hhonSame := (sessOK_qFree_with_eq (W := Fig8DFG Pt ℓ) rfl (sessOK_hw_transport (hw0 := hw0)
    (fwdHonestCE_df_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100 (P := Psame)
      (noGrow_sessOK (scBase (.fst (.fst .v3))) rfl fun ρs hps _ => by rcases ρs with (_ | ⟨_, tl⟩); rw [show tl = ρ₂ from hps]; exact hp₀.1.1.1)
      (noGrow_sessOK (.fst (.snd .v3)) rfl (fun _ _ _ => trivial))
      (noGrow_sessOK (.fst (.snd (.snd .v3))) rfl fun ρs hps _ => by rcases ρs with (_ | ⟨_, tl⟩); rw [show tl = ρ₂ from hps]; exact hp₀.2.2.2)))).conseq
    (Q' := fun _ opt => ∀ c0, opt = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0)
    (fun _ h => h) (fun ρs _ hps ⟨hhonPost, hhonEq⟩ c0 hc0 => by
      rcases ρs with (_ | ⟨_, tl⟩); rw [show tl = ρ₂ from hps] at hhonEq
      exact wireFig8CtShp_of_honest_and_ser_le (hhonPost c0 hc0) ((fwdHonestCE_ser_le (hhonEq.symm.trans hc0) hp₀.2.2.1).trans hp₀.2.2.2)) le_rfl
  have hzSame := fun {t : Ty sSig} (e : Expr aSessOps (.nat :: Γ₂) t) (hng : noGrowE e = true) =>
    noGrow_sessOK (W := Fig8DFG Pt ℓ) (I := IDF) (A := A) (WD := WD16 hw0 qc) (P := Psame) (Q := fun ρs v => v = e.eval ρs) e hng (fun _ _ _ => rfl)
  have hsameArg := (liftSessReE_pair_sessOK (hzSame (.fst .v3) rfl) (liftSessReE_pair_sessOK (hzSame (.fst (.snd .v3)) rfl)
    (liftSessReE_pair_sessOK (hzSame (.fst (.snd (.snd .v3))) rfl) (liftSessReE_pair_sessOK (hzSame (.snd (.snd (.snd .v3))) rfl)
      (liftSessReE_pair_sessOK (hzSame .v1 rfl) (liftSessReE_pair_sessOK hhonSame (hzSame .v0 rfl))))))).conseq
    (Q' := fun _ (x : (dfRecvSameInT ℓ Pt).denote) => SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧
      x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (fun _ h => h) (fun ρs _ hps ⟨hstEq, _, hwEq', _, hparEq, hhonSat, _⟩ => by
      rcases ρs with (_ | ⟨_, tl⟩); have htl : tl = ρ₂ := hps; subst htl; rw [hstEq, hwEq', hparEq]
      exact ⟨hp₀.1, hp₀.2.2.2, hpInfo.2.2.2.2.1.trans h232nc, hlctLen, hhonSat⟩) le_rfl
  exact liftSessReC_df_caseOpt_qfit hfindCi (fun _ hp' hρ' => singletonWk_renComp_df_qfit hnewArg hnew hp' hρ')
    (fun _ hp₃ hρ₃ => singletonWk_renComp_df_qfit hsameArg hsame hp₃.1 hρ₃) rfl ⟨hparsedFit, hparseFit, hρ₀⟩

private theorem dfRecvHookC_qfit {W_cap j N : ℕ} [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) {hw0 : 0 < w}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (A : AnsPred (reSampI dfBaseI (dfReFn hw0))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 A qc)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hCapDlIj : 9 * W_cap + 1400 ≤ N) (hCapDf : 18 * W_cap + 2800 ≤ N) {ρ₀ : Env [dfRecvInT ℓ Pt]}
    (hp₀ : SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) (envHd ρ₀).1 ∧ RawSnapsWF (envHd ρ₀).1.1.2.2.2 ∧
      HonestSerLeBase (ℓ := ℓ) (Pt := Pt) (envHd ρ₀).1.1.1 ∧ (envHd ρ₀).2.2.1.length ≤ W_cap)
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    CQF A (dfQd N) (lDFC hw0 (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)) ρ₀ := by
  have hqFit : Fits w q := fits64 hw64 (by clear * - hq32; omega)
  have hnc1 : natCap (j + 1) < 2 ^ 62 := by dsimp only [natCap]; linarith
  have hncFit : Fits w (natCap (j + 1)) := fits64 hw64 (lt_trans hnc1 (by norm_num))
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by omega) hWio
  dsimp only [dfRecvHookC]
  exact fwdRecvDispatchC_qfit_of_branches hw64 hw192 hPt hℓ idA idB A qc hCrypto hq32 hWio
    (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q) (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q)
    (fun _ hpn hρn => fwdRecvNewC_qfit hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hqFit hW100 hnc1 hncFit hCapDlIj hCapDf hpn hρn)
    (fun _ hps hρs => fwdRecvSameC_qfit hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hqFit hW100 hnc1 hCapDlIj hCapDf hps hρs)
    hp₀ hρ₀

theorem dfStepHaltedC_recv_qfit {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    {P : Env [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ₂, P ρ₂ → DFReach ℓ q k (envHd (envTl (envTl ρ₂))) ∧
      envHd (envTl (envTl (envTl ρ₂))) = (e2eSessionCodec ℓ Pt).qenc inp ∧
      (envHd ρ₂).2.1.length ≤ L_inj ℓ n ∧ 9 * (envHd ρ₂).2.1.length + 1 ≤ n ∧
      HonestSerLeDF (envHd (envTl (envTl ρ₂)))) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    let A : AnsPred J := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
      fig8CapNat
    let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
    ∀ ρ₂, P ρ₂ → EnvFitsW w (aEnc ℓ Pt) ρ₂ →
      compQFit (I := J) (t := .prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfHaltedT ℓ Pt))
        A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.bind (.ret (findRevHonestIdxE q
                (ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
                (.fst (.var .zero))
                (.fst (.snd (.var .zero)))))
            (.bind (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
                (wkTop1CompH (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)))
              (.ret (.pair (smRRecvPackEH (.fst (.var .zero))) (.pair (.snd (.var .zero))
                    (.ite (.snd (.snd (.var (.succ (.succ .zero))))) (kemOnDeliverPostAtomicE q
                        (.fst (.var (.succ (.succ .zero))))
                        (.var (.succ .zero))
                        (.fst (.var .zero))
                        (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
                      (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))))))) ρ₂ := by
  have _ := hqep; have _ := hQ
  intro hw0 J A Qd ρ₂ hp₂ hρ₂
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hpr := hP ρ₂ hp₂
  let W_cap := (envHd ρ₂).2.1.length; let j := q - k
  have hjLt : j < q := by omega
  have hq1Fit : Fits w (q + 1) := fits64 hw64 (by clear * - hq32; omega)
  have hWioInj : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_of_le_outerSessXS (qep := qep) hw64 hℓ hW (by
    dsimp only [L_inj, L_honest, outerSessXS]; have := Nat.div_le_self n 9; linarith)
  have hWio : Fits w (400 * W_cap + 2 ^ 31) := fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 hpr.2.2.1) _) hWioInj
  let qc := dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  have hjOpt := sessOK_hw_transport (hw0 := hw0) (findRevHonestIdxE_df_sessOK hw64 hw192 hℓ q q j (L_inj ℓ n) hq1Fit (fits_mono (by omega) hWioInj)
    (A := A) (qc := qc) (P := P) (honestE := ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
    (qBE := .fst (.var .zero)) (wE := .fst (.snd (.var .zero))) rfl rfl rfl fun ρ' hp' => by
      have hpr' := hP ρ' hp'; rcases ρ' with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact ⟨hpr'.1.1.1.1.1.2.2.2.2.1, hpr'.2.2.1⟩)
  change SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.ret _)) _ _ at hjOpt
  refine liftSessReC_bind_sessOK_qfit (fig8SmDFWireBij ℓ Pt) hjOpt hp₂ hρ₂ (liftSessReE_qfit (fig8SmDFWireBij ℓ Pt) A _ ρ₂) fun jOpt _ hjOptFit => ?_
  let ρ₃ := Env.cons jOpt ρ₂
  exact liftSessReC_bind_uncond_qfit (fig8SmDFWireBij ℓ Pt)
    (wkTop1CompH_df_on_withAtomicSmp_qfit
      (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := fun ρ' => ρ' = ρ₃)
        (Q := fun _ (x : (dfRecvInT ℓ Pt).denote) => Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧
          RawSnapsWF x.1.1.2.2.2 ∧ HonestSerLeBase (ℓ := ℓ) (Pt := Pt) x.1.1.1 ∧ x.2.2.1.length ≤ W_cap)
        (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))) rfl fun ρ' hp' _ => by
          rw [hp']; rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact ⟨hpr.1.1.1, hpr.1.2, hpr.2.2.2.2, le_rfl⟩)
      (fun _ hph hρh => dfRecvHookC_qfit hw64 hw192 hPt hℓ idA idB (fig8DFAnsCap ℓ q n) A qc
        (dfQuerySuite_opCap_loc C K Dh encPt encT decT lam hw0 hw192 (fig8DFAnsCap ℓ q n))
        (dfCryptoQuerySuite_opCap C K Dh encPt encT decT lam hw0 (fig8DFAnsCap ℓ q n))
        hq32 hjLt hWio (cap_dl_ij_of_wireLen hpr.2.2.2.1) (cap_df_probe_of_wireLen hpr.2.2.2.1) hph hρh) rfl ⟨hjOptFit, hρ₂⟩)
    (fun _ => liftSessReE_qfit (fig8SmDFWireBij ℓ Pt) A _ _)

end AutoVars
end RecvSubtreeWalk


end Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFRecv
