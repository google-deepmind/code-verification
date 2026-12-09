/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simHaltedT, recvHookOfBranchesC, callSub1C, findRevHonestIdxE, and kemOnDeliverPostAtomicE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ  -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8AnsCap and sessQueryMaxF8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import Q_sess and RAMWordWindow appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift  -- proof-setup: allow-public-import liftSessReC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8Reach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe  -- proof-setup: allow-public-import HonestSerLeF8 appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap and sessOpAnsCap appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Challenger Query-Domain Fit (`compQFit`) for `simFig8` Receive Arms (`OuterDFSimQFitF8Recv`)

**Not trusted** (`Computational/Proofs/` only, `0` bytes changed in `Computational/Specifications/`,
`std3` kernel axioms only, `0` option raises).

Proves challenger query-domain fit
(`compQFit A (sessChalQDom … (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)) …`) for the halted
`simFig8` receive dispatcher arm (`Deliver` `.dl` + `Inject` `.ij` in `simHaltedStepDispatchC`)
under `HonestSerLeF8` and `9 * w.length + 1 ≤ n` for `#22` (`BankedSessionSpecs` /
`OuterDFSimQueryDom`):

1. **§1 Static Non-Challenger Tag Freedom & `liftSessReC` `compQFit` Combinators**:
   * `liftSessReE_qfit`, `liftSessReC_qfit_of_queriesIn_false`, and modular `queriesIn_false_*`
     lemmas: discharges every lifted expression (`liftSessReE`) and every `.query`-free
     subcomputation (`parseRecvAtomicC`, `evalCKSAtomicC`, `onAcceptPureAtomicC`,
     `onAnswerPureAtomicC`) without unfolding inner SPQR/crypto DAGs via
     `CanonQueries.compQFit_of_queriesIn`.
   * `compQFit_renameM`, `liftSessReC_ite_qfit_uncond`, `liftSessReC_caseOpt_qfit`, and
     `callSub1C_qfit`.
2. **§2 Isolated `.dl` / `.ij` Challenger Query Encoding Bound (`qd_dl_ij_of_wireFig8CtShp`)**:
   * Bounds `(BitCodec.encode ((fig8SmWireBij ℓ Pt).toQ g₀ (qB, c))).length ≤ 9 * W_cap + 1400 ≤ N`
     for `g₀ ∈ {.dl, .ij}` and `Sat (aEnc ℓ Pt) fig8CtT (wireFig8CtShp W_cap nc) c` (`nc < 2 ^ 62`),
     instantiated at `W_cap = w.length` and `N = sessQueryMaxF8 ℓ n` via `cap_dl_ij_of_wireLen`
     (`9 * W_cap + 1 ≤ n → 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n`).
3. **§3 Receive Subtree `compQFit` Walk (`simHaltedStepDispatchC_recv_qfit`)**:
   * `honestLookupE_ser_le` (combines `HonestSerLe` with `honestLookupE`'s `bytesEq 32 32` match to
     tighten matched honest ciphertexts from `L_honest ℓ` down to `w.length`) →
     `semResyncAtomicC_qfit` → `semFwdAnswerAtomicC_qfit` → `semFwdHookAtomicC_qfit` →
     `recvSameBranchAtomicC_qfit` + `recvNewOfFwdC_qfit` → `recvHookOfBranchesC_qfit` →
     `simHaltedStepDispatchC_recv_qfit`.
4. **§4 Four Closed `0`-Hypothesis Non-Vacuous `X25519Pt` Regime A / Regime B Witnesses**:
   * `outerDFSimQFitF8Recv_witness_regimeA_w64` (`w = 64, n = 2 ^ 20, ℓ = 1024, qep = 142, q = 138`),
   * `outerDFSimQFitF8Recv_witness_regimeA_lmax` (`w = 64, n = 2 ^ 20, ℓ = 999999, qep = 142, q = 138`),
   * `outerDFSimQFitF8Recv_witness_regimeB_w192_n130` (`w = 192, n = 2 ^ 130, ℓ = 1024, qep = 2 ^ 30 + 4, q = 2 ^ 30`),
   * `outerDFSimQFitF8Recv_witness_regimeB_lmax` (`w = 192, n = 2 ^ 130, ℓ = 999999, qep = 2 ^ 30 + 4, q = 2 ^ 30`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.OuterDFSimQFitF8Recv

open OracleComp OracleSpec
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.SM (boolEq otherE pGet)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
  spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.Abstract (sessionWireMin)
open CryptoVerification.E2E.RAM (Fig8G SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ramQueryIOK ramTime ramTime0
  ramTimeK)
open _root_.ReductionDsl (B BV256 Comp Env Expr GhostStT Iface Ops PtT SMTag Sig Ty U32 U64 Var
  atomicSessionOps atomicSig bits e2eSessionCodec fig8CtT fig8HdrT fig8SmIface foldML iterM lctT
  liftRen smQT smRT wireSaltCtT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (emptyE2EIface liftCompEmpty
  renComp spqrRecvAtomicC wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemCoinsT kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  knownSeedBAtomicFastC knownSeedDecryptAtomicFastC parseOutT parseRecvAtomicC parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT simBaseT
  simFullT simMirT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (bits_le_of_lt_pow eLet eMapOpt
  eraseFirstNatC findChainIdxE ghostAcceptC mEpoch modifyChainAcceptC sOpPure scBase ssChains
  ssHonest ssMir ssPq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C fwdHookInpT
  honestLookupE mkCAtomicE recvHookInpT recvHookOfBranchesC recvNewEvictedE recvNewInpT
  recvNewOfFwdC recvNewSCAmbE recvOutT recvSameInpT wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKSAtomicC fwaC'
  fwaQ fwdAnsInpT fwhHonest fwhToAnsInp honestFindE onAcceptPureAtomicC onAnswerPureAtomicC poLct
  poPk poPq' poT? recvSameBranchAtomicC resyncInpT rsmCi rsmHonest rsmIsDel rsmParsed rsmQ rsmSC
  rsmW rsyC rsyQ rsyR semFwdAnswerAtomicC semFwdHookAtomicC semResyncAtomicC)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Compile.CanonQueries (compQFit_of_queriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (queriesIn_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalPrefix fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDom_tyFlat prefixedFlatSer_bits regQ_ge13 tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_bytes_of_le)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fig8ToQ)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  f8CryptoQuerySuite_opCap parseRecvAtomicC_pw_sessOK pq_len_le_3600000_of_sat_pqShp
  regimeB_ramWidthOK_w192_n2pow130)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF
  honestFig8CtShp layEnc_len_le_tyDomBits natCap outerPrimCap outerSessXS simFullShp spqrSiteD1600
  tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (liftSessReE_fst_sessOK
  liftSessReE_ite_sessOK liftSessReE_pair_sessOK liftSessReE_snd_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_ite_qFree liftSessReC_query_qFree liftSessReC_renameM
  liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach f8Reach_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew (findRevHonestIdxE_sessOK
  recvNewSCAmbE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (
  fits_of_le_outerSessXS getChainDE_sessOK ghostChainShp honestFindE_sessOK len_le_of_sat_bytes32
  mkCE_pred_sessOK natCap_mono noGrowE noGrow_sessOK noOpE qFree_of_noOpE sat_bv256
  sat_bytes32_of_len_le sat_optPt sat_u32 sat_u64 wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLe HonestSerLeBase
  HonestSerLeF8 honestSerLe_mem honestSerLe_nil)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8SessQueryCodeAll_opCap fig8ChalAnsA_opCap
  sessOpAnsCap)

/-! ## §1. Static Non-Challenger Tag Freedom & `liftSessReC` `compQFit` Combinators -/

open Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift (callSub1C_qFree_qfit
  callSub1C_qfit cap_dl_ij_of_wireLen compQFit_congr compQFit_liftSessReC_of_queriesIn
  compQFit_renameM dropSamplePtC_eq_loc dropSamplePtC_renameM_loc env_liftRen
  liftSessReC_bind_qfit liftSessReC_bind_sessOK_qfit liftSessReC_bind_uncond_qfit
  liftSessReC_caseOpt_qFree_qfit liftSessReC_caseOpt_qfit liftSessReC_ite_qfit_uncond
  liftSessReC_qfit_of_queriesIn_false liftSessReC_ret_bind_qFree_qfit liftSessReE_qfit
  noSamp_renameM_loc queriesIn_false_candFinishIterC queriesIn_false_chainSeedIterC
  queriesIn_false_ghostAcceptC queriesIn_false_knownSeedDecryptAtomicFastC
  queriesIn_false_liftCompEmpty queriesIn_false_modifyChainAcceptC
  queriesIn_false_parseRecvAtomicC queriesIn_false_renComp queriesIn_false_spqrRecvAtomicC
  reSampC_renameM_loc sessOK_qFree_with_eq)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


section Combinators
section AutoVars

variable {ℓ : ℕ} {qep : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto}
  {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem fits64 {w n : ℕ} (hw64 : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw64)

private theorem queriesIn_false_evalCKSAtomicC {L B_cap T Kc : ℕ} (idA idB : IdentityKey) {Γ : List (Ty sSig)} (inpE : Expr aSessOps Γ _) :
    QueriesIn (fun _ => False) (evalCKSAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB L B_cap T Kc inpE) :=
  ⟨trivial, queriesIn_false_knownSeedDecryptAtomicFastC idA idB _ _ _ _ _ _, trivial⟩

private theorem queriesIn_false_onAcceptPureAtomicC {L : ℕ} {Γ : List (Ty sSig)} (inpE : Expr aSessOps Γ _) :
    QueriesIn (fun _ => False) (onAcceptPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) L qep inpE) :=
  ⟨trivial, ⟨⟨queriesIn_false_ghostAcceptC _ _ _, trivial⟩, queriesIn_false_modifyChainAcceptC _ _ _ _⟩, trivial⟩

private theorem queriesIn_false_onAnswerPureAtomicC {L : ℕ} {Γ : List (Ty sSig)} (inpE : Expr aSessOps Γ _) :
    QueriesIn (fun _ => False) (onAnswerPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) L qep inpE) :=
  ⟨trivial, trivial, trivial, queriesIn_false_onAcceptPureAtomicC _⟩

private theorem foldr_findIdx_lt {α : Type} (p : α → Bool) : ∀ (ys : List α) (k : ℕ),
    (ys.foldr (fun x (acc : Option ℕ × ℕ) => (if p x then some 0 else acc.1.map (· + 1), acc.2 + 1)) (none, 0)).1 = some k → k < ys.length
  | [], _, h => nomatch h
  | x :: ys, k, h => by
      dsimp only [List.foldr] at h
      by_cases hp : p x = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h; exact Nat.succ_pos _
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨k0, hk0, rfl⟩ := h; exact Nat.succ_lt_succ (foldr_findIdx_lt p ys k0 hk0)

omit [SampleableType Pt] in
private theorem qFree_findChainIdxE {ιW : Type} {W : OracleSpec ιW} {Γ : List (Ty sSig)}
    {csE : Expr aSessOps Γ (.list (ghostChainT ℓ Pt))} {rkE : Expr aSessOps Γ _}
    (hcs : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) csE = true)
    (hrk : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) rkE = true) :
    qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) csE rkE) = true := by
  dsimp only [findChainIdxE, eLet, qFree]; rw [hcs, hrk]; rfl

omit [SampleableType Pt] in
private theorem findChainIdxE_eval_lt_five {Γ : List (Ty sSig)}
    {csE : Expr aSessOps Γ (.list (ghostChainT ℓ Pt))} {rkE : Expr aSessOps Γ _} {ρ : Env Γ} {ci : ℕ}
    (hci : (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) csE rkE).eval ρ = some ci) : ci < 5 := by
  let cs := csE.eval ρ; let rk := rkE.eval ρ
  let p : (ghostChainT ℓ Pt).denote → Bool := fun g =>
    match g.1 with
    | none => false
    | some pk => (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) .pkEq (.pair (.var .zero) (.var (.succ .zero)))).eval (.cons pk (.cons rk .nil))
  have heval : (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) csE rkE).eval ρ =
      ((cs.take 5).foldr (fun g (acc : Option ℕ × ℕ) => (if p g then some 0 else acc.1.map (· + 1), acc.2 + 1)) (none, 0)).1 := by
    dsimp only [findChainIdxE, eLet, Expr.eval, Expr.v0]
    congr 1; refine congrArg (fun f => List.foldr f (none, 0) (cs.take 5)) (funext fun g => funext fun acc => ?_)
    rcases g with ⟨_ | pk, _⟩ <;> rcases acc with ⟨_ | _, _⟩ <;> rfl
  rw [heval] at hci; exact lt_of_lt_of_le (foldr_findIdx_lt p (cs.take 5) ci hci) (List.length_take_le 5 cs)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem wireFig8CtShp_of_wireFig8CtShp {M W_cap nc : ℕ} [BitCodec Pt] {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hs0 : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp M nc) c0) (hserLe : c0.2.2.1.1.length ≤ W_cap) :
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c0 :=
  ⟨hs0.1, hs0.2.1, ⟨sat_bytes32_of_len_le hserLe, hs0.2.2.1.2⟩, hs0.2.2.2⟩

end AutoVars
end Combinators

section ChalQueryEncodingBound

private theorem qd_f8_of_sat {ℓ N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g₀ : SMTag) (htag : ([true] ++ fig8SmChalPrefix g₀).length ≤ 24)
    (sh : Shp ((fig8SmIface ℓ Pt).dom g₀)) (x : ((fig8SmIface ℓ Pt).dom g₀).denote)
    (hsat : Sat (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).dom g₀) sh x)
    (htb : 24 + tyDomBits ((fig8SmIface ℓ Pt).dom g₀) sh ≤ N) :
    sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (fig8SmWireBij ℓ Pt) N (.inr (.inr g₀)) x := by
  have hlay := layEnc_len_le_tyDomBits ((fig8SmIface ℓ Pt).dom g₀) (tyFlat_noTbl _ (fig8SmDom_tyFlat g₀)) sh x hsat
  have hb := fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x
  have hl : ((fig8SmChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] g₀).bits x).length ≤
      24 + (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).dom g₀) (tyFlat_noTbl _ (fig8SmDom_tyFlat g₀))) x).length := by
    rw [fig8SmChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
    exact Nat.add_le_add_right htag _
  have hinr : (BitCodec.encode (fig8ToQ ℓ Pt g₀ x)).length ≤
      (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length := by
    change _ ≤ (true :: BitCodec.encode (fig8ToQ ℓ Pt g₀ x)).length; simp only [List.length_cons]; omega
  dsimp only [sessChalQDom, fig8SmWireBij]; rw [← hb] at hinr
  exact ((hinr.trans hl).trans (Nat.add_le_add_left hlay 24)).trans htb

private theorem qd_dl_ij_of_wireFig8CtShp {ℓ W_cap nc N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hnc : nc < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N) {g₀ : SMTag} (hg : g₀ = .dl ∨ g₀ = .ij) :
    ∀ (x : ((fig8SmIface ℓ Pt).dom g₀).denote),
      (match g₀, x with
       | .dl, (_, c) => Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c
       | .ij, (_, c) => Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c
       | _, _ => False) →
      sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fig8SmWireBij ℓ Pt) N (.inr (.inr g₀)) x := by
  have hbnc : bits nc ≤ 62 := bits_le_of_lt_pow (by decide : 0 < 62) hnc
  rcases hg with rfl | rfl <;> intro x hx <;>
    exact qd_f8_of_sat _ (by decide) ((), wireFig8CtShp W_cap nc) x ⟨trivial, hx⟩
      ((by dsimp only [fig8SmIface, CryptoGames.SM.smIface, fig8CtT, fig8HdrT, lctT, wireSaltCtT, wireFig8CtShp, wireBytesShp, PtT, B, U64, BV256, tyDomBits]; linarith : _ ≤ 9 * W_cap + 1400).trans hCap)

end ChalQueryEncodingBound

section RecvSubtreeWalk
section AutoVars

variable {ℓ : ℕ} {w : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "f8BaseI" => sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "f8ReFn" => sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
local notation "lF8E" => liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "lF8C" => liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "f8Qd" => sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem liftSessReC_query_qFree_qfit {N : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {Γ : List (Ty sSig)} {g₀ : SMTag}
    {e : Expr aSessOps Γ ((fig8SmIface ℓ Pt).dom g₀)}
    (hqf : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) e = true) {ρ : Env Γ}
    (hqd : f8Qd N (.inr (.inr g₀)) (e.eval ρ)) :
    compQFit A (f8Qd N) (lF8C hw0 (Comp.query (I := fig8SmIface ℓ Pt) g₀ e)) ρ :=
  compQFit_congr (liftSessReC_query_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 g₀ e hqf) hqd

omit [BitCodec Pt] [SampleableType Pt] in
private theorem honestLookupE_ser_le {Lq : ℕ} {Γ : List (Ty sSig)}
    {sCE : Expr aSessOps Γ (simFullT ℓ Pt)} {qBE : Expr aSessOps Γ .bool} {wE : Expr aSessOps Γ (B 32)}
    {ρ : Env Γ} {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hc0 : (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) Lq sCE qBE wE).eval ρ = some c0)
    {b : (simBaseT ℓ Pt).denote} (hb : (sCE.eval ρ).1 = b) (hHon : HonestSerLeBase (ℓ := ℓ) (Pt := Pt) b) :
    c0.2.2.1.1.length ≤ (wE.eval ρ).length := by
  dsimp only [honestLookupE, eLet, eMapOpt, ssHonest, scBase, Expr.v0, Expr.v1, Expr.eval, Env.get] at hc0
  rcases hf : List.find? _ (List.take Lq ((Env.cons (t := .prod (simFullT ℓ Pt) (.prod .bool (B 32)))
      (sCE.eval ρ, (qBE.eval ρ, wE.eval ρ)) ρ).get Var.zero).1.1.2.2.2.2.1) with _ | wc
  · rw [hf] at hc0; exact nomatch hc0
  · rw [hf] at hc0; injection hc0 with hc0'; rw [← hc0']
    have hpred := List.find?_some hf
    exact honestSerLe_mem hHon (hb ▸ List.mem_of_mem_take (List.mem_of_find?_eq_some hf)) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpred).1)

private theorem semResyncAtomicC_qfit {W_cap j N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (idA idB : IdentityKey) (L qep T : ℕ)
    (hnc : natCap j < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N) {Γ : List (Ty sSig)}
    (inpE : Expr aSessOps Γ (resyncInpT ℓ Pt))
    (hqfInp : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) inpE = true) (ρ : Env Γ)
    (hc0 : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) (inpE.eval ρ).2.2.2.2.2.2.1) :
    compQFit A (f8Qd N) (lF8C hw0 (semResyncAtomicC idA idB L qep T inpE)) ρ := by
  dsimp only [semResyncAtomicC]
  exact liftSessReC_ret_bind_qFree_qfit (fig8SmWireBij ℓ Pt) hqfInp
    (liftSessReC_caseOpt_qFree_qfit (fig8SmWireBij ℓ Pt) rfl (fun _ => liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ _) fun _ _ =>
      liftSessReC_bind_uncond_qfit (fig8SmWireBij ℓ Pt)
        (liftSessReC_query_qFree_qfit rfl (qd_dl_ij_of_wireFig8CtShp hnc hCap (Or.inl rfl) ((inpE.eval ρ).2.1, (inpE.eval ρ).2.2.2.2.2.2.1) hc0))
        (fun _ => liftSessReC_qfit_of_queriesIn_false (fig8SmWireBij ℓ Pt) A _ (by dsimp only [QueriesIn]; exact ⟨trivial, trivial, queriesIn_false_onAcceptPureAtomicC _, trivial⟩) _))

private theorem semFwdAnswerAtomicC_qfit {W_cap j N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (idA idB : IdentityKey) (L qep T : ℕ)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N) {Γ : List (Ty sSig)}
    (inpE : Expr aSessOps Γ (fwdAnsInpT ℓ Pt))
    (hqfInp : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) inpE = true) (ρ : Env Γ)
    (hc' : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (inpE.eval ρ).2.2.2.2.2.2.2) :
    compQFit A (f8Qd N) (lF8C hw0 (semFwdAnswerAtomicC idA idB L qep T inpE)) ρ := by
  dsimp only [semFwdAnswerAtomicC]
  exact liftSessReC_ret_bind_qFree_qfit (fig8SmWireBij ℓ Pt) hqfInp
    (liftSessReC_bind_uncond_qfit (fig8SmWireBij ℓ Pt)
      (liftSessReC_ite_qfit_uncond (fig8SmWireBij ℓ Pt)
        (liftSessReC_query_qFree_qfit rfl (qd_dl_ij_of_wireFig8CtShp hnc1 hCap (Or.inl rfl) ((inpE.eval ρ).2.1, (inpE.eval ρ).2.2.2.2.2.2.2) hc'))
        (liftSessReC_query_qFree_qfit rfl (qd_dl_ij_of_wireFig8CtShp hnc1 hCap (Or.inr rfl) ((inpE.eval ρ).2.1, (inpE.eval ρ).2.2.2.2.2.2.2) hc')))
      (fun _ => liftSessReC_qfit_of_queriesIn_false (fig8SmWireBij ℓ Pt) A _ (by dsimp only [QueriesIn]; exact ⟨queriesIn_false_onAnswerPureAtomicC _, trivial⟩) _))

private theorem semFwdHookAtomicC_qfit {W_cap j N : ℕ} {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) {WD : SiteD aSessOps (reSampI f8BaseI (f8ReFn hw0))}
    (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ) (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {Binp : ℕ} (inpE : Expr aSessOps Γ (fwdHookInpT ℓ Pt))
    (hinp : SOKw A WD P (lF8E hw0 inpE)
      (fun _ x => (∀ c0, x.2.2.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) x.2.2.2.2.2.2.2.2) Binp)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w sEnc ρ) :
    compQFit A (f8Qd N) (lF8C hw0 (semFwdHookAtomicC idA idB L qep B_cap T Kc inpE)) ρ := by
  have hnc : natCap j < 2 ^ 62 := lt_of_le_of_lt (natCap_mono (Nat.le_succ j)) hnc1
  dsimp only [semFwdHookAtomicC]
  exact liftSessReC_bind_sessOK_qfit (fig8SmWireBij ℓ Pt) hinp hp hρ (liftSessReE_qfit (fig8SmWireBij ℓ Pt) A inpE ρ) fun x ⟨hhon, hc'⟩ _ =>
    liftSessReC_caseOpt_qFree_qfit (fig8SmWireBij ℓ Pt) rfl
      (fun _ => semFwdAnswerAtomicC_qfit A idA idB L qep T hnc1 hCap (fwhToAnsInp .v0) rfl (.cons x ρ) hc')
      (fun c0 hopt => liftSessReC_ite_qfit_uncond (fig8SmWireBij ℓ Pt)
        (liftSessReC_bind_uncond_qfit (fig8SmWireBij ℓ Pt)
          (liftSessReC_qfit_of_queriesIn_false (fig8SmWireBij ℓ Pt) A _ (queriesIn_false_evalCKSAtomicC idA idB _) _)
          (fun r? => liftSessReC_caseOpt_qFree_qfit (fig8SmWireBij ℓ Pt) rfl (fun _ => liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ _)
            (fun r0 _ => semResyncAtomicC_qfit A idA idB L qep T hnc hCap _ rfl (.cons r0 (.cons r? (.cons c0 (.cons x ρ)))) (hhon c0 hopt))))
        (semFwdAnswerAtomicC_qfit A idA idB L qep T hnc1 hCap (fwhToAnsInp .v1) rfl (.cons c0 (.cons x ρ)) hc'))

private theorem recvSameBranchAtomicC_qfit {W_cap j N : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ) {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (qc : QueryCode f8BaseI)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ N) {ρ₀ : Env [recvSameInpT ℓ Pt]}
    (hp₀ : let x := envHd ρ₀; SatE (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧ x.2.2.1.length ≤ W_cap ∧
      x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    compQFit A (f8Qd N) (lF8C hw0 (recvSameBranchAtomicC idA idB L qep B_cap T Kc .v0)) ρ₀ := by
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  rcases ρ₀ with (_ | ⟨x0, _ | _⟩); dsimp only [envHd] at hp₀; dsimp only [recvSameBranchAtomicC]
  refine liftSessReC_ret_bind_qFree_qfit (fig8SmWireBij ℓ Pt) rfl ?_
  let ρ₁ : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] := .cons x0 (.cons x0 .nil)
  refine liftSessReC_ite_qfit_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ ρ₁) ?_
  let P1 : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] → Prop := fun ρ' => envHd ρ' = x0
  have hgT := liftSessReE_fst_sessOK (Q₁ := fun _ t => t ≤ natCap (j + 1))
    (liftSessReE_snd_sessOK (Q₂ := fun _ (p : ℕ × ℕ × List ℕ) => p.1 ≤ natCap j)
      (getChainDE_sessOK hw64 (natCap j) (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P1)
        (Q := fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) cs)
        (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)) rfl fun ρ' hp' _ => by
          rcases ρ' with (_ | ⟨x, _⟩); dsimp only [P1, envHd] at hp'; subst hp'
          change SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j))
            (if (x.2.1 : Bool) = true then x.1.1.2.2.2.2.2.1.2 else x.1.1.2.2.2.2.2.1.1)
          by_cases hb : (x.2.1 : Bool) = true
          · simp only [hb, ↓reduceIte]; exact hp₀.1.1.2.2.2.2.2.1.2
          · simp only [hb]; exact hp₀.1.1.2.2.2.2.2.1.1)
        (noGrow_sessOK (P := P1) (rsmCi .v0) rfl (fun _ _ _ => trivial))) (fun _ _ hg => hg.2.1)) (fun _ _ hp => hp.trans hncLe)
  let Qc : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c'
  have hmkC := (mkCE_pred_sessOK hw64 hw192 Qc
    (noGrow_sessOK (P := P1) (rsmHonest .v0) rfl fun ρ' hp' _ c0 hc0 => by
      rcases ρ' with (_ | ⟨x, _⟩); dsimp only [P1, envHd] at hp'; subst hp'
      have hs0 := hp₀.2.2.2.2 c0 hc0; exact ⟨⟨hs0.1.1.trans hncLe, hs0.1.2⟩, hs0.2.1.trans hncLe, hs0.2.2⟩)
    ((liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hgT
        (noGrow_sessOK (P := P1) (Q := fun _ op => SatE (.opt PtT) (1, 768) op) (poT? (rsmParsed .v0)) rfl (fun _ _ _ => sat_optPt hPt _)))
      (noGrow_sessOK (P := P1) (Q := fun _ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ x0.2.2.1.length)
        (poLct (rsmParsed .v0)) rfl fun ρ' hp' _ => by rcases ρ' with (_ | ⟨x, _⟩); dsimp only [P1, envHd] at hp'; subst hp'; exact ⟨hp₀.2.2.1, hp₀.2.2.2.1⟩)).conseq
      (B' := 0) (Q' := Qc) (fun _ h => h) (fun _ _ _ ⟨⟨ht1, hT1⟩, hlct1, hlctLen⟩ => ⟨⟨ht1, hT1⟩, hlct1, ⟨sat_bytes32_of_len_le (hlctLen.trans hp₀.2.1), sat_u64 _⟩, sat_bv256 _⟩) (by omega))).conseq
    (B' := 16000) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hz := fun {t : Ty sSig} (e : Expr aSessOps _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P1) (Q := fun ρ' v => v = e.eval ρ') e hng (fun _ _ _ => rfl)
  have hfwdInp := (liftSessReE_pair_sessOK (hz (rsmSC .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmQ .v0) rfl)
      (liftSessReE_pair_sessOK (hz (rsmW .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmIsDel .v0) rfl)
        (liftSessReE_pair_sessOK (hz (.some (rsmCi .v0)) rfl) (liftSessReE_pair_sessOK (hz (poPk (rsmParsed .v0)) rfl)
          (liftSessReE_pair_sessOK (hz (poPq' (rsmParsed .v0)) rfl) (liftSessReE_pair_sessOK (hz (rsmHonest .v0) rfl) hmkC)))))))).conseq
    (Q' := fun _ (y : (fwdHookInpT ℓ Pt).denote) =>
      (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) y.2.2.2.2.2.2.2.2)
    (fun _ h => h) (fun ρ' _ hp' ⟨_, _, _, _, _, _, _, hhonEq, hcWire⟩ => by rcases ρ' with (_ | ⟨x, _⟩); rw [show x = x0 from hp'] at hhonEq; exact ⟨fun c0 hc0 => hp₀.2.2.2.2 c0 (hhonEq.symm.trans hc0), hcWire⟩) le_rfl
  exact semFwdHookAtomicC_qfit A idA idB L qep B_cap T Kc hnc1 hCap _ hfwdInp rfl ⟨hρ₀.1, hρ₀⟩

private theorem recvNewOfFwdC_qfit {W_cap j N : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ) {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (qc : QueryCode f8BaseI)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hncFit : Fits w (natCap (j + 1))) (hCap : 9 * W_cap + 1400 ≤ N) {ρ₀ : Env [recvNewInpT ℓ Pt]}
    (hp₀ : let x := envHd ρ₀; SatE (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧ RawSnapsWF x.1.2.2.2 ∧
      x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0))
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    compQFit A (f8Qd N) (lF8C hw0 (recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (semFwdHookAtomicC idA idB L qep B_cap T Kc .v0))) ρ₀ := by
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hnc1Step : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  rcases ρ₀ with (_ | ⟨inp0, _ | _⟩); dsimp only [envHd] at hp₀
  let ρ₀ : Env [recvNewInpT ℓ Pt] := .cons inp0 .nil
  dsimp only [recvNewOfFwdC]
  refine liftSessReC_ite_qfit_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ ρ₀) ?_
  have hambBind := recvNewSCAmbE_sessOK (A := A) (qc := qc) hw64 q j hncFit
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) (.fst .v0) rfl fun ρ' hp' _ => by rw [hp']; exact ⟨hp₀.1, hp₀.2.1⟩)
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) (Q := fun _ _ => True) (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
  refine liftSessReC_bind_sessOK_qfit (fig8SmWireBij ℓ Pt) hambBind rfl hρ₀ (liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ ρ₀) fun sAmb _ hsAmbFit => ?_
  let ρ₁ : Env [simFullT ℓ Pt, recvNewInpT ℓ Pt] := .cons sAmb ρ₀
  refine liftSessReC_ite_qfit_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ ρ₁) ?_
  refine liftSessReC_caseOpt_qfit (fig8SmWireBij ℓ Pt)
    (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := fun ρ' => ρ' = ρ₁)
      (Q := fun _ (opt : (Ty.opt (PtT (ℓ := ℓ) (Pt := Pt))).denote) => ∀ x, opt = some x → True)
      (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))) rfl (fun _ _ _ _ _ => trivial))
    (fun ρ' _ _ => liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ ρ') (fun ρ₂ hp₂ hρ₂ => ?_) rfl ⟨hsAmbFit, hρ₀⟩
  refine liftSessReC_ite_qfit_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ ρ₂) ?_
  let P2 : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] → Prop := fun ρ' => envTl ρ' = ρ₁
  let epE : Expr aSessOps [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] .nat := pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))
  have hep1_ok : SOKw A (WD16 hw0 qc) P2 (lF8E hw0 (.add epE (.nat 1))) (fun _ ep1 => ep1 ≤ natCap (j + 1)) 0 := by
    have hnoAdd : noOpE (.add epE (.nat 1)) = true := by dsimp only [noOpE]; simp [OuterDFSimF8SOKRecvSame.noOpE_of_noGrowE epE rfl]
    have hepLe : ∀ ρ', P2 ρ' → epE.eval ρ' ≤ natCap j := fun ρ' hp' => by
      rcases ρ' with (_ | ⟨_, tl⟩); rw [show tl = ρ₁ from hp']
      change (if (inp0.2.1 : Bool) = true then inp0.1.1.1.2.2.1.2 else inp0.1.1.1.2.2.1.1) ≤ natCap j
      by_cases hb : (inp0.2.1 : Bool) = true
      · simp only [hb, ↓reduceIte]; exact hp₀.1.1.1.2.2.1.2
      · simp only [hb]; exact hp₀.1.1.1.2.2.1.1
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hnoAdd)]
    exact SessOK.ret A _
      (fun ρ' hp' _ => ⟨OuterDFSimF8SOKRecvSame.exprFitsW_of_noGrowE w sEnc epE rfl ρ', fits64 hw64 (by norm_num), fits_mono ((Nat.add_le_add_right (hepLe ρ' hp') 1).trans hnc1Step) hncFit⟩)
      (fun ρ' hp' _ => (Nat.add_le_add_right (hepLe ρ' hp') 1).trans hnc1Step)
      (fun ρ' _ _ => le_of_eq (OuterDFSimF8SOKRecvSame.exprWork_of_noOpE _ _ hnoAdd ρ'))
  have hev2 := OuterDFSimF8SOKRecvNew.recvNewEvictedE_sessOK
    (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P2) (Q := fun _ _ => True) (.snd (.snd (.snd (.snd (.snd .v2))))) rfl (fun _ _ _ => trivial)) (hep1_ok <~T le_rfl)
  let Qc2 : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c'
  have hfb2 := (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hep1_ok
      (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P2) (Q := fun _ op => SatE (.opt PtT) (1, 768) op) (.some .v0) rfl (fun _ _ _ => sat_optPt hPt _)))
    (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P2) (Q := fun _ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ W_cap)
      (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))) rfl fun ρ' hp' _ => by rcases ρ' with (_ | ⟨_, tl⟩); rw [show tl = ρ₁ from hp']; exact ⟨hp₀.2.2.2.1, hp₀.2.2.2.2.1.trans hp₀.2.2.1⟩)).conseq
    (B' := 0) (Q' := Qc2) (fun _ h => h) (fun _ _ _ ⟨⟨ht1, hT1⟩, hlct1, hlctLen⟩ => ⟨⟨ht1, hT1⟩, hlct1, ⟨sat_bytes32_of_len_le hlctLen, sat_u64 _⟩, sat_bv256 _⟩) (by omega)
  have hc'Arg2 := (liftSessReE_ite_sessOK (Q := Qc2) hev2 (hfb2 <~ (Nat.zero_le 16000))
    ((mkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 Qc2
      (noGrow_sessOK (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ' hp' _ c0 hc0 => by
        rcases ρ' with (_ | ⟨_, tl⟩); rw [show tl = ρ₁ from hp'] at hc0
        have hs0 := hp₀.2.2.2.2.2 c0 hc0; exact ⟨⟨hs0.1.1.trans hncLe, hs0.1.2⟩, hs0.2.1.trans hncLe, hs0.2.2⟩) hfb2).conseq
      (B' := 16000) (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq
    (B' := 16000) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hhonArg2 : SOKw A (WD16 hw0 qc) P2 (lF8E hw0 (.ite (recvNewEvictedE (.snd (.snd (.snd (.snd (.snd .v2))))) (.add epE (.nat 1))) .none (.snd (.snd (.snd (.snd (.snd .v2)))))))
      (fun _ opt => ∀ c0, opt = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) 0 :=
    (liftSessReE_ite_sessOK (Q := fun _ opt => ∀ c0, opt = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0)
      hev2 (noGrow_sessOK .none rfl (fun _ _ _ _ h => nomatch h))
      (noGrow_sessOK (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ' hp' _ c0 hc0 => by rcases ρ' with (_ | ⟨_, tl⟩); rw [show tl = ρ₁ from hp'] at hc0; exact hp₀.2.2.2.2.2 c0 hc0)) <~ (by omega)
  have hz2 := fun {t : Ty sSig} (e : Expr aSessOps _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P2) (Q := fun ρ' v => v = e.eval ρ') e hng (fun _ _ _ => rfl)
  have hfwdInp2 := (liftSessReE_pair_sessOK (hz2 .v1 rfl) (liftSessReE_pair_sessOK (hz2 (.fst (.snd .v2)) rfl)
      (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd .v2))) rfl) (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.snd .v2)))) rfl)
        (liftSessReE_pair_sessOK (hz2 .none rfl) (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2)))))))) rfl)
          (liftSessReE_pair_sessOK (hz2 (.fst (.fst (.snd (.snd (.snd (.snd .v2)))))) rfl) (liftSessReE_pair_sessOK hhonArg2 hc'Arg2)))))))).conseq
    (Q' := fun _ (y : (fwdHookInpT ℓ Pt).denote) =>
      (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0) ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) y.2.2.2.2.2.2.2.2)
    (fun _ h => h) (fun _ _ _ ⟨_, _, _, _, _, _, _, hhonSat, hcWire⟩ => ⟨hhonSat, hcWire⟩) le_rfl
  exact callSub1C_qfit (fig8SmWireBij ℓ Pt) hfwdInp2 (fun ρf hpf hρf => semFwdHookAtomicC_qfit A idA idB L qep B_cap T Kc hnc1 hCap .v0
    (noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := fun ρ' => ρ' = ρf) .v0 rfl fun ρ' hp' _ => by rw [hp']; rcases ρf with (_ | ⟨_, _⟩); exact hpf) rfl hρf) hp₂.1 hρ₂

private theorem parseRecv_lift_eq (hw0 : 0 < w) {Γ : List (Ty sSig)} (idA idB : IdentityKey) (Bc : ℕ)
    (qBE : Expr aSessOps Γ .bool) (pqE wE : Expr aSessOps Γ (B 32)) :
    lF8C hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp (fig8SmIface ℓ Pt)) idA idB Bc qBE pqE wE) =
    lF8C hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB Bc qBE pqE wE) :=
  congrArg (lF8C hw0) (eq_of_heq (@Eq.rec _ (withAtomicSmp (fig8SmIface ℓ Pt))
    (fun J _ => HEq (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp (fig8SmIface ℓ Pt)) idA idB Bc qBE pqE wE)
      (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) J idA idB Bc qBE pqE wE))
    HEq.rfl (fig8SmIface ℓ Pt) rfl))

private theorem sessOK_parseRecv_fig8 {Bparse : ℕ} {hw1 hw0 : 0 < w}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {qc : QueryCode f8BaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {Q : Env Γ → (Ty.opt (parseOutT ℓ Pt)).denote → Prop}
    {idA idB : IdentityKey} {Bc : ℕ} {qBE : Expr aSessOps Γ .bool} {pqE wE : Expr aSessOps Γ (B 32)}
    (h : SOKw A (WD16 hw1 qc) P (lF8C hw1 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp (fig8SmIface ℓ Pt)) idA idB Bc qBE pqE wE)) Q Bparse) :
    SOKw A (WD16 hw0 qc) P (lF8C hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB Bc qBE pqE wE)) Q Bparse := by
  cases Subsingleton.elim hw1 hw0; exact (parseRecv_lift_eq hw1 idA idB Bc qBE pqE wE) ▸ h

private theorem parseRecv_fig8_qfit {N : ℕ} {hw0 : 0 < w} (A : AnsPred (reSampI f8BaseI (f8ReFn hw0)))
    {Γ : List (Ty sSig)} (idA idB : IdentityKey) (Bc : ℕ) (qBE : Expr aSessOps Γ .bool) (pqE wE : Expr aSessOps Γ (B 32)) (ρ : Env Γ) :
    compQFit A (f8Qd N) (lF8C hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB Bc qBE pqE wE)) ρ := by
  rw [← parseRecv_lift_eq hw0 idA idB Bc qBE pqE wE]
  exact liftSessReC_qfit_of_queriesIn_false (fig8SmWireBij ℓ Pt) A _ (queriesIn_false_parseRecvAtomicC (withAtomicSmp (fig8SmIface ℓ Pt)) idA idB Bc qBE pqE wE) ρ

private theorem recvHookOfBranchesC_qfit_of_branches {W_cap j N : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (idA idB : IdentityKey) {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (qc : QueryCode f8BaseI)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 A qc)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (sameBranchC : Comp aSessOps (fig8SmIface ℓ Pt) [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp aSessOps (fig8SmIface ℓ Pt) [recvNewInpT ℓ Pt] (recvOutT ℓ Pt))
    (hsame : ∀ ρs : Env [recvSameInpT ℓ Pt], (let x := envHd ρs; SatE (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
      x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0)) →
      EnvFitsW w sEnc ρs → compQFit A (f8Qd N) (lF8C hw0 sameBranchC) ρs)
    (hnew : ∀ ρn : Env [recvNewInpT ℓ Pt], (let x := envHd ρn; SatE (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
      RawSnapsWF x.1.2.2.2 ∧ x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
      x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
      (∀ c0, x.2.2.2.2.2 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0)) →
      EnvFitsW w sEnc ρn → compQFit A (f8Qd N) (lF8C hw0 newBranchC) ρn)
    {ρ₀ : Env [recvHookInpT ℓ Pt]}
    (hp₀ : SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₀).1 ∧ RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
      HonestSerLeBase (ℓ := ℓ) (Pt := Pt) (envHd ρ₀).1.1 ∧ (envHd ρ₀).2.2.1.length ≤ W_cap)
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    compQFit A (f8Qd N) (lF8C hw0 (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q sameBranchC newBranchC)) ρ₀ := by
  rcases ρ₀ with (_ | ⟨inp0, _ | _⟩); dsimp only [envHd] at hp₀
  let ρ₀ : Env [recvHookInpT ℓ Pt] := .cons inp0 .nil
  have hqFit : Fits w q := fits64 hw64 (by clear * - hq32; omega)
  have h232nc : 2 ^ 32 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by omega) hWio
  dsimp only [recvHookOfBranchesC]
  refine liftSessReC_ite_qfit_uncond (fig8SmWireBij ℓ Pt) (liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ ρ₀) ?_
  have hparseCall := sessOK_parseRecv_fig8 (hw0 := hw0) (parseRecvAtomicC_pw_sessOK hw64 hw192 hPt hℓ hWio A qc hCrypto idA idB (2 ^ 32) (by norm_num)
    (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) rfl fun ρ' hp' _ => by
      rw [hp']; refine pq_len_le_3600000_of_sat_pqShp (Pt := Pt) hℓ _ ?_
      change SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
        (if (inp0.2.1 : Bool) = true then inp0.1.1.2.1.2 else inp0.1.1.2.1.1)
      by_cases hb : (inp0.2.1 : Bool) = true
      · simp only [hb, ↓reduceIte]; exact hp₀.1.1.2.1.2
      · simp only [hb]; exact hp₀.1.1.2.1.1)
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) (.fst (.snd (.snd .v0))) rfl fun ρ' hp' _ => ⟨by rw [hp']; exact hp₀.2.2.2, rfl⟩))
  refine liftSessReC_bind_sessOK_qfit (fig8SmWireBij ℓ Pt) hparseCall rfl hρ₀ (parseRecv_fig8_qfit A idA idB (2 ^ 32) _ _ _ ρ₀) fun parseOpt hparsePost hparseFit => ?_
  let ρ₁ : Env [.opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt] := .cons parseOpt ρ₀
  refine liftSessReC_caseOpt_qFree_qfit (fig8SmWireBij ℓ Pt) rfl (fun _ => liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ ρ₁) fun parsed hpOpt => ?_
  have hparsedFit : ValFitsW w sEnc (parseOutT ℓ Pt) parsed := by rw [show parseOpt = some parsed from hpOpt] at hparseFit; exact hparseFit
  have hpInfo := hparsePost parsed hpOpt
  rcases hpInfo.2.2.2.2.2 with ⟨w0, hwEq, hlen8, _⟩
  have hlctLen : parsed.2.2.2.2.2.1.1.length ≤ inp0.2.2.1.length := by rw [show inp0.2.2.1 = w0 from hwEq]; exact le_trans (Nat.le_add_right _ 8) hlen8
  let ρ₂ : Env [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt] := .cons parsed ρ₁
  have hhonLkp := sessOK_qFree_with_eq (W := Fig8G Pt ℓ) rfl
    ((honestFindE_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100 (P := fun ρ' => ρ' = ρ₂)
      (sCE := .fst .v2) (qBE := .fst (.snd .v2)) (wE := .fst (.snd (.snd .v2)))
      (noGrow_sessOK _ rfl fun ρ' hp' _ => by rw [hp']; exact hp₀.1) (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
      (noGrow_sessOK _ rfl fun ρ' hp' _ => by rw [hp']; exact hp₀.2.2.2)).conseq
      (B' := q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) (fun _ h => h) (fun _ _ _ h => h) (by omega))
  refine liftSessReC_bind_sessOK_qfit (fig8SmWireBij ℓ Pt) hhonLkp rfl ⟨hparsedFit, hparseFit, hρ₀⟩ (liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ ρ₂)
    fun honOpt ⟨hhonPost, hhonEq⟩ hhonFit => ?_
  have hhonWire : ∀ c0, honOpt = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap j)) c0 := fun c0 hc0 =>
    wireFig8CtShp_of_wireFig8CtShp (M := L_honest ℓ) (hhonPost c0 hc0) ((honestLookupE_ser_le (hhonEq.symm.trans hc0) rfl hp₀.2.2.1).trans hp₀.2.2.2)
  exact liftSessReC_caseOpt_qFree_qfit (fig8SmWireBij ℓ Pt) (by apply qFree_findChainIdxE <;> rfl) (ρ := .cons honOpt ρ₂)
    (fun _ => callSub1C_qFree_qfit (fig8SmWireBij ℓ Pt) rfl (v := (inp0.1, inp0.2.1, inp0.2.2.1, inp0.2.2.2, parsed, honOpt)) rfl
      (hnew _ ⟨hp₀.1, hp₀.2.1, hp₀.2.2.2, hpInfo.2.2.2.2.1.trans h232nc, hlctLen, hhonWire⟩
        ⟨⟨hρ₀.1.1, hρ₀.1.2.1, hρ₀.1.2.2.1, hρ₀.1.2.2.2, hparsedFit, hhonFit⟩, trivial⟩))
    (fun ci hci => callSub1C_qFree_qfit (fig8SmWireBij ℓ Pt) rfl (v := (inp0.1, inp0.2.1, inp0.2.2.1, inp0.2.2.2, parsed, honOpt, ci)) rfl
      (hsame _ ⟨hp₀.1, hp₀.2.2.2, hpInfo.2.2.2.2.1.trans h232nc, hlctLen, hhonWire⟩
        ⟨⟨hρ₀.1.1, hρ₀.1.2.1, hρ₀.1.2.2.1, hρ₀.1.2.2.2, hparsedFit, hhonFit, fits64 hw64 (lt_trans (findChainIdxE_eval_lt_five hci) (by norm_num))⟩, trivial⟩))

private theorem recvHookOfBranchesC_qfit {W_cap qep j N : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (idA idB : IdentityKey) {hw0 : 0 < w}
    (A : AnsPred (reSampI f8BaseI (f8ReFn hw0))) (qc : QueryCode f8BaseI)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 A qc)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hCap : 9 * W_cap + 1400 ≤ N) {ρ₀ : Env [recvHookInpT ℓ Pt]}
    (hp₀ : SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₀).1 ∧ RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
      HonestSerLeBase (ℓ := ℓ) (Pt := Pt) (envHd ρ₀).1.1 ∧ (envHd ρ₀).2.2.1.length ≤ W_cap)
    (hρ₀ : EnvFitsW w sEnc ρ₀) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    compQFit A (f8Qd N) (lF8C hw0 (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp)) ρ₀ := by
  intro fwdSpec sameSpec newSpec
  have hnc1 : natCap (j + 1) < 2 ^ 62 := by dsimp only [natCap]; linarith
  have hncFit : Fits w (natCap (j + 1)) := fits64 hw64 (lt_trans hnc1 (by norm_num))
  exact recvHookOfBranchesC_qfit_of_branches hw64 hw192 hPt hℓ idA idB A qc hCrypto hq32 hWio sameSpec.comp newSpec.comp
    (fun _ hps hρs => compQFit_congr (congrArg (lF8C hw0) rfl)
      (recvSameBranchAtomicC_qfit hw64 hw192 hPt idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) A qc hnc1 hCap hps hρs))
    (fun _ hpn hρn => compQFit_congr (congrArg (lF8C hw0) rfl)
      (recvNewOfFwdC_qfit hw64 hw192 hPt idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) A qc hnc1 hncFit hCap hpn hρn))
    hp₀ hρ₀

theorem simHaltedStepDispatchC_recv_qfit {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp) {P : Env (.prod .bool (.prod (B 32) .bool) ::
      [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) → Prop}
    (hP : ∀ ρ₁, P ρ₁ → F8Reach ℓ q k (envHd (envTl ρ₁)) ∧
      envHd (envTl (envTl ρ₁)) = (e2eSessionCodec ℓ Pt).qenc inp ∧
      (envHd ρ₁).2.1.length ≤ L_inj ℓ n ∧ 9 * (envHd ρ₁).2.1.length + 1 ≤ n ∧
      HonestSerLeF8 (envHd (envTl ρ₁))) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
    let A : AnsPred J := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
      idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    let recvHookC := recvHookOfBranchesC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q sameSpec.comp newSpec.comp
    ∀ ρ₁, P ρ₁ → EnvFitsW w (aEnc ℓ Pt) ρ₁ →
      compQFit (I := J) (t := .prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (.bind (.ret (.ite (.snd (.snd .v0))
                (findRevHonestIdxE q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0)))
                .none))
            (.bind (callSub1C recvHookC (.pair (.fst .v2) .v1)) (.ret (.pair (.pair .none (.pair (.fst .v0) .none))
                  (.pair (.snd .v0)
                    (kemOnDeliverPostAtomicE q (.fst .v2) .v1 (.fst .v0) (.snd .v3)))))))) ρ₁ := by
  have _ := hqep; have _ := hQ
  intro hw0 J A Qd fwdSpec sameSpec newSpec recvHookC ρ₁ hp₁ hρ₁
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hpr := hP ρ₁ hp₁; let W_cap := (envHd ρ₁).2.1.length; let j := q - k
  have hjLt : j < q := by omega
  have hq1Fit : Fits w (q + 1) := fits64 hw64 (by clear * - hq32; omega)
  have hWioInj : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_of_le_outerSessXS (qep := qep) hw64 hℓ hW (by
    dsimp only [L_inj, L_honest, outerSessXS]; have := Nat.div_le_self n 9; linarith)
  have hWio : Fits w (400 * W_cap + 2 ^ 31) := fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 hpr.2.2.1) _) hWioInj
  let qc := f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
  have hjOpt : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (.ite (.snd (.snd .v0))
          (findRevHonestIdxE q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0))) .none))
      (fun _ _ => True) (q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) :=
    (liftSessReE_ite_sessOK (Q := fun _ _ => True) (noGrow_sessOK (.snd (.snd .v0)) rfl (fun _ _ _ => trivial))
      (findRevHonestIdxE_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j (L_inj ℓ n) hq1Fit (fits_mono (by omega) hWioInj) (P := P)
        (honestE := ssHonest (scBase (.fst .v1))) (qBE := .fst .v0) (wE := .fst (.snd .v0)) rfl rfl rfl fun ρ' hp' => by
          have hpr' := hP ρ' hp'; rcases ρ' with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨hpr'.1.1.1.1.2.2.2.2.1, hpr'.2.2.1⟩)
      ((noGrow_sessOK .none rfl (fun _ _ _ => trivial)) <~ (Nat.zero_le _))) <~ (Nat.zero_add _).le
  refine liftSessReC_bind_sessOK_qfit (fig8SmWireBij ℓ Pt) hjOpt hp₁ hρ₁ (liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ ρ₁) fun jOpt _ hjOptFit => ?_
  let ρ₂ := Env.cons jOpt ρ₁
  exact liftSessReC_bind_uncond_qfit (fig8SmWireBij ℓ Pt)
    (callSub1C_qfit (fig8SmWireBij ℓ Pt)
      (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := fun ρ' => ρ' = ρ₂)
        (Q := fun _ (x : (recvHookInpT ℓ Pt).denote) => Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
          RawSnapsWF x.1.2.2.2 ∧ HonestSerLeBase (ℓ := ℓ) (Pt := Pt) x.1.1 ∧ x.2.2.1.length ≤ W_cap)
        (.pair (.fst .v2) .v1) rfl fun ρ' hp' _ => by rw [hp']; rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨hpr.1.1.1, hpr.1.2, hpr.2.2.2.2, le_rfl⟩)
      (fun _ hph hρh => recvHookOfBranchesC_qfit hw64 hw192 hPt hℓ idA idB A qc
        (f8CryptoQuerySuite_opCap C K Dh encPt encT decT lam hw0 (fig8AnsCap ℓ q n))
        hq32 hjLt hWio (cap_dl_ij_of_wireLen hpr.2.2.2.1) hph hρh) rfl ⟨hjOptFit, hρ₁⟩)
    (fun _ => liftSessReE_qfit (fig8SmWireBij ℓ Pt) A _ _)

end AutoVars
end RecvSubtreeWalk



end Computational.Proofs.WordRAM.Session.OuterDFSimQFitF8Recv
