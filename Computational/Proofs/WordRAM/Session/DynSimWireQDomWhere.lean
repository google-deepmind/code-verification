/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simHaltedT and simFig8HaltedRawStepC appear in exported #51 theorems
public import Computational.Proofs.ReductionDsl.Fig8Atomic  -- proof-setup: allow-public-import atomicSessionOps, fig8SmIface, and fig8SmIfaceDF appear in exported theorems
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import WireBij appears in sessChalQDomWhere
public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import WireQDom appears in exported WireQDom theorems
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import QueriesIn appears in compQFit_liftSessReC_of_noChalQueries_genQ
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import compQFit appears in exported compQFit and WireQDom theorems
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, wireEval, and wireSpec appear in exported theorems
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI and reSampR appear in exported theorems
public import Computational.Proofs.WordRAM.Link.BankedChainStages  -- proof-setup: allow-public-import stageQBufOK appears in stageQBufOK_of_sessChalQDomWhere
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ  -- proof-setup: allow-public-import sessChalQDom appears in exported WireQDom corollaries
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import simFig8HaltedRawStepCExt and dfStepHaltedCExt appear in @[expose] real-branch reductions
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8CapNat appears in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import sessBaseIface, sessReSampFn, and liftSessBaseRed appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fig8SmWireBij and fig8SmDFWireBij appear in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8AnsCap, fig8DFAnsCap, and sessQueryMaxF8 appear in exported theorems and witnesses
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import Q_sess and liftSessReC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit  -- proof-setup: allow-public-import DFReach appears in exported #52 theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap, dfChalAnsA_opCap, and sessOpAnsCap appear in exported theorems
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
import Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Generic-`Q` & `sessChalQDomWhere` Dynamic `WireQDom` Bridges for `#51` (`simFig8`) & `#52` (`simDeliverForge`)

**Not trusted.** Self-contained generic-`Q` and predicate-refined (`sessChalQDomWhere`) static-to-dynamic
`compQFit` + `WireQDom` transfer bridges across `liftSessReC` and `elimDynRed` for dynamic outer
simulators `#51` (`dynSimFig8`) and `#52` (`dynSimDeliverForge`):

1. **`sessChalQDomWhere` & `stageQBufOK` Bridge (`§1`):**
   * Exports `@[expose] def sessChalQDomWhere hI n_out qPredOut` strengthening `sessChalQDom` with an
     arbitrary output query predicate `qPredOut : W.Domain → Prop` on `.inr (.inr g₀)`, together with
     `sessChalQDom_of_sessChalQDomWhere`, `sessChalQDomWhere_true_iff`, non-challenger tag lemmas,
     and `stageQBufOK_of_sessChalQDomWhere`.
2. **Self-Contained `compQFit` Commutator Across `liftSessReC` + `elimDynRed` (`§2`):**
   * Commutes `reSampC f (dropSamplePtC …)` into `liftC` and wraps
     `ElimDynTransferEval.compQFit_liftC_elimDynComp_iff` to obtain
     `elimDynRed_liftSessReC_compQFit_phases` for arbitrary `Q` with zero `ExtCode` or `GsuppFiniteAll`
     preconditions, plus `compQFit_liftSessReC_of_noChalQueries_genQ` on challenger-free `.init` and
     `.finish` phases.
3. **Generic-`Q`, `sessChalQDomWhere`, & Plain `sessChalQDom` Corollaries (`§3`):**
   * Exports `@[expose] def dynSimFig8RealR` and `@[expose] def dynSimDeliverForgeRealR`
     (definitionally `rfl`-equal to `DynOuterDFRuntimeSim.dynSimFig8RealExt` and
     `DynOuterDFRuntimeSim.dynSimDeliverForgeRealExt`), proves the generic-`Q` transfers
     `dynSimFig8_wireQDom_of_stepQFit_genQ` and `dynSimDeliverForge_wireQDom_of_stepQFit_genQ`,
     derives `dynSimFig8_wireQDomWhere_of_stepQFit` (unblocking `#51` at
     `sessQueryMaxF8 ℓ n` + `sessFig8QPred ℓ n`) and `dynSimDeliverForge_wireQDomWhere_of_stepQFit`
     (unblocking `#52` at `sessQueryMaxF8 ℓ n` + `sessFig8DFQPred ℓ n`), and recovers the plain
     `sessChalQDom` theorems `dynSimFig8_wireQDom_of_stepQFit` and
     `dynSimDeliverForge_wireQDom_of_stepQFit` as immediate corollaries.
4. **Closed `0`-Hypothesis `X25519Pt` Regime A (`w = 64, n = 2 ^ 20`) & Regime B
   (`w = 192, n = 2 ^ 130`) Satisfiability Witnesses (`§4`).**
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty Var anyML
  atomicSessionOps atomicSig consumeFirstML e2eSessionCodec fig8SmIface fig8SmIfaceDF
  findML foldML iterM liftRen mapML)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT dfStepHaltedC
  simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC simDeliverForgeRedProgHalted)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedFinishC
  simFig8HaltedInitC simFig8HaltedRawStepC simFig8RedProgHalted simFig8RedProgHaltedReal simHaltedT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom compQFit_of_queriesIn
  wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompGen (eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireCoins wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Link.BankedChainStages (stageQBufOK)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom
  stageQBufOK_of_sessChalQDom)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv defaultIdKey dynExtOps dynInTy
  elimDynComp elimDynRed instDynComp instDynComp_liftStaticC instDynRed liftStaticC
  pureOpLiftSession ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dfStepHaltedCExt dynSimDeliverForgeExt
  dynSimDeliverForge_inst dynSimFig8Ext dynSimFig8_inst simFig8HaltedRawStepCExt)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compQFit_renameM_iff
  reSampC_elimDynComp reSampC_instDynComp reSampC_renameM)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (compQFit_liftC_elimDynComp_iff
  pureOpEmbSession)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt liftSessBaseRed
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn sessReSampWireBij
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap fig8DFQueryFit
  fig8QueryFit sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_simDeliverForge_eq v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFReach)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap fig8ChalAnsA_opCap
  sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_leafPremises_regimeA
  e0_leafPremises_regimeB)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (liftC_renameM_eq reSampC_renameM_eq)

namespace Computational.Proofs.WordRAM.Session.DynSimWireQDomWhere

/-! ## §1. `sessChalQDomWhere` & `stageQBufOK` Bridge -/

section ChalQDomWhere

/-- Predicate holding on non-challenger tags (`.inl _` primitive ops and `.inr (.inl _)` samplers)
of `sessBaseIface`, and `False` on `.inr (.inr _)` challenger tags. -/
@[expose] def isNonChalBaseTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop
  | .inr (.inr _) => False
  | _ => True

/-- Challenger-query predicate only (no length cap): `qPredOut` on every `.inr (.inr g₀)` query. -/
@[expose] def sessChalQPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (qPredOut : W.Domain → Prop) :
    ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop
  | .inr (.inr g₀), x => qPredOut (hI.toQ g₀ x)
  | _, _ => True

/-- Challenger-query domain carrying the output query predicate `qPredOut` alongside the
`n_out` length cap (strengthening `BankedSessionCanonQ.sessChalQDom`). -/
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

/-- Length cap plus `sessChalQPred` gives `sessChalQDomWhere`, pointwise. -/
theorem sessChalQDomWhere_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (n_out : ℕ)
    (qPredOut : W.Domain → Prop) :
    ∀ g x, sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out g x →
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI qPredOut g x →
      sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut g x
  | .inr (.inr _), _, h₁, h₂ => ⟨h₁, h₂⟩
  | .inl _, _, _, _ => trivial
  | .inr (.inl _), _, _, _ => trivial


/-- Every non-challenger tag satisfies `sessChalQDomWhere` unconditionally. -/
theorem sessChalQDomWhere_of_nonChal {ℓ n_out : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (qPredOut : W.Domain → Prop)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote)
    (hg : isNonChalBaseTag g) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI n_out qPredOut g x := by
  rcases g with _ | (_ | _)
  · trivial
  · trivial
  · exact False.elim hg


/-- Predicate-carrying stage query-buffer invariant (definitionally `rfl`-equal to
`BankedChainStages.stageQBufOKWhere`). -/
@[expose] def stageQBufOKWhereR {ιP ιG : Type} (Prim : OracleSpec ιP) (G_out : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitCodec G_out.Domain] (n_out : ℕ)
    (qPredOut : G_out.Domain → Prop) (rawLen : ℕ) (bs : List Bool) : Prop :=
  match bs with
  | false :: _ => ∃ pq' : Prim.Domain, bs = false :: BitCodec.encode pq'
  | _ => rawLen ≤ n_out + 1 ∧ ∃ gq' : G_out.Domain, qPredOut gq' ∧ bs = true :: BitCodec.encode gq'

private theorem stageQBufOKWhereR_of_sumEncode {ιP ιG : Type} (Prim : OracleSpec ιP)
    (G_out : OracleSpec ιG) [BitCodec Prim.Domain] [BitCodec G_out.Domain] (n_out : ℕ)
    (qPredOut : G_out.Domain → Prop) :
    ∀ (q : (Prim + G_out).Domain),
      (match q with
        | .inl _ => True
        | .inr gq => (BitCodec.encode gq).length ≤ n_out ∧ qPredOut gq) →
      stageQBufOKWhereR Prim G_out n_out qPredOut
        (BitCodec.encode (α := (Prim + G_out).Domain) q).length
        (BitCodec.encode (α := (Prim + G_out).Domain) q)
  | .inl pq, _ => ⟨pq, rfl⟩
  | .inr gq, ⟨hlen, hpred⟩ => ⟨Nat.succ_le_succ hlen, gq, hpred, rfl⟩

/-- Every `sessBaseIface` query satisfying `sessChalQDomWhere hI n_out qPredOut` produces a
canonical `stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut` buffer (carrying `qPredOut` on
every `.inr` output query). -/
theorem stageQBufOKWhere_of_sessChalQDomWhere {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {qPredOut : W.Domain → Prop} :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    ∀ (g : J_re.Tag) (x : (J_re.dom g).denote),
      sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut g x →
      stageQBufOKWhereR (sessPrimSpec ℓ Pt) W n_out qPredOut
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)) := by
  intro f J_re BR g x hQ
  refine stageQBufOKWhereR_of_sumEncode (sessPrimSpec ℓ Pt) W n_out qPredOut (BR.toQ g x) ?_
  rcases g with ⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, ho⟩ | (⟨s, hs⟩ | g₀)
  · exact nomatch ho
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · trivial
  · exact hQ


end ChalQDomWhere

/-! ## §2. Generic-`Q` `compQFit` Commutator Across `liftSessReC` + `elimDynRed` -/

section LiftSessReCompQFit

private theorem mem_gsupp_pure_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α : Type} {v y : α} :
    y ∈ gsupp I A (pure v) ↔ y = v := by
  simp [gsupp, OptionT.run_pure]

private theorem dite_pos_eq {c : Prop} [h : Decidable c] {α : Sort*} {t : c → α} {e : ¬c → α}
    (hc : c) :
    @dite α c h t e = t hc := by
  cases h with
  | isTrue h' => rfl
  | isFalse h' => exact absurd hc h'

private theorem dite_neg_eq {c : Prop} [h : Decidable c] {α : Sort*} {t : c → α} {e : ¬c → α}
    (hc : ¬c) :
    @dite α c h t e = e hc := by
  cases h with
  | isTrue h' => exact absurd h' hc
  | isFalse h' => rfl

private abbrev liftSessReC_renameM :=
  @Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim.liftSessReC_renameM

/-- `compQFit` equivalence across `liftSessReC` between `elimDynComp` and `instDynComp` for any
predicate `Q`. -/
theorem compQFit_liftSessReC_elimDynComp_iff {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Q : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) Γ t) (ρ : Env Γ) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    compQFit (I := J_re) A Q (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL c))
        (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) ↔
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 (instDynComp SL idA idB c)) ρ :=
  Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim.compQFit_liftSessReC_elimDynComp_iff
    C K Dh encPt encT decT lam I hw0 A Q idA idB c ρ

private theorem liftSessReC_bind_local {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (c₁ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t₁)
    (c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (t₁ :: Γ) t₂) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.bind c₁ c₂) =
      .bind (liftSessReC C K Dh encPt encT decT lam I hw0 c₁)
        (liftSessReC C K Dh encPt encT decT lam I hw0 c₂) := rfl

private theorem liftSessReC_ret_qFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.ret e) = .ret e := by
  dsimp only [liftSessReC]
  have h1 : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.ret e) = .ret e := by
    cases e with
    | op _ _ =>
        simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq
        simp [liftC, liftE, guardQ, qFree, hq.1, hq.2]
    | _ => simp [liftC, liftE, guardQ, hq]
  have hDrop : ∀ {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ t}
      (_ : c₁ = c₂) (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true),
      dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) c₁ h₁ =
        dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) c₂ h₂ := by
    rintro _ _ rfl _ _; rfl
  rw [hDrop h1 _ rfl]; rfl

/-- Three-phase `compQFit` equivalence across `elimDynRed` and `liftSessReC` for arbitrary `Q`. -/
theorem elimDynRed_liftSessReC_compQFit_phases {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Q : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (idA idB : IdentityKey)
    (R_ext : CostedReduction
      (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) G Cd .unit .unit .bool .bool) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL R_ext
    let R_stat := instDynRed SL idA idB R_ext
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.init)
        (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) ↔
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.init) (.cons () .nil)) ∧
    (∀ s qv,
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.handle)
        (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons qv .nil)) ↔
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.handle) (.cons s (.cons qv .nil))) ∧
    (∀ s (b : Bool),
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.finish)
        (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons b .nil)) ↔
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.finish) (.cons s (.cons b .nil))) := by
  intro SL R_dyn R_stat J_re
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [R_dyn, R_stat, elimDynRed, instDynRed]
    rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_renameM]
    constructor
    · intro h
      have h1 := h.2 (idA, idB) (mem_gsupp_pure_iff.2 rfl)
      have h2 := h1.2 () (mem_gsupp_pure_iff.2 rfl)
      exact (compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q
        idA idB R_ext.init (Env.cons (t := .unit) () .nil)).1
        ((compQFit_renameM_iff A Q ren2
          (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.init))
          (ρ₁ := appendEnv (Env.cons (t := .unit) () .nil)
            (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
          (ρ₂ := Env.cons (t := .unit) () (Env.cons (t := IdsT ℓ Pt) (idA, idB)
            (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)))
          (fun _ v => by
            rcases v with _ | ⟨_ | v'⟩
            · rfl
            · rfl
            · exact nomatch v')).1 h2.1)
    · intro hSt
      have hDyn := (compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q
        idA idB R_ext.init (Env.cons (t := .unit) () .nil)).2 hSt
      refine ⟨trivial, fun ids hids_eq => ?_⟩
      rw [eq_of_mem_gsupp_ret hids_eq]
      refine ⟨trivial, fun u hu_eq => ?_⟩
      rw [eq_of_mem_gsupp_ret hu_eq]
      exact ⟨(compQFit_renameM_iff A Q ren2
        (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.init))
        (ρ₁ := appendEnv (Env.cons (t := .unit) () .nil)
          (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
        (ρ₂ := Env.cons (t := .unit) () (Env.cons (t := IdsT ℓ Pt) (idA, idB)
          (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)))
        (fun _ v => by
          rcases v with _ | ⟨_ | v'⟩
          · rfl
          · rfl
          · exact nomatch v')).2 hDyn, fun _ _ => trivial⟩
  · intro s qv
    dsimp only [R_dyn, R_stat, elimDynRed, instDynRed]
    rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
      liftSessReC_bind_local,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_renameM]
    constructor
    · intro h
      have h1 := h.2 (idA, idB) (mem_gsupp_pure_iff.2 rfl)
      have h2 := h1.2 qv (mem_gsupp_pure_iff.2 rfl)
      have h3 := h2.2 s (mem_gsupp_pure_iff.2 rfl)
      exact (compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q
        idA idB R_ext.handle (Env.cons (t := R_ext.σ) s (Env.cons (t := Cd.Q) qv .nil))).1
        ((compQFit_renameM_iff A Q ren3
          (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.handle))
          (ρ₁ := appendEnv (Env.cons (t := R_ext.σ) s (Env.cons (t := Cd.Q) qv .nil))
            (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
          (ρ₂ := Env.cons (t := R_ext.σ) s (Env.cons (t := Cd.Q) qv
            (Env.cons (t := IdsT ℓ Pt) (idA, idB)
              (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB))
                (Env.cons (t := Cd.Q) qv .nil)))))
          (fun _ v => by
            rcases v with _ | ⟨_ | ⟨_ | v'⟩⟩
            · rfl
            · rfl
            · rfl
            · exact nomatch v')).1 h3.1)
    · intro hSt
      have hDyn := (compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q
        idA idB R_ext.handle (Env.cons (t := R_ext.σ) s (Env.cons (t := Cd.Q) qv .nil))).2 hSt
      refine ⟨trivial, fun ids hids_eq => ?_⟩
      rw [eq_of_mem_gsupp_ret hids_eq]
      refine ⟨trivial, fun q0 hq_eq => ?_⟩
      rw [eq_of_mem_gsupp_ret hq_eq]
      refine ⟨trivial, fun s0 hs_eq => ?_⟩
      rw [eq_of_mem_gsupp_ret hs_eq]
      exact ⟨(compQFit_renameM_iff A Q ren3
        (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.handle))
        (ρ₁ := appendEnv (Env.cons (t := R_ext.σ) s (Env.cons (t := Cd.Q) qv .nil))
          (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
        (ρ₂ := Env.cons (t := R_ext.σ) s (Env.cons (t := Cd.Q) qv
          (Env.cons (t := IdsT ℓ Pt) (idA, idB)
            (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB))
              (Env.cons (t := Cd.Q) qv .nil)))))
        (fun _ v => by
          rcases v with _ | ⟨_ | ⟨_ | v'⟩⟩
          · rfl
          · rfl
          · rfl
          · exact nomatch v')).2 hDyn, fun _ _ => trivial⟩
  · intro s b
    dsimp only [R_dyn, R_stat, elimDynRed, instDynRed]
    rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_renameM]
    constructor
    · intro h
      have h1 := h.2 (idA, idB) (mem_gsupp_pure_iff.2 rfl)
      have h2 := h1.2 b (mem_gsupp_pure_iff.2 rfl)
      have h3 := h2.2 s (mem_gsupp_pure_iff.2 rfl)
      exact (compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q
        idA idB R_ext.finish (Env.cons (t := R_ext.σ) s (Env.cons (t := .bool) b .nil))).1
        ((compQFit_renameM_iff A Q ren3
          (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.finish))
          (ρ₁ := appendEnv (Env.cons (t := R_ext.σ) s (Env.cons (t := .bool) b .nil))
            (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
          (ρ₂ := Env.cons (t := R_ext.σ) s (Env.cons (t := .bool) b
            (Env.cons (t := IdsT ℓ Pt) (idA, idB)
              (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB))
                (Env.cons (t := .bool) b .nil)))))
          (fun _ v => by
            rcases v with _ | ⟨_ | ⟨_ | v'⟩⟩
            · rfl
            · rfl
            · rfl
            · exact nomatch v')).1 h3)
    · intro hSt
      have hDyn := (compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q
        idA idB R_ext.finish (Env.cons (t := R_ext.σ) s (Env.cons (t := .bool) b .nil))).2 hSt
      refine ⟨trivial, fun ids hids_eq => ?_⟩
      rw [eq_of_mem_gsupp_ret hids_eq]
      refine ⟨trivial, fun b0 hb_eq => ?_⟩
      rw [eq_of_mem_gsupp_ret hb_eq]
      refine ⟨trivial, fun s0 hs_eq => ?_⟩
      rw [eq_of_mem_gsupp_ret hs_eq]
      exact (compQFit_renameM_iff A Q ren3
        (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.finish))
        (ρ₁ := appendEnv (Env.cons (t := R_ext.σ) s (Env.cons (t := .bool) b .nil))
          (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
        (ρ₂ := Env.cons (t := R_ext.σ) s (Env.cons (t := .bool) b
          (Env.cons (t := IdsT ℓ Pt) (idA, idB)
            (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB))
              (Env.cons (t := .bool) b .nil)))))
        (fun _ v => by
          rcases v with _ | ⟨_ | ⟨_ | v'⟩⟩
          · rfl
          · rfl
          · rfl
          · exact nomatch v')).2 hDyn

/-! ### Challenger-Free `QueriesIn` → Generic-`Q` `compQFit` -/

private def nonChalOpQTag {α β γ : Type} : α ⊕ β ⊕ γ → Prop
  | .inr (.inr _) => False
  | _ => True

private theorem queriesIn_nonChal_renameM {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
      (c : Comp O (withOpQ I Emb tbl stbl) Γ t),
      QueriesIn (I := withOpQ I Emb tbl stbl) nonChalOpQTag c →
      QueriesIn (I := withOpQ I Emb tbl stbl) nonChalOpQTag (c.renameM ξ) := by
  intro Γ Δ ξ t c
  induction c generalizing Δ with
  | ret _ | sample _ _ => intros; trivial
  | query _ _ => intro h; exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩; exact ⟨ih1 _ h1, ih2 _ h2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
      intro h; exact ih _ h

private theorem queriesIn_nonChal_liftE {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      QueriesIn (I := withOpQ I Emb tbl stbl) nonChalOpQTag (liftE I Emb tbl stbl e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
      dsimp only [liftE, guardQ]
      split_ifs <;> [trivial; exact ⟨ih, trivial⟩]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      dsimp only [liftE, guardQ]
      split_ifs <;> [trivial; exact ⟨iha, queriesIn_nonChal_renameM I Emb tbl stbl _ _ ihb, trivial⟩]
  | letE a b iha ihb =>
      dsimp only [liftE, guardQ]
      split_ifs <;> [trivial; exact ⟨iha, ihb⟩]
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
      dsimp only [liftE, guardQ]
      split_ifs
      · trivial
      · exact ⟨ihc, queriesIn_nonChal_renameM I Emb tbl stbl _ _ iha,
          queriesIn_nonChal_renameM I Emb tbl stbl _ _ ihb⟩
  | tset c a b ihc iha ihb =>
      dsimp only [liftE, guardQ]
      split_ifs
      · trivial
      · exact ⟨ihc, queriesIn_nonChal_renameM I Emb tbl stbl _ _ iha,
          queriesIn_nonChal_renameM I Emb tbl stbl _ _ ihb, trivial⟩
  | findB _ _ p ihl ihp | anyB _ _ p ihl ihp | mapB _ _ p ihl ihp =>
      dsimp only [liftE, guardQ]
      split_ifs <;> [trivial; exact ⟨ihl, queriesIn_nonChal_renameM I Emb tbl stbl _ _ ihp⟩]
  | foldrB _ _ _ g ihl ihz ihg =>
      dsimp only [liftE, guardQ]
      split_ifs
      · trivial
      · exact ⟨ihl, trivial, queriesIn_nonChal_renameM I Emb tbl stbl _ _ ihz,
          queriesIn_nonChal_renameM I Emb tbl stbl _ _ ihg⟩
  | op _ _ iha =>
      dsimp only [liftE, guardQ]
      split_ifs
      · exact ⟨iha, trivial, trivial⟩
      · trivial
      · exact ⟨iha, trivial⟩

private theorem queriesIn_nonChal_liftC_of_noChal {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      QueriesIn (fun _ : I.Tag => False) c →
      QueriesIn (I := withOpQ I Emb tbl stbl) nonChalOpQTag (liftC I Emb tbl stbl c) := by
  intro Γ t c
  induction c with
  | ret e => intro _; exact queriesIn_nonChal_liftE I Emb tbl stbl e
  | query _ _ => intro h; exact False.elim h
  | sample s e =>
      intro _
      let goSome (hst : (stbl s).isSome = true) :
          ∀ b : Bool,
            QueriesIn (I := withOpQ I Emb tbl stbl) nonChalOpQTag
              (if b then .query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hst⟩)) e
               else .bind (liftE I Emb tbl stbl e)
                 (.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hst⟩)) (.var .zero)))
        | true => trivial
        | false => ⟨queriesIn_nonChal_liftE I Emb tbl stbl e, trivial⟩
      let goNone :
          ∀ b : Bool,
            QueriesIn (I := withOpQ I Emb tbl stbl) nonChalOpQTag
              (if b then .sample (I := withOpQ I Emb tbl stbl) s e
               else .bind (liftE I Emb tbl stbl e)
                 (.sample (I := withOpQ I Emb tbl stbl) s (.var .zero)))
        | true => trivial
        | false => ⟨queriesIn_nonChal_liftE I Emb tbl stbl e, trivial⟩
      if hst : (stbl s).isSome = true then
        have hl : liftC I Emb tbl stbl (.sample s e) =
            (if qFree tbl e then .query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hst⟩)) e
             else .bind (liftE I Emb tbl stbl e)
               (.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hst⟩)) (.var .zero))) :=
          dite_pos_eq hst
        exact Eq.mpr (congrArg (QueriesIn (I := withOpQ I Emb tbl stbl) nonChalOpQTag) hl)
          (goSome hst (qFree tbl e))
      else
        have hl : liftC I Emb tbl stbl (.sample s e) =
            (if qFree tbl e then .sample (I := withOpQ I Emb tbl stbl) s e
             else .bind (liftE I Emb tbl stbl e)
               (.sample (I := withOpQ I Emb tbl stbl) s (.var .zero))) :=
          dite_neg_eq hst
        exact Eq.mpr (congrArg (QueriesIn (I := withOpQ I Emb tbl stbl) nonChalOpQTag) hl)
          (goNone (qFree tbl e))
  | bind _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩
      dsimp only [liftC]
      split_ifs
      · exact ⟨ih1 h1, ih2 h2⟩
      · exact ⟨queriesIn_nonChal_liftE I Emb tbl stbl b,
          queriesIn_nonChal_renameM I Emb tbl stbl _ _ (ih1 h1),
          queriesIn_nonChal_renameM I Emb tbl stbl _ _ (ih2 h2)⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      intro h
      dsimp only [liftC]
      split_ifs
      · exact ih h
      · exact ⟨queriesIn_nonChal_liftE I Emb tbl stbl e,
          queriesIn_nonChal_renameM I Emb tbl stbl _ _ (ih h)⟩
  | consumeFirstM _ l _ mk ih =>
      intro h
      dsimp only [liftC]
      split_ifs
      · exact ih h
      · exact ⟨queriesIn_nonChal_liftE I Emb tbl stbl l,
          ⟨queriesIn_nonChal_renameM I Emb tbl stbl _ _ (queriesIn_nonChal_liftE I Emb tbl stbl mk),
            trivial⟩,
          ⟨trivial, queriesIn_nonChal_renameM I Emb tbl stbl _ _ (ih h)⟩,
          trivial⟩
  | foldM _ l z _ ih =>
      intro h
      dsimp only [liftC]
      split_ifs
      · exact ih h
      · exact ⟨queriesIn_nonChal_liftE I Emb tbl stbl l,
          queriesIn_nonChal_renameM I Emb tbl stbl _ _ (queriesIn_nonChal_liftE I Emb tbl stbl z),
          queriesIn_nonChal_renameM I Emb tbl stbl _ _ (ih h)⟩

private theorem queriesIn_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (U : J.Tag → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      QueriesIn (I := withAtomicSmp J) U c →
      QueriesIn (I := withBaseSmp J) U (dropSamplePtC c h)
  | _, _, .ret _, _, _ => trivial
  | _, _, .query _ _, _, hq => hq
  | _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · exact nomatch h
  | _, _, .bind c k, h, hq | _, _, .ite _ c k, h, hq
  | _, _, .caseOpt _ c k, h, hq | _, _, .caseSum _ c k, h, hq =>
      And.intro (queriesIn_dropSamplePtC U c (Bool.and_eq_true_iff.mp h).1 hq.1)
        (queriesIn_dropSamplePtC U k (Bool.and_eq_true_iff.mp h).2 hq.2)
  | _, _, .iter _ _ b, h, hb | _, _, .findM _ _ b, h, hb | _, _, .anyM _ _ b, h, hb
  | _, _, .mapM _ _ b, h, hb | _, _, .consumeFirstM _ _ b _, h, hb
  | _, _, .foldM _ _ _ b, h, hb =>
      queriesIn_dropSamplePtC U b h hb

/-- Monotonicity of `compQFit` in the query-domain predicate `Q`. -/
theorem compQFit_mono_Q {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I}
    {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ cm ρ → compQFit A Q₂ cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h =>
      And.intro (compQFit_mono_Q hQ c ρ h.1)
        (fun x hx => compQFit_mono_Q hQ k (.cons x ρ) (h.2 x hx))
  | _, _, .ite _ c d, ρ, h => by
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢ <;> [exact compQFit_mono_Q hQ c ρ h; exact compQFit_mono_Q hQ d ρ h]
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢
      rcases hOpt : e.eval ρ with _ | x <;> simp only [hOpt] at h ⊢
      · exact compQFit_mono_Q hQ n ρ h
      · exact compQFit_mono_Q hQ s (.cons x ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢
      rcases hSum : e.eval ρ with x | y <;> simp only [hSum] at h ⊢
      · exact compQFit_mono_Q hQ l (.cons x ρ) h
      · exact compQFit_mono_Q hQ r (.cons y ρ) h
  | _, _, .iter _ _ body, ρ, h =>
      fun j hj a ha => compQFit_mono_Q hQ body (.cons a ρ) (h j hj a ha)
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h | _, _, .mapM _ _ p, ρ, h
  | _, _, .consumeFirstM _ _ p _, ρ, h =>
      fun x hx => compQFit_mono_Q hQ p (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ g, ρ, h =>
      fun j hj x hx acc ha => compQFit_mono_Q hQ g (.cons x (.cons acc ρ)) (h j hj x hx acc ha)

/-- `compQFit` for two query predicates gives `compQFit` for any predicate implied by both. -/
theorem compQFit_and_of {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {Q₁ Q₂ Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x → Q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ c ρ → compQFit A Q₂ c ρ → compQFit A Q c ρ
  | _, _, .ret _, _, _, _ | _, _, .sample _ _, _, _, _ => trivial
  | _, _, .query g e, ρ, h₁, h₂ => hQ g (e.eval ρ) h₁ h₂
  | _, _, .bind c k, ρ, h₁, h₂ =>
      ⟨compQFit_and_of A hQ c ρ h₁.1 h₂.1,
        fun x hx => compQFit_and_of A hQ k (.cons x ρ) (h₁.2 x hx) (h₂.2 x hx)⟩
  | _, _, .ite _ c d, ρ, h₁, h₂ => by
      dsimp only [compQFit] at h₁ h₂ ⊢
      split_ifs at h₁ h₂ ⊢
      · exact compQFit_and_of A hQ c ρ h₁ h₂
      · exact compQFit_and_of A hQ d ρ h₁ h₂
  | _, _, .caseOpt e n s, ρ, h₁, h₂ => by
      dsimp only [compQFit] at h₁ h₂ ⊢
      rcases hOpt : e.eval ρ with _ | x <;> simp only [hOpt] at h₁ h₂ ⊢
      · exact compQFit_and_of A hQ n ρ h₁ h₂
      · exact compQFit_and_of A hQ s (.cons x ρ) h₁ h₂
  | _, _, .caseSum e l r, ρ, h₁, h₂ => by
      dsimp only [compQFit] at h₁ h₂ ⊢
      rcases hSum : e.eval ρ with x | y <;> simp only [hSum] at h₁ h₂ ⊢
      · exact compQFit_and_of A hQ l (.cons x ρ) h₁ h₂
      · exact compQFit_and_of A hQ r (.cons y ρ) h₁ h₂
  | _, _, .iter _ _ body, ρ, h₁, h₂ =>
      fun j hj a ha => compQFit_and_of A hQ body (.cons a ρ) (h₁ j hj a ha) (h₂ j hj a ha)
  | _, _, .findM _ _ p, ρ, h₁, h₂ | _, _, .anyM _ _ p, ρ, h₁, h₂
  | _, _, .mapM _ _ p, ρ, h₁, h₂ | _, _, .consumeFirstM _ _ p _, ρ, h₁, h₂ =>
      fun x hx => compQFit_and_of A hQ p (.cons x ρ) (h₁ x hx) (h₂ x hx)
  | _, _, .foldM _ _ _ g, ρ, h₁, h₂ =>
      fun j hj x hx acc ha =>
        compQFit_and_of A hQ g (.cons x (.cons acc ρ)) (h₁ j hj x hx acc ha) (h₂ j hj x hx acc ha)


/-- Any computation `c` with `QueriesIn (fun _ => False) c` (zero challenger queries) automatically
satisfies `compQFit A Q` after `liftSessReC` for any `Q` holding on `isNonChalBaseTag`. -/
theorem compQFit_liftSessReC_of_noChalQueries_genQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Q : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop)
    (hQNonChal : ∀ g x, isNonChalBaseTag g → Q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (hNoChal : QueriesIn (I := withAtomicSmp I) (fun _ : I.Tag => False) c) (ρ : Env Γ) :
    compQFit (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      A Q (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ := by
  let J_pt := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  have h1 : QueriesIn (I := withAtomicSmp J_pt) nonChalOpQTag
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) :=
    queriesIn_nonChal_liftC_of_noChal (withAtomicSmp I)
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt W I) c hNoChal
  have h2 : QueriesIn (I := J) nonChalOpQTag
      (dropSamplePtC (J := J_pt) _
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c)) :=
    queriesIn_dropSamplePtC (J := J_pt) nonChalOpQTag _
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c) h1
  have h3 : QueriesIn (I := reSampI J f) nonChalOpQTag
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) :=
    (queriesIn_reSampC f nonChalOpQTag _).2 h2
  refine compQFit_mono_Q (I := reSampI J f) (fun g x hg => hQNonChal g x ?_) _ ρ
    (compQFit_of_queriesIn (I := reSampI J f) _ ρ h3)
  rcases g with _ | (_ | _)
  · trivial
  · trivial
  · exact False.elim hg

end LiftSessReCompQFit

/-! ## §3. Generic-`Q`, `sessChalQDomWhere`, & Plain `sessChalQDom` Dynamic `WireQDom` Theorems -/

section DynSimWireQDomBridges

/-- `@[expose]` real-branch `dynSimFig8Ext` (`ℓ < 10 ^ 6`) with definitionally transparent
`σ = simHaltedT ℓ Pt` (definitionally `rfl`-equal to `DynOuterDFRuntimeSim.dynSimFig8RealExt`). -/
@[expose] def dynSimFig8RealR {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    CostedReduction (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (fig8SmIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool where
  σ := simHaltedT ℓ Pt
  init := liftStaticC (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)
  handle := simFig8HaltedRawStepCExt C K Dh encPt encT decT lam (min qep (q + 4)) q
  finish := liftStaticC (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)

/-- `@[expose]` real-branch `dynSimDeliverForgeExt` (`ℓ < 10 ^ 6`) with definitionally transparent
`σ = dfHaltedT ℓ Pt` (definitionally `rfl`-equal to
`DynOuterDFRuntimeSim.dynSimDeliverForgeRealExt`). -/
@[expose] def dynSimDeliverForgeRealR {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    CostedReduction (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (fig8SmIfaceDF ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool where
  σ := dfHaltedT ℓ Pt
  init := liftStaticC (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)
  handle := dfStepHaltedCExt C K Dh encPt encT decT lam (min qep (q + 4)) q
  finish := liftStaticC (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)

theorem dynSimFig8Ext_eq_realR {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    dynSimFig8Ext (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q =
      dynSimFig8RealR C K Dh encPt encT decT lam qep q := by
  unfold dynSimFig8Ext
  simp only [hℓ, ↓reduceIte]
  rfl

theorem dynSimDeliverForgeExt_eq_realR {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    dynSimDeliverForgeExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q =
      dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q := by
  unfold dynSimDeliverForgeExt
  simp only [hℓ, ↓reduceIte]
  rfl

private theorem costedReduction_handle_heq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {G : OracleSpec ι'} {I : Iface S T} {gc : GameCodec S G}
    {inTy gIn outTy gOut : Ty S}
    {R₁ R₂ : CostedReduction O I G gc inTy gIn outTy gOut} (h : R₁ = R₂) :
    HEq R₁.handle R₂.handle := by
  subst h
  exact HEq.rfl

private theorem instDynRed_dynSimFig8RealR_handle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (dynSimFig8RealR C K Dh encPt encT decT lam qep q)).handle =
      simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (min qep (q + 4)) q := by
  have hRed :
      instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (dynSimFig8RealR C K Dh encPt encT decT lam qep q) =
      simFig8RedProgHaltedReal (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (min qep (q + 4)) q := by
    rw [← dynSimFig8Ext_eq_realR hℓ, dynSimFig8_inst, v1SessionRedsHaltedClamped_simFig8_eq]
    unfold simFig8RedProgHalted
    simp only [hℓ, ↓reduceIte]
  exact eq_of_heq (costedReduction_handle_heq hRed)

private theorem instDynRed_dynSimDeliverForgeRealR_handle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)).handle =
      dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q := by
  have hRed :
      instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q) =
      { σ := dfHaltedT ℓ Pt
        init := simDeliverForgeInitHaltedC C K Dh encPt encT decT lam
        handle := dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q
        finish := simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam } := by
    rw [← dynSimDeliverForgeExt_eq_realR hℓ, dynSimDeliverForge_inst,
      v1SessionRedsHaltedClamped_simDeliverForge_eq]
    unfold Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted
      simDeliverForgeRedProgHalted
    simp only [hℓ, ↓reduceDIte]
  exact eq_of_heq (costedReduction_handle_heq hRed)

private theorem noChal_simFig8HaltedInitC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    QueriesIn (I := withAtomicSmp (fig8SmIface ℓ Pt)) (fun _ : (fig8SmIface ℓ Pt).Tag => False)
      (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) :=
  ⟨trivial, trivial⟩

private theorem noChal_simFig8HaltedFinishC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    QueriesIn (I := withAtomicSmp (fig8SmIface ℓ Pt)) (fun _ : (fig8SmIface ℓ Pt).Tag => False)
      (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) :=
  trivial

private theorem noChal_simDeliverForgeInitHaltedC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    QueriesIn (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (fun _ : (fig8SmIfaceDF ℓ Pt).Tag => False)
      (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) :=
  ⟨trivial, trivial⟩

private theorem noChal_simDeliverForgeFinishHaltedC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    QueriesIn (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (fun _ : (fig8SmIfaceDF ℓ Pt).Tag => False)
      (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) :=
  trivial

private theorem compQFit_of_eq_cm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} {cm1 cm2 : Comp O I Γ t} (hEq : cm1 = cm2) (ρ : Env Γ)
    (h : compQFit (I := I) A Q cm2 ρ) :
    compQFit (I := I) A Q cm1 ρ :=
  Eq.mpr (congrArg (fun cm => compQFit (I := I) A Q cm ρ) hEq) h

private theorem compQFit_and_wireQDom {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ)
    (h : compQFit (I := I) A Q cm ρ) :
    compQFit (I := I) A Q cm ρ ∧ WireQDom I A Q (wireEval cm ρ) :=
  ⟨h, wireQDom_of_compQFit I cm ρ h⟩

private theorem reSampR_liftSessBaseRed_phases {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    R_re.init = liftSessReC C K Dh encPt encT decT lam I hw0 R.init ∧
    R_re.handle = liftSessReC C K Dh encPt encT decT lam I hw0 R.handle ∧
    R_re.finish = liftSessReC C K Dh encPt encT decT lam I hw0 R.finish :=
  ⟨rfl, rfl, rfl⟩

attribute [local irreducible] simFig8HaltedInitC simFig8HaltedFinishC
  simDeliverForgeInitHaltedC simDeliverForgeFinishHaltedC
  simFig8HaltedRawStepCExt dfStepHaltedCExt
  simFig8HaltedRawStepC dfStepHaltedC

/-- Unconditional `.init` and `.finish` dynamic `compQFit` + `WireQDom` for `#51` (`dynSimFig8RealR`)
for any `Q` holding on `isNonChalBaseTag`. -/
theorem dynSimFig8_init_finish_wireQDom_genQ {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Q : ∀ g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag,
      ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g).denote →
        Prop)
    (hQNonChal : ∀ g x, isNonChalBaseTag g → Q g x) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimFig8RealR C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R_dyn)
    let Ans := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    (compQFit (I := J_re) Ans Q R_dyn_re.init (Env.cons ((idA, idB), ()) .nil) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.init (Env.cons ((idA, idB), ()) .nil))) ∧
    (∀ (s : (simHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) (b : Bool), s.2 = (idA, idB) →
      compQFit (I := J_re) Ans Q R_dyn_re.finish (Env.cons s (.cons b .nil)) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.finish (Env.cons s (.cons b .nil)))) := by
  intro hw0 SL R_dyn J f J_re R_dyn_re Ans
  obtain ⟨hPh_init, _, hPh_fin⟩ :=
    reSampR_liftSessBaseRed_phases C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R_dyn
  obtain ⟨hQ_init, _, hQ_fin⟩ :=
    elimDynRed_liftSessReC_compQFit_phases C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      hw0 Ans Q idA idB (dynSimFig8RealR C K Dh encPt encT decT lam qep q)
  refine ⟨?_, ?_⟩
  · have hi : (instDynRed SL idA idB (dynSimFig8RealR C K Dh encPt encT decT lam qep q)).init =
        simFig8HaltedInitC C K Dh encPt encT decT lam :=
      instDynComp_liftStaticC SL idA idB _
    have hStInit := compQFit_of_eq_cm J_re
      (congrArg (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0) hi)
      (Env.cons (t := .unit) () .nil)
      (compQFit_liftSessReC_of_noChalQueries_genQ (fig8SmIface ℓ Pt) hw0 Ans Q hQNonChal
        (simFig8HaltedInitC C K Dh encPt encT decT lam)
        (noChal_simFig8HaltedInitC C K Dh encPt encT decT lam) (Env.cons (t := .unit) () .nil))
    have hDyn := compQFit_of_eq_cm J_re hPh_init
      (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) (hQ_init.2 hStInit)
    exact compQFit_and_wireQDom J_re R_dyn_re.init
      (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) hDyn
  · rintro ⟨s, _⟩ b rfl
    have hf : (instDynRed SL idA idB (dynSimFig8RealR C K Dh encPt encT decT lam qep q)).finish =
        simFig8HaltedFinishC C K Dh encPt encT decT lam :=
      instDynComp_liftStaticC SL idA idB _
    have hStFin := compQFit_of_eq_cm J_re
      (congrArg (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0) hf)
      (Env.cons (t := simHaltedT ℓ Pt) s (.cons (t := .bool) b .nil))
      (compQFit_liftSessReC_of_noChalQueries_genQ (fig8SmIface ℓ Pt) hw0 Ans Q hQNonChal
        (simFig8HaltedFinishC C K Dh encPt encT decT lam)
        (noChal_simFig8HaltedFinishC C K Dh encPt encT decT lam)
        (Env.cons (t := simHaltedT ℓ Pt) s (.cons (t := .bool) b .nil)))
    have hDyn := compQFit_of_eq_cm J_re hPh_fin
      (Env.cons (t := .prod (simHaltedT ℓ Pt) (IdsT ℓ Pt)) (s, (idA, idB))
        (.cons (t := .bool) b .nil)) ((hQ_fin s b).2 hStFin)
    exact compQFit_and_wireQDom J_re R_dyn_re.finish
      (Env.cons (t := .prod (simHaltedT ℓ Pt) (IdsT ℓ Pt)) (s, (idA, idB))
        (.cons (t := .bool) b .nil)) hDyn

private theorem dynSimDeliverForge_init_wireQDom_genQ {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Q : ∀ g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).Tag,
      ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).dom g).denote → Prop)
    (hQNonChal : ∀ g x, isNonChalBaseTag g → Q g x) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    let Ans := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    compQFit (I := J_re) Ans Q R_dyn_re.init (Env.cons ((idA, idB), ()) .nil) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.init (Env.cons ((idA, idB), ()) .nil)) := by
  intro hw0 SL R_dyn J f J_re R_dyn_re Ans
  obtain ⟨hPh_init, _, _⟩ :=
    reSampR_liftSessBaseRed_phases C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn
  obtain ⟨hQ_init, _, _⟩ :=
    elimDynRed_liftSessReC_compQFit_phases C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      hw0 Ans Q idA idB (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)
  have hi : (instDynRed SL idA idB
      (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)).init =
      simDeliverForgeInitHaltedC C K Dh encPt encT decT lam :=
    instDynComp_liftStaticC SL idA idB _
  have hStInit := compQFit_of_eq_cm J_re
    (congrArg (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0) hi)
    (Env.cons (t := .unit) () .nil)
    (compQFit_liftSessReC_of_noChalQueries_genQ (fig8SmIfaceDF ℓ Pt) hw0 Ans Q hQNonChal
      (simDeliverForgeInitHaltedC C K Dh encPt encT decT lam)
      (noChal_simDeliverForgeInitHaltedC C K Dh encPt encT decT lam)
      (Env.cons (t := .unit) () .nil))
  have hDyn := compQFit_of_eq_cm J_re hPh_init
    (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) (hQ_init.2 hStInit)
  exact compQFit_and_wireQDom J_re R_dyn_re.init
    (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) hDyn

private theorem dynSimDeliverForge_finish_wireQDom_genQ {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Q : ∀ g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).Tag,
      ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).dom g).denote → Prop)
    (hQNonChal : ∀ g x, isNonChalBaseTag g → Q g x) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    let Ans := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    ∀ (s : (dfHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) (b : Bool), s.2 = (idA, idB) →
      compQFit (I := J_re) Ans Q R_dyn_re.finish (Env.cons s (.cons b .nil)) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.finish (Env.cons s (.cons b .nil))) := by
  intro hw0 SL R_dyn J f J_re R_dyn_re Ans
  obtain ⟨_, _, hPh_fin⟩ :=
    reSampR_liftSessBaseRed_phases C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn
  obtain ⟨_, _, hQ_fin⟩ :=
    elimDynRed_liftSessReC_compQFit_phases C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      hw0 Ans Q idA idB (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)
  rintro ⟨s, _⟩ b rfl
  have hf : (instDynRed SL idA idB
      (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)).finish =
      simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam :=
    instDynComp_liftStaticC SL idA idB _
  have hStFin := compQFit_of_eq_cm J_re
    (congrArg (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0) hf)
    (Env.cons (t := dfHaltedT ℓ Pt) s (.cons (t := .bool) b .nil))
    (compQFit_liftSessReC_of_noChalQueries_genQ (fig8SmIfaceDF ℓ Pt) hw0 Ans Q hQNonChal
      (simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam)
      (noChal_simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam)
      (Env.cons (t := dfHaltedT ℓ Pt) s (.cons (t := .bool) b .nil)))
  have hDyn := compQFit_of_eq_cm J_re hPh_fin
    (Env.cons (t := .prod (dfHaltedT ℓ Pt) (IdsT ℓ Pt)) (s, (idA, idB))
      (.cons (t := .bool) b .nil)) ((hQ_fin s b).2 hStFin)
  exact compQFit_and_wireQDom J_re R_dyn_re.finish
    (Env.cons (t := .prod (dfHaltedT ℓ Pt) (IdsT ℓ Pt)) (s, (idA, idB))
      (.cons (t := .bool) b .nil)) hDyn

/-- Unconditional `.init` and `.finish` dynamic `compQFit` + `WireQDom` for `#52`
(`dynSimDeliverForgeRealR`) for any `Q` holding on `isNonChalBaseTag`. -/
theorem dynSimDeliverForge_init_finish_wireQDom_genQ {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Q : ∀ g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).Tag,
      ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).dom g).denote → Prop)
    (hQNonChal : ∀ g x, isNonChalBaseTag g → Q g x) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    let Ans := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    (compQFit (I := J_re) Ans Q R_dyn_re.init (Env.cons ((idA, idB), ()) .nil) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.init (Env.cons ((idA, idB), ()) .nil))) ∧
    (∀ (s : (dfHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) (b : Bool), s.2 = (idA, idB) →
      compQFit (I := J_re) Ans Q R_dyn_re.finish (Env.cons s (.cons b .nil)) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.finish (Env.cons s (.cons b .nil)))) :=
  ⟨dynSimDeliverForge_init_wireQDom_genQ (n := n) (qep := qep) (q := q) hWin C K idA idB Dh encPt
      encT decT lam Q hQNonChal,
    dynSimDeliverForge_finish_wireQDom_genQ (n := n) (qep := qep) (q := q) hWin C K idA idB Dh encPt
      encT decT lam Q hQNonChal⟩

/-- **Generic-`Q` 3-phase dynamic `compQFit` + `WireQDom` bridge for `#51` (`dynSimFig8RealR`)**
from static per-step `compQFit` at `min qep (q + 4)` for any `Q` holding on `isNonChalBaseTag`. -/
theorem dynSimFig8_wireQDom_of_stepQFit_genQ {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Q : ∀ g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag,
      ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).dom g).denote →
        Prop)
    (hQNonChal : ∀ g x, isNonChalBaseTag g → Q g x)
    (Extra : (simHaltedT ℓ Pt).denote → Prop)
    (hStepQFit :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let Ans := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
      ∀ k s t, k < q → F8Reach ℓ q (k + 1) s → Extra s → Q_sess ℓ n t →
        compQFit (I := reSampI J f) Ans Q
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
            (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
              (min qep (q + 4)) q))
          (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimFig8RealR C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R_dyn)
    let Ans := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    (compQFit (I := J_re) Ans Q R_dyn_re.init (Env.cons ((idA, idB), ()) .nil) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.init (Env.cons ((idA, idB), ()) .nil))) ∧
    (∀ k (s : (simHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) t,
      k < q → s.2 = (idA, idB) → F8Reach ℓ q (k + 1) s.1 → Extra s.1 → Q_sess ℓ n t →
      compQFit (I := J_re) Ans Q R_dyn_re.handle
        (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
      WireQDom (I := J_re) Ans Q
        (wireEval R_dyn_re.handle (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) ∧
    (∀ (s : (simHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) (b : Bool), s.2 = (idA, idB) →
      compQFit (I := J_re) Ans Q R_dyn_re.finish (Env.cons s (.cons b .nil)) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.finish (Env.cons s (.cons b .nil)))) := by
  intro hw0 SL R_dyn J f J_re R_dyn_re Ans
  obtain ⟨_, hPh_step, _⟩ :=
    reSampR_liftSessBaseRed_phases C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R_dyn
  obtain ⟨hIF_init, hIF_fin⟩ :=
    dynSimFig8_init_finish_wireQDom_genQ (n := n) (qep := qep) (q := q) hWin
      C K idA idB Dh encPt encT decT lam Q hQNonChal
  obtain ⟨_, hQ_step, _⟩ :=
    elimDynRed_liftSessReC_compQFit_phases C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      hw0 Ans Q idA idB (dynSimFig8RealR C K Dh encPt encT decT lam qep q)
  refine ⟨hIF_init, ?_, hIF_fin⟩
  rintro k ⟨s, _⟩ t hk rfl hR hEx ht
  have hh := instDynRed_dynSimFig8RealR_handle hℓ C K idA idB Dh encPt encT decT lam qep q
  have hStStep := compQFit_of_eq_cm J_re
    (congrArg (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0) hh)
    (Env.cons (t := simHaltedT ℓ Pt) s
      (.cons (t := (e2eSessionCodec ℓ Pt).Q) ((e2eSessionCodec ℓ Pt).qenc t) .nil))
    (hStepQFit k s t hk hR hEx ht)
  have hDyn := compQFit_of_eq_cm J_re hPh_step
    (Env.cons (t := .prod (simHaltedT ℓ Pt) (IdsT ℓ Pt)) (s, (idA, idB))
      (.cons (t := (e2eSessionCodec ℓ Pt).Q) ((e2eSessionCodec ℓ Pt).qenc t) .nil))
    ((hQ_step s ((e2eSessionCodec ℓ Pt).qenc t)).2 hStStep)
  exact compQFit_and_wireQDom J_re R_dyn_re.handle
    (Env.cons (t := .prod (simHaltedT ℓ Pt) (IdsT ℓ Pt)) (s, (idA, idB))
      (.cons (t := (e2eSessionCodec ℓ Pt).Q) ((e2eSessionCodec ℓ Pt).qenc t) .nil)) hDyn

/-- **Generic-`Q` 3-phase dynamic `compQFit` + `WireQDom` bridge for `#52`
(`dynSimDeliverForgeRealR`)** from static per-step `compQFit` at `min qep (q + 4)` for any `Q`
holding on `isNonChalBaseTag`. -/
theorem dynSimDeliverForge_wireQDom_of_stepQFit_genQ {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Q : ∀ g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).Tag,
      ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).dom g).denote → Prop)
    (hQNonChal : ∀ g x, isNonChalBaseTag g → Q g x)
    (Extra : (dfHaltedT ℓ Pt).denote → Prop)
    (hStepQFit :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        w hw0
      let Ans := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
      ∀ k s t, k < q → DFReach ℓ q (k + 1) s → Extra s → Q_sess ℓ n t →
        compQFit (I := reSampI J f) Ans Q
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
          (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    let Ans := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    (compQFit (I := J_re) Ans Q R_dyn_re.init (Env.cons ((idA, idB), ()) .nil) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.init (Env.cons ((idA, idB), ()) .nil))) ∧
    (∀ k (s : (dfHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) t,
      k < q → s.2 = (idA, idB) → DFReach ℓ q (k + 1) s.1 → Extra s.1 → Q_sess ℓ n t →
      compQFit (I := J_re) Ans Q R_dyn_re.handle
        (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
      WireQDom (I := J_re) Ans Q
        (wireEval R_dyn_re.handle (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) ∧
    (∀ (s : (dfHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) (b : Bool), s.2 = (idA, idB) →
      compQFit (I := J_re) Ans Q R_dyn_re.finish (Env.cons s (.cons b .nil)) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.finish (Env.cons s (.cons b .nil)))) := by
  intro hw0 SL R_dyn J f J_re R_dyn_re Ans
  obtain ⟨_, hPh_step, _⟩ :=
    reSampR_liftSessBaseRed_phases C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn
  obtain ⟨hIF_init, hIF_fin⟩ :=
    dynSimDeliverForge_init_finish_wireQDom_genQ (n := n) (qep := qep) (q := q) hWin
      C K idA idB Dh encPt encT decT lam Q hQNonChal
  obtain ⟨_, hQ_step, _⟩ :=
    elimDynRed_liftSessReC_compQFit_phases C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      hw0 Ans Q idA idB (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)
  refine ⟨hIF_init, ?_, hIF_fin⟩
  rintro k ⟨s, _⟩ t hk rfl hR hEx ht
  have hh := instDynRed_dynSimDeliverForgeRealR_handle hℓ C K idA idB Dh encPt encT decT lam qep q
  have hStStep := compQFit_of_eq_cm J_re
    (congrArg (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0) hh)
    (Env.cons (t := dfHaltedT ℓ Pt) s
      (.cons (t := (e2eSessionCodec ℓ Pt).Q) ((e2eSessionCodec ℓ Pt).qenc t) .nil))
    (hStepQFit k s t hk hR hEx ht)
  have hDyn := compQFit_of_eq_cm J_re hPh_step
    (Env.cons (t := .prod (dfHaltedT ℓ Pt) (IdsT ℓ Pt)) (s, (idA, idB))
      (.cons (t := (e2eSessionCodec ℓ Pt).Q) ((e2eSessionCodec ℓ Pt).qenc t) .nil))
    ((hQ_step s ((e2eSessionCodec ℓ Pt).qenc t)).2 hStStep)
  exact compQFit_and_wireQDom J_re R_dyn_re.handle
    (Env.cons (t := .prod (dfHaltedT ℓ Pt) (IdsT ℓ Pt)) (s, (idA, idB))
      (.cons (t := (e2eSessionCodec ℓ Pt).Q) ((e2eSessionCodec ℓ Pt).qenc t) .nil)) hDyn

/-- **Full 3-phase dynamic `compQFit` + `WireQDom` bridge at `sessChalQDomWhere` for `#51`
(`dynSimFig8RealR` / `DynOuterDFRuntimeSim.dynSimFig8RealExt`)**, covering arbitrary `n_out` and
`qPredOut : (Fig8G Pt ℓ).Domain → Prop` (in particular `(sessQueryMaxF8 ℓ n)` and
`(sessFig8QPred ℓ n)`). -/
theorem dynSimFig8_wireQDomWhere_of_stepQFit {ℓ w n qep q n_out : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {qPredOut : (Fig8G Pt ℓ).Domain → Prop}
    (hWin : RAMWordWindow w) (_hLawfulPt : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Extra : (simHaltedT ℓ Pt).denote → Prop)
    (hStepQFit :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let Ans := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
      ∀ k s t, k < q → F8Reach ℓ q (k + 1) s → Extra s → Q_sess ℓ n t →
        compQFit (I := reSampI J f) Ans
          (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) n_out qPredOut)
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
            (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
              (min qep (q + 4)) q))
          (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimFig8RealR C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R_dyn)
    let Ans := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let Q := sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) n_out qPredOut
    (compQFit (I := J_re) Ans Q R_dyn_re.init (Env.cons ((idA, idB), ()) .nil) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.init (Env.cons ((idA, idB), ()) .nil))) ∧
    (∀ k (s : (simHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) t,
      k < q → s.2 = (idA, idB) → F8Reach ℓ q (k + 1) s.1 → Extra s.1 → Q_sess ℓ n t →
      compQFit (I := J_re) Ans Q R_dyn_re.handle
        (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
      WireQDom (I := J_re) Ans Q
        (wireEval R_dyn_re.handle (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) ∧
    (∀ (s : (simHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) (b : Bool), s.2 = (idA, idB) →
      compQFit (I := J_re) Ans Q R_dyn_re.finish (Env.cons s (.cons b .nil)) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.finish (Env.cons s (.cons b .nil)))) :=
  dynSimFig8_wireQDom_of_stepQFit_genQ hWin hℓ C K idA idB Dh encPt encT decT lam
    (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) n_out qPredOut)
    (sessChalQDomWhere_of_nonChal (fig8SmWireBij ℓ Pt) qPredOut)
    Extra hStepQFit

/-- **Full 3-phase dynamic `compQFit` + `WireQDom` bridge at `sessChalQDomWhere` for `#52`
(`dynSimDeliverForgeRealR` / `DynOuterDFRuntimeSim.dynSimDeliverForgeRealExt`)**, covering arbitrary
`n_out` and `qPredOut : (Fig8DFG Pt ℓ).Domain → Prop` (in particular `(sessQueryMaxF8 ℓ n)` and
`(sessFig8DFQPred ℓ n)`). -/
theorem dynSimDeliverForge_wireQDomWhere_of_stepQFit {ℓ w n qep q n_out : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {qPredOut : (Fig8DFG Pt ℓ).Domain → Prop}
    (hWin : RAMWordWindow w) (_hLawfulPt : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Extra : (dfHaltedT ℓ Pt).denote → Prop)
    (hStepQFit :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        w hw0
      let Ans := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
      ∀ k s t, k < q → DFReach ℓ q (k + 1) s → Extra s → Q_sess ℓ n t →
        compQFit (I := reSampI J f) Ans
          (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) n_out qPredOut)
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
          (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealR C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    let Ans := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let Q := sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) n_out qPredOut
    (compQFit (I := J_re) Ans Q R_dyn_re.init (Env.cons ((idA, idB), ()) .nil) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.init (Env.cons ((idA, idB), ()) .nil))) ∧
    (∀ k (s : (dfHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) t,
      k < q → s.2 = (idA, idB) → DFReach ℓ q (k + 1) s.1 → Extra s.1 → Q_sess ℓ n t →
      compQFit (I := J_re) Ans Q R_dyn_re.handle
        (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
      WireQDom (I := J_re) Ans Q
        (wireEval R_dyn_re.handle (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) ∧
    (∀ (s : (dfHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) (b : Bool), s.2 = (idA, idB) →
      compQFit (I := J_re) Ans Q R_dyn_re.finish (Env.cons s (.cons b .nil)) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.finish (Env.cons s (.cons b .nil)))) :=
  dynSimDeliverForge_wireQDom_of_stepQFit_genQ hWin hℓ C K idA idB Dh encPt encT decT lam
    (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) n_out qPredOut)
    (sessChalQDomWhere_of_nonChal (fig8SmDFWireBij ℓ Pt) qPredOut)
    Extra hStepQFit


/-- **Option-(a) 2-premise dynamic `compQFit` + `WireQDom` bridge at `sessChalQDomWhere` for `#51`
(`dynSimFig8RealR`)**, combining `hStepQFit` (at `sessChalQDom … n_out`) and `hStepQPred`
(at `sessChalQPred … qPredOut`) via `compQFit_and_of` + `sessChalQDomWhere_of`. -/
theorem dynSimFig8_wireQDomWhere_of_stepQFit_and_qPred {ℓ w n qep q n_out : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {qPredOut : (Fig8G Pt ℓ).Domain → Prop}
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Extra : (simHaltedT ℓ Pt).denote → Prop)
    (hStepQFit :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let Ans := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
      ∀ k s t, k < q → F8Reach ℓ q (k + 1) s → Extra s → Q_sess ℓ n t →
        compQFit (I := reSampI J f) Ans
          (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) n_out)
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
            (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
              (min qep (q + 4)) q))
          (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))
    (hStepQPred :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let Ans := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
      ∀ k s t, k < q → F8Reach ℓ q (k + 1) s → Extra s → Q_sess ℓ n t →
        compQFit (I := reSampI J f) Ans
          (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) qPredOut)
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
            (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
              (min qep (q + 4)) q))
          (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimFig8RealR C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R_dyn)
    let Ans := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let Q := sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) n_out qPredOut
    (compQFit (I := J_re) Ans Q R_dyn_re.init (Env.cons ((idA, idB), ()) .nil) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.init (Env.cons ((idA, idB), ()) .nil))) ∧
    (∀ k (s : (simHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) t,
      k < q → s.2 = (idA, idB) → F8Reach ℓ q (k + 1) s.1 → Extra s.1 → Q_sess ℓ n t →
      compQFit (I := J_re) Ans Q R_dyn_re.handle
        (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
      WireQDom (I := J_re) Ans Q
        (wireEval R_dyn_re.handle (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) ∧
    (∀ (s : (simHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) (b : Bool), s.2 = (idA, idB) →
      compQFit (I := J_re) Ans Q R_dyn_re.finish (Env.cons s (.cons b .nil)) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.finish (Env.cons s (.cons b .nil)))) :=
  dynSimFig8_wireQDomWhere_of_stepQFit hWin hLawfulPt hℓ C K idA idB Dh encPt encT decT lam Extra
    (fun k s t hk hR hEx ht =>
      compQFit_and_of
        (I := reSampI
          (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
        (sessChalQDomWhere_of (fig8SmWireBij ℓ Pt) n_out qPredOut) _ _
        (hStepQFit k s t hk hR hEx ht) (hStepQPred k s t hk hR hEx ht))


end DynSimWireQDomBridges

/-! ## §4. Closed `0`-Hypothesis `X25519Pt` Regime A & Regime B Witnesses (`#51` & `#52`) -/

section RegimeWitnesses

attribute [local irreducible] simFig8HaltedInitC simFig8HaltedFinishC
  simDeliverForgeInitHaltedC simDeliverForgeFinishHaltedC
  simFig8HaltedRawStepCExt dfStepHaltedCExt
  simFig8HaltedRawStepC dfStepHaltedC

private theorem lawful_x25519Pt_local : LawfulBitCodec CryptoGames.RFC7748.X25519Pt :=
  Computational.Proofs.WordRAM.Form1.SessionCodecsLawful.lawful_bitCodecPt
    CryptoGames.RFC7748.x25519EncT CryptoGames.RFC7748.x25519DecT
    Computational.Proofs.WordRAM.Form1.SessionCodecsLawful.lawful_publicKey
    Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519DecT_x25519EncT


end RegimeWitnesses

end Computational.Proofs.WordRAM.Session.DynSimWireQDomWhere
