/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMid  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSupportWhereQFit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.BlobAIQ
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Canonical `Auth.gdh` (`canonAuTGdhR`) Simulation & Resource Closers (`AuthGdhSimRes`)

Untrusted, proofs only (`Computational/Proofs/`). Imports static & phase bridges from
`AuthGdhSimCore` + `AuthGdhSimMid` and closes T-arm leaves `#5` (`PQ-AU-RES-gdh`: `AuthGdhCHT`,
`AuthGdhQCT`, `AuthGdhExecOKT`) and `#16` (`PQ-AU-SIM-gdh`: `KernelSim1` + `CanonDom1` on
`(canonAuthHeadlineRedsT S b w n).gdh`) across `RAMWordWindow w` (`64 ≤ w ≤ 192`) and both
bounded (`Regime A`: `w = 64, n = 2 ^ 20`) and unbounded (`Regime B`: `w = 192, n = 2 ^ 130`,
`ramWireMax`-free) wire regimes, parameterized over `(D : AuTGdhDynReachG, H : AuTGdhHonestReachG)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimRes

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec GameWireCodec OracleRAMTransducer RAMCfg
  RAMMacros RAMProgram RAMSnapshot ShortAnsAt TransducerWireSpec evalRAMPhase ramRunPhase stepFuel)
open _root_.ReductionDsl (Comp CostedReduction Env GameCodec Iface Ops PB Sig Ty pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes QueryBudget Setup authSpec
  primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin gdhWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  simulateQ_liftImpl wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit compileRedB gsupp_bind_elim phaseOKG_coup run_simulateQ_ansGuard_inl
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authRSer authRSer_bits pbSer pbSer_bits)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1HonestLeaves Arm1PhaseLeaves
  canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (wireRedR_queriesWithin_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds isGameKind0B
  isGameKindNonzeroB runRAMHandleLoop_coup2Kind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (evalRAMPhase_honest_wireIso
  phaseOKG_q_where_halts_queries shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG
  pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  SigDdhAnsHonest UnboundedAuthSide authNIO isGameKind isQueryBoundP_mono_pred pqChalAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhNatRCG canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (AuthGdhCHT AuthGdhQCT
  authGdhCHT_of_leaves canonAuthHeadlineRedsT canonAuthHeadlineRedsT_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonHB wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (AuthGdhSideNoWireMax
  localCanonAuTGdhR_eq_canonAuTGdhR ramPhaseHaltsAt_of_phaseOKG_narrow
  unboundedAuthSide_toNoWireMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSupportWhereQFit (supportWhere_subset_gsupp_of_qfit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns auTGdhShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (AuTGdhHonestReach
  AuTGdhHonestReachG hw0_of_side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer (auTGdhHonAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidNq (localCanonAuTGdh_finish_nq_le
  localCanonAuTGdh_handle_noDhSecrets localCanonAuTGdh_handle_nq_le localCanonAuTGdh_init_nq_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps (au_tgdh_queryCaps_of_ans)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp (AuSigDdhShortDom AuTGdhDynReach
  AuTGdhDynReachG auSigDdhShortDom_of_not_var auTGdhDelta0 auTGdhDelta1 auTGdhDeltaInit auTGdhHm
  authGame_kind_Zero_or_One authSigDdhDomShort_eq_authChalDomShort authSigDdhDomShort_of_not_var
  canonAuTGdhR_finish_compQFit_of canonAuTGdhR_handle_kind1_compQFit_of
  canonAuTGdhR_init_compQFit_of compQFit_mono_ans_dom gsupp_mono_ans isVarSigDdhTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit (auTGdh_init_core_honest
  auTGdh_init_core_unbounded auTGdh_reachInit_any gdhInHonest_cIn_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidStepFin (auTGdh_fin_core
  auTGdh_step_core)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidQFit (auSigDdh_hAns_shortDom
  auTGdhPhaseFacts auTGdh_hHA_honest auTGdh_hPA_shortDom auTGdh_qfit rem_step_counts)

export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuthGdhSideNoWireMax
  auTGdhAns auTGdhShortAns)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (AuTGdhHonestReachG
  AuTGdhHonestReach hw0_of_side)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer (auTGdhHonAns)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSupportWhereQFit (
  supportWhere_subset_gsupp_of_qfit)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMid (AuSigDdhShortDom
  AuTGdhDynReach AuTGdhDynReachG auTGdhPhaseFacts auTGdh_qfit)

section DynReachAndHeadlineClosers

/-! ### Zero-Unfolding Cast & Interface Bridges (`kiSdJ` ↔ `reSampI`, `localCanonAuTGdhR` ↔ `canonAuTGdhR`) -/

set_option linter.style.haveILetI false in
private theorem phaseOKG_kiSdJ_to_reSampI {w : ℕ} (hw0 : 0 < w)
    {A : AnsPred (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ t}
    {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : letI : BitCodec (Σ g : (kiSdJ w hw0).Tag, ((kiSdJ w hw0).dom g).denote) :=
           (kiSdWS w hw0).domCodec
         letI : BitCodec (Σ q : (Σ g : (kiSdJ w hw0).Tag, ((kiSdJ w hw0).dom g).denote),
           (wireSpec (kiSdJ w hw0)).Range q) := (kiSdWS w hw0).pairCodec
         PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc A p fuel snap bs cm ρ m Rel) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    PhaseOKG (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      w RAMMacros.none sEnc A p fuel snap bs cm ρ m Rel :=
  h

private theorem mem_wireEval_gsupp_reSampI_to_kiSdJ {w : ℕ} (hw0 : 0 < w)
    {A : AnsPred (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ t}
    {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) A (wireEval cm ρ)) :
    v ∈ gsupp (kiSdJ w hw0) A (wireEval (I := kiSdJ w hw0) cm ρ) :=
  hv

set_option linter.style.haveILetI false in
private theorem mem_ramRunPhase_reSampI_to_kiSdJ {w : ℕ} (hw0 : 0 < w)
    {A : AnsPred (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {v : Option (List Bool × RAMCfg numRegs)}
    (hv : letI := (kiSdWS w hw0).domCodec
          letI := (kiSdWS w hw0).pairCodec
          v ∈ supportWhere (fun q y => A q.1 q.2 y)
            (ramRunPhase (spec := wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)))
              w RAMMacros.none p fuel snap bs)) :
    letI : BitCodec (Σ g : (kiSdJ w hw0).Tag, ((kiSdJ w hw0).dom g).denote) :=
      (kiSdWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : (kiSdJ w hw0).Tag, ((kiSdJ w hw0).dom g).denote),
      (wireSpec (kiSdJ w hw0)).Range q) := (kiSdWS w hw0).pairCodec
    v ∈ supportWhere (wireAnsPred A)
      (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none p fuel snap bs) :=
  hv

private theorem compQFit_kiSdJ_to_reSampI {w : ℕ} (hw0 : 0 < w)
    {A : AnsPred (kiSdJ w hw0)}
    {Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ t}
    {ρ : Env Γ}
    (h : compQFit (I := kiSdJ w hw0) A Q cm ρ) :
    compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) A Q cm ρ :=
  h

private theorem isQueryBoundP_kiSdJ_to_reSampI {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ t}
    {ρ : Env Γ} {q : ℕ}
    (h : IsQueryBoundP (spec := unifSpec + wireSpec (kiSdJ w hw0))
      (wireEval (I := kiSdJ w hw0) cm ρ) (fun z => z.isRight = true) q) :
    IsQueryBoundP (wireEval (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) cm ρ)
      (fun z => z.isRight = true) q :=
  h

set_option linter.style.haveILetI false in
private theorem auTGdh_hPA_shortDom_reSampI {w : ℕ} (hw0 : 0 < w)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote)
    (hq : AuSigDdhShortDom g x)
    (hShort :
      letI := (kiSdWS w hw0).domCodec
      letI := (kiSdWS w hw0).pairCodec
      ShortAnsAt (wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)))
        (pqChalAnsBudget ∘ (kiSdWS w hw0).wireIso.toQ) ⟨g, x⟩ y) :
    auTGdhAns w hw0 g x y :=
  auTGdh_hPA_shortDom hw0 g x y hq hShort

theorem nq_init_cast_R {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {R₁ R₂ : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32)}
    (hEq : R₁ = R₂)
    (h : ∀ x : Bytes × Bytes, IsQueryBoundP (wireEval R₁.init (.cons x .nil))
      (fun q => q.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot))) :
    ∀ x : Bytes × Bytes, IsQueryBoundP (wireEval (I := kiSdJ w hw0) R₂.init (.cons x .nil))
      (fun z => z.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  subst hEq; exact h

theorem nq_fin_cast_R {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {R₁ R₂ : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32)}
    (hEq : R₁ = R₂)
    (h : ∀ (s : R₁.σ.denote) (bv : Bool),
      IsQueryBoundP (wireEval R₁.finish (.cons s (.cons bv .nil)))
        (fun q => q.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot))) :
    ∀ (s : R₂.σ.denote) (bv : Bool),
      IsQueryBoundP (wireEval (I := kiSdJ w hw0) R₂.finish (.cons s (.cons bv .nil)))
        (fun z => z.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  subst hEq; exact h

theorem nq_step_cast_R {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {R₁ R₂ : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32)}
    (hEq : R₁ = R₂)
    (h : ∀ (s : R₁.σ.denote) (t : AuthQuery S) (kk : Fin 2), authQueryKind t = kk.val →
      IsQueryBoundP (wireEval R₁.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun q => q.isRight = true) (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk)) :
    ∀ (s : R₂.σ.denote) (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val →
      IsQueryBoundP (wireEval (I := kiSdJ w hw0) R₂.handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun z => z.isRight = true) (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) := by
  subst hEq; exact h

theorem noDh_cast_R {S : Setup} {w : ℕ} (hw0 : 0 < w)
    {A₁ : AnsPred (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))}
    {A₂ : AnsPred (kiSdJ w hw0)} (hA : A₁ = A₂)
    {R₁ R₂ : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32)}
    (hEq : R₁ = R₂)
    (h : ∀ (s : R₁.σ.denote) (q : (authCodec S).Q.denote)
      (v : (authCodec S).R.denote × R₁.σ.denote),
      v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) A₁
        (wireEval R₁.handle (.cons s (.cons q .nil))) → NoDhSecretsAuth v.1) :
    ∀ (s : R₂.σ.denote) (q : (authCodec S).Q.denote)
      (v : (authCodec S).R.denote × R₂.σ.denote),
      v ∈ gsupp (kiSdJ w hw0) A₂ (wireEval (I := kiSdJ w hw0) R₂.handle (.cons s (.cons q .nil))) →
      NoDhSecretsAuth v.1 := by
  subst hEq; subst hA; exact h

def arm1PhaseLeaves_cast_tr {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ}
    {counts : Fin 2 → ℕ} {qI : ℕ} {qK : Fin 2 → ℕ} {qF : ℕ}
    {tr₁ tr₂ : OracleRAMTransducer} (h : tr₁ = tr₂)
    (L : Arm1PhaseLeaves S b w n nIO q_off counts qI qK qF pqChalAnsBudget (gdhWire (authGame S)) tr₁) :
    Arm1PhaseLeaves S b w n nIO q_off counts qI qK qF pqChalAnsBudget (gdhWire (authGame S)) tr₂ := by
  subst h; exact L

def arm1HonestLeaves_cast_tr {S : Setup} {b : QueryBudget} {w n : ℕ}
    {counts : Fin 2 → ℕ} {tr₁ tr₂ : OracleRAMTransducer} (h : tr₁ = tr₂)
    (L : Arm1HonestLeaves b w n counts GdhInHonest SigDdhAnsHonest (gdhWire (authGame S)) tr₁) :
    Arm1HonestLeaves b w n counts GdhInHonest SigDdhAnsHonest (gdhWire (authGame S)) tr₂ := by
  subst h; exact L

theorem compileRedB_congr_hw {S : Setup} {w : ℕ}
    (EC_fn : ∀ h : 0 < w, ExtCodeC pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w h)))
    (R_fn : ∀ h : 0 < w, CostedReduction pqAtomicOps
      (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w h))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (rc : RedCode) (ks : List ℕ) (h₁ h₂ : 0 < w) :
    withKindFuels (compileRedB 35 w (pqAuthEMF w) (EC_fn h₁) (R_fn h₁) rc) ks =
    withKindFuels (compileRedB 35 w (pqAuthEMF w) (EC_fn h₂) (R_fn h₂) rc) ks := by
  cases Subsingleton.elim h₁ h₂
  rfl

theorem kernelSim1_congr_hw {S : Setup} {w : ℕ} (hw₁ hw₂ : 0 < w)
    {Ans' : AnsPred pqAuthSigAndDdhIface}
    {Rd : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32)}
    {tr : OracleRAMTransducer} {qFuel : ℕ}
    {oa : OracleComp (unifSpec + authSpec S) Bool} {x : Bytes × Bytes}
    (h : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw₁)
      Ans' Rd (gdhWire (authGame S)) tr w qFuel oa x) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw₂)
      Ans' Rd (gdhWire (authGame S)) tr w qFuel oa x := by
  cases Subsingleton.elim hw₁ hw₂
  exact h

/-! ### Polymorphic `Arm1PhaseLeaves`, `Arm1HonestLeaves`, & `AuthGdhCHT` (`#5`) -/

section AbstractLeaves

variable {ι ιW ιT : Type} {G : OracleSpec ι} {W : OracleSpec ιW} {T : OracleSpec ιT}
  [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {S₀ : Sig} {O : Ops S₀} {J : Iface S₀ T}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {Cd : GameCodec S₀ G} {rIn out : Ty S₀}

private noncomputable def arm1PhaseLeaves_of_narrow
    {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
    {qI : ℕ} {qK : Fin 2 → ℕ} {qF : ℕ} {ansW : W.Domain → ℕ}
    {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
    (e : WireIso (wireSpec J) W) (B : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred J) (Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O J)
    (Rd : CostedReduction O J G Cd rIn .unit .bool out) (rc : RedCode) (ks : List ℕ)
    (Inv : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd.σ.denote → Prop)
    (Reach : ℕ → (Fin 2 → ℕ) → Rd.σ.denote → Prop)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec J) (ansW ∘ e.toQ) ⟨g, x⟩ y → A g x y)
    (hInit : ∀ x, (wire.cIn.encode x).length ≤ nIO →
      ∃ RelI : List Bool × RAMSnapshot numRegs → Unit × Rd.σ.denote → Prop,
        PhaseOKG w RAMMacros.none enc A (compileRedB B w E EC Rd rc).initP
          (compileRedB B w E EC Rd rc).tInit (RAMSnapshot.empty numRegs) (wire.cIn.encode x)
          Rd.init (.cons x .nil) id RelI ∧
        compQFit (fun g x y => A g x y ∧ ShortAnsAt (wireSpec J) (ansW ∘ e.toQ) ⟨g, x⟩ y)
          Q_dom Rd.init (.cons x .nil) ∧
        IsQueryBoundP (wireEval Rd.init (.cons x .nil)) (fun q => q.isRight = true) qI ∧
        (∀ {out : List Bool} {c_end : RAMCfg numRegs},
          some (out, c_end) ∈ supportWhere (fun q y => A q.1 q.2 y)
            (ramRunPhase (spec := wireSpec J) w RAMMacros.none
              (compileRedB B w E EC Rd rc).initP (compileRedB B w E EC Rd rc).tInit
              (RAMSnapshot.empty numRegs) (wire.cIn.encode x)) →
          ∀ a ∈ c_end.touched, a < canonSpace S b q_off nIO) ∧
        (∀ out sn v, v ∈ gsupp J A (wireEval Rd.init (.cons x .nil)) → RelI (out, sn) v →
          (∃ a tail, wire.cAIn.decode out = some (a, tail)) ∧
            Inv b.q_total counts sn v.2 ∧ Reach b.q_total counts v.2))
    (hFin : ∀ k rem snap s (c₀ : Bool), (wire.cAOut.encode c₀).length ≤ n →
      Inv k rem snap s → Reach k rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
      ∃ RelF : List Bool × RAMSnapshot numRegs → out.denote → Prop,
        PhaseOKG w RAMMacros.none enc A (compileRedB B w E EC Rd rc).finishP
          (compileRedB B w E EC Rd rc).tFin snap (wire.cAOut.encode c₀)
          Rd.finish (.cons s (.cons c₀ .nil)) id RelF ∧
        compQFit (fun g x y => A g x y ∧ ShortAnsAt (wireSpec J) (ansW ∘ e.toQ) ⟨g, x⟩ y)
          Q_dom Rd.finish (.cons s (.cons c₀ .nil)) ∧
        IsQueryBoundP (wireEval Rd.finish (.cons s (.cons c₀ .nil))) (fun q => q.isRight = true) qF ∧
        (∀ {out : List Bool} {c_end : RAMCfg numRegs},
          some (out, c_end) ∈ supportWhere (fun q y => A q.1 q.2 y)
            (ramRunPhase (spec := wireSpec J) w RAMMacros.none
              (compileRedB B w E EC Rd rc).finishP (compileRedB B w E EC Rd rc).tFin snap
              (wire.cAOut.encode c₀)) →
          ∀ a ∈ c_end.touched, a < canonSpace S b q_off nIO) ∧
        (∀ out sn o, RelF (out, sn) o → ∃ o' tail, wire.cOut.decode out = some (o', tail)))
    (hStep : ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
      wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
      Inv (k + 1) rem snap s → Reach (k + 1) rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
      ∃ RelS : List Bool × RAMSnapshot numRegs → Cd.R.denote × Rd.σ.denote → Prop,
        PhaseOKG w RAMMacros.none enc A (compileRedB B w E EC Rd rc).handleP
          (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)
          Rd.handle (.cons s (.cons (Cd.qenc t) .nil)) id RelS ∧
        compQFit (fun g x y => A g x y ∧ ShortAnsAt (wireSpec J) (ansW ∘ e.toQ) ⟨g, x⟩ y)
          Q_dom Rd.handle (.cons s (.cons (Cd.qenc t) .nil)) ∧
        IsQueryBoundP (wireEval Rd.handle (.cons s (.cons (Cd.qenc t) .nil)))
          (fun q => q.isRight = true) (qK kk) ∧
        (∀ {out : List Bool} {c_end : RAMCfg numRegs},
          some (out, c_end) ∈ supportWhere (fun q y => A q.1 q.2 y)
            (ramRunPhase (spec := wireSpec J) w RAMMacros.none
              (compileRedB B w E EC Rd rc).handleP
              (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)) →
          ∀ a ∈ c_end.touched, a < canonSpace S b q_off nIO) ∧
        (∀ out sn v, v ∈ gsupp J A (wireEval Rd.handle (.cons s (.cons (Cd.qenc t) .nil))) →
          RelS (out, sn) v →
          out = BitCodec.encode (wire.game.decR t out) ∧
            Inv k (Function.update rem kk (rem kk - 1)) sn v.2 ∧
            Reach k (Function.update rem kk (rem kk - 1)) v.2)) :
    Arm1PhaseLeaves S b w n nIO q_off counts qI qK qF ansW wire
      (withKindFuels (compileRedB B w E EC Rd rc) ks) where
  Good := fun k rem snap =>
    (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) ∧
      ∃ s, Inv k rem snap s ∧ Reach k rem s
  init x hx := by
    obtain ⟨RelI, hOK, hQF, hQB, hTch, hPostI⟩ := hInit x hx
    exact ramPhaseHaltsAt_of_phaseOKG_narrow e w RAMMacros.none enc A Q_dom
      (compileRedB B w E EC Rd rc).initP (compileRedB B w E EC Rd rc).tInit qI
      (canonSpace S b q_off nIO) ansW (RAMSnapshot.empty numRegs) (wire.cIn.encode x)
      Rd.init (.cons x .nil) id RelI _ hOK hQF hPA hQB (fun ho => hTch ho)
      (fun out sn v ht _ hvg hrel => by
        dsimp only [id] at hrel
        obtain ⟨hdec, hInv0, hRc0⟩ := hPostI out sn v hvg hrel
        exact ⟨ht, hdec, ht, v.2, hInv0, hRc0⟩)
  fin k rem snap hG c₀ hc := by
    obtain ⟨hT, s, hInv, hRc⟩ := hG
    obtain ⟨RelF, hOK, hQF, hQB, hTch, hPostF⟩ := hFin k rem snap s c₀ hc hInv hRc hT
    exact ramPhaseHaltsAt_of_phaseOKG_narrow e w RAMMacros.none enc A Q_dom
      (compileRedB B w E EC Rd rc).finishP (compileRedB B w E EC Rd rc).tFin qF
      (canonSpace S b q_off nIO) ansW snap (wire.cAOut.encode c₀)
      Rd.finish (.cons s (.cons c₀ .nil)) id RelF _ hOK hQF hPA hQB (fun ho => hTch ho)
      (fun out sn o ht _ _ hrel => by
        dsimp only [id] at hrel
        exact ⟨ht, hPostF out sn o hrel⟩)
  step k rem snap hG t kk hkind hrem hlen := by
    obtain ⟨hT, s, hInv, hRc⟩ := hG
    obtain ⟨RelS, hOK, hQF, hQB, hTch, hPostS⟩ := hStep k rem snap s t kk hkind hrem hlen hInv hRc hT
    exact ramPhaseHaltsAt_of_phaseOKG_narrow e w RAMMacros.none enc A Q_dom
      (compileRedB B w E EC Rd rc).handleP
      (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) (qK kk)
      (canonSpace S b q_off nIO) ansW snap (wire.game.encQ t)
      Rd.handle (.cons s (.cons (Cd.qenc t) .nil)) id RelS _ hOK hQF hPA hQB (fun ho => hTch ho)
      (fun out sn v ht _ hvg hrel => by
        dsimp only [id] at hrel
        obtain ⟨hcan, hInv', hRc'⟩ := hPostS out sn v hvg hrel
        exact ⟨ht, hcan, ht, v.2, hInv', hRc'⟩)

private noncomputable def arm1HonestLeaves_of_honestSt
    {b : QueryBudget} {w n : ℕ} {counts : Fin 2 → ℕ}
    {honestIn : rIn.denote → Prop} {honestW : (q : W.Domain) → W.Range q → Prop}
    {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
    (e : WireIso (wireSpec J) W) (B : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred J) (Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O J)
    (Rd : CostedReduction O J G Cd rIn .unit .bool out) (rc : RedCode) (ks : List ℕ)
    (Inv : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd.σ.denote → Prop)
    (Reach : ℕ → (Fin 2 → ℕ) → Rd.σ.denote → Prop)
    (HonestSt : Rd.σ.denote → Prop)
    (hHA : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), Q_dom g x → honestW (e.toQ ⟨g, x⟩) a' →
      A g x (e.ansBack ⟨g, x⟩ a'))
    (hInit : ∀ x, honestIn x →
      ∃ RelI : List Bool × RAMSnapshot numRegs → Unit × Rd.σ.denote → Prop,
        PhaseOKG w RAMMacros.none enc A (compileRedB B w E EC Rd rc).initP
          (compileRedB B w E EC Rd rc).tInit (RAMSnapshot.empty numRegs) (wire.cIn.encode x)
          Rd.init (.cons x .nil) id RelI ∧
        compQFit A Q_dom Rd.init (.cons x .nil) ∧
        (∀ out sn v, v ∈ gsupp J A (wireEval Rd.init (.cons x .nil)) → RelI (out, sn) v →
          Inv b.q_total counts sn v.2 ∧ Reach b.q_total counts v.2) ∧
        (∀ v ∈ supportWhere (fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y)
          (wireEval Rd.init (.cons x .nil)), HonestSt v.2))
    (hStep : ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
      wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
      Inv (k + 1) rem snap s → Reach (k + 1) rem s → HonestSt s →
      ∃ RelS : List Bool × RAMSnapshot numRegs → Cd.R.denote × Rd.σ.denote → Prop,
        PhaseOKG w RAMMacros.none enc A (compileRedB B w E EC Rd rc).handleP
          (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)
          Rd.handle (.cons s (.cons (Cd.qenc t) .nil)) id RelS ∧
        compQFit A Q_dom Rd.handle (.cons s (.cons (Cd.qenc t) .nil)) ∧
        (∀ out sn v, v ∈ gsupp J A (wireEval Rd.handle (.cons s (.cons (Cd.qenc t) .nil))) →
          RelS (out, sn) v →
          out = BitCodec.encode (Cd.rdec t v.1) ∧
            wire.game.decR t out = Cd.rdec t v.1 ∧
            Inv k (Function.update rem kk (rem kk - 1)) sn v.2 ∧
            Reach k (Function.update rem kk (rem kk - 1)) v.2) ∧
        (∀ v ∈ supportWhere (fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y)
          (wireEval Rd.handle (.cons s (.cons (Cd.qenc t) .nil))),
          (BitCodec.encode (Cd.rdec t v.1)).length ≤ n ∧ HonestSt v.2)) :
    Arm1HonestLeaves b w n counts honestIn honestW wire
      (withKindFuels (compileRedB B w E EC Rd rc) ks) where
  H := fun k rem snap => ∃ s, Inv k rem snap s ∧ Reach k rem s ∧ HonestSt s
  init x huv p₀ hp₀ := by
    let HonW : ∀ q : (wireSpec J).Domain, (wireSpec J).Range q → Prop :=
      fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y
    obtain ⟨RelI, hOK, hQF, hPostI, hHon⟩ := hInit x huv
    refine evalRAMPhase_honest_wireIso e HonW honestW (fun _ a ha => ⟨a, ha, rfl⟩)
      (post := fun _ sn => ∃ s, Inv b.q_total counts sn s ∧ Reach b.q_total counts s ∧ HonestSt s)
      ?_ p₀ hp₀
    refine evalRAMPhase_honest_of_where w RAMMacros.none _ _ _ (wire.cIn.encode x)
      HonW HonW (fun _ _ h => h)
      (fun _ sn => ∃ s, Inv b.q_total counts sn s ∧ Reach b.q_total counts s ∧ HonestSt s) ?_
    intro o ho
    obtain ⟨out, c, hsome, -, -, v, hvW, hvg, hrel⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none enc A Q_dom
        (compileRedB B w E EC Rd rc).initP (compileRedB B w E EC Rd rc).tInit
        (RAMSnapshot.empty numRegs) (wire.cIn.encode x) Rd.init (.cons x .nil) id RelI
        hOK hQF HonW (fun g x' _ hq ⟨a, ha, heq⟩ => heq ▸ hHA g x' a hq ha) o ho
    dsimp only [id] at hrel
    obtain ⟨hInv0, hRc0⟩ := hPostI out { data := c.data, touched := c.touched } v hvg hrel
    exact ⟨out, c, hsome, v.2, hInv0, hRc0, hHon v hvW⟩
  step k rem snap hG t kk hkind hrem hlen p hp := by
    let HonW : ∀ q : (wireSpec J).Domain, (wireSpec J).Range q → Prop :=
      fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y
    obtain ⟨s, hInv, hRc, hHon⟩ := hG
    obtain ⟨RelS, hOK, hQF, hPostS, hHon'⟩ := hStep k rem snap s t kk hkind hrem hlen hInv hRc hHon
    refine evalRAMPhase_honest_wireIso e HonW honestW (fun _ a ha => ⟨a, ha, rfl⟩)
      (post := fun out sn => out = BitCodec.encode (wire.game.decR t out) ∧
        out.length ≤ n ∧
        ∃ s', Inv k (Function.update rem kk (rem kk - 1)) sn s' ∧
          Reach k (Function.update rem kk (rem kk - 1)) s' ∧ HonestSt s')
      ?_ p hp
    refine evalRAMPhase_honest_of_where w RAMMacros.none _ _ snap
      (wire.game.encQ t) HonW HonW (fun _ _ h => h)
      (fun out sn => out = BitCodec.encode (wire.game.decR t out) ∧
        out.length ≤ n ∧
        ∃ s', Inv k (Function.update rem kk (rem kk - 1)) sn s' ∧
          Reach k (Function.update rem kk (rem kk - 1)) s' ∧ HonestSt s') ?_
    intro o ho
    obtain ⟨out, c, hsome, -, -, v, hvW, hvg, hrel⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none enc A Q_dom
        (compileRedB B w E EC Rd rc).handleP
        (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap
        (wire.game.encQ t) Rd.handle (.cons s (.cons (Cd.qenc t) .nil)) id RelS
        hOK hQF HonW (fun g x' _ hq ⟨a, ha, heq⟩ => heq ▸ hHA g x' a hq ha) o ho
    dsimp only [id] at hrel
    obtain ⟨hout, hdec, hInv', hRc'⟩ := hPostS out { data := c.data, touched := c.touched } v hvg hrel
    obtain ⟨hlenR, hHonS⟩ := hHon' v hvW
    exact ⟨out, c, hsome, by rw [hdec]; exact hout, by rw [hout]; exact hlenR,
      v.2, hInv', hRc', hHonS⟩

end AbstractLeaves

set_option linter.style.haveILetI false in
noncomputable def auTGdhPhaseLeaves_of_R_rc (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw0 : 0 < w)
    (R : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (rc : RedCode) (ks : List ℕ) (di d0 d1 hm : ℕ)
    (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (hRinit : ∀ (x : Bytes × Bytes),
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0) (wireEval (I := kiSdJ w hw0) R.init (.cons x .nil)),
        Reach2 0 0 v.2)
    (hRstep0 : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n → Reach2 c0 c1 s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (I := kiSdJ w hw0) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 (c0 + 1) c1 v.2)
    (hRstep1 : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 < authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t ≠ 0 → ((authGame S).encQ t).length ≤ n → Reach2 c0 c1 s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (I := kiSdJ w hw0) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 c0 (c1 + 1) v.2)
    (hInitCore : ∀ (x : Bytes × Bytes), ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n →
      letI := (kiSdWS w hw0).domCodec
      letI := (kiSdWS w hw0).pairCodec
      let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc
      PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (auTGdhAns w hw0) R0.initP R0.tInit
        (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x) R.init (.cons x .nil) id
        (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
          ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
            NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) di d0 d1 0 0 hm R.σ p.2 z.2) ∧
      (∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.initP R0.tInit
            (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x)) →
        (∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          ∃ a tail, (gdhWire (authGame S)).cAIn.decode out = some (a, tail)))
    (hFinCore : ∀ {c0 c1 : ℕ} (snap : RAMSnapshot numRegs) (s : R.σ.denote) (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
      NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) di d0 d1 c0 c1 hm R.σ snap s →
      Reach2 c0 c1 s →
      letI := (kiSdWS w hw0).domCodec
      letI := (kiSdWS w hw0).pairCodec
      let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc
      PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (auTGdhAns w hw0) R0.finishP R0.tFin snap
        ((gdhWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
          p.1 = (pbSer w 32 []).bits o) ∧
      ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
        ∀ {out : List Bool} {c_end : RAMCfg numRegs},
          some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
            (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.finishP R0.tFin snap
              ((gdhWire (authGame S)).cAOut.encode bv)) →
          ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)))
    (hStepCore : ∀ {c0 c1 : ℕ} (snap : RAMSnapshot numRegs) (s : R.σ.denote) (t : AuthQuery S),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ n →
      NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) di d0 d1 c0 c1 hm R.σ snap s →
      Reach2 c0 c1 s →
      letI := (kiSdWS w hw0).domCodec
      letI := (kiSdWS w hw0).pairCodec
      let fuel := stepFuel w (phaseFuel 35 rc.step R.handle) ks (authGame S) t
      let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
      let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
      PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (auTGdhAns w hw0)
        (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
        fuel snap ((authGame S).encQ t) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × R.σ.denote) =>
          p.1 = (authRSer w []).bits v.1 ∧
            NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) di d0 d1 c0' c1' hm R.σ p.2 v.2) ∧
      ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
        ∀ {out : List Bool} {c_end : RAMCfg numRegs},
          some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
            (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
              (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
              fuel snap ((authGame S).encQ t)) →
          ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)))
    (hQInit : ∀ x : Bytes × Bytes,
      compQFit (I := kiSdJ w hw0) (auTGdhShortAns w hw0) AuSigDdhShortDom R.init (.cons x .nil))
    (hQFin : ∀ (s : R.σ.denote) (bv : Bool),
      compQFit (I := kiSdJ w hw0) (auTGdhShortAns w hw0) AuSigDdhShortDom R.finish
        (.cons s (.cons bv .nil)))
    (hQStep0 : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n → Reach2 c0 c1 s →
      compQFit (I := kiSdJ w hw0) (auTGdhShortAns w hw0) AuSigDdhShortDom R.handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hQStep1 : ∀ (s : R.σ.denote) (t : AuthQuery S), (authGame S).kind t ≠ 0 →
      compQFit (I := kiSdJ w hw0) (auTGdhShortAns w hw0) AuSigDdhShortDom R.handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hNqInit : ∀ x : Bytes × Bytes, IsQueryBoundP (wireEval (I := kiSdJ w hw0) R.init (.cons x .nil))
      (fun z => z.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot)))
    (hNqFin : ∀ (s : R.σ.denote) (bv : Bool),
      IsQueryBoundP (wireEval (I := kiSdJ w hw0) R.finish (.cons s (.cons bv .nil)))
        (fun z => z.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot)))
    (hNqStep : ∀ (s : R.σ.denote) (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val →
      IsQueryBoundP (wireEval (I := kiSdJ w hw0) R.handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun z => z.isRight = true) (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk))
    (hNoDh : ∀ (s : R.σ.denote) (q : (authCodec S).Q.denote)
      (v : (authCodec S).R.denote × R.σ.denote),
      v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (I := kiSdJ w hw0) R.handle (.cons s (.cons q .nil))) →
      NoDhSecretsAuth v.1) :
    Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqChalAnsBudget (gdhWire (authGame S))
      (withKindFuels (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc)
        ks) :=
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let Inv : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop := fun k rem snap s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
    NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) di d0 d1
      (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) hm R.σ snap s
  let Reach : ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop := fun k rem s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
    Reach2 (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) s
  arm1PhaseLeaves_of_narrow (kiSdWS w hw0).wireIso 35 sEnc (auTGdhAns w hw0) AuSigDdhShortDom
    (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc ks Inv Reach
    (auTGdh_hPA_shortDom_reSampI hw0)
    (fun x hx => by
      have hCore := hInitCore x hx
      refine ⟨_, phaseOKG_kiSdJ_to_reSampI hw0 hCore.1,
        compQFit_mono_ans_dom (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
          (fun _ _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun _ _ h => h) _ _
          (compQFit_kiSdJ_to_reSampI hw0 (hQInit x)),
        isQueryBoundP_kiSdJ_to_reSampI hw0 (hNqInit x),
        fun ho => (hCore.2 (mem_ramRunPhase_reSampI_to_kiSdJ hw0 ho)).1,
        fun out sn v hvg ⟨_, hN⟩ =>
          ⟨⟨(), out, rfl⟩,
            ⟨le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hN⟩,
            ⟨le_rfl, le_rfl, by simp,
              by simpa only [Nat.sub_self] using
                hRinit x v (mem_wireEval_gsupp_reSampI_to_kiSdJ hw0 hvg)⟩⟩⟩)
    (fun k rem snap s c₀ _ hInv hRc hT => by
      obtain ⟨_, _, hsum, hN⟩ := hInv
      obtain ⟨_, _, _, hR2⟩ := hRc
      have hCore := hFinCore snap s c₀ (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) hN hR2
      refine ⟨_, phaseOKG_kiSdJ_to_reSampI hw0 hCore.1,
        compQFit_mono_ans_dom (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
          (fun _ _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun _ _ h => h) _ _
          (compQFit_kiSdJ_to_reSampI hw0 (hQFin s c₀)),
        isQueryBoundP_kiSdJ_to_reSampI hw0 (hNqFin s c₀),
        fun ho => hCore.2 hT (mem_ramRunPhase_reSampI_to_kiSdJ hw0 ho),
        fun out _ o hout => ?_⟩
      have heq : out = (pbSer w 32 []).bits o := hout
      rw [heq, pbSer_bits]
      exact ⟨o, [], by
        change BitCodec.decode (BitCodec.encode o) = some (o, [])
        simpa only [List.append_nil] using
          Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_bytes o []⟩)
    (fun k rem snap s t kk hk hrem hlen hInv hRc hT => by
      obtain ⟨hr0, hr1, hsum, hN⟩ := hInv
      obtain ⟨_, _, _, hR2⟩ := hRc
      obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
        rem_step_counts b hk hrem hr0 hr1 hsum
      have hCore := hStepCore snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hN hR2
      have hQstep : compQFit
          (fun g x y => auTGdhAns w hw0 g x y ∧
            ShortAnsAt (wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)))
              (pqChalAnsBudget ∘ (kiSdWS w hw0).wireIso.toQ) ⟨g, x⟩ y)
          AuSigDdhShortDom R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
        by_cases h0 : (authGame S).kind t = 0
        · exact compQFit_mono_ans_dom (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
            (fun _ _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun _ _ h => h) _ _
            (compQFit_kiSdJ_to_reSampI hw0 (hQStep0 (hk0 h0) (Nat.sub_le _ _) hlt h0 hlen hR2))
        · exact compQFit_mono_ans_dom (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
            (fun _ _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun _ _ h => h) _ _
            (compQFit_kiSdJ_to_reSampI hw0 (hQStep1 s t h0))
      refine ⟨_, phaseOKG_kiSdJ_to_reSampI hw0 hCore.1, hQstep,
        isQueryBoundP_kiSdJ_to_reSampI hw0 (hNqStep s t kk hk),
        fun ho => hCore.2 hT (mem_ramRunPhase_reSampI_to_kiSdJ hw0 ho),
        fun out sn v hvg hrel => ?_⟩
      have hout : out = (authRSer w []).bits v.1 := hrel.1
      have hN' := hrel.2
      have hvg' := mem_wireEval_gsupp_reSampI_to_kiSdJ hw0 hvg
      have hnoDh := hNoDh s _ v hvg'
      have hcan : out = BitCodec.encode ((authGame S).decR t out) := by
        rw [hout, authRSer_bits w [] t hnoDh, authGame_decR_encode]
      have hInv' : Inv k (Function.update rem kk (rem kk - 1)) sn v.2 :=
        ⟨hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩
      have hRc' : Reach k (Function.update rem kk (rem kk - 1)) v.2 := by
        refine ⟨hr0', hr1', hsum', ?_⟩
        rw [he0, he1]
        by_cases h0 : (authGame S).kind t = 0
        · simp only [h0, ↓reduceIte, Nat.add_zero]
          exact hRstep0 (hk0 h0) (Nat.sub_le _ _) hlt h0 hlen hR2 v hvg'
        · simp only [h0, ↓reduceIte, Nat.add_zero]
          exact hRstep1 (Nat.sub_le _ _) (hk1 h0) hlt h0 hlen hR2 v hvg'
      exact ⟨hcan, hInv', hRc'⟩)

set_option linter.style.haveILetI false in
noncomputable def auTGdhHonestLeaves_of_R_rc (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw0 : 0 < w) (hn : authWireMin ≤ n)
    (R : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (rc : RedCode) (ks : List ℕ) (di d0 d1 hm : ℕ)
    (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (HonestSt : R.σ.denote → Prop)
    (hRinit : ∀ (x : Bytes × Bytes),
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0) (wireEval (I := kiSdJ w hw0) R.init (.cons x .nil)),
        Reach2 0 0 v.2)
    (hRstep0 : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n → Reach2 c0 c1 s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (I := kiSdJ w hw0) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 (c0 + 1) c1 v.2)
    (hRstep1 : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 < authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t ≠ 0 → ((authGame S).encQ t).length ≤ n → Reach2 c0 c1 s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (I := kiSdJ w hw0) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 c0 (c1 + 1) v.2)
    (hHonInit : ∀ (x : Bytes × Bytes),
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)
        (wireEval (I := kiSdJ w hw0) R.init (.cons x .nil)),
        HonestSt v.2)
    (hHonStep : ∀ {s : R.σ.denote} {t : AuthQuery S},
      ((authGame S).encQ t).length ≤ n → HonestSt s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)
        (wireEval (I := kiSdJ w hw0) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ HonestSt v.2)
    (hInitCore : ∀ (x : Bytes × Bytes), ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n →
      letI := (kiSdWS w hw0).domCodec
      letI := (kiSdWS w hw0).pairCodec
      let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc
      PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (auTGdhAns w hw0) R0.initP R0.tInit
        (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x) R.init (.cons x .nil) id
        (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
          ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
            NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) di d0 d1 0 0 hm R.σ p.2 z.2))
    (hStepCore : ∀ {c0 c1 : ℕ} (snap : RAMSnapshot numRegs) (s : R.σ.denote) (t : AuthQuery S),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ n →
      NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) di d0 d1 c0 c1 hm R.σ snap s →
      Reach2 c0 c1 s →
      letI := (kiSdWS w hw0).domCodec
      letI := (kiSdWS w hw0).pairCodec
      let fuel := stepFuel w (phaseFuel 35 rc.step R.handle) ks (authGame S) t
      let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
      let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
      PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (auTGdhAns w hw0)
        (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
        fuel snap ((authGame S).encQ t) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × R.σ.denote) =>
          p.1 = (authRSer w []).bits v.1 ∧
            NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) di d0 d1 c0' c1' hm R.σ p.2 v.2))
    (hQInit : ∀ x : Bytes × Bytes,
      compQFit (I := kiSdJ w hw0) (auTGdhAns w hw0)
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) R.init (.cons x .nil))
    (hQStep0 : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n → Reach2 c0 c1 s →
      compQFit (I := kiSdJ w hw0) (auTGdhAns w hw0)
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) R.handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hQStep1 : ∀ (s : R.σ.denote) (t : AuthQuery S), (authGame S).kind t ≠ 0 →
      compQFit (I := kiSdJ w hw0) (auTGdhAns w hw0)
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) R.handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hNoDh : ∀ (s : R.σ.denote) (q : (authCodec S).Q.denote)
      (v : (authCodec S).R.denote × R.σ.denote),
      v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (I := kiSdJ w hw0) R.handle (.cons s (.cons q .nil))) →
      NoDhSecretsAuth v.1) :
    Arm1HonestLeaves b w n (authKindCounts b) GdhInHonest SigDdhAnsHonest (gdhWire (authGame S))
      (withKindFuels (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc)
        ks) :=
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let e := (kiSdWS w hw0).wireIso
  let Q_dom := AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)
  let Inv : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop := fun k rem snap s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
    NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) di d0 d1
      (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) hm R.σ snap s
  let Reach : ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop := fun k rem s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
    Reach2 (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) s
  have hPQ : ∀ (g : (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)).Tag)
      (x' : ((reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)).dom g).denote)
      (y : (wireSpec (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))).Range ⟨g, x'⟩),
      Q_dom g x' →
      (∃ a, SigDdhAnsHonest (e.toQ ⟨g, x'⟩) a ∧ e.ansBack ⟨g, x'⟩ a = y) →
      auTGdhHonAns w hw0 g x' y :=
    fun g x' _ hq hHon =>
      ⟨hHon, by
        rcases hHon with ⟨a, ha, rfl⟩
        exact auTGdh_hHA_honest hw0 g x' a
          ((authSigDdhDomShort_eq_authChalDomShort _ _ _ g x').mp hq) ha⟩
  have hHonA : ∀ (g : (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)).Tag)
      (x' : ((reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)).dom g).denote)
      (y : ((reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)).cod g).denote),
      auTGdhHonAns w hw0 g x' y → auTGdhAns w hw0 g x' y :=
    fun _ _ _ h => h.2
  arm1HonestLeaves_of_honestSt e 35 sEnc (auTGdhAns w hw0) Q_dom
    (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc ks Inv Reach HonestSt
    (fun g x' a hq ha =>
      auTGdh_hHA_honest hw0 g x' a
        ((authSigDdhDomShort_eq_authChalDomShort _ _ _ g x').mp hq) ha)
    (fun x huv => by
      have hx_fit : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n :=
        gdhInHonest_cIn_len_le hn huv
      have hCore := hInitCore x hx_fit
      have hQi := compQFit_kiSdJ_to_reSampI hw0 (hQInit x)
      refine ⟨_, phaseOKG_kiSdJ_to_reSampI hw0 hCore, hQi,
        fun _ sn v hvg ⟨_, hN⟩ =>
          ⟨⟨le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hN⟩,
            ⟨le_rfl, le_rfl, by simp,
              by simpa only [Nat.sub_self] using
                hRinit x v (mem_wireEval_gsupp_reSampI_to_kiSdJ hw0 hvg)⟩⟩,
        fun v hv => hHonInit x v
          (mem_wireEval_gsupp_reSampI_to_kiSdJ hw0
            (supportWhere_subset_gsupp_of_qfit
              (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
              hPQ hHonA R.init (.cons x .nil) hQi hv))⟩)
    (fun k rem snap s t kk hk hrem hlen hInv hRc hHon => by
      obtain ⟨hr0, hr1, hsum, hN⟩ := hInv
      obtain ⟨_, _, _, hR2⟩ := hRc
      obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
        rem_step_counts b hk hrem hr0 hr1 hsum
      have hCore := hStepCore snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hN hR2
      have hQstep : compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
          (auTGdhAns w hw0) Q_dom R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
        by_cases h0 : (authGame S).kind t = 0
        · exact compQFit_kiSdJ_to_reSampI hw0 (hQStep0 (hk0 h0) (Nat.sub_le _ _) hlt h0 hlen hR2)
        · exact compQFit_kiSdJ_to_reSampI hw0 (hQStep1 s t h0)
      refine ⟨_, phaseOKG_kiSdJ_to_reSampI hw0 hCore, hQstep,
        fun out sn v hvg hrel => ?_,
        fun v hv => hHonStep hlen hHon v
          (mem_wireEval_gsupp_reSampI_to_kiSdJ hw0
            (supportWhere_subset_gsupp_of_qfit
              (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
              hPQ hHonA R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) hQstep hv))⟩
      have hout : out = (authRSer w []).bits v.1 := hrel.1
      have hN' := hrel.2
      have hvg' := mem_wireEval_gsupp_reSampI_to_kiSdJ hw0 hvg
      have hnoDh := hNoDh s _ v hvg'
      have hbits : out = BitCodec.encode ((authCodec S).rdec t v.1) := by
        rw [hout, authRSer_bits w [] t hnoDh]
      have hdec : (authGame S).decR t out = (authCodec S).rdec t v.1 := by
        rw [hbits, authGame_decR_encode]
      have hInv' : Inv k (Function.update rem kk (rem kk - 1)) sn v.2 :=
        ⟨hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩
      have hRc' : Reach k (Function.update rem kk (rem kk - 1)) v.2 := by
        refine ⟨hr0', hr1', hsum', ?_⟩
        rw [he0, he1]
        by_cases h0 : (authGame S).kind t = 0
        · simp only [h0, ↓reduceIte, Nat.add_zero]
          exact hRstep0 (hk0 h0) (Nat.sub_le _ _) hlt h0 hlen hR2 v hvg'
        · simp only [h0, ↓reduceIte, Nat.add_zero]
          exact hRstep1 (Nat.sub_le _ _) (hk1 h0) hlt h0 hlen hR2 v hvg'
      exact ⟨hbits, hdec, hInv', hRc'⟩)

set_option linter.style.haveILetI false in
theorem advGameBounded_to_kindBounds {S : Setup} {b : QueryBudget} {n : ℕ}
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa) :
    IsQueryBoundP oa (fun q => q.isRight = true) b.q_total ∧
    IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0) ∧
    IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1) ∧
    AllGameQueries (fun t => ((authGame S).encQ t).length ≤ n) oa := by
  refine ⟨hAdv.1, ?_, ?_, hAdv.2.2⟩
  · exact isQueryBoundP_mono_pred oa
      (fun q hq => by rcases q with _ | t <;> [cases hq; exact hq])
      (hAdv.2.1 0)
  · refine isQueryBoundP_mono_pred oa (fun q hq => ?_) (hAdv.2.1 1)
    rcases q with _ | t
    · cases hq
    · simp only [isGameKindNonzeroB, decide_eq_true_eq] at hq
      have hk1 := ((authGame_kind_Zero_or_One S t).2.mp hq).1
      simp [isGameKind, hk1]

theorem answersIn_implA_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (h : ∀ g x y, A₁ g x y → A₂ g x y) :
    AnswersIn (implA I A₁) A₂ :=
  fun g x y hy => h g x y (answersIn_implA A₁ g x y hy)

set_option linter.style.haveILetI false in
/-- **Polymorphic-`Ans'` `(q_cap, AuthGdhSideNoWireMax)` `KernelSim1` builder for `canonAuTGdhR`**
(holds at BOTH Regime A `w = 64, n = 2 ^ 20, q_cap = n` and Regime B `w = 192, n = 2 ^ 130,
q_cap = 2 ^ 20` for any `Ans'` refining `auTGdhAns`)! -/
theorem pqBaseSampFn_proof_irrel (w : ℕ) (hw₁ hw₂ : 0 < w) :
    pqBaseSampFn w hw₁ = pqBaseSampFn w hw₂ := by
  cases Subsingleton.elim hw₁ hw₂; rfl

theorem canonDom1_congr {ιG ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {T : OracleSpec.{0, 0} ιT} {I : Iface pqAtomicSig T}
    {f₁ f₂ : SampFn I} (hf : f₁ = f₂)
    {Ans₁ Ans₂ : AnsPred I} (hA : Ans₁ = Ans₂)
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    {Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out}
    {oa : OracleComp (unifSpec + G) Bool} {x : rIn.denote}
    (h : CanonDom1 f₁ Ans₁ Q Rd oa x) :
    CanonDom1 f₂ Ans₂ Q Rd oa x := by
  subst hf; subst hA; exact h

theorem compQFit_kiSdJ_to_reSampI_explicit {w : ℕ} (hw0 : 0 < w)
    {A : AnsPred (kiSdJ w hw0)}
    {Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ t)
    (ρ : Env Γ)
    (h : compQFit (I := kiSdJ w hw0) A Q cm ρ) :
    compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) A Q cm ρ :=
  h

theorem canonDom1_auTGdh_of_R (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (Rd : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (R : CostedReduction pqAtomicOps
      (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (hEq : reSampR (pqBaseSampFn w hw0) Rd = R)
    (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (x : Bytes × Bytes)
    (hRinit : ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (I := kiSdJ w hw0) R.init (.cons x .nil)), Reach2 0 0 v.2)
    (hRstep0 : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap → Reach2 c0 c1 s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (I := kiSdJ w hw0) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 (c0 + 1) c1 v.2)
    (hRstep1 : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 < authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t ≠ 0 → ((authGame S).encQ t).length ≤ q_cap → Reach2 c0 c1 s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (I := kiSdJ w hw0) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 c0 (c1 + 1) v.2)
    (A₀ : AnsPred (kiSdJ w hw0))
    (Q_dom₀ : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hInitQ : compQFit (I := kiSdJ w hw0) A₀ Q_dom₀ R.init (.cons x .nil))
    (hStepOn : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap → Reach2 c0 c1 s →
      compQFit (I := kiSdJ w hw0) A₀ Q_dom₀ R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hStepK1 : ∀ (s : R.σ.denote) (t : AuthQuery S), (authGame S).kind t ≠ 0 →
      compQFit (I := kiSdJ w hw0) A₀ Q_dom₀ R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hFinQ : ∀ (s : R.σ.denote) (bv : Bool),
      compQFit (I := kiSdJ w hw0) A₀ Q_dom₀ R.finish (.cons s (.cons bv .nil)))
    (Ans' : AnsPred pqAuthSigAndDdhIface)
    (hAns₀ : ∀ g z y, Ans' g z y → A₀ g z y)
    (hAns : ∀ g z y, Ans' g z y → auTGdhAns w hw0 g z y)
    (Q_dom : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQdom : ∀ g z, Q_dom₀ g z → Q_dom g z)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true)
      (authKindCounts b 1))
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ q_cap) oa) :
    CanonDom1 (pqBaseSampFn w hw0) Ans' Q_dom Rd oa x := by
  have hgw : GuardedQueriesWithin (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Ans' Q_dom
      (fun _ => 0) 0 (wireRedR R (fun _ => oa) x) :=
    wireRedR_queriesWithin_reach2 (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      Ans' Q_dom R (authGame S)
      (fun t => ((authGame S).encQ t).length ≤ q_cap) Reach2 x b.q_total
      (authKindCounts b 0) (authKindCounts b 1)
      (fun v hv => hRinit v
        (mem_wireEval_gsupp_reSampI_to_kiSdJ hw0
          (gsupp_mono_ans (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) hAns
            (wireEval R.init (.cons x .nil)) hv)))
      (fun c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv => by
        have hv' := mem_wireEval_gsupp_reSampI_to_kiSdJ hw0
          (gsupp_mono_ans (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) hAns
            (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))) hv)
        by_cases h0 : (authGame S).kind t = 0
        · simp only [h0, ↓reduceIte, Nat.add_zero]
          exact hRstep0 (hk0 h0) hc1 hklt h0 ht hR v hv'
        · simp only [h0, ↓reduceIte, Nat.add_zero]
          exact hRstep1 hc0 (hk1 h0) hklt h0 ht hR v hv')
      (compQFit_mono_ans_dom (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        hAns₀ hQdom R.init (.cons x .nil)
        (compQFit_kiSdJ_to_reSampI_explicit hw0 R.init (.cons x .nil) hInitQ))
      (fun c0 c1 t s hklt hc0 hc1 hk0 _ ht hR =>
        compQFit_mono_ans_dom (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) hAns₀ hQdom
          R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))
          (compQFit_kiSdJ_to_reSampI_explicit hw0 R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))
            (by
              by_cases h0 : (authGame S).kind t = 0
              · exact hStepOn (hk0 h0) hc1 hklt h0 ht hR
              · exact hStepK1 s t h0)))
      (fun _ _ s bv _ _ _ _ =>
        compQFit_mono_ans_dom (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
          hAns₀ hQdom R.finish (.cons s (.cons bv .nil))
          (compQFit_kiSdJ_to_reSampI_explicit hw0 R.finish (.cons s (.cons bv .nil)) (hFinQ s bv)))
      oa hQ hQ0 hQ1 hFit
  subst hEq
  exact ⟨hgw⟩

set_option linter.style.haveILetI false in
theorem primShortAns_to_auTGdhShortAns {w : ℕ} (hw : 0 < w)
    (g : pqAuthSigAndDdhIface.Tag) (x' : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote)
    (h : (∃ a : (primSpec + sigAndDdhSpec).Range ((pqAuthSigDdhWireSecW tightWidths).toQ g x'),
          ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
            ((pqAuthSigDdhWireSecW tightWidths).toQ g x') a ∧
          (pqAuthSigDdhWireSecW tightWidths).ansBack g x' a = y) ∧
        nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) g x' y) :
    auTGdhShortAns w hw g x' y := by
  letI := (kiSdWS w hw).domCodec
  letI := (kiSdWS w hw).pairCodec
  rcases h with ⟨⟨a, ha, rfl⟩, hn⟩
  exact ⟨(shortAnsAt_wireIso_iff (kiSdWS w hw).wireIso pqChalAnsBudget ⟨g, x'⟩ a).mp ha, hn⟩

end DynReachAndHeadlineClosers

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimRes
