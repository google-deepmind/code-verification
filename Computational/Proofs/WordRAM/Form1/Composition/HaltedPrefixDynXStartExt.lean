/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.InlineParsePreKey
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Specifications.Session.PrimOracle

/-!
# Dynamic `dynX` Bounds for Session-Start, Slot-Promotion, & External `SM` Routing (`HaltedPrefixDynXStartExt`, #67)

Untrusted, proofs only (`Computational/Proofs/`). Proves tight `CSpec` / `dynX` bounds under
`PrefixTrackAInv S ℓ b qStart s` and `SetupFits32 S` for:
1. Stage-1 control arm (`localStartHaltedClampedC ... true` + `promoteSlotKC`) in `prefixHandlePreHalted`;
2. Stage-2 control arm (`localStartHaltedClampedC ... false`) in `prefixHandlePostHalted`;
3. Stage-2 external promoted-session arm (`extSmStepHaltedC`) in `prefixHandlePostHalted`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXStartExt

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget SessionId Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey currentVersion)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (E2ECryptoOp E2EPureOp E2ESessionTag e2eOps e2ePureOps e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B BV256 BV512 Comp Env Expr FinT IdKey Iface Ops
  PB PK PU32 PlainT Sig Ty U32 U64 U8 UniformSamplerTag Var atomicE2EOps atomicPureOps atomicSig
  bits bundleT e2eSessionTargetIface ghostStIo hdrT keyIndQT keyIndRT prefixCtxT sidT sidV smQT
  smQenc smRT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.M3Interfaces (defaultPrefixCtxE drvSetStE e2eDrvStateTy
  e2eInstMetaTy e2eMirrorBaseTy e2eMirrorSendEntryTy e2eModelInstTy respNotRevealedE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV bndIkB bndOpkB bndPqB bndSpkB caseOptV
  caseSumV e2eKeyIndStateTy eAny eCaseOpt eCaseSum eFind eLet finValE hdrEkA hdrIkA hdrKemCt
  hdrOpkId hdrPqId hdrSpkId isNoneE isSomeE letV mkStepAPqxdhHooks nat2EqE nat3EqE nat4EqE optMapE
  orE sidEqE sidKeyE v)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (bhE2EDrvInstCleanE bhE2EInstIkACorrE corrTblE
  extSmStepC filterDeliverE filterInjectE filterSmQueryE forwardExtSmC isBobAcceptSmRE isBobRecvSmQE
  mkDeliverSmQE mkInjectSmQE promoteSlotKC promoteSlotKE)
open Computational.Proofs.E2E.Dsl.TablesHonest (cost_e2eCryptoOp cost_e2ePureOp e2eCryptoOp
  e2ePureOp)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC
  initKemFailSessionTrackE2EE initKemTrackE2EE initV1BraidStE2EE kiStepBodyClampedC
  kiStepHaltedClampedC localStartBodyClampedC localStartHaltedClampedC promoteSlotKHaltedC sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castDen castExpr lift1Comp
  liftE2EExpr liftE2EOp liftE2EOp_cod liftE2EOp_dom liftPureOp liftSessionComp liftSessionComp_cost
  liftSessionTag snocAtomicE)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (drvHaltedTy prefixHandlePostHalted
  prefixHandlePreHalted prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  wk1Comp_cost)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl liftC qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_pbytes_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpCod_layK_le e2eOpGuardCap
  e2eOpRawExt e2eOpSer e2eOpSer_bits e2eOpSer_time_le isDynAnsE2EOp isPow8E2EOp prefixLiftQueryCode)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (CSpec DrKeyShort ESpec
  HdrShort PrefixTrackAInv WSpec cspec_bind cspec_caseOpt cspec_caseSum cspec_ite cspec_lift1Comp
  cspec_query cspec_ret cspec_sample_noStbl espec_caseOpt espec_cons espec_fst espec_guardQ_binary
  espec_letE espec_op_some espec_pair espec_qFree espec_snd espec_some foldrX_zero
  loopX_le_mul_of_mem siteDInl siteDInlR siteDPureE2E tightLiftSiteD0 tightPureOpW tightSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  prefixLiftQueryCode_XQ_sess_tight_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  e2eSessionWireBijR isNonHmacE2EOp prefixLiftIface prefixWireBij)

/-! ## §1. Static Cost Lower Bounds & Pure-Op `tightPureOpW` Helpers -/

section StaticLBAndPureOps

private theorem p32_val : (32 : ℕ+).val = 32 := rfl

private theorem lb_initIk {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (dsE : Expr (e2eOps ℓ P C K decT encT) Γ
      (e2eMirrorBaseTy S ℓ))
    (bndE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.bundleT) :
    151 * nPrins ≤
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhDrvInitiateIkOkE nPrins dsE bndE).cost := by
  simp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.bhDrvInitiateIkOkE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins, bndIkB, eLet, eAny, v, Ext.wk, Expr.cost,
    cost_e2ePureOp, E2EPureOp.cost, cost_e2eCryptoOp, E2ECryptoOp.cost, p32_val, Nat.reduceAdd]
  omega

private theorem lb_drvKi {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (dsE : Expr (e2eOps ℓ P C K decT encT) Γ
      (e2eMirrorBaseTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)) :
    151 * nPrins ≤
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhDrvKiQueryOkE nPrins dsE kqE).cost := by
  let Δ0 := (e2eMirrorBaseTy S ℓ).prod
    (CryptoVerification.E2E.Costed.keyIndQT S) :: Γ
  let uibOpkT : Ty (e2eSig ℓ) := (CryptoVerification.E2E.Costed.FinT S.N_id).prod
    ((CryptoVerification.E2E.Costed.FinT S.N_send_opk).prod CryptoVerification.E2E.Costed.bundleT)
  have hInit1 := lb_initIk (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (Pt := Pt)
    (decT := decT) (encT := encT) (Γ := uibOpkT :: Δ0) nPrins
    (.fst (.var (.succ .zero))) (.snd (.snd (.var .zero)))
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.bhDrvKiQueryOkE
  simp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAcceptHdr?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsTestSession?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsRevealDhSecrets?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptNoOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR4,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR6,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR7, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR8,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR9, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR10,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.cost_sumRight?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.cost_optSumLeft?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.cost_optSumRight?, orE, isSomeE, isNoneE, optMapE,
    bndOpkB, eLet, eCaseOpt, v, Ext.wk, Expr.cost, Nat.reduceAdd]
  omega

private theorem lb_kiOk {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)) :
    151 * nPrins ≤
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE nPrins qStart σE kqE).cost := by
  let Δ0 := (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ).prod
    (CryptoVerification.E2E.Costed.keyIndQT S) :: Γ
  have h1 := lb_drvKi (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (Pt := Pt)
    (decT := decT) (encT := encT) (Γ := Δ0) nPrins
    (Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase (.fst (.var .zero)))
    (.snd (.var .zero))
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE
  simp only [eLet, Expr.cost, v, Ext.wk] at h1 ⊢
  omega

private theorem cost_caseSum_ge_left {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t u v : Ty S₀}
    {e : Expr O₀ Γ (.sum t u)} {l : Comp O₀ I₀ (t :: Γ) v} {r : Comp O₀ I₀ (u :: Γ) v}
    {m : ℕ} (h : m ≤ l.cost) : m + 1 ≤ (Comp.caseSum e l r).cost := by
  simp only [Comp.cost]; omega

private theorem cost_bind_ge_left {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {c : Comp O₀ I₀ Γ a} {k : Comp O₀ I₀ (a :: Γ) b}
    {m : ℕ} (h : m ≤ c.cost) : m + 1 ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega

private theorem lb_prefixKiStepHaltedC {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qStart : ℕ) (b_on : QueryBudget)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart)))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)) :
    151 * b_on.q_total + 2 ≤
      (prefixKiStepHaltedC
        (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart) b_on σHE kqE).cost := by
  dsimp only [prefixKiStepHaltedC, prefixSubprogramsHalted, kiStepHaltedClampedC, kiStepBodyClampedC,
    lift1Comp]
  simp only [Comp.cost, wk1Comp_cost, liftSessionComp_cost, Expr.cost]
  have h := lb_kiOk (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (Pt := Pt)
    (decT := decT) (encT := encT)
    (Γ := [.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
      (CryptoVerification.E2E.Costed.keyIndQT S)])
    b_on.q_total (min qStart (min b_on.q_total S.N_send_tot)) (.fst .v0) (.snd .v0)
  omega

set_option linter.unusedSimpArgs false in
/-- Both `((redsHalted ...).prefixRed k).handlePre.cost` and `.handlePost.cost` are bounded below
by `151 * (onlineClampedBudget b).q_total + 4` via the shared `.ki` arm. -/
theorem redsHalted_prefixRed_handlePre_Post_cost_ge_ki {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget)
    (qStart qDR qInst k : ℕ) :
    151 * (onlineClampedBudget b).q_total + 4 ≤
      min ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePre.cost
          ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePost.cost := by
  have hki := lb_prefixKiStepHaltedC (Pt := Pt) S ℓ P C K decT encT qStart
    (onlineClampedBudget b)
    (Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S),
      drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart),
      (e2eTargetGameCodec S ℓ Pt).Q])
    .v2 .v0
  refine le_min ?_ ?_
  · dsimp only [redsHalted, prefixRedHalted, prefixHandlePreHalted]
    exact le_trans (by omega) (cost_caseSum_ge_left (cost_caseSum_ge_left (cost_bind_ge_left hki)))
  · dsimp only [redsHalted, prefixRedHalted, prefixHandlePostHalted]
    exact cost_caseSum_ge_left (cost_caseSum_ge_left hki)

private theorem bits_div_256_eq_zero_of_lt {n : ℕ} (hn : n < 2 ^ 64) : bits n / 256 = 0 := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have hlt : n < 2 ^ 250 := lt_trans hn (by decide)
    have hlog : Nat.log 2 n < 250 := (Nat.log_lt_iff_lt_pow (by decide) h0).2 hlt
    have hb : bits n = Nat.log 2 n + 1 := rfl
    omega

@[simp] private theorem qFree_castExpr {S₀ : Sig} {O₀ : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O₀ T') {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O₀ Γ t₁) :
    qFree tbl (castExpr h e) = qFree tbl e := by
  cases h; rfl

@[simp] private theorem exprWork_castExpr {S₀ : Sig} {O₀ : Ops S₀}
    (opX : (o : O₀.Op) → (O₀.dom o).denote → ℕ)
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O₀ Γ t₁) (ρ : Env Γ) :
    exprWork opX (castExpr h e) ρ = exprWork opX e ρ := by
  cases h; rfl

@[simp] private theorem castExpr_eq_self {S₀ : Sig} {O₀ : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (h : t = t) (e : Expr O₀ Γ t) : castExpr h e = e := by
  cases Subsingleton.elim h rfl; rfl

private theorem eval_castExpr_self {S₀ : Sig} {O₀ : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (h : t = t) (e : Expr O₀ Γ t) (ρ : Env Γ) : (castExpr h e).eval ρ = e.eval ρ := by
  rw [castExpr_eq_self]

@[simp] private theorem castDen_eq_self {S₀ : Sig} {t : Ty S₀} (h : t = t) (x : t.denote) :
    castDen h x = x := by
  cases Subsingleton.elim h rfl; rfl

@[simp] private theorem liftVar_zero {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} :
    liftVar (ℓ := ℓ) (Pt := Pt)
      (Var.zero : Var (t :: Γ) t) = Var.zero := rfl

@[simp] private theorem liftVar_succ {ℓ : ℕ} {Pt : Type} {s0 t : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    (v : Var Γ t) :
    liftVar (ℓ := ℓ) (Pt := Pt)
      (v.succ : Var (s0 :: Γ) t) =
      (liftVar (ℓ := ℓ) (Pt := Pt) v).succ := rfl

@[simp] private theorem env_get_zero {S₀ : Sig} {t : Ty S₀} {Γ : List (Ty S₀)}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get Var.zero = x := rfl

@[simp] private theorem env_get_succ {S₀ : Sig} {s₀ t : Ty S₀} {Γ : List (Ty S₀)}
    (x : s₀.denote) (ρ : Env Γ) (v : Var Γ t) :
    (Env.cons x ρ).get v.succ = ρ.get v := rfl

private theorem liftE2EExpr_letE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t₁ t₂ : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t₁)
    (b : Expr (e2eOps ℓ P C K decT encT) (t₁ :: Γ) t₂) :
    liftE2EExpr (Pt := Pt) (.letE e b) = .letE (liftE2EExpr (Pt := Pt) e) (liftE2EExpr (Pt := Pt) b) := rfl

private theorem liftE2EExpr_pair {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t₁ t₂ : Ty (e2eSig ℓ)}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ t₁)
    (b : Expr (e2eOps ℓ P C K decT encT) Γ t₂) :
    liftE2EExpr (Pt := Pt) (.pair a b) = .pair (liftE2EExpr (Pt := Pt) a) (liftE2EExpr (Pt := Pt) b) := rfl

private theorem liftE2EExpr_caseOpt {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {a t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ (.opt a))
    (n : Expr (e2eOps ℓ P C K decT encT) Γ t)
    (s : Expr (e2eOps ℓ P C K decT encT) (a :: Γ) t) :
    liftE2EExpr (Pt := Pt) (.caseOpt e n s) =
      .caseOpt (liftE2EExpr (Pt := Pt) e) (liftE2EExpr (Pt := Pt) n) (liftE2EExpr (Pt := Pt) s) := rfl

private theorem castExpr_var_zero_arg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (gS : _root_.ReductionDsl.E2ESessionTag)
    {t₁ : Ty (atomicSig ℓ Pt)}
    (h : t₁ = (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)).dom gS)
    {Δ : List (Ty (atomicSig ℓ Pt))} (x : t₁.denote) (ρ0 : Env Δ)
    (y : ((e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)).dom gS).denote)
    (hy : HEq x y) :
    (BitCodec.encode (⟨.inl (.inr (.inr gS)),
      (castExpr h (Expr.var (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (t := t₁) Var.zero)).eval (.cons x ρ0)⟩ :
      Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
        ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length =
    (BitCodec.encode (⟨.inl (.inr (.inr gS)), y⟩ :
      Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
        ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length := by
  cases h
  cases eq_of_heq hy
  rfl

private theorem workLoopX_le_mul_of_mem {α : Type} (K : ℕ) (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs.take K, f x ≤ B) : loopX K xs f ≤ K * B :=
  loopX_le_mul_of_mem K xs f B h

private theorem ite_bool_eq_some {β : Type} {c : Bool} {a b : Option β} {y : β}
    (h : (if c = true then a else b) = some y) :
    (c = true ∧ a = some y) ∨ (c = false ∧ b = some y) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr ⟨rfl, h⟩
  · simp only [↓reduceIte] at h; exact Or.inl ⟨rfl, h⟩

private theorem reSampC_bind {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} (fn : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I₀)
    {Γ : List (Ty S₀)} {a b : Ty S₀} (c : Comp O₀ I₀ Γ a) (k : Comp O₀ I₀ (a :: Γ) b) :
    reSampC fn (.bind c k) = .bind (reSampC fn c) (reSampC fn k) := rfl

private theorem hite_some {α : Type} {P : Prop} [Decidable P] {t : Option α} {v : α}
    (h : (if P then none else t) = some v) : t = some v := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at h; cases h
  · simp only [hP, ↓reduceIte] at h; exact h

private theorem hite_some_left {α : Type} {P : Prop} [Decidable P] {x v : α}
    (h : (if P then some x else none) = some v) : x = v := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at h; injection h
  · simp only [hP, ↓reduceIte] at h; cases h

private theorem ite_both {α : Type} {Q : α → Prop} {P : Prop} {d : Decidable P} {x y : α}
    (hx : Q x) (hy : Q y) : Q (@ite α P d x y) := by
  cases d with
  | isFalse _ => exact hy
  | isTrue _ => exact hx

@[simp] private theorem eval_castExpr {S₀ : Sig} {O₀ : Ops S₀}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O₀ Γ t₁) (ρ : Env Γ) :
    (castExpr h e).eval ρ = castDen h (e.eval ρ) := by
  cases h; rfl

@[simp] private theorem qFree_liftE2E_pureOp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (op : CryptoVerification.E2E.Costed.E2EPureOp)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((e2ePureOps ℓ).dom op)) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt)
        (e2ePureOp op a)) =
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) a) := by
  dsimp only [e2ePureOp, liftE2EExpr]
  exact (qFree_castExpr _ _ _).trans (by
    dsimp only [qFree, liftE2EOp, modelRawTbl]
    exact qFree_castExpr _ _ _)

private theorem exprWork_liftE2E_pureOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
    (op : CryptoVerification.E2E.Costed.E2EPureOp)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((e2ePureOps ℓ).dom op))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    exprWork (tightLiftSiteD0 ℓ w MP hw0 qcs).f
      (liftE2EExpr (Pt := Pt)
        (e2ePureOp op a)) ρ =
    exprWork (tightLiftSiteD0 ℓ w MP hw0 qcs).f (liftE2EExpr (Pt := Pt) a) ρ +
      tightPureOpW ℓ Pt w (liftPureOp op)
        (castDen (liftE2EOp_dom (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (.inl op))
          ((liftE2EExpr (Pt := Pt) a).eval ρ)) :=
  (exprWork_castExpr _ _ _ _).trans
    (congrArg₂ (· + ·) (exprWork_castExpr _ _ _ _) (congrArg _ (eval_castExpr _ _ _)))

private theorem eval_liftE2E_pureOp {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (op : CryptoVerification.E2E.Costed.E2EPureOp)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ ((e2ePureOps ℓ).dom op))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt)
      (e2ePureOp op a)).eval ρ =
    castDen (liftE2EOp_cod (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inl op)).symm
      ((atomicPureOps ℓ Pt).eval (liftPureOp op)
        (castDen (liftE2EOp_dom (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.inl op))
          ((liftE2EExpr (Pt := Pt) a).eval ρ))) :=
  (eval_castExpr _ _ _).trans (congrArg _ (congrArg _ (eval_castExpr _ _ _)))

section PureOpSimp
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] [Inhabited Pt]
  {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} {capS : ℕ}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS}
  {Γ : List (Ty (e2eSig ℓ))}

local macro "def_e2e_pureOp_simp " wkNm:ident evNm:ident " (" op:term ") " bs:bracketedBinder* : command => `(
  section
  @[simp] private theorem $wkNm $bs*
      (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ ((e2ePureOps ℓ).dom ($op)))
      (ρ : Env (liftCtx (Pt := Pt) Γ)) :
      exprWork (tightLiftSiteD0 ℓ w MP hw0 qcs).f
        (liftE2EExpr (Pt := Pt) (e2ePureOp ($op) a)) ρ =
      exprWork (tightLiftSiteD0 ℓ w MP hw0 qcs).f (liftE2EExpr (Pt := Pt) a) ρ +
        tightPureOpW ℓ Pt w ($op) ((liftE2EExpr (Pt := Pt) a).eval ρ) :=
    exprWork_liftE2E_pureOp MP hw0 qcs ($op) a ρ
  omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
  @[simp] private theorem $evNm $bs*
      (a : Expr (e2eOps ℓ P C K decT encT) Γ ((e2ePureOps ℓ).dom ($op)))
      (ρ : Env (liftCtx (Pt := Pt) Γ)) :
      (liftE2EExpr (Pt := Pt) (e2ePureOp ($op) a)).eval ρ =
      (atomicPureOps ℓ Pt).eval ($op) ((liftE2EExpr (Pt := Pt) a).eval ρ) :=
    eval_liftE2E_pureOp ($op) a ρ
  end)

def_e2e_pureOp_simp exprWork_liftE2E_u32Lit eval_liftE2E_u32Lit (.u32Lit v) (v : BitVec 32)
def_e2e_pureOp_simp exprWork_liftE2E_ghostStateJoin eval_liftE2E_ghostStateJoin (.ghostStateJoin)
def_e2e_pureOp_simp exprWork_liftE2E_finVal eval_liftE2E_finVal (.finVal N) (N : ℕ)
def_e2e_pureOp_simp exprWork_liftE2E_finEq eval_liftE2E_finEq (.finEq N) (N : ℕ)
def_e2e_pureOp_simp exprWork_liftE2E_pu32OfNat eval_liftE2E_pu32OfNat (.pu32OfNat)
def_e2e_pureOp_simp exprWork_liftE2E_u32OfNat eval_liftE2E_u32OfNat (.u32OfNat)
def_e2e_pureOp_simp exprWork_liftE2E_pu32Eq eval_liftE2E_pu32Eq (.pu32Eq)
def_e2e_pureOp_simp exprWork_liftE2E_pu32ToNat eval_liftE2E_pu32ToNat (.pu32ToNat)
def_e2e_pureOp_simp exprWork_liftE2E_pbytesEq eval_liftE2E_pbytesEq (.pbytesEq m₁ m₂) (m₁ m₂ : ℕ+)
def_e2e_pureOp_simp exprWork_liftE2E_pbytesLen eval_liftE2E_pbytesLen (.pbytesLen m) (m : ℕ+)
def_e2e_pureOp_simp exprWork_liftE2E_pbytesToBv256 eval_liftE2E_pbytesToBv256 (.pbytesToBv256)
def_e2e_pureOp_simp exprWork_liftE2E_idKeyOfPbytes eval_liftE2E_idKeyOfPbytes (.idKeyOfPbytes)
def_e2e_pureOp_simp exprWork_liftE2E_parsePreKeyWire eval_liftE2E_parsePreKeyWire (.parsePreKeyWire)
def_e2e_pureOp_simp exprWork_liftE2E_partneredInnerBytes eval_liftE2E_partneredInnerBytes (.partneredInnerBytes)
def_e2e_pureOp_simp exprWork_liftE2E_pbytesLit eval_liftE2E_pbytesLit (.pbytesLit m bs) (m : ℕ+) (bs : SignalPqxdh.Bytes)
def_e2e_pureOp_simp exprWork_liftE2E_bv256Lit eval_liftE2E_bv256Lit (.bv256Lit v) (v : BitVec 256)
def_e2e_pureOp_simp exprWork_liftE2E_checkShortCiphertext eval_liftE2E_checkShortCiphertext (.checkShortCiphertext)

end PureOpSimp

scoped macro "pureOp_simp " "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { failIfUnchanged := false }) only [
    liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero, liftVar_succ,
    exprWork_liftE2E_u32Lit, eval_liftE2E_u32Lit, exprWork_liftE2E_ghostStateJoin, eval_liftE2E_ghostStateJoin,
    exprWork_liftE2E_finVal, eval_liftE2E_finVal, exprWork_liftE2E_finEq, eval_liftE2E_finEq,
    exprWork_liftE2E_pu32OfNat, eval_liftE2E_pu32OfNat, exprWork_liftE2E_u32OfNat, eval_liftE2E_u32OfNat,
    exprWork_liftE2E_pu32Eq, eval_liftE2E_pu32Eq, exprWork_liftE2E_pu32ToNat, eval_liftE2E_pu32ToNat,
    exprWork_liftE2E_pbytesEq, eval_liftE2E_pbytesEq, exprWork_liftE2E_pbytesLen, eval_liftE2E_pbytesLen,
    exprWork_liftE2E_pbytesToBv256, eval_liftE2E_pbytesToBv256, exprWork_liftE2E_idKeyOfPbytes, eval_liftE2E_idKeyOfPbytes,
    exprWork_liftE2E_parsePreKeyWire, eval_liftE2E_parsePreKeyWire, exprWork_liftE2E_partneredInnerBytes, eval_liftE2E_partneredInnerBytes,
    exprWork_liftE2E_pbytesLit, eval_liftE2E_pbytesLit, exprWork_liftE2E_bv256Lit, eval_liftE2E_bv256Lit,
    exprWork_liftE2E_checkShortCiphertext, eval_liftE2E_checkShortCiphertext, $extra,*])

private theorem tightPureOpW_finVal_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    {N : ℕ} (hN : N ≤ 2 ^ 32) (k : Fin N) :
    tightPureOpW ℓ Pt w (.finVal N) k ≤ 5000 := by
  have hk : k.val < 2 ^ 64 := lt_of_lt_of_le k.isLt (le_trans hN (by decide))
  have hdiv := bits_div_256_eq_zero_of_lt hk
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, FinT]
  omega

private theorem tightPureOpW_finEq_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    {N : ℕ} (hN : N ≤ 2 ^ 32) (ab : Fin N × Fin N) :
    tightPureOpW ℓ Pt w (.finEq N) ab ≤ 10000 := by
  have ha : ab.1.val < 2 ^ 64 := lt_of_lt_of_le ab.1.isLt (le_trans hN (by decide))
  have hb : ab.2.val < 2 ^ 64 := lt_of_lt_of_le ab.2.isLt (le_trans hN (by decide))
  have hda := bits_div_256_eq_zero_of_lt ha
  have hdb := bits_div_256_eq_zero_of_lt hb
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, FinT]
  omega

private theorem tightPureOpW_pu32Eq_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (ab : UInt32 × UInt32) :
    tightPureOpW ℓ Pt w .pu32Eq ab ≤ 9000 := by
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, PU32]
  omega

private theorem tightPureOpW_pu32OfNat_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    {n : ℕ} (hn : n < 2 ^ 64) :
    tightPureOpW ℓ Pt w .pu32OfNat n ≤ 5000 := by
  have hd := bits_div_256_eq_zero_of_lt hn
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, PU32]
  omega

private theorem tightPureOpW_u32OfNat_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    {n : ℕ} (hn : n < 2 ^ 64) :
    tightPureOpW ℓ Pt w .u32OfNat n ≤ 5000 := by
  have hd := bits_div_256_eq_zero_of_lt hn
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, U32]
  omega

private theorem tightPureOpW_pu32ToNat_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (u : UInt32) :
    tightPureOpW ℓ Pt w .pu32ToNat u ≤ 55000 := by
  have hu : u.toNat < 2 ^ 64 := lt_trans u.toBitVec.isLt (by decide)
  have hd := bits_div_256_eq_zero_of_lt hu
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, PU32]
  omega

private theorem tightPureOpW_pbytesEq_short_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {w : ℕ} (hWin : RAMWordWindow w) (m₁ m₂ : ℕ+)
    (ab : SignalPqxdh.Bytes × SignalPqxdh.Bytes) (hmin : min ab.1.length ab.2.length ≤ 1568) :
    tightPureOpW ℓ Pt w (.pbytesEq m₁ m₂) ab ≤ 3500 := by
  rcases ab with ⟨a, b⟩
  change blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ 3500
  have hw64 : 64 ≤ w := hWin.1
  have hB := blobEqExtra_pbytes_le w a b
  have hd : min a.length b.length / w ≤ 1568 / 64 :=
    (Nat.div_le_div_left hw64 (by decide)).trans (Nat.div_le_div_right hmin)
  omega

private theorem tightPureOpW_pbytesLen32_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (bs : SignalPqxdh.Bytes) (hbs : bs.length ≤ 32) :
    tightPureOpW ℓ Pt w (.pbytesLen 32) bs ≤ 20000 := by
  have hd := bits_div_256_eq_zero_of_lt (lt_of_le_of_lt hbs (by decide))
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, PB,
    p32_val]
  have hb : bits 32 = 6 := by decide
  rw [hb]
  omega

private theorem tightPureOpW_pbytesToBv256_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (bs : SignalPqxdh.Bytes) (hbs : bs.length ≤ 32) :
    tightPureOpW ℓ Pt w .pbytesToBv256 bs ≤ 70000 := by
  have hd := bits_div_256_eq_zero_of_lt (lt_of_le_of_lt hbs (by decide))
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, PB, BV256,
    p32_val]
  omega

private theorem tightPureOpW_idKeyOfPbytes_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (bs : SignalPqxdh.Bytes) (hbs : bs.length ≤ 32) :
    tightPureOpW ℓ Pt w .idKeyOfPbytes bs ≤ 70000 := by
  have hd := bits_div_256_eq_zero_of_lt (lt_of_le_of_lt hbs (by decide))
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, PB, IdKey,
    p32_val]
  omega

private theorem tightPureOpW_u32Lit_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (u : BitVec 32) :
    tightPureOpW ℓ Pt w (.u32Lit u) () ≤ 5000 := by
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, U32]
  omega

set_option linter.unusedSimpArgs false in
private theorem tightPureOpW_ghostStateJoin_init_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (isB : Bool) (ver : BitVec 32) (locId : (_root_.ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (_root_.ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : BitVec 256) (prevCtr : BitVec 32) (pend : Bool)
    (cEps : List ℕ) (hcEps : cEps = [] ∨ cEps = [0])
    (sc? : Option (_root_.ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (rcs : List (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (hrcs : rcs = [] ∨ ∃ pk ck?, rcs = [(pk, (ck?, []))])
    (pqSt : Bytes) (hpq : pqSt.length ≤ 8200) :
    tightPureOpW ℓ Pt w .ghostStateJoin
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (0, (cEps, (sc?, (rcs, pqSt))))))))))) ≤
      1200000 := by
  have hb0 : bits 0 = 1 := rfl
  rcases remId? with _ | _ <;>
  rcases sc? with _ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
  rcases hcEps with rfl | rfl <;>
  rcases hrcs with rfl | ⟨pk0, (_ | ⟨_, _⟩), rfl⟩ <;>
  { dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
      AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig,
      _root_.ReductionDsl.AtomicSort.io, _root_.ReductionDsl.ghostPartsT,
      _root_.ReductionDsl.drSenderChainT, _root_.ReductionDsl.drRecvChainT,
      U32, B, BV256, PK, _root_.ReductionDsl.IdKey, p32_val,
      _root_.ReductionDsl.ghostStIo, _root_.ReductionDsl.ghostJoinEval,
      List.take, List.map, List.sum, List.foldr, Option.map]
    simp only [hb0, show 1 / 256 = 0 from rfl]
    omega }

end StaticLBAndPureOps

/-! ## §2. Per-Op `XQ` & `ESpec` Lemmas for Start-Arm Primitive Calls -/

section StartPrimSpecs

/-- For any non-HMAC, non-`pow8`, static-answer `o` (`isDynAnsE2EOp o = false`) with
`e2eOpGuardCap ℓ o ≤ C`, `prefixLiftQueryCode.XQ` is bounded independently of `capM` and `capS`
using `e2eOpCod_layK_le` (`≤ 10099`). -/
private theorem prefixLiftQueryCode_XQ_static_op_le (ℓ w capM capS C R : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true)
    (hpowF : isPow8E2EOp o = false)
    (hdynF : isDynAnsE2EOp o = false)
    (hRawStat : ∀ n, e2eOpRawExt ℓ o n = R)
    (hCap : e2eOpGuardCap ℓ o ≤ C)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
      325 * (BitCodec.encode ((prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
        10100 * (C + 1) + 2 * R + 10 * w + 18000 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  have hst := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.e2eOpSer_stk_le
    MP (e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh
  have hb : ((e2eOpSer MP (e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh).2.bits x).length =
      (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)).length :=
    congrArg List.length (e2eOpSer_bits MP (e2eSessionTargetIfaceR ℓ Pt w hw0)
      (e2eSessionWireBijR ℓ Pt w hw0) w o ho hnh x)
  have ht := e2eOpSer_time_le MP (e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh x
  rw [hb] at ht
  have hk := e2eOpCod_layK_le MP (e2eSessionTargetIfaceR ℓ Pt w hw0) o ho
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hCap 1)
  have _ := hdynF
  simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true,
    ↓reduceIte, hRawStat]
  unfold ndesTD
  dsimp only [Bij] at ht hmul ⊢
  omega

private theorem encode_bitvec_len {k : ℕ} (v : BitVec k) : (BitCodec.encode v).length = k := by
  simp [BitCodec.encode]

private theorem encode_bytes_bv8_len : ∀ (bs : Bytes), (BitCodec.encode bs).length = 9 * bs.length + 1
  | [] => rfl
  | b :: bs => by
      change (true :: (BitCodec.encode b ++ BitCodec.encode bs)).length = 9 * (bs.length + 1) + 1
      simp only [List.length_cons, List.length_append, encode_bitvec_len, encode_bytes_bv8_len bs]
      omega

private theorem encode_publicKey_len (pk : PublicKey) : (BitCodec.encode pk).length = 256 :=
  Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length pk

private theorem encode_nat_lt32_le (m : ℕ) (hm : m < 32) :
    (BitCodec.encode m).length ≤ 12 := by
  have h1 := Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le m
  by_cases h0 : m = 0
  · subst h0; have hb0 : bits 0 = 1 := rfl; omega
  · have hlog : Nat.log 2 m < 5 := (Nat.log_lt_iff_lt_pow (by decide) h0).2 hm
    have hb : bits m = Nat.log 2 m + 1 := rfl
    omega

private theorem xq_sessionKeyPairGen_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (x : BitVec 256) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
      .inr (.inr (.inl .sessionKeyPairGen))
    qcs.qc.XQ (.inl (.inl ⟨o0, rfl⟩)) x + 6 ≤ 20000000 := by
  intro qcs o0
  have hw2 : w ≤ 192 := hWin.2
  have hXQ := prefixLiftQueryCode_XQ_static_op_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
    1024 (2 ^ 17) Pt MP (hwPos hWin) (hwFour hWin) o0 rfl rfl rfl rfl (fun _ => rfl) le_rfl x
  have hLen : (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨o0, rfl⟩)) x)).length ≤ 400 := by
    change (false :: true :: (BitCodec.encode (0 : ℕ) ++
      BitCodec.encode (SessionPrim.symOpList.idxOf .sessionKeyPairGen + 1) ++
      BitCodec.encode x)).length ≤ 400
    have hi : SessionPrim.symOpList.idxOf .sessionKeyPairGen ≤ SessionPrim.symOpList.length :=
      List.idxOf_le_length
    have hl : SessionPrim.symOpList.length = 10 := rfl
    rw [hl] at hi
    generalize SessionPrim.symOpList.idxOf .sessionKeyPairGen = idx at hi ⊢
    simp only [List.length_cons, List.length_append, encode_bitvec_len]
    have h0 := encode_nat_lt32_le 0 (by decide)
    have h1 := encode_nat_lt32_le (idx + 1) (by omega)
    omega
  dsimp only [qcs, prefixLiftQueryCodecSpecInst]
  omega

private theorem xq_sessionRootCreateChain_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (x : BitVec 256 × (PublicKey × BitVec 256)) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
      .inr (.inr (.inl .sessionRootCreateChain))
    qcs.qc.XQ (.inl (.inl ⟨o0, rfl⟩)) x + 6 ≤ 20000000 := by
  intro qcs o0
  rcases x with ⟨rk, pk, sk⟩
  have hw2 : w ≤ 192 := hWin.2
  have hXQ := prefixLiftQueryCode_XQ_static_op_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
    1024 (2 ^ 17) Pt MP (hwPos hWin) (hwFour hWin) o0 rfl rfl rfl rfl (fun _ => rfl) le_rfl
    (rk, (pk, sk))
  have hLen : (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨o0, rfl⟩)) (rk, (pk, sk)))).length ≤ 1000 := by
    change (false :: true :: (BitCodec.encode (0 : ℕ) ++
      BitCodec.encode (SessionPrim.symOpList.idxOf .sessionRootCreateChain + 1) ++
      (BitCodec.encode rk ++ (BitCodec.encode pk ++ BitCodec.encode sk)))).length ≤ 1000
    have hi : SessionPrim.symOpList.idxOf .sessionRootCreateChain ≤ SessionPrim.symOpList.length :=
      List.idxOf_le_length
    have hl : SessionPrim.symOpList.length = 10 := rfl
    rw [hl] at hi
    generalize SessionPrim.symOpList.idxOf .sessionRootCreateChain = idx at hi ⊢
    simp only [List.length_cons, List.length_append, encode_bitvec_len, encode_publicKey_len]
    have h0 := encode_nat_lt32_le 0 (by decide)
    have h1 := encode_nat_lt32_le (idx + 1) (by omega)
    omega
  dsimp only [qcs, prefixLiftQueryCodecSpecInst]
  omega

private theorem xq_and_ans_spqrV1InitOp {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (x : Bool × BitVec 256) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
      .inr (.inr (.inr (.inl .spqrV1InitOp)))
    qcs.qc.XQ (.inl (.inl ⟨o0, rfl⟩)) x + 6 ≤ 670000000 ∧
      ∀ rawOut : Bytes, qcs.A (.inl (.inl ⟨o0, rfl⟩)) x rawOut → rawOut.length ≤ 8200 := by
  intro qcs o0
  rcases x with ⟨isA, k0⟩
  refine ⟨?_, fun rawOut hAns => ?_⟩
  · have hw2 : w ≤ 192 := hWin.2
    have hXQ := prefixLiftQueryCode_XQ_static_op_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
      (2 ^ 16) (2 ^ 17) Pt MP (hwPos hWin) (hwFour hWin) o0 rfl rfl rfl rfl (fun _ => rfl) le_rfl
      (isA, k0)
    have hLen : (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
        (.inl (.inl ⟨o0, rfl⟩)) (isA, k0))).length ≤ 400 := by
      change (false :: true :: (BitCodec.encode (2 : ℕ) ++
        BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrV1InitOp) ++
        (BitCodec.encode isA ++ BitCodec.encode k0))).length ≤ 400
      simp only [List.length_cons, List.length_append, encode_bitvec_len]
      have h0 := encode_nat_lt32_le 2 (by decide)
      have h1 := encode_nat_lt32_le (SessionPrim.spqrOpList.idxOf .spqrV1InitOp) (by
        have hi : SessionPrim.spqrOpList.idxOf .spqrV1InitOp ≤ SessionPrim.spqrOpList.length :=
          List.idxOf_le_length
        have hl : SessionPrim.spqrOpList.length = 12 := rfl
        omega)
      have hb : (BitCodec.encode isA).length = 1 := by cases isA <;> rfl
      omega
    dsimp only [qcs, prefixLiftQueryCodecSpecInst]
    omega
  · have hShort := hAns rfl
    unfold _root_.MainSecurity.ShortAnsAt at hShort
    change (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
        (.inl (.inl ⟨o0, rfl⟩)) (isA, k0)) ++ BitCodec.encode rawOut).length ≤
      (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
        (.inl (.inl ⟨o0, rfl⟩)) (isA, k0))).length + 2 ^ 16 at hShort
    rw [List.length_append, encode_bytes_bv8_len rawOut] at hShort
    omega

private theorem xq_spqrNegotiateInit_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (x : BitVec 8 × (BitVec 32 × Bytes)) (hx : x.2.2.length ≤ 32) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
      .inr (.inr (.inr (.inl .spqrNegotiateInit)))
    qcs.qc.XQ (.inl (.inl ⟨o0, rfl⟩)) x + 6 ≤ 11000000000 := by
  intro qcs o0
  rcases x with ⟨ver, dir, ak⟩
  have hw2 : w ≤ 192 := hWin.2
  have hXQ := prefixLiftQueryCode_XQ_static_op_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
    (2 ^ 20) (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) o0 rfl rfl rfl rfl (fun _ => rfl) le_rfl
    (ver, (dir, ak))
  have hLen : (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨o0, rfl⟩)) (ver, (dir, ak)))).length ≤ 500 := by
    change (false :: true :: (BitCodec.encode (2 : ℕ) ++
      BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrNegotiateInit) ++
      (BitCodec.encode ver ++ (BitCodec.encode dir ++ BitCodec.encode ak)))).length ≤ 500
    simp only [List.length_cons, List.length_append, encode_bitvec_len, encode_bytes_bv8_len]
    have h0 := encode_nat_lt32_le 2 (by decide)
    have h1 := encode_nat_lt32_le (SessionPrim.spqrOpList.idxOf .spqrNegotiateInit) (by
      have hi : SessionPrim.spqrOpList.idxOf .spqrNegotiateInit ≤ SessionPrim.spqrOpList.length :=
        List.idxOf_le_length
      have hl : SessionPrim.spqrOpList.length = 12 := rfl
      omega)
    dsimp only at hx
    omega
  dsimp only [qcs, prefixLiftQueryCodecSpecInst]
  omega

private theorem espec_liftE2E_sessionKeyPairGen {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.BV256)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) a) = true)
    (hwk : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) a) ρ = 0) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftE2EExpr (Pt := Pt)
        (e2eCryptoOp .sessionKeyPairGen a))
      ρ (fun _ => True) 20000000 := by
  intro qcs
  dsimp only [e2eCryptoOp, liftE2EExpr]
  exact (castExpr_eq_self _ _).symm ▸ WSpec.mono
    (espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (.inr (.inr (.inl .sessionKeyPairGen))) (rfl : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inl .sessionKeyPairGen)))).isSome = true)
      (Qa := fun _ => True) (Q := fun _ => True) (Ba := 0) (Bq := 20000000) (Bp := 0)
      (espec_qFree (Q := fun _ => True) (B := 0) _ ρ
        ((qFree_castExpr _ _ _).trans hqf) trivial
        ((exprWork_castExpr _ _ _ _).le.trans hwk.le))
      (fun x _ => xq_sessionKeyPairGen_le ℓ qep w n MP hWin hLaw hPtW hP hSpqr x)
      (fun _ _ _ _ => ⟨trivial, le_rfl⟩))
    (fun _ _ => trivial) (by omega)

private theorem espec_liftE2E_sessionRootCreateChain {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.BV256)))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) a) = true)
    (hwk : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) a) ρ = 0) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftE2EExpr (Pt := Pt)
        (e2eCryptoOp .sessionRootCreateChain a))
      ρ (fun _ => True) 20000000 := by
  intro qcs
  dsimp only [e2eCryptoOp, liftE2EExpr]
  exact (castExpr_eq_self _ _).symm ▸ WSpec.mono
    (espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (.inr (.inr (.inl .sessionRootCreateChain))) (rfl : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inl .sessionRootCreateChain)))).isSome = true)
      (Qa := fun _ => True) (Q := fun _ => True) (Ba := 0) (Bq := 20000000) (Bp := 0)
      (espec_qFree (Q := fun _ => True) (B := 0) _ ρ
        ((qFree_castExpr _ _ _).trans hqf) trivial
        ((exprWork_castExpr _ _ _ _).le.trans hwk.le))
      (fun x _ => xq_sessionRootCreateChain_le ℓ qep w n MP hWin hLaw hPtW hP hSpqr x)
      (fun _ _ _ _ => ⟨trivial, le_rfl⟩))
    (fun _ _ => trivial) (by omega)

private theorem espec_liftE2E_spqrV1InitOp {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod .bool CryptoVerification.E2E.Costed.BV256))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) a) = true)
    (hwk : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) a) ρ = 0) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftE2EExpr (Pt := Pt)
        (e2eCryptoOp .spqrV1InitOp a))
      ρ (fun (pqSt : Bytes) => pqSt.length ≤ 8200) 670000000 := by
  intro qcs
  dsimp only [e2eCryptoOp, liftE2EExpr]
  exact (castExpr_eq_self _ _).symm ▸ WSpec.mono
    (espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (.inr (.inr (.inr (.inl .spqrV1InitOp)))) (rfl : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inl .spqrV1InitOp))))).isSome = true)
      (Qa := fun _ => True) (Q := fun (pqSt : Bytes) => pqSt.length ≤ 8200)
      (Ba := 0) (Bq := 670000000) (Bp := 0)
      (espec_qFree (Q := fun _ => True) (B := 0) _ ρ
        ((qFree_castExpr _ _ _).trans hqf) trivial
        ((exprWork_castExpr _ _ _ _).le.trans hwk.le))
      (fun x _ => (xq_and_ans_spqrV1InitOp ℓ qep w n MP hWin hLaw hPtW hP hSpqr x).1)
      (fun x rawOut _ hAns =>
        ⟨(xq_and_ans_spqrV1InitOp ℓ qep w n MP hWin hLaw hPtW hP hSpqr x).2 rawOut hAns, le_rfl⟩))
    (fun _ h => h) (by omega)

set_option linter.unusedSimpArgs false in
private theorem espec_initFixedSpkBobE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (idsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          CryptoVerification.E2E.Costed.BV256)))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_i : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) idsE) = true)
    (hwk_i : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) idsE) ρ = 0)
    (hqf_k : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) keysE) = true)
    (hwk_k : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) keysE) ρ = 0) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.initFixedSpkBobE idsE keysE))
      ρ (fun _ => True) 700000000 := by
  intro qcs
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.initFixedSpkBobE, eLet, v, Ext.wk,
    Ext.refl, Ext.step, liftE2EExpr_letE, liftE2EExpr_pair]
  refine WSpec.mono
    (espec_letE (Qx := fun _ => True) (Q := fun _ => True) (Bx := 0) (Bb := 695000000)
      (espec_qFree (Q := fun _ => True) (B := 0) _ ρ (by simp [qFree, hqf_i, hqf_k]) trivial
        (by simp [qcs, exprWork, hwk_i, hwk_k]))
      fun p _ => ?_)
    (fun _ _ => trivial) (by omega)
  refine WSpec.mono
    (espec_letE (Qx := fun _ => True) (Q := fun _ => True) (Bx := 20000000) (Bb := 673000000)
      (espec_liftE2E_sessionKeyPairGen ℓ qep w n MP hWin hLaw hPtW hP hSpqr
        (.fst (.snd (.var .zero))) (.cons p ρ) rfl rfl)
      fun kpB _ => ?_)
    (fun _ _ => trivial) (by omega)
  refine WSpec.mono
    (espec_letE (Qx := fun (pqSt : Bytes) => pqSt.length ≤ 8200) (Q := fun _ => True)
      (Bx := 670000000) (Bb := 1500000)
      (espec_liftE2E_spqrV1InitOp ℓ qep w n MP hWin hLaw hPtW hP hSpqr
        (.pair (.bool false) (.snd (.snd (.snd (.var (.succ .zero)))))) (.cons kpB (.cons p ρ))
        rfl rfl)
      fun pqSt hpq => ?_)
    (fun _ _ => trivial) (by omega)
  refine espec_qFree (Q := fun _ => True) (B := 1500000) _ (.cons pqSt (.cons kpB (.cons p ρ)))
    (by simp [liftE2EExpr, qFree]) trivial ?_
  simp only [liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero,
    liftVar_succ, exprWork_liftE2E_u32Lit, eval_liftE2E_u32Lit, exprWork_liftE2E_ghostStateJoin]
  dsimp only [atomicPureOps, AtomicPureOp.eval]
  have hu1 := tightPureOpW_u32Lit_le ℓ Pt w (BitVec.ofNat 32 currentVersion.toNat)
  have hu2 := tightPureOpW_u32Lit_le ℓ Pt w 0#32
  have hg := tightPureOpW_ghostStateJoin_init_le ℓ Pt w true
    (BitVec.ofNat 32 currentVersion.toNat) p.1.2 (some p.1.1) p.2.2.1.1 0#32 false
    [] (Or.inl rfl) (some (kpB, (p.2.2.1.2, 0#32))) [] (Or.inl rfl) pqSt hpq
  omega

set_option linter.unusedSimpArgs false in
private theorem espec_initFixedSpkAliceE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (idsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256))))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_i : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) idsE) = true)
    (hwk_i : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) idsE) ρ = 0)
    (hqf_k : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) keysE) = true)
    (hwk_k : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) keysE) ρ = 0) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.initFixedSpkAliceE idsE keysE))
      ρ (fun _ => True) 740000000 := by
  intro qcs
  let τp : Ty (e2eSig ℓ) :=
    .prod (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey)
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)))
  let τMid : Ty (e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.PK
      (.prod (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.BV256)
        (CryptoVerification.E2E.Costed.B 32))
  let τRc : Ty (e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.initFixedSpkAliceE, eLet, eCaseOpt, v,
    Ext.wk, Ext.refl, Ext.step, liftE2EExpr_letE, liftE2EExpr_pair, liftE2EExpr_caseOpt]
  refine WSpec.mono
    (espec_letE
      (Qx := fun (_ : (liftTy (ℓ := ℓ) (Pt := Pt) τp).denote) => True)
      (Q := fun _ => True) (Bx := 0) (Bb := 735000000)
      (espec_qFree (Q := fun _ => True) (B := 0) _ ρ (by simp [qFree, hqf_i, hqf_k]) trivial
        (by simp [qcs, exprWork, hwk_i, hwk_k]))
      fun p _ => ?_)
    (fun _ _ => trivial) (by decide)
  let ρ_p : Env (liftCtx (Pt := Pt) (τp :: Γ)) := Env.cons p ρ
  have hFstSpk : ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftE2EExpr (Pt := Pt)
        (.fst (e2eCryptoOp .sessionKeyPairGen
          (.fst (.snd (.var .zero))))))
      ρ_p (fun _ => True) 20000000 :=
    espec_fst (Qa := fun _ => True) (Q := fun _ => True)
      (espec_liftE2E_sessionKeyPairGen ℓ qep w n MP hWin hLaw hPtW hP hSpqr
        (.fst (.snd (.var .zero))) ρ_p rfl rfl)
      (fun _ _ => trivial)
  have hInPair : ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (.pair
        (liftE2EExpr (Pt := Pt)
          (e2eCryptoOp .sessionKeyPairGen
            (.fst (.snd (.snd (.snd (.var .zero)))))))
        (liftE2EExpr (Pt := Pt)
          (e2eCryptoOp .spqrV1InitOp
            (.pair (.bool true) (.snd (.snd (.snd (.snd (.var .zero)))))))))
      ρ_p (fun q0 => q0.2.length ≤ 8200) (20000000 + 670000000) :=
    espec_pair
      (Q₁ := fun _ => True)
      (Q₂ := fun (b0 : Bytes) => b0.length ≤ 8200)
      (B₁ := 20000000) (B₂ := 670000000)
      (espec_liftE2E_sessionKeyPairGen ℓ qep w n MP hWin hLaw hPtW hP hSpqr
        (.fst (.snd (.snd (.snd (.var .zero))))) ρ_p rfl rfl)
      (espec_liftE2E_spqrV1InitOp ℓ qep w n MP hWin hLaw hPtW hP hSpqr
        (.pair (.bool true) (.snd (.snd (.snd (.snd (.var .zero)))))) ρ_p rfl rfl)
      (fun _ _ _ h2 => h2)
  have hMid : ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (.pair
        (liftE2EExpr (Pt := Pt)
          (.fst (e2eCryptoOp .sessionKeyPairGen
            (.fst (.snd (.var .zero))))))
        (.pair
          (liftE2EExpr (Pt := Pt)
            (e2eCryptoOp .sessionKeyPairGen
              (.fst (.snd (.snd (.snd (.var .zero)))))))
          (liftE2EExpr (Pt := Pt)
            (e2eCryptoOp .spqrV1InitOp
              (.pair (.bool true) (.snd (.snd (.snd (.snd (.var .zero))))))))))
      ρ_p (fun mid => mid.2.2.length ≤ 8200) (20000000 + (20000000 + 670000000)) :=
    espec_pair hFstSpk hInPair (fun _ _ _ h2 => h2)
  refine WSpec.mono
    (espec_letE
      (Qx := fun (mid : (liftTy (ℓ := ℓ) (Pt := Pt) τMid).denote) => mid.2.2.length ≤ 8200)
      (Q := fun _ => True)
      (Bx := 20000000 + (20000000 + 670000000))
      (Bb := 22000000)
      hMid
      fun mid hmid => ?_)
    (fun _ _ => trivial) (by decide)
  let ρ_mid : Env (liftCtx (Pt := Pt) (τMid :: τp :: Γ)) := Env.cons mid ρ_p
  refine WSpec.mono
    (espec_caseOpt
      (Qe := fun (_ : Option (liftTy (ℓ := ℓ) (Pt := Pt) τRc).denote) => True)
      (Q := fun _ => True) (Be := 20000000) (B := 1500000)
      (espec_liftE2E_sessionRootCreateChain ℓ qep w n MP hWin hLaw hPtW hP hSpqr
        (.pair (.fst (.fst (.snd (.snd (.var (.succ .zero))))))
          (.pair (.fst (.var .zero)) (.snd (.fst (.snd (.var .zero))))))
        ρ_mid rfl rfl)
      (fun _ => espec_qFree (Q := fun _ => True) (B := 1500000) _ ρ_mid
        (by simp [liftE2EExpr, qFree]) trivial ?_)
      (fun rc _ =>
        let ρ_rc : Env (liftCtx (Pt := Pt) (τRc :: τMid :: τp :: Γ)) := Env.cons rc ρ_mid
        espec_qFree (Q := fun _ => True) (B := 1500000) _ ρ_rc
          (by simp [liftE2EExpr, qFree]) trivial ?_))
    (fun _ _ => trivial) (by decide)
  · dsimp only [ρ_mid, ρ_p]
    simp only [liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero,
      liftVar_succ, exprWork_liftE2E_u32Lit, eval_liftE2E_u32Lit, exprWork_liftE2E_ghostStateJoin]
    dsimp only [atomicPureOps, AtomicPureOp.eval]
    have hu1 := tightPureOpW_u32Lit_le ℓ Pt w (BitVec.ofNat 32 currentVersion.toNat)
    have hu2 := tightPureOpW_u32Lit_le ℓ Pt w 0#32
    have hu3 := tightPureOpW_u32Lit_le ℓ Pt w 0#32
    have hg := tightPureOpW_ghostStateJoin_init_le ℓ Pt w false
      (BitVec.ofNat 32 currentVersion.toNat) p.1.1 (some p.1.2) p.2.2.1.1 0#32 true
      [0] (Or.inr rfl) none [(mid.1, (some (p.2.2.1.2, 0#32), []))]
      (Or.inr ⟨mid.1, some (p.2.2.1.2, 0#32), rfl⟩) mid.2.2 hmid
    omega
  · dsimp only [ρ_rc, ρ_mid, ρ_p]
    simp only [liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero,
      liftVar_succ, exprWork_liftE2E_u32Lit, eval_liftE2E_u32Lit, exprWork_liftE2E_ghostStateJoin]
    dsimp only [atomicPureOps, AtomicPureOp.eval]
    have hu1 := tightPureOpW_u32Lit_le ℓ Pt w (BitVec.ofNat 32 currentVersion.toNat)
    have hu2 := tightPureOpW_u32Lit_le ℓ Pt w 0#32
    have hu3 := tightPureOpW_u32Lit_le ℓ Pt w 0#32
    have hg := tightPureOpW_ghostStateJoin_init_le ℓ Pt w false
      (BitVec.ofNat 32 currentVersion.toNat) p.1.1 (some p.1.2) rc.1 0#32 true
      [0] (Or.inr rfl) (some (mid.2.1, (rc.2, 0#32)))
      [(mid.1, (some (p.2.2.1.2, 0#32), []))]
      (Or.inr ⟨mid.1, some (p.2.2.1.2, 0#32), rfl⟩) mid.2.2 hmid
    omega

private theorem espec_initFixedSpkGsE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (idsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (argE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)) .bool)))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_i : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) idsE) = true)
    (hwk_i : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) idsE) ρ = 0)
    (hqf_a : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) argE) = true)
    (hwk_a : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) argE) ρ = 0) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.initFixedSpkGsE idsE argE))
      ρ (fun _ => True) 1450000000 := by
  intro qcs
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.initFixedSpkGsE, eLet, v, Ext.wk,
    Ext.refl, liftE2EExpr_letE, liftE2EExpr_pair]
  refine WSpec.mono
    (espec_letE (Qx := fun _ => True) (Q := fun _ => True) (Bx := 0) (Bb := 1445000000)
      (espec_qFree (Q := fun _ => True) (B := 0) _ ρ (by simp [qFree, hqf_i, hqf_a]) trivial
        (by simp [qcs, exprWork, hwk_i, hwk_a]))
      fun p _ => ?_)
    (fun _ _ => trivial) (by omega)
  refine WSpec.mono
    (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
      (B₁ := 1440000000) (B₂ := 0)
      (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
        (B₁ := 740000000) (B₂ := 700000000)
        (espec_initFixedSpkAliceE ℓ qep w n MP hWin hLaw hPtW hP hSpqr
          (.fst (.var .zero))
          (.pair (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero)))))
          (.cons p ρ) (by simp [liftE2EExpr, qFree]) (by simp [liftE2EExpr, exprWork])
          (by simp [liftE2EExpr, qFree]) (by simp [liftE2EExpr, exprWork]))
        (espec_initFixedSpkBobE ℓ qep w n MP hWin hLaw hPtW hP hSpqr
          (.fst (.var .zero))
          (.pair (.fst (.snd (.var .zero)))
            (.pair (.fst (.fst (.snd (.snd (.var .zero)))))
              (.snd (.snd (.fst (.snd (.snd (.var .zero))))))))
          (.cons p ρ) (by simp [liftE2EExpr, qFree]) (by simp [liftE2EExpr, exprWork])
          (by simp [liftE2EExpr, qFree]) (by simp [liftE2EExpr, exprWork]))
        (fun _ _ _ _ => trivial))
      (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons p ρ)
        (by simp [liftE2EExpr, qFree]) trivial (by simp [liftE2EExpr, exprWork]))
      (fun _ _ _ _ => trivial))
    (fun _ _ => trivial) (by omega)

set_option linter.unusedSimpArgs false in
private theorem espec_initV1BraidStE2EE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (isAlice : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    (pqrKeyE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (BV256 (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ)
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) pqrKeyE = true)
    (hwk : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f pqrKeyE ρ = 0) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (initV1BraidStE2EE isAlice pqrKeyE) ρ (fun _ => True) 11200000000 := by
  intro qcs
  dsimp only [qcs, initV1BraidStE2EE, Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2eSpqrE]
  refine WSpec.mono
    (espec_caseOpt (Qe := fun _ => True) (Q := fun _ => True) (Be := 11100000000) (B := 80000)
      ?_ ?_ ?_)
    (fun _ _ => trivial) (by omega)
  · refine WSpec.mono
      (espec_snd (Qa := fun _ => True) (Q := fun _ => True) (B := 100000 + (11000000000 + 0)) ?_
        (fun _ _ => trivial))
      (fun _ _ => trivial) (by omega)
    let argInit : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
        (.prod (U8 (ℓ := ℓ) (Pt := Pt))
          (.prod (U32 (ℓ := ℓ) (Pt := Pt)) (B (ℓ := ℓ) (Pt := Pt) 32))) :=
      .pair (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE (.u8Lit 1#8) .unit)
        (.pair (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE
          (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
          (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE .bv256ToBytes32 pqrKeyE))
    refine espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (I := e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
      (E := modelE ℓ Pt (SessG ℓ))
      (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
      (stbl := noStbl _)
      (A := fun g x y => (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A (.inl g) x y)
      (W := tightLiftSiteD0 ℓ w MP (hwPos hWin)
        (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr))
      (a := argInit)
      (.inr (.inr (.inr (.inl .spqrNegotiateInit)))) rfl
      (Qa := fun (x : BitVec 8 × (BitVec 32 × Bytes)) => x.2.2.length ≤ 32)
      (Q := fun _ => True) (Ba := 100000) (Bq := 11000000000) (Bp := 0)
      ?_
      (fun x hx => xq_spqrNegotiateInit_le ℓ qep w n MP hWin hLaw hPtW hP hSpqr x hx)
      (fun _ _ _ _ => ⟨trivial, le_rfl⟩)
    refine espec_qFree (Q := fun (x : BitVec 8 × (BitVec 32 × Bytes)) => x.2.2.length ≤ 32)
      (B := 100000) argInit ρ
      (by
        change (true && true && (true && true && (true &&
          qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) pqrKeyE))) = true
        rw [hqf]
        rfl)
      (by
        change (1#8, (if isAlice then 0#32 else 1#32,
          CryptoGames.HMAC.keyToBytes32 (pqrKeyE.eval ρ))).2.2.length ≤ 32
        simp [CryptoGames.HMAC.keyToBytes32])
      ?_
    have hwk0 : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
        (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f pqrKeyE ρ = 0 := hwk
    change 0 + tightPureOpW ℓ Pt w (.u8Lit 1#8) () +
      (0 + tightPureOpW ℓ Pt w (.u32Lit (if isAlice then 0#32 else 1#32)) () +
        (exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
          (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f pqrKeyE ρ +
          tightPureOpW ℓ Pt w .bv256ToBytes32 (pqrKeyE.eval ρ))) ≤ 100000
    rw [hwk0]
    dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
      AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, U8, U32, B, Ty.io, Sig.io, atomicSig,
      AtomicSort.io, BV256, p32_val]
    have hklen : (CryptoGames.HMAC.keyToBytes32 (pqrKeyE.eval ρ)).length = 32 := by
      simp [CryptoGames.HMAC.keyToBytes32]
    rw [hklen]
    omega
  · intro _
    refine espec_qFree (Q := fun _ => True) (B := 80000) _ ρ rfl trivial ?_
    dsimp only [exprWork, tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl,
      AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl,
      tightSiteD, tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
      AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, B,
      p32_val, List.length_nil]
    omega
  · intro o1 _
    refine WSpec.mono
      (espec_caseOpt (Qe := fun _ => True) (Q := fun _ => True) (Be := 0) (B := 80000)
        (espec_qFree (B := 0) (.var .zero) (.cons o1 ρ) rfl trivial le_rfl)
        ?_ ?_)
      (fun _ _ => trivial) (by omega)
    · intro _
      refine espec_qFree (Q := fun _ => True) (B := 80000) _ (.cons o1 ρ) rfl trivial ?_
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE, exprWork,
        tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl,
        AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl,
        tightSiteD, tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
        AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, B,
        p32_val, List.length_nil]
      omega
    · intro v1 _
      exact WSpec.mono
        (espec_qFree (Q := fun _ => True) (B := 0) (.var .zero) (.cons v1 (.cons o1 ρ)) rfl trivial le_rfl)
        (fun _ _ => trivial) (by omega)

private theorem espec_initKemFailSessionTrackE2EE {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (pqrKeyE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (BV256 (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ)
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) pqrKeyE = true)
    (hwk : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f pqrKeyE ρ = 0) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (initKemFailSessionTrackE2EE pqrKeyE) ρ (fun _ => True) 22500000000 := by
  intro qcs
  dsimp only [qcs, initKemFailSessionTrackE2EE, initKemTrackE2EE]
  refine WSpec.mono
    (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
      (B₁ := 22450000000) (B₂ := 0) ?_
      (espec_qFree (Q := fun _ => True) (B := 0) .nil ρ rfl trivial le_rfl)
      (fun _ _ _ _ => trivial))
    (fun _ _ => trivial) (by omega)
  refine espec_letE (Qx := fun _ => True) (Q := fun _ => True) (Bx := 0) (Bb := 22450000000)
    (espec_qFree (Q := fun _ => True) (B := 0) pqrKeyE ρ hqf trivial hwk.le)
    fun pk _ => ?_
  refine WSpec.mono
    (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
      (B₁ := 30000) (B₂ := 22400000000) ?_ ?_ (fun _ _ _ _ => trivial))
    (fun _ _ => trivial) (by omega)
  · refine espec_qFree (Q := fun _ => True) (B := 30000) _ (.cons pk ρ) rfl trivial ?_
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE, exprWork,
      tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, AutoCompHaltedPrefixDynXCoreBase.siteDInlR,
      AutoCompHaltedPrefixDynXCoreBase.siteDInl, tightSiteD, tightPureOpW, compSz, atomicPureOps,
      AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io,
      Sig.io, atomicSig, AtomicSort.io, U64]
    omega
  · refine WSpec.mono
      (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
        (B₁ := 0) (B₂ := 22400000000)
        (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons pk ρ) rfl trivial le_rfl)
        ?_ (fun _ _ _ _ => trivial))
      (fun _ _ => trivial) (by omega)
    refine WSpec.mono
      (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
        (B₁ := 22400000000) (B₂ := 0) ?_
        (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons pk ρ) rfl trivial le_rfl)
        (fun _ _ _ _ => trivial))
      (fun _ _ => trivial) (by omega)
    exact espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
      (espec_initV1BraidStE2EE ℓ qep w n MP hWin hLaw hPtW hP hSpqr true (.var .zero)
        (.cons pk ρ) rfl rfl)
      (espec_initV1BraidStE2EE ℓ qep w n MP hWin hLaw hPtW hP hSpqr false (.var .zero)
        (.cons pk ρ) rfl rfl)
      (fun _ _ _ _ => trivial)

end StartPrimSpecs

/-! ## §3. Pure `qFree` + `exprWork` Helpers for `bhE2EGuardE`, `pqxdhTestStepC`, `pqxdhRevealSpkStepC`, & `promoteSlotKC` -/

section StartPureBounds

set_option linter.unusedSimpArgs false in
private theorem qFree_listGetOptE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    (K : ℕ) {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
    (l : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list τ))
    (idx : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (hl : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) l) = true)
    (hi : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) idx) = true) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE K l idx)) =
      true := by
  simp [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE, eLet, v, Ext.wk, Ext.refl,
    liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, qFree, hl, hi]

private theorem exprWork_listGetOptE_eq_zero {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (opX : (o : (atomicE2EOps ℓ P C K decT encT).Op) →
      ((atomicE2EOps ℓ P C K decT encT).dom o).denote → ℕ)
    (K0 : ℕ) {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
    (l : Expr (e2eOps ℓ P C K decT encT) Γ (.list τ))
    (idx : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hl : exprWork opX (liftE2EExpr (Pt := Pt) l) ρ = 0)
    (hi : exprWork opX (liftE2EExpr (Pt := Pt) idx) ρ = 0) :
    exprWork opX
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE K0 l idx))
      ρ = 0 := by
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE, eLet, v, Ext.wk, Ext.refl,
    liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, exprWork]
  rw [hl, hi]
  simp only [Nat.zero_add, max_self]
  exact foldrX_zero _ _ _

set_option linter.unusedSimpArgs false in
private theorem qFree_listSetE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    (K0 : ℕ) {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
    (l : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list τ))
    (idx : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (val : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ τ)
    (hl : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) l) = true)
    (hi : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) idx) = true)
    (hv : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) val) = true) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE K0 l idx val)) = true := by
  simp [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE, eLet, v, Ext.wk, Ext.refl,
    liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, qFree, hl, hi, hv]

private theorem exprWork_listSetE_eq {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (opX : (o : (atomicE2EOps ℓ P C K decT encT).Op) →
      ((atomicE2EOps ℓ P C K decT encT).dom o).denote → ℕ)
    (K0 : ℕ) {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
    (l : Expr (e2eOps ℓ P C K decT encT) Γ (.list τ))
    (idx : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (val : Expr (e2eOps ℓ P C K decT encT) Γ τ)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hl : exprWork opX (liftE2EExpr (Pt := Pt) l) ρ = 0)
    (hi : exprWork opX (liftE2EExpr (Pt := Pt) idx) ρ = 0) :
    exprWork opX
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE K0 l idx val)) ρ =
      exprWork opX (liftE2EExpr (Pt := Pt) val) ρ := by
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE, eLet, v, Ext.wk, Ext.refl,
    liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, exprWork]
  rw [hl, hi]
  simp only [Nat.zero_add, Nat.add_zero, max_self]
  rw [foldrX_zero]
  omega

set_option linter.unusedSimpArgs false in
private theorem qFree_e2eSidEqE {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {Γ : List (Ty (e2eSig ℓ))}
    (a b : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S))
    (ha : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) a) = true)
    (hb : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) b) = true) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.e2eSidEqE a b)) =
      true := by
  simp [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.e2eSidEqE, eLet, eCaseSum, v, Ext.wk, Ext.refl,
    Ext.step, liftE2EExpr, qFree, ha, hb]

set_option linter.unusedSimpArgs false in
private theorem exprWork_e2eSidEqE_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (a b : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (ha : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) a) ρ = 0)
    (hb : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) b) ρ = 0) :
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.e2eSidEqE a b)) ρ ≤
      35000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.e2eSidEqE, eLet, eCaseSum, v, Ext.wk, Ext.refl, Ext.step]
  dsimp only [liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero,
    liftVar_succ]
  rw [ha, hb]
  rcases (liftE2EExpr (Pt := Pt) a).eval ρ with ⟨u1, i1⟩ | ⟨u1, i1⟩ | ⟨k1, j1, o1⟩ | ⟨k1, j1, l1⟩ <;>
  rcases (liftE2EExpr (Pt := Pt) b).eval ρ with ⟨u2, i2⟩ | ⟨u2, i2⟩ | ⟨k2, j2, o2⟩ | ⟨k2, j2, l2⟩
  all_goals pureOp_simp [Sum.elim]
  all_goals try omega
  · have h1 := tightPureOpW_finEq_le ℓ Pt w hId (u1, u2)
    have h2 := tightPureOpW_finEq_le ℓ Pt w hSOpk (i1, i2)
    omega
  · have h1 := tightPureOpW_finEq_le ℓ Pt w hId (u1, u2)
    have h2 := tightPureOpW_finEq_le ℓ Pt w hSNo (i1, i2)
    omega
  · have h1 := tightPureOpW_finEq_le ℓ Pt w hId (k1, k2)
    have h2 := tightPureOpW_finEq_le ℓ Pt w hRecv (j1, j2)
    have h3 := tightPureOpW_finEq_le ℓ Pt w hOpk (o1, o2)
    omega
  · have h1 := tightPureOpW_finEq_le ℓ Pt w hId (k1, k2)
    have h2 := tightPureOpW_finEq_le ℓ Pt w hRecv (j1, j2)
    have h3 := tightPureOpW_finEq_le ℓ Pt w hNoOpk (l1, l2)
    omega

set_option linter.unusedSimpArgs false in
private theorem qFree_bhE2EGuardE {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (qStart nPrins nBundles nOpks nSends : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S))
    (hσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) σE) = true)
    (hs : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) sidE) = true) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhE2EGuardE
          qStart nPrins nBundles nOpks nSends σE sidE)) = true := by
  simp [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhE2EGuardE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardFindBundleE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardCheckPrinOpkE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardOpkAvailableE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhBaseOpkOkE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardCorrOkE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvConsumedOpks,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbSends,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbBundles,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbPrins,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbOpks,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imRespPrin,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imRespSpkIdx,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imOpkId,
    hdrEkA, hdrSpkId, hdrPqId, bndIkB, bndSpkB,
    bndPqB, bndOpkB, optMapE, eLet, eCaseOpt, eAny, eFind, v, Ext.wk, Ext.refl, qFree_e2eSidEqE,
    liftE2EExpr, qFree, hσ, hs]

private theorem list_find_mem {α : Type} {l : List α} {p : α → Bool} {x : α}
    (h : l.find? p = some x) : x ∈ l :=
  List.mem_of_find?_eq_some h

set_option linter.unusedSimpArgs false in
private theorem exprWork_bhE2EGuardE_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S)
    (nInst q nSpk : ℕ) (hnInst : nInst ≤ q) (hnSpk : nSpk ≤ q)
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hwk_σ : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) σE) ρ = 0)
    (hwk_s : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) sidE) ρ = 0)
    (hPrins : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.1, e.2.length ≤ 32)
    (hBundles : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.1,
      e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568)
    (hOpks : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.1, e.2.length ≤ 32)
    (hSends : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.2,
      e.2.1.1.length ≤ 32 ∧ e.2.1.2.2.1.length ≤ 32 ∧
      (∀ opk ∈ e.2.1.2.2.2.2.1, opk.2.length ≤ 32) ∧
      HdrShort (ℓ := ℓ) (Pt := Pt) e.2.2)
    (hInstHdr : ∀ d ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1,
      HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1) :
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhE2EGuardE
          nInst q nSpk q q σE sidE)) ρ ≤
      400000 * q + 10000 ∧
    (∀ gHit, (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhE2EGuardE
          nInst q nSpk q q σE sidE)).eval ρ = some gHit →
      gHit.1.1.length ≤ 32 ∧ gHit.2.1.1.length ≤ 32) := by
  let _ := hSends
  have ⟨hId, hRecv, hOpk, _, _, _⟩ := hS
  let σv := (liftE2EExpr (Pt := Pt) σE).eval ρ
  let sidv := (liftE2EExpr (Pt := Pt) sidE).eval ρ
  let ps := (σv, sidv)
  let fW := (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
  have hAny1 : exprWork fW
      (liftE2EExpr (Pt := Pt)
        (eAny nInst
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts (.fst (.var .zero)))
          fun d => Computational.Proofs.E2E.Dsl.StartAndExtSmAux.e2eSidEqE
            (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid
              (v d))
            (.snd (.var (.succ .zero)))))
      (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ) ≤ nInst * 35000 := by
    dsimp only [eAny, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts, v, liftE2EExpr,
      exprWork, Expr.eval, Env.get, env_get_zero, env_get_succ, liftVar]
    rw [Nat.zero_add]
    exact workLoopX_le_mul_of_mem nInst _ _ 35000 fun d _ =>
      exprWork_e2eSidEqE_le MP hWin qcs hS
        (Γ := e2eModelInstTy S ℓ ::
          .prod (e2eDrvStateTy S ℓ)
            (CryptoVerification.E2E.Costed.sidT S) :: Γ)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid (.var .zero))
        (.snd (.var (.succ .zero))) (.cons d (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ)) rfl rfl
  have hFindS : exprWork fW
      (liftE2EExpr (Pt := Pt)
        (eFind q
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbSends
            (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase (.fst (.var .zero))))
          fun sbh => Computational.Proofs.E2E.Dsl.StartAndExtSmAux.e2eSidEqE
            (.fst (v sbh))
            (.snd (.var (.succ .zero)))))
      (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ) ≤ q * 35000 := by
    dsimp only [eFind, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbSends,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase, v, liftE2EExpr, exprWork, Expr.eval,
      Env.get, env_get_zero, env_get_succ, liftVar]
    rw [Nat.zero_add]
    exact workLoopX_le_mul_of_mem q _ _ 35000 fun sbh _ =>
      exprWork_e2eSidEqE_le MP hWin qcs hS
        (Γ := e2eMirrorSendEntryTy S ℓ ::
          .prod (e2eDrvStateTy S ℓ)
            (CryptoVerification.E2E.Costed.sidT S) :: Γ)
        (.fst (.var .zero))
        (.snd (.var (.succ .zero))) (.cons sbh (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ)) rfl rfl
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhE2EGuardE, eLet, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step] at hAny1 hFindS ⊢
  dsimp (config := { failIfUnchanged := false }) only [liftE2EExpr, exprWork, Expr.eval] at hAny1 hFindS ⊢
  simp only [hwk_σ, hwk_s, Nat.zero_add]
  refine ⟨?_, ?_⟩
  · rcases hfs : List.find?
        (fun x => (liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.e2eSidEqE
            (.fst (.var .zero)) (.snd (.var (.succ .zero))))).eval (.cons x (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ)))
        (List.take q σv.1.2.2.2) with _ | sbh
    · dsimp only [eFind,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbSends,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
        liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero, liftVar_succ,
        ps, σv, sidv, fW]
        at hAny1 hFindS hfs ⊢
      rw [hfs]
      dsimp only [Option.elim]
      have := Nat.mul_le_mul_right 35000 hnInst
      omega
    · have hAnyEk : exprWork fW
          (liftE2EExpr (Pt := Pt)
            (eAny nInst
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts
                (.fst (.var (.succ .zero))))
              fun d =>
                e2ePureOp (.pbytesEq 32 32)
                  (.pair
                    (hdrEkA
                      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr
                        (v d)))
                    (hdrEkA
                      (.snd (.snd (.var (.succ .zero))))))))
          (.cons sbh (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ)) ≤ nInst * 3500 := by
        dsimp only [eAny, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr, hdrEkA, v, Ext.wk, Ext.refl, fW, ps,
          σv, sidv]
        pureOp_simp [Nat.zero_add]
        exact workLoopX_le_mul_of_mem nInst _ _ 3500 fun d hd =>
          tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (d.2.1.2.1, sbh.2.2.2.1)
            ((Nat.min_le_left d.2.1.2.1.length _).trans ((hInstHdr d (List.mem_of_mem_take hd)).2.1.trans (by decide : 32 ≤ 1568)))
      have hGFB : exprWork fW
          (liftE2EExpr (Pt := Pt)
            (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardFindBundleE nSpk
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbBundles
                (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase
                  (.fst (.var (.succ .zero)))))
              (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero)))))
          (.cons sbh (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ)) ≤ nSpk * 55000 := by
        dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardFindBundleE, optMapE, eLet,
          eCaseOpt, eFind, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbBundles,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase, bndSpkB, bndPqB, hdrSpkId, hdrPqId,
          v, Ext.wk, Ext.refl, Ext.step, fW, ps, σv, sidv]
        pureOp_simp []
        dsimp only [atomicPureOps, AtomicPureOp.eval]
        have hLp : loopX nSpk σv.1.2.1
            (fun e =>
              (0 + (0 + tightPureOpW ℓ Pt w (.pbytesEq 32 32) (e.2.1, sbh.2.1.2.2.1)) +
                (0 + (0 + tightPureOpW ℓ Pt w (.pbytesEq 1568 1568) (e.2.2, sbh.2.1.2.2.2.2.2.2.1)))) +
              ((0 + (0 + (0 + tightPureOpW ℓ Pt w (.finVal S.N_recv) e.1.2 +
                    tightPureOpW ℓ Pt w .pu32OfNat e.1.2.val)) +
                  tightPureOpW ℓ Pt w .pu32Eq (sbh.2.2.2.2.1, UInt32.ofNat e.1.2.val)) +
                (0 + (0 + (0 + tightPureOpW ℓ Pt w (.finVal S.N_recv) e.1.2 +
                    tightPureOpW ℓ Pt w .pu32OfNat e.1.2.val)) +
                  tightPureOpW ℓ Pt w .pu32Eq
                    (sbh.2.2.2.2.2.2.1, UInt32.ofNat e.1.2.val)))) ≤
            nSpk * 55000 := by
          refine workLoopX_le_mul_of_mem nSpk _ _ 55000 fun e he => ?_
          have heb := hBundles e (List.mem_of_mem_take he)
          have h1 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (e.2.1, sbh.2.1.2.2.1)
            ((Nat.min_le_left e.2.1.length _).trans (heb.1.trans (by decide : 32 ≤ 1568)))
          have h2 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 1568 1568 (e.2.2, sbh.2.1.2.2.2.2.2.2.1)
            ((Nat.min_le_left e.2.2.length _).trans heb.2)
          have h3 := tightPureOpW_finVal_le ℓ Pt w hRecv e.1.2
          have h4 := tightPureOpW_pu32OfNat_le ℓ Pt w
            (lt_of_lt_of_le e.1.2.isLt (le_trans hRecv (by decide)))
          have h5 := tightPureOpW_pu32Eq_le ℓ Pt w (sbh.2.2.2.2.1, UInt32.ofNat e.1.2.val)
          have h6 := tightPureOpW_pu32Eq_le ℓ Pt w (sbh.2.2.2.2.2.2.1, UInt32.ofNat e.1.2.val)
          omega
        simp only [Nat.zero_add] at hLp ⊢
        rcases List.find? _ (List.take nSpk σv.1.2.1) with _ | _ <;>
          (dsimp only [Option.elim, env_get_zero, env_get_succ]; omega)
      dsimp (config := { failIfUnchanged := false }) only [eFind, eAny,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbSends,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr, hdrEkA,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase, v, Ext.wk, Ext.refl, Ext.step,
        liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero, liftVar_succ, ps,
        σv, sidv, fW]
        at hAny1 hFindS hAnyEk hGFB hfs ⊢
      rw [hfs]
      dsimp only [Option.elim]
      rcases hgb : (liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardFindBundleE nSpk
            (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbBundles
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase
                (.fst (.var (.succ .zero)))))
            (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))).eval
          (.cons sbh (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ)) with _ | uj
      · dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
          liftE2EExpr, Expr.eval, env_get_zero, env_get_succ,
          liftVar_zero, liftVar_succ, ps, σv, sidv] at hgb
        rw [hgb]
        dsimp only [Option.elim]
        have := Nat.mul_le_mul_right 35000 hnInst
        have := Nat.mul_le_mul_right 3500 hnInst
        have := Nat.mul_le_mul_right 55000 hnSpk
        omega
      · dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
          liftE2EExpr, Expr.eval, env_get_zero, env_get_succ,
          liftVar_zero, liftVar_succ, ps, σv, sidv] at hgb
        rw [hgb]
        dsimp only [Option.elim]
        have hCPO : exprWork fW
            (liftE2EExpr (Pt := Pt)
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardCheckPrinOpkE q q
                (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase
                  (.fst (.var (.succ (.succ .zero)))))
                (.var .zero) (.fst (.snd (.var (.succ .zero))))))
            (.cons uj (.cons sbh (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ))) ≤ 135000 * q := by
          dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardCheckPrinOpkE,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhBaseOpkOkE,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbPrins,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbOpks, bndIkB, bndOpkB, eLet, eCaseOpt,
            eAny, v, Ext.wk, Ext.refl, Ext.step, fW, ps, σv, sidv]
          pureOp_simp [Nat.zero_add]
          dsimp (config := { failIfUnchanged := false }) only [atomicPureOps, AtomicPureOp.eval]
          refine (Nat.add_le_add
            (workLoopX_le_mul_of_mem q _ _ 15000 fun e he => by
              have h1 := tightPureOpW_finEq_le ℓ Pt w hId (e.1, uj.1)
              have h2 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (e.2, sbh.2.1.1)
                ((Nat.min_le_left e.2.length _).trans ((hPrins e (List.mem_of_mem_take he)).trans (by decide : 32 ≤ 1568)))
              omega)
            (show _ ≤ q * 110000 from by
              rcases sbh.2.1.2.2.2.2.1 with _ | opkPair
              · dsimp (config := { failIfUnchanged := false }) only [Option.elim]; omega
              · pureOp_simp [Option.elim, Nat.zero_add]
                refine workLoopX_le_mul_of_mem q _ _ 110000 fun e he => ?_
                have h1 := tightPureOpW_finEq_le ℓ Pt w hId (e.1.1, uj.1)
                have h2 := tightPureOpW_finEq_le ℓ Pt w hRecv (e.1.2.1, uj.2)
                have h3 := tightPureOpW_finVal_le ℓ Pt w hOpk e.1.2.2
                have h4 := tightPureOpW_pu32OfNat_le ℓ Pt w
                  (lt_of_lt_of_le e.1.2.2.isLt (le_trans hOpk (by decide)))
                have h5 := tightPureOpW_pu32Eq_le ℓ Pt w (UInt32.ofNat e.1.2.2.val, opkPair.1)
                have h6 := tightPureOpW_pu32ToNat_le ℓ Pt w opkPair.1
                have h7 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (e.2, opkPair.2)
                  ((Nat.min_le_left e.2.length _).trans ((hOpks e (List.mem_of_mem_take he)).trans (by decide : 32 ≤ 1568)))
                omega)).trans (by omega)
        have hOpkAvail : exprWork fW
            (liftE2EExpr (Pt := Pt)
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardOpkAvailableE nInst q
                (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta
                  (.fst (.var (.succ (.succ .zero)))))
                (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvConsumedOpks
                  (.fst (.var (.succ (.succ .zero)))))
                (.var .zero) (.fst (.snd (.var (.succ .zero))))))
            (.cons uj (.cons sbh (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ))) ≤ 110000 * q := by
          dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardOpkAvailableE,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvConsumedOpks,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imRespPrin,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imRespSpkIdx,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imOpkId,
            bndOpkB, eLet, eCaseOpt, eAny, v, Ext.wk, Ext.refl, Ext.step, fW, ps, σv, sidv]
          pureOp_simp [Nat.zero_add]
          rcases sbh.2.1.2.2.2.2.1 with _ | opkPair
          · dsimp only [Option.elim]; exact Nat.zero_le _
          · dsimp only [Option.elim]
            refine (Nat.add_le_add
              (workLoopX_le_mul_of_mem nInst _ _ 29000 fun im _ => by
                refine (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_).trans
                  (by decide : 10000 + 10000 + 9000 ≤ 29000)
                · rcases im.2.2.1 with _ | rp
                  · exact Nat.zero_le _
                  · exact tightPureOpW_finEq_le ℓ Pt w hId (rp, uj.1)
                · rcases im.2.2.2.1 with _ | rs
                  · exact Nat.zero_le _
                  · exact tightPureOpW_finEq_le ℓ Pt w hRecv (rs, uj.2)
                · rcases im.2.2.2.2 with _ | oid
                  · exact Nat.zero_le _
                  · exact tightPureOpW_pu32Eq_le ℓ Pt w (oid, opkPair.1))
              (workLoopX_le_mul_of_mem q _ _ 80000 fun c _ => by
                have h1 := tightPureOpW_finEq_le ℓ Pt w hId (c.1, uj.1)
                have h2 := tightPureOpW_finEq_le ℓ Pt w hRecv (c.2.1, uj.2)
                have h3 := tightPureOpW_finVal_le ℓ Pt w hOpk c.2.2
                have h4 := tightPureOpW_pu32ToNat_le ℓ Pt w opkPair.1
                omega)).trans ?_
            exact (Nat.add_le_add_right (Nat.mul_le_mul_right 29000 hnInst) (q * 80000)).trans
              (by rw [← Nat.mul_add, Nat.mul_comm]; exact Nat.mul_le_mul_right q (by decide))
        have hCorr : exprWork fW
            (liftE2EExpr (Pt := Pt)
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardCorrOkE q
                (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins
                  (.fst (.var (.succ (.succ .zero)))))
                (.fst (.var .zero)) (.fst (.snd (.var (.succ .zero))))))
            (.cons uj (.cons sbh (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ))) ≤ 10000 * q := by
          dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardCorrOkE,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins, bndOpkB, eLet, eCaseOpt,
            eAny, v, Ext.wk, Ext.refl, Ext.step, fW, ps, σv, sidv]
          pureOp_simp [Nat.zero_add]
          rcases sbh.2.1.2.2.2.2.1 with _ | _
          · dsimp only [Option.elim]
            refine (workLoopX_le_mul_of_mem q _ _ 10000 fun c _ => ?_).trans (Nat.mul_comm q 10000).le
            have h1 := tightPureOpW_finEq_le ℓ Pt w hId (uj.1, c)
            omega
          · dsimp only [Option.elim]; exact Nat.zero_le _
        have := Nat.mul_le_mul_right 35000 hnInst
        have := Nat.mul_le_mul_right 3500 hnInst
        have := Nat.mul_le_mul_right 55000 hnSpk
        dsimp (config := { failIfUnchanged := false }) only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvConsumedOpks,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
          liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero, liftVar_succ,
          ps, σv, sidv, fW]
          at hCPO hOpkAvail hCorr ⊢
        omega
  · intro gHit hgHit
    dsimp (config := { failIfUnchanged := false }) only [Expr.eval, Option.elim, env_get_zero,
      env_get_succ, liftVar_zero, liftVar_succ, eFind,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbSends,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase, v, liftE2EExpr, ps, σv, sidv] at hgHit
    have hgHit1 := hite_some hgHit
    rcases hfs : List.find?
        (fun x => (liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.e2eSidEqE
            (.fst (.var .zero)) (.snd (.var (.succ .zero))))).eval (.cons x (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ)))
        (List.take q σv.1.2.2.2) with _ | sbh
    · dsimp (config := { failIfUnchanged := false }) only [liftE2EExpr, Expr.eval,
        env_get_zero, env_get_succ, liftVar_zero, liftVar_succ, ps, σv, sidv] at hfs
      rw [hfs] at hgHit1; cases hgHit1
    · have hsbh := hSends sbh (List.mem_of_mem_take (list_find_mem hfs))
      dsimp (config := { failIfUnchanged := false }) only [liftE2EExpr, Expr.eval, env_get_zero,
        env_get_succ, liftVar_zero, liftVar_succ, ps, σv, sidv] at hfs
      rw [hfs] at hgHit1
      dsimp only [Option.elim] at hgHit1
      have hgHit2 := hite_some hgHit1
      rcases hgb : (liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardFindBundleE nSpk
            (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbBundles
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase
                (.fst (.var (.succ .zero)))))
            (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))).eval
          (.cons sbh (Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) ps ρ)) with _ | uj
      · dsimp (config := { failIfUnchanged := false }) only [
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
          liftE2EExpr, Expr.eval, env_get_zero, env_get_succ,
          liftVar_zero, liftVar_succ, ps, σv, sidv] at hgb
        rw [hgb] at hgHit2; cases hgHit2
      · dsimp (config := { failIfUnchanged := false }) only [
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
          liftE2EExpr, Expr.eval, env_get_zero, env_get_succ,
          liftVar_zero, liftVar_succ, ps, σv, sidv] at hgb
        rw [hgb] at hgHit2
        dsimp only [Option.elim] at hgHit2
        have hgEq := hite_some_left hgHit2
        subst hgEq
        exact ⟨hsbh.2.2.2.1, hsbh.1⟩

set_option linter.unusedSimpArgs false in
private theorem exprWork_sidEqHooks_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (a b : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (ha : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) a) ρ = 0)
    (hb : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) b) ρ = 0) :
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (sidEqE
          (mkStepAPqxdhHooks
            ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ))
          a b)) ρ ≤ 130000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  have hKey : ∀ (xE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S)),
      exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) xE) ρ = 0 →
      exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
        (liftE2EExpr (Pt := Pt)
          (sidKeyE
            (mkStepAPqxdhHooks
              ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
              (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)) xE)) ρ ≤ 16000 := by
    intro xE hx0
    dsimp only [sidKeyE, finValE, mkStepAPqxdhHooks, eCaseSum, v, Ext.wk, Ext.refl]
    dsimp only [liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero,
      liftVar_succ]
    rw [hx0]
    rcases (liftE2EExpr (Pt := Pt) xE).eval ρ with ⟨u1, i1⟩ | ⟨u1, i1⟩ | ⟨k1, j1, o1⟩ | ⟨k1, j1, l1⟩
    all_goals pureOp_simp [Sum.elim]
    · have h1 := tightPureOpW_finVal_le ℓ Pt w hId u1
      have h2 := tightPureOpW_finVal_le ℓ Pt w hSOpk i1
      omega
    · have h1 := tightPureOpW_finVal_le ℓ Pt w hId u1
      have h2 := tightPureOpW_finVal_le ℓ Pt w hSNo i1
      omega
    · have h1 := tightPureOpW_finVal_le ℓ Pt w hId k1
      have h2 := tightPureOpW_finVal_le ℓ Pt w hRecv j1
      have h3 := tightPureOpW_finVal_le ℓ Pt w hOpk o1
      omega
    · have h1 := tightPureOpW_finVal_le ℓ Pt w hId k1
      have h2 := tightPureOpW_finVal_le ℓ Pt w hRecv j1
      have h3 := tightPureOpW_finVal_le ℓ Pt w hNoOpk l1
      omega
  have hka := hKey a ha
  have hkb := hKey b hb
  dsimp only [sidEqE, nat4EqE, nat3EqE, nat2EqE, eLet, v, Ext.wk, Ext.refl, liftE2EExpr, exprWork]
  omega

private def Kr1Short {ℓ : ℕ} {Pt : Type} (kr : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ∀ dk, kr = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) →
    DrKeyShort (ℓ := ℓ) (Pt := Pt) dk

private def Kr2Short {ℓ : ℕ} {Pt : Type} (kr : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ∀ sk, kr = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) →
    sk.length ≤ 32

private theorem cspec_pqxdhTestStepC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S) (q : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_st : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) stE) = true)
    (hwk_st : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) stE) ρ = 0)
    (hqf_sid : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) sidE) = true)
    (hwk_sid : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) sidE) ρ = 0)
    (hSpkSk : ∀ b ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.1, b.2.1.length ≤ 32)
    (hSessDr : ∀ ie ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hRespDr : ∀ re ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.1 ∧
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.2.1) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (liftSessionComp (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepC (Pt := Pt)
            ℓ S MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q stE sidE)))
      ρ
      (fun out => Kr1Short (ℓ := ℓ) (Pt := Pt) out.1 ∧
        (∀ b ∈ out.2.2.2.1, b.2.1.length ≤ 32))
      (800000 * q + 10000) :=
  HaltedPrefixDynXKi.cspec_pqxdhTestStepC (hWin := hWin) hS q stE sidE ρ hqf_st hwk_st hqf_sid hwk_sid
    hSpkSk hSessDr hRespDr

private theorem cspec_pqxdhRevealSpkStepC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S) (q : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_st : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) stE) = true)
    (hwk_st : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) stE) ρ = 0)
    (hqf_u : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) uE) = true)
    (hwk_u : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) uE) ρ = 0)
    (hqf_j : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) jE) = true)
    (hwk_j : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) jE) ρ = 0)
    (hSpkSk : ∀ b ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.1, b.2.1.length ≤ 32) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (liftSessionComp (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepC (Pt := Pt)
            ℓ S MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q stE uE jE)))
      ρ (fun out => Kr2Short (ℓ := ℓ) (Pt := Pt) out.1) 30000 :=
  HaltedPrefixDynXKi.cspec_pqxdhRevealSpkStepC (hWin := hWin) hS q stE uE jE ρ hqf_st hwk_st hqf_u hwk_u hqf_j hwk_j
    hSpkSk

private theorem qFree_extractDrKey32E {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (krE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.keyIndRT)
    (hkr : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) krE) = true) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.extractDrKey32E krE)) = true := by
  simp [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.extractDrKey32E, eCaseSum, v, Ext.wk, liftE2EExpr, qFree, hkr]

set_option linter.unusedSimpArgs false in
private theorem exprWork_extractDrKey32E_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    {Γ : List (Ty (e2eSig ℓ))}
    (krE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.keyIndRT)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hwk : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) krE) ρ = 0)
    (hShort : Kr1Short (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) krE).eval ρ)) :
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.extractDrKey32E krE)) ρ ≤ 300000 := by
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.extractDrKey32E, eCaseSum, v, Ext.wk, Ext.refl]
  dsimp only [liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero,
    liftVar_succ]
  rw [hwk]
  generalize hkr : (liftE2EExpr (Pt := Pt) krE).eval ρ = krv
  rcases krv with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (dk | _))))))))
  all_goals pureOp_simp [Sum.elim]
  all_goals try omega
  have hdk := hShort dk hkr
  have hl1 := tightPureOpW_pbytesLen32_le ℓ Pt w dk.1 hdk.1
  have hl2 := tightPureOpW_pbytesLen32_le ℓ Pt w dk.2.1 hdk.2.1
  have hl3 := tightPureOpW_pbytesLen32_le ℓ Pt w dk.2.2 hdk.2.2
  have hb1 := tightPureOpW_pbytesToBv256_le ℓ Pt w dk.1 hdk.1
  have hb2 := tightPureOpW_pbytesToBv256_le ℓ Pt w dk.2.1 hdk.2.1
  have hb3 := tightPureOpW_pbytesToBv256_le ℓ Pt w dk.2.2 hdk.2.2
  omega

set_option linter.unusedSimpArgs false in
private theorem qFree_extractSpkSk32E {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (krE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.keyIndRT)
    (hkr : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) krE) = true) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.extractSpkSk32E krE)) = true := by
  simp [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.extractSpkSk32E, eCaseSum, v, Ext.wk, liftE2EExpr, qFree, hkr]

set_option linter.unusedSimpArgs false in
private theorem exprWork_extractSpkSk32E_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    {Γ : List (Ty (e2eSig ℓ))}
    (krE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.keyIndRT)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hwk : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) krE) ρ = 0)
    (hShort : Kr2Short (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) krE).eval ρ)) :
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.extractSpkSk32E krE)) ρ ≤ 100000 := by
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.extractSpkSk32E, eCaseSum, v, Ext.wk, Ext.refl]
  dsimp only [liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero,
    liftVar_succ]
  rw [hwk]
  generalize hkr : (liftE2EExpr (Pt := Pt) krE).eval ρ = krv
  rcases krv with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | sk)))))))))
  all_goals pureOp_simp [Sum.elim]
  all_goals try omega
  have hsk := hShort sk hkr
  have hl := tightPureOpW_pbytesLen32_le ℓ Pt w sk hsk
  have hb := tightPureOpW_pbytesToBv256_le ℓ Pt w sk hsk
  omega

private theorem fin_b_top (q : ℕ) :
    (400000 * q + 10000) + 1540000000 ≤ 400000 * q + 1550000000 := by omega

set_option linter.unusedSimpArgs false in
private theorem espec_finishStartSpkGenE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S)
    (nInst q nSpk : ℕ) (hnInst : nInst ≤ q) (hnSpk : nSpk ≤ q)
    {Γ : List (Ty (e2eSig ℓ))}
    (bModeE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .bool))
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eDrvStateTy S ℓ))
    (argsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (CryptoVerification.E2E.Costed.sidT S)
        (.prod CryptoVerification.E2E.Costed.keyIndRT
          (.prod CryptoVerification.E2E.Costed.keyIndRT CryptoVerification.E2E.Costed.BV256))))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_b : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) bModeE) = true)
    (hwk_b : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) bModeE) ρ = 0)
    (hqf_σ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) σE) = true)
    (hwk_σ : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) σE) ρ = 0)
    (hqf_a : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) argsE) = true)
    (hwk_a : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) argsE) ρ = 0)
    (hPrins : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.1, e.2.length ≤ 32)
    (hBundles : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.1,
      e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568)
    (hOpks : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.1, e.2.length ≤ 32)
    (hSends : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.2,
      e.2.1.1.length ≤ 32 ∧ e.2.1.2.2.1.length ≤ 32 ∧
      (∀ opk ∈ e.2.1.2.2.2.2.1, opk.2.length ≤ 32) ∧
      HdrShort (ℓ := ℓ) (Pt := Pt) e.2.2)
    (hInstHdr : ∀ d ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1,
      HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1)
    (hKr1 : Kr1Short (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) argsE).eval ρ).2.1)
    (hKr2 : Kr2Short (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) argsE).eval ρ).2.2.1) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.finishStartSpkGenE
          nInst q nSpk q q bModeE σE argsE))
      ρ (fun _ => True) (400000 * q + 1550000000) := by
  intro qcs
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.finishStartSpkGenE, eLet, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step]
  change ESpec _ _ _ _ _ _
    (.letE (.pair (.pair (liftE2EExpr bModeE) (liftE2EExpr σE)) (liftE2EExpr argsE)) _) ρ _ _
  refine WSpec.mono
    (espec_letE
      (Qx := fun p => p = (((liftE2EExpr (Pt := Pt) bModeE).eval ρ,
        (liftE2EExpr (Pt := Pt) σE).eval ρ), (liftE2EExpr (Pt := Pt) argsE).eval ρ))
      (Q := fun _ => True)
      (Bx := 0) (Bb := 400000 * q + 1550000000)
      (espec_qFree (B := 0) _ ρ (by simp [qFree, hqf_b, hqf_σ, hqf_a]) rfl
        (by simp [qcs, exprWork, hwk_b, hwk_σ, hwk_a]))
      fun p hp => ?_)
    (fun _ _ => trivial) (Nat.zero_add _).le
  subst hp
  let τpFin : Ty (e2eSig ℓ) :=
    .prod (.prod (.opt .bool) (e2eDrvStateTy S ℓ))
      (.prod (CryptoVerification.E2E.Costed.sidT S)
        (.prod CryptoVerification.E2E.Costed.keyIndRT
          (.prod CryptoVerification.E2E.Costed.keyIndRT CryptoVerification.E2E.Costed.BV256)))
  let ρp : Env (liftCtx (Pt := Pt) (τpFin :: Γ)) := Env.cons
    (((liftE2EExpr (Pt := Pt) bModeE).eval ρ,
      (liftE2EExpr (Pt := Pt) σE).eval ρ), (liftE2EExpr (Pt := Pt) argsE).eval ρ) ρ
  have hGuard := exprWork_bhE2EGuardE_le MP hWin qcs hS nInst q nSpk hnInst hnSpk
    (.snd (.fst (.var .zero))) (.fst (.snd (.var .zero))) ρp rfl rfl
    hPrins hBundles hOpks hSends hInstHdr
  refine WSpec.mono
    (espec_caseOpt
      (Qe := fun optG => ∀ gHit ∈ optG, gHit.1.1.length ≤ 32 ∧ gHit.2.1.1.length ≤ 32)
      (Q := fun _ => True)
      (Be := 400000 * q + 10000) (B := 1540000000)
      (espec_qFree (B := 400000 * q + 10000) _ ρp
        (qFree_bhE2EGuardE nInst q nSpk q q _ _ rfl rfl)
        (fun gHit hg => hGuard.2 gHit hg) hGuard.1)
      (fun _ => WSpec.mono
        (espec_qFree (Q := fun _ => True) (B := 0) _ ρp rfl trivial le_rfl)
        (fun _ _ => trivial) (Nat.zero_le _))
      (fun gHit hgHit => ?_))
    (fun _ _ => trivial) (fin_b_top q)
  have hg32 := hgHit gHit (by simp)
  let τgHit : Ty (e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.hdrT
      (.prod CryptoVerification.E2E.Costed.bundleT
        (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv)))
  let ρg : Env (liftCtx (Pt := Pt) (τgHit :: τpFin :: Γ)) := Env.cons gHit ρp
  refine WSpec.mono
    (espec_caseOpt (Qe := fun _ => True) (Q := fun _ => True) (Be := 1530000000) (B := 0)
      ?_
      (fun _ => espec_qFree (B := 0) _ ρg rfl trivial le_rfl)
      (fun slotPair _ => espec_qFree (B := 0) _ (.cons slotPair ρg)
        (by simp [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSetInstsAndMetaE,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSnocE,
          eLet,
          v,
          Ext.wk,
          Ext.refl, liftE2EExpr, qFree])
        trivial
        (by
          dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSetInstsAndMetaE,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSnocE, eLet, v, Ext.wk, Ext.refl,
            liftE2EExpr, exprWork]
          omega)))
    (fun _ _ => trivial) (by decide)
  -- `finishStartSlotE`
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.finishStartSlotE, eLet, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step]
  let τSlotP : Ty (e2eSig ℓ) :=
    .prod (.prod (CryptoVerification.E2E.Costed.sidT S)
      (.prod CryptoVerification.E2E.Costed.hdrT
        (.prod CryptoVerification.E2E.Costed.bundleT
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
            (CryptoVerification.E2E.Costed.FinT S.N_recv)))))
      (.prod CryptoVerification.E2E.Costed.keyIndRT
        (.prod CryptoVerification.E2E.Costed.keyIndRT
          (.prod CryptoVerification.E2E.Costed.BV256 (.opt .bool))))
  change ESpec _ _ _ _ _ _ (.letE _ _) ρg _ _
  refine WSpec.mono
    (espec_letE
      (Qx := fun (pSlot : (liftTy (ℓ := ℓ) (Pt := Pt) τSlotP).denote) =>
        pSlot.1.2.1.1.length ≤ 32 ∧ pSlot.1.2.2.1.1.length ≤ 32 ∧
        Kr1Short (ℓ := ℓ) (Pt := Pt) pSlot.2.1 ∧ Kr2Short (ℓ := ℓ) (Pt := Pt) pSlot.2.2.1)
      (Q := fun _ => True)
      (Bx := 0) (Bb := 1520000000)
      (espec_qFree (B := 0) _ ρg rfl ⟨hg32.1, hg32.2, hKr1, hKr2⟩ le_rfl)
      fun pSlot ⟨hikA, hikB, hkr1', hkr2'⟩ => ?_)
    (fun _ _ => trivial) (by decide)
  let ρs : Env (liftCtx (Pt := Pt) (τSlotP :: τgHit :: τpFin :: Γ)) := Env.cons pSlot ρg
  refine WSpec.mono
    (espec_caseOpt (Qe := fun _ => True) (Q := fun _ => True) (Be := 300000) (B := 1510000000)
      (espec_qFree (B := 300000) _ ρs
        (qFree_extractDrKey32E _ rfl) trivial
        (exprWork_extractDrKey32E_le MP hWin qcs (.fst (.snd (.var .zero)))
          ρs rfl hkr1'))
      (fun _ => WSpec.mono
        (espec_qFree (Q := fun _ => True) (B := 0) .none ρs rfl trivial le_rfl)
        (fun _ _ => trivial) (Nat.zero_le _))
      (fun dkWords _ => ?_))
    (fun _ _ => trivial) (by decide)
  let τDk : Ty (e2eSig ℓ) :=
    .prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
      CryptoVerification.E2E.Costed.BV256
  let ρd : Env (liftCtx (Pt := Pt) (τDk :: τSlotP :: τgHit :: τpFin :: Γ)) := Env.cons dkWords ρs
  refine WSpec.mono
    (espec_caseOpt (Qe := fun _ => True) (Q := fun _ => True) (Be := 100000) (B := 1500000000)
      (espec_qFree (B := 100000) _ ρd
        (qFree_extractSpkSk32E _ rfl) trivial
        (exprWork_extractSpkSk32E_le MP hWin qcs (.fst (.snd (.snd (.var (.succ .zero)))))
          ρd rfl hkr2'))
      (fun _ => WSpec.mono
        (espec_qFree (Q := fun _ => True) (B := 0) .none ρd rfl trivial le_rfl)
        (fun _ _ => trivial) (Nat.zero_le _))
      (fun spkCoins _ => ?_))
    (fun _ _ => trivial) (by decide)
  let ρc : Env (liftCtx (Pt := Pt)
      (CryptoVerification.E2E.Costed.BV256 :: τDk :: τSlotP :: τgHit :: τpFin :: Γ)) :=
    Env.cons spkCoins ρd
  refine WSpec.mono
    (espec_letE (Qx := fun _ => True) (Q := fun _ => True) (Bx := 150000) (Bb := 1480000000)
      (espec_qFree (B := 150000) _ ρc
        (by simp [hdrIkA,
          bndIkB, liftE2EExpr, qFree])
        trivial
        (by
          dsimp only [hdrIkA, bndIkB, ρc, ρd, ρs, ρg, ρp, qcs]
          pureOp_simp []
          have h1 := tightPureOpW_idKeyOfPbytes_le ℓ Pt w pSlot.1.2.1.1 hikA
          have h2 := tightPureOpW_idKeyOfPbytes_le ℓ Pt w pSlot.1.2.2.1.1 hikB
          omega))
      fun initIn _ => ?_)
    (fun _ _ => trivial) (by decide)
  let τInitIn : Ty (e2eSig ℓ) :=
    .prod (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey)
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)))
  let ρi : Env (liftCtx (Pt := Pt)
      (τInitIn :: CryptoVerification.E2E.Costed.BV256 :: τDk :: τSlotP :: τgHit :: τpFin :: Γ)) :=
    Env.cons initIn ρc
  exact WSpec.mono
    (espec_some (Qa := fun _ => True) (Q := fun _ => True)
      (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
        (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
          (espec_qFree (Q := fun _ => True) (B := 0) _ ρi rfl trivial le_rfl)
          (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
            (espec_qFree (Q := fun _ => True) (B := 0) _ ρi rfl trivial le_rfl)
            (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
              (espec_qFree (Q := fun _ => True) (B := 0) _ ρi rfl trivial le_rfl)
              (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
                (espec_qFree (Q := fun _ => True) (B := 0) _ ρi rfl trivial le_rfl)
                (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
                  (espec_qFree (Q := fun _ => True) (B := 0) _ ρi rfl trivial le_rfl)
                  (espec_caseOpt (Qe := fun _ => True) (Q := fun _ => True) (Be := 0)
                    (B := 1450000000)
                    (espec_qFree (Q := fun _ => True) (B := 0) _ ρi rfl trivial le_rfl)
                    (fun _ => WSpec.mono
                      (espec_qFree (Q := fun _ => True) (B := 0) .none ρi rfl trivial le_rfl)
                      (fun _ _ => trivial) (Nat.zero_le _))
                    (fun bBit _ =>
                      let ρbBit : Env (liftCtx (Pt := Pt)
                          (.bool :: τInitIn :: CryptoVerification.E2E.Costed.BV256 :: τDk ::
                            τSlotP :: τgHit :: τpFin :: Γ)) :=
                        Env.cons bBit ρi
                      espec_some (Qa := fun _ => True) (Q := fun _ => True)
                        (espec_initFixedSpkGsE ℓ qep w n MP hWin hLaw hPtW hP hSpqr
                          (.fst (.var (.succ .zero)))
                          (.pair (.fst (.snd (.var (.succ .zero))))
                            (.pair (.snd (.snd (.var (.succ .zero)))) (.var .zero)))
                          ρbBit rfl rfl rfl rfl)
                        (fun _ _ => trivial)))
                  (fun _ _ _ _ => trivial))
                (fun _ _ _ _ => trivial))
              (fun _ _ _ _ => trivial))
            (fun _ _ _ _ => trivial))
          (fun _ _ _ _ => trivial))
        (espec_qFree (Q := fun _ => True) (B := 0) _ ρi rfl trivial (by
          dsimp only [hdrOpkId, liftE2EExpr, exprWork]
          exact le_rfl))
        (fun _ _ _ _ => trivial))
      (fun _ _ => trivial))
    (fun _ _ => trivial) (by decide)

private theorem ls_b_top (q : ℕ) :
    (0 + (1850000 * q + 2000000000)) + 22500000000 ≤ 1850000 * q + 24600000000 := by omega
private theorem ls_b_caseOpt (q : ℕ) :
    (600000 * q + 10000) + (1250000 * q + 1950000000) ≤ 1850000 * q + 2000000000 := by omega
private theorem ls_b_test (q : ℕ) :
    (800000 * q + 10000) + (450000 * q + 1900000000) ≤ 1250000 * q + 1950000000 := by omega
private theorem ls_b_rev (q : ℕ) :
    30000 + (450000 * q + 1850000000) ≤ 450000 * q + 1900000000 := by omega
private theorem ls_b_samp (q : ℕ) :
    6 + (450000 * q + 1840000000) ≤ 450000 * q + 1850000000 := by omega
private theorem ls_b_fin (q : ℕ) :
    (400000 * q + 1550000000) + 300000 ≤ 450000 * q + 1840000000 := by omega

set_option linter.unusedSimpArgs false in
private theorem espec_e2eStateRepr_prepStartSpkE {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S) (nInst q nSpk : ℕ)
    (hnInst : nInst ≤ q) (hnSpk : nSpk ≤ q)
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_σ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) σE) = true)
    (hqf_s : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) sidE) = true)
    (hwk_σ : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) σE) ρ = 0)
    (hwk_s : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) sidE) ρ = 0)
    (hPrins : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.1, e.2.length ≤ 32)
    (hBundles : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.1,
      e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568)
    (hOpks : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.1, e.2.length ≤ 32)
    (hInstHdr : ∀ d ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1,
      HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1) :
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.prepStartSpkE nInst q nSpk q q σE sidE))
      ρ (fun _ => True) (600000 * q + 10000) := by
  have ⟨hId, hRecv, hOpk, _, _, _⟩ := hS
  have hSidEq : ∀ {Δ : List (Ty (e2eSig ℓ))}
      (a b : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Δ
        (CryptoVerification.E2E.Costed.sidT S))
      (σ0 : Env (liftCtx (Pt := Pt) Δ)),
      exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) a) σ0 = 0 →
      exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) b) σ0 = 0 →
      exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
        (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE a b)) σ0 ≤ 130000 := by
    intro Δ a b σ0 ha hb
    dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE, eLet, v, Ext.wk, Ext.refl, liftE2EExpr, exprWork, Expr.eval]
    rw [ha, hb]
    let τab : Ty (e2eSig ℓ) := .prod (CryptoVerification.E2E.Costed.sidT S) (CryptoVerification.E2E.Costed.sidT S)
    let ρab : Env (liftCtx (Pt := Pt) (τab :: Δ)) :=
      .cons ((liftE2EExpr (Pt := Pt) a).eval σ0, (liftE2EExpr (Pt := Pt) b).eval σ0) σ0
    have hs := exprWork_sidEqHooks_le MP hWin qcs hS (.fst (.var .zero)) (.snd (.var .zero)) ρab rfl rfl
    dsimp only [ρab] at hs
    omega
  refine espec_qFree (B := 600000 * q + 10000) _ ρ
    (by
      simp [Computational.Proofs.E2E.Dsl.E2EStateRepr.prepStartSpkE,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.guardOpkAvailableE,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCorrOkE,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseOpkOkE,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.miSid,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.miHdr,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespPrin,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespSpkIdx,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.imOpkId,
        sidEqE,
        sidKeyE,
        finValE,
        nat4EqE,
        nat3EqE,
        nat2EqE,
        mkStepAPqxdhHooks,
        bndSpkB,
        bndPqB,
        bndIkB,
        bndOpkB,
        hdrEkA,
        hdrSpkId,
        hdrPqId,
        optMapE,
        eLet,
        eCaseOpt,
        eCaseSum,
        eAny,
        eFind,
        v,
        Ext.wk,
        Ext.refl,
        Ext.step,
        liftE2EExpr, qFree, hqf_σ, hqf_s])
    trivial ?_
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.prepStartSpkE, optMapE, eCaseOpt, v, Ext.wk,
    Ext.refl, liftE2EExpr, exprWork, Expr.eval]
  suffices hG : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE nInst q nSpk q q σE sidE)) ρ ≤
      600000 * q + 10000 by
    rcases (liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE nInst q nSpk q q σE sidE)).eval ρ with _ | _ <;>
      (dsimp only [Option.elim]; omega)
  let σv := (liftE2EExpr (Pt := Pt) σE).eval ρ
  let sidv := (liftE2EExpr (Pt := Pt) sidE).eval ρ
  let τps : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ)
    (CryptoVerification.E2E.Costed.sidT S)
  let ρ_ps : Env (liftCtx (Pt := Pt) (τps :: Γ)) := .cons (σv, sidv) ρ
  let fW := (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
  have hAny1 : exprWork fW
      (liftE2EExpr (Pt := Pt)
        (eAny nInst
          (Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts (.fst (.var .zero)))
          fun d => Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE
            (Computational.Proofs.E2E.Dsl.E2EStateRepr.miSid
              (v d))
            (.snd (.var (.succ .zero))))) ρ_ps ≤ nInst * 130000 := by
    dsimp only [eAny, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts, v, liftE2EExpr, exprWork,
      Expr.eval, Env.get, env_get_zero, env_get_succ, liftVar_zero, liftVar_succ]
    rw [Nat.zero_add]
    exact workLoopX_le_mul_of_mem nInst _ _ 130000 fun d _ =>
      hSidEq (Δ := e2eModelInstTy S ℓ :: τps :: Γ)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.miSid (.var .zero))
        (.snd (.var (.succ .zero))) (.cons d ρ_ps) rfl rfl
  have hFindS : exprWork fW
      (liftE2EExpr (Pt := Pt)
        (eFind q
          (Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends
            (Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase (.fst (.var .zero))))
          fun sbh => Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE
            (.fst (v sbh))
            (.snd (.var (.succ .zero))))) ρ_ps ≤ q * 130000 := by
    dsimp only [eFind, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase, v, liftE2EExpr, exprWork, Expr.eval,
      Env.get, env_get_zero, env_get_succ, liftVar_zero, liftVar_succ]
    rw [Nat.zero_add]
    exact workLoopX_le_mul_of_mem q _ _ 130000 fun sbh _ =>
      hSidEq (Δ := e2eMirrorSendEntryTy S ℓ :: τps :: Γ)
        (.fst (.var .zero)) (.snd (.var (.succ .zero))) (.cons sbh ρ_ps) rfl rfl
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE, eLet, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step] at hAny1 hFindS ⊢
  dsimp (config := { failIfUnchanged := false }) only [liftE2EExpr, exprWork, Expr.eval] at hAny1 hFindS ⊢
  simp only [hwk_σ, hwk_s, Nat.zero_add]
  rcases hfs : List.find?
      (fun x => (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE
          (.fst (.var .zero)) (.snd (.var (.succ .zero))))).eval (.cons x ρ_ps))
      (List.take q σv.1.2.2.2) with _ | sbh
  · dsimp only [eFind,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
      liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero, liftVar_succ,
      ρ_ps, σv, sidv, fW] at hAny1 hFindS hfs ⊢
    rw [hfs]
    dsimp only [Option.elim]
    have := Nat.mul_le_mul_right 130000 hnInst
    omega
  · let ρ_sbh : Env (liftCtx (Pt := Pt)
        (e2eMirrorSendEntryTy S ℓ :: τps :: Γ)) :=
      .cons sbh ρ_ps
    have hAnyEk : exprWork fW
        (liftE2EExpr (Pt := Pt)
          (eAny nInst
            (Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts (.fst (.var (.succ .zero))))
            fun d =>
              e2ePureOp (.pbytesEq 32 32)
                (.pair
                  (hdrEkA
                    (Computational.Proofs.E2E.Dsl.E2EStateRepr.miHdr
                      (v d)))
                  (hdrEkA
                    (.snd (.snd (.var (.succ .zero)))))))) ρ_sbh ≤ nInst * 3500 := by
      dsimp only [eAny, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.miHdr, hdrEkA, v, Ext.wk, Ext.refl, fW, ρ_sbh,
        ρ_ps, σv, sidv]
      pureOp_simp [Nat.zero_add]
      exact workLoopX_le_mul_of_mem nInst _ _ 3500 fun d hd =>
        tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (d.2.1.2.1, sbh.2.2.2.1)
          ((Nat.min_le_left d.2.1.2.1.length _).trans
            ((hInstHdr d (List.mem_of_mem_take hd)).2.1.trans (by decide : 32 ≤ 1568)))
    have hGFB : exprWork fW
        (liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE nSpk
            (Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles
              (Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase (.fst (.var (.succ .zero)))))
            (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))) ρ_sbh ≤ nSpk * 55000 := by
      dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE, optMapE, eLet,
        eCaseOpt, eFind, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase, bndSpkB, bndPqB, hdrSpkId, hdrPqId, v,
        Ext.wk, Ext.refl, Ext.step, fW, ρ_sbh, ρ_ps, σv, sidv]
      pureOp_simp []
      dsimp only [atomicPureOps, AtomicPureOp.eval]
      rcases List.find? _ (List.take nSpk σv.1.2.1) with _ | _ <;>
        simp only [Option.elim, Nat.zero_add, Nat.add_zero]
      all_goals
        refine workLoopX_le_mul_of_mem nSpk _ _ 55000 fun e he => ?_
        have heb := hBundles e (List.mem_of_mem_take he)
        have h1 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (e.2.1, sbh.2.1.2.2.1)
          ((Nat.min_le_left e.2.1.length _).trans (heb.1.trans (by decide : 32 ≤ 1568)))
        have h2 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 1568 1568 (e.2.2, sbh.2.1.2.2.2.2.2.2.1)
          ((Nat.min_le_left e.2.2.length _).trans heb.2)
        have h3 := tightPureOpW_finVal_le ℓ Pt w hRecv e.1.2
        have h4 := tightPureOpW_pu32OfNat_le ℓ Pt w
          (lt_of_lt_of_le e.1.2.isLt (le_trans hRecv (by decide)))
        have h5 := tightPureOpW_pu32Eq_le ℓ Pt w (sbh.2.2.2.2.1, UInt32.ofNat e.1.2.val)
        have h6 := tightPureOpW_pu32Eq_le ℓ Pt w (sbh.2.2.2.2.2.2.1, UInt32.ofNat e.1.2.val)
        omega
    dsimp (config := { failIfUnchanged := false }) only [eFind, eAny,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.miHdr, hdrEkA,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr,
      exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero, liftVar_succ, ρ_sbh, ρ_ps, σv,
      sidv, fW]
      at hAny1 hFindS hAnyEk hGFB hfs ⊢
    rw [hfs]
    dsimp only [Option.elim]
    rcases hgb : (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE nSpk
          (Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles
            (Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase (.fst (.var (.succ .zero)))))
          (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))).eval ρ_sbh with _ | uj
    · dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
        ρ_sbh, ρ_ps, σv, sidv] at hgb
      rw [hgb]
      dsimp only [Option.elim]
      have := Nat.mul_le_mul_right 130000 hnInst
      have := Nat.mul_le_mul_right 3500 hnInst
      have := Nat.mul_le_mul_right 55000 hnSpk
      omega
    · let τUj0 : Ty (e2eSig ℓ) :=
        .prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv)
      let ρ_uj0 : Env (liftCtx (Pt := Pt)
          (τUj0 :: e2eMirrorSendEntryTy S ℓ :: τps :: Γ)) :=
        .cons uj ρ_sbh
      dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase, ρ_sbh, ρ_ps, σv, sidv] at hgb
      rw [hgb]
      dsimp only [Option.elim]
      have hCPO : exprWork fW
          (liftE2EExpr (Pt := Pt)
            (Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE q q
              (Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase (.fst (.var (.succ (.succ .zero)))))
              (.var .zero) (.fst (.snd (.var (.succ .zero)))))) ρ_uj0 ≤ 135000 * q := by
        dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseOpkOkE,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks, bndIkB, bndOpkB, eLet, eCaseOpt, eAny, v,
          Ext.wk, Ext.refl, Ext.step, fW, ρ_uj0, ρ_sbh, ρ_ps, σv, sidv]
        pureOp_simp [Nat.zero_add]
        dsimp (config := { failIfUnchanged := false }) only [atomicPureOps, AtomicPureOp.eval]
        refine (Nat.add_le_add
          (workLoopX_le_mul_of_mem q _ _ 15000 fun e he => by
            have h1 := tightPureOpW_finEq_le ℓ Pt w hId (e.1, uj.1)
            have h2 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (e.2, sbh.2.1.1)
              ((Nat.min_le_left e.2.length _).trans ((hPrins e (List.mem_of_mem_take he)).trans (by decide : 32 ≤ 1568)))
            omega)
          (show _ ≤ q * 110000 from by
            rcases sbh.2.1.2.2.2.2.1 with _ | opkPair
            · dsimp (config := { failIfUnchanged := false }) only [Option.elim]; omega
            · pureOp_simp [Option.elim, Nat.zero_add]
              refine workLoopX_le_mul_of_mem q _ _ 110000 fun e he => ?_
              have h1 := tightPureOpW_finEq_le ℓ Pt w hId (e.1.1, uj.1)
              have h2 := tightPureOpW_finEq_le ℓ Pt w hRecv (e.1.2.1, uj.2)
              have h3 := tightPureOpW_finVal_le ℓ Pt w hOpk e.1.2.2
              have h4 := tightPureOpW_pu32OfNat_le ℓ Pt w
                (lt_of_lt_of_le e.1.2.2.isLt (le_trans hOpk (by decide)))
              have h5 := tightPureOpW_pu32Eq_le ℓ Pt w (UInt32.ofNat e.1.2.2.val, opkPair.1)
              have h6 := tightPureOpW_pu32ToNat_le ℓ Pt w opkPair.1
              have h7 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (e.2, opkPair.2)
                ((Nat.min_le_left e.2.length _).trans ((hOpks e (List.mem_of_mem_take he)).trans (by decide : 32 ≤ 1568)))
              omega)).trans (by omega)
      have hOpkAvail : exprWork fW
          (liftE2EExpr (Pt := Pt)
            (Computational.Proofs.E2E.Dsl.E2EStateRepr.guardOpkAvailableE nInst q
              (Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta (.fst (.var (.succ (.succ .zero)))))
              (Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks (.fst (.var (.succ (.succ .zero)))))
              (.var .zero) (.fst (.snd (.var (.succ .zero)))))) ρ_uj0 ≤ 110000 * q := by
        dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.guardOpkAvailableE,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespPrin,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespSpkIdx,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.imOpkId,
          bndOpkB, eLet, eCaseOpt, eAny, v, Ext.wk, Ext.refl, Ext.step, fW, ρ_uj0, ρ_sbh, ρ_ps, σv, sidv]
        pureOp_simp [Nat.zero_add]
        rcases sbh.2.1.2.2.2.2.1 with _ | opkPair
        · dsimp only [Option.elim]; exact Nat.zero_le _
        · dsimp only [Option.elim]
          refine (Nat.add_le_add
            (workLoopX_le_mul_of_mem nInst _ _ 29000 fun im _ => by
              refine (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_).trans
                (by decide : 10000 + 10000 + 9000 ≤ 29000)
              · rcases im.2.2.1 with _ | rp
                · exact Nat.zero_le _
                · exact tightPureOpW_finEq_le ℓ Pt w hId (rp, uj.1)
              · rcases im.2.2.2.1 with _ | rs
                · exact Nat.zero_le _
                · exact tightPureOpW_finEq_le ℓ Pt w hRecv (rs, uj.2)
              · rcases im.2.2.2.2 with _ | oid
                · exact Nat.zero_le _
                · exact tightPureOpW_pu32Eq_le ℓ Pt w (oid, opkPair.1))
            (workLoopX_le_mul_of_mem q _ _ 80000 fun c _ => by
              have h1 := tightPureOpW_finEq_le ℓ Pt w hId (c.1, uj.1)
              have h2 := tightPureOpW_finEq_le ℓ Pt w hRecv (c.2.1, uj.2)
              have h3 := tightPureOpW_finVal_le ℓ Pt w hOpk c.2.2
              have h4 := tightPureOpW_pu32ToNat_le ℓ Pt w opkPair.1
              omega)).trans ?_
          exact (Nat.add_le_add_right (Nat.mul_le_mul_right 29000 hnInst) (q * 80000)).trans
            (by rw [← Nat.mul_add, Nat.mul_comm]; exact Nat.mul_le_mul_right q (by decide))
      have hCorr : exprWork fW
          (liftE2EExpr (Pt := Pt)
            (Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCorrOkE q
              (Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins (.fst (.var (.succ (.succ .zero)))))
              (.fst (.var .zero)) (.fst (.snd (.var (.succ .zero)))))) ρ_uj0 ≤ 10000 * q := by
        dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCorrOkE,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins, bndOpkB, eLet, eCaseOpt, eAny, v,
          Ext.wk, Ext.refl, Ext.step, fW, ρ_uj0, ρ_sbh, ρ_ps, σv, sidv]
        pureOp_simp [Nat.zero_add]
        rcases sbh.2.1.2.2.2.2.1 with _ | _
        · dsimp only [Option.elim]
          refine (workLoopX_le_mul_of_mem q _ _ 10000 fun c _ => ?_).trans (Nat.mul_comm q 10000).le
          have h1 := tightPureOpW_finEq_le ℓ Pt w hId (uj.1, c)
          omega
        · dsimp only [Option.elim]; exact Nat.zero_le _
      have := Nat.mul_le_mul_right 130000 hnInst
      have := Nat.mul_le_mul_right 3500 hnInst
      have := Nat.mul_le_mul_right 55000 hnSpk
      dsimp (config := { failIfUnchanged := false }) only [Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks,
        Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins, liftE2EExpr, exprWork, Expr.eval,
        env_get_zero, env_get_succ, liftVar_zero, liftVar_succ, ρ_uj0, ρ_sbh, ρ_ps, σv, sidv, fW]
        at hCPO hOpkAvail hCorr ⊢
      omega

set_option maxHeartbeats 800000 in
/-- **`CSpec` bound on `localStartHaltedClampedC` (`bm = true` or `bm = false`)** under
`PrefixTrackAInv` and `SetupFits32`. -/
theorem cspec_localStartHaltedClampedC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S)
    (b : QueryBudget) (qStart : ℕ) (bm : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (sidT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ)
    (hqf_σ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hwk_σ : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f σHE ρ = 0)
    (hqf_sid : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sidE = true)
    (hwk_sid : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f sidE ρ = 0)
    (hs : PrefixTrackAInv S ℓ b qStart (σHE.eval ρ)) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let q := (onlineClampedBudget b).q_total
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (localStartHaltedClampedC (onlineClampedBudget b) qStart bm σHE sidE))
      ρ (fun _ => True) (1850000 * q + 24600000000) := by
  intro qcs q
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min q S.N_send_tot)
  let nSpk := min q S.N_spk_tot
  have hnInst : nInst ≤ q := (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
  have hnSpk : nSpk ≤ q := Nat.min_le_left _ _
  have hSpkSk0 : ∀ e ∈ (σHE.eval ρ).1.2.2.2.2.2.1.2.2.1, e.2.1.length ≤ 32 := hs.1.2.2.2.1
  have hSessDr0 : ∀ ie ∈ (σHE.eval ρ).1.2.2.2.2.2.1.2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.2.1 :=
    fun ie hie => ⟨(hs.2.stSess_short ie hie).2.2.2.2.1, (hs.2.stSess_short ie hie).2.2.2.2.2.1⟩
  have hRespDr0 : ∀ re ∈ (σHE.eval ρ).1.2.2.2.2.2.1.2.2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.1 ∧
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.2.1 :=
    fun re hre => ⟨(hs.2.stResp_short re hre).2.2.2.2.2.1, (hs.2.stResp_short re hre).2.2.2.2.2.2⟩
  dsimp only [localStartHaltedClampedC]
  rw [reSampC_bind]
  refine WSpec.mono
    (cspec_bind
      (Qa := fun p0 => p0 = (σHE.eval ρ, sidE.eval ρ))
      (Q := fun _ => True)
      (Bc := 0) (Bk := 1850000 * q + 24600000000)
      (cspec_ret (espec_qFree (B := 0) _ ρ (by simp [qFree, hqf_σ, hqf_sid]) rfl
        (by simp [qcs, exprWork, hwk_σ, hwk_sid])))
      fun p0 hp0 => ?_)
    (fun _ _ => trivial) (Nat.zero_add _).le
  subst hp0
  let ρ1 := Env.cons
    (t := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S))
    (σHE.eval ρ, sidE.eval ρ) ρ
  rw [reSampC_bind]
  refine WSpec.mono
    (cspec_bind (Qa := fun _ => True) (Q := fun _ => True)
      (Bc := 0 + (1850000 * q + 2000000000)) (Bk := 22500000000)
      (show CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
          (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
            (lift1Comp
              (a := .prod (e2eDrvStateTy S ℓ)
                (CryptoVerification.E2E.Costed.sidT S))
              (b := .prod (.prod (.opt .nat)
                  (e2eDrvStateTy S ℓ))
                (.opt CryptoVerification.E2E.Costed.BV256))
              (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)))
              (localStartBodyClampedC (Pt := Pt) b_on qStart bm)))
          ρ1 (fun _ => True) (0 + (1850000 * q + 2000000000)) from
        cspec_lift1Comp
          (a := .prod (e2eDrvStateTy S ℓ)
            (CryptoVerification.E2E.Costed.sidT S))
          (b := .prod (.prod (.opt .nat)
              (e2eDrvStateTy S ℓ))
            (.opt CryptoVerification.E2E.Costed.BV256))
          (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
          (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)))
          (localStartBodyClampedC (Pt := Pt) b_on qStart bm) ρ1
          (Qa := fun v0 => v0 = ((σHE.eval ρ).1, sidE.eval ρ)) (Q := fun _ => True)
          (Ba := 0) (Bb := 1850000 * q + 2000000000)
          (espec_qFree (B := 0) _ ρ1 (by simp [qFree])
            (by simp only [ρ1, Expr.eval, env_get_zero]) (by simp [exprWork]))
          fun v0 hv0 => ?_)
      fun rOut _ => ?_)
    (fun _ _ => trivial) (ls_b_top q)
  · subst hv0
    let τ0 : Ty (e2eSig ℓ) :=
      .prod (e2eDrvStateTy S ℓ)
        (CryptoVerification.E2E.Costed.sidT S)
    let ρb : Env (liftCtx (Pt := Pt) [τ0]) := .cons ((σHE.eval ρ).1, sidE.eval ρ) .nil
    change CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)))
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (liftSessionComp (Pt := Pt) (localStartBodyClampedC (Pt := Pt) b_on qStart bm)))
      ρb (fun _ => True) (1850000 * q + 2000000000)
    have hPrep := espec_e2eStateRepr_prepStartSpkE MP hWin qcs hS nInst q nSpk hnInst hnSpk
      (.fst (.var .zero)) (.snd (.var .zero)) ρb rfl rfl rfl rfl
      hs.2.mbPrins_short hs.2.mbBundles_short hs.2.mbOpks_short hs.2.insts_hdr_short
    dsimp only [localStartBodyClampedC, liftSessionComp, castComp, reSampC]
    refine WSpec.mono
      (cspec_caseOpt (Qe := fun _ => True) (Q := fun _ => True)
        (Be := 600000 * q + 10000) (B := 1250000 * q + 1950000000) hPrep
        (fun _ => WSpec.mono
          (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρb rfl trivial le_rfl))
          (fun _ _ => trivial) (Nat.zero_le _))
        (fun uj _ => ?_))
      (fun _ _ => trivial) (ls_b_caseOpt q)
    let τUj : Ty (e2eSig ℓ) :=
      .prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv)
    let τKrSt : Ty (e2eSig ℓ) :=
      .prod CryptoVerification.E2E.Costed.keyIndRT
        (e2eKeyIndStateTy ℓ S)
    let ρ_uj : Env (liftCtx (Pt := Pt) (τUj :: [τ0])) := Env.cons uj ρb
    refine WSpec.mono
      (cspec_bind
        (Qa := fun (r1 : (liftTy (ℓ := ℓ) (Pt := Pt) τKrSt).denote) =>
          Kr1Short (ℓ := ℓ) (Pt := Pt) r1.1 ∧
          (∀ b0 ∈ r1.2.2.2.1, b0.2.1.length ≤ 32))
        (Q := fun _ => True)
        (Bc := 800000 * q + 10000) (Bk := 450000 * q + 1900000000)
        (cspec_pqxdhTestStepC S ℓ w MP hWin qcs hS q
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt (.fst (.var (.succ .zero))))
          (.snd (.var (.succ .zero))) ρ_uj rfl rfl rfl rfl
          hSpkSk0 hSessDr0 hRespDr0)
        fun r1 ⟨hkr1, hSpkSk1⟩ => ?_)
      (fun _ _ => trivial) (ls_b_test q)
    let ρ_r1 : Env (liftCtx (Pt := Pt) (τKrSt :: τUj :: [τ0])) := Env.cons r1 ρ_uj
    refine WSpec.mono
      (cspec_ite (Qb := fun _ => True) (Q := fun _ => True)
        (Bb := 0) (B := 450000 * q + 1900000000)
        (espec_qFree (Q := fun _ => True) (B := 0) _ ρ_r1
          (by simp [Computational.Proofs.E2E.Dsl.M3Interfaces.krIsDrKeyRespE, Expr.v0, liftE2EExpr, qFree])
          trivial
          (by
            dsimp only [Computational.Proofs.E2E.Dsl.M3Interfaces.krIsDrKeyRespE, Expr.v0,
              liftE2EExpr, exprWork, Expr.eval, env_get_zero, liftVar_zero, ρ_r1]
            rcases r1.1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl))
        (fun _ => ?_)
        (fun _ => WSpec.mono
          (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρ_r1
            (by simp [Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetStE, liftE2EExpr, qFree])
            trivial
            (by simp [Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetStE, liftE2EExpr, exprWork])))
          (fun _ _ => trivial) (Nat.zero_le _)))
      (fun _ _ => trivial) (Nat.zero_add _).le
    refine WSpec.mono
      (cspec_bind
        (Qa := fun (r2 : (liftTy (ℓ := ℓ) (Pt := Pt)
          (.prod CryptoVerification.E2E.Costed.keyIndRT
            (e2eKeyIndStateTy ℓ S))).denote) =>
          Kr2Short (ℓ := ℓ) (Pt := Pt) r2.1)
        (Q := fun _ => True)
        (Bc := 30000) (Bk := 450000 * q + 1850000000)
        (cspec_pqxdhRevealSpkStepC S ℓ w MP hWin qcs hS q
          (.snd (.var .zero)) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
          ρ_r1 rfl rfl rfl rfl rfl rfl hSpkSk1)
        fun r2 hkr2 => ?_)
      (fun _ _ => trivial) (ls_b_rev q)
    let ρ_r2 : Env (liftCtx (Pt := Pt) (τKrSt :: τKrSt :: τUj :: [τ0])) :=
      Env.cons r2 ρ_r1
    refine WSpec.mono
      (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := 6) (Bk := 450000 * q + 1840000000)
        (cspec_sample_noStbl
          (I := e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
          (E := modelE ℓ Pt (SessG ℓ))
          (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
          (A := fun g x y => qcs.A (.inl g) x y)
          (W := tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
          (_root_.ReductionDsl.UniformSamplerTag.base _root_.ReductionDsl.AtomicBaseUnif.bv256)
          (Qe := fun _ => True) (Q := fun _ => True) (Be := 0) (Bs := 6)
          (espec_qFree (B := 0) _ ρ_r2
            (by rw [castExpr_eq_self]; rfl) trivial le_rfl)
          (fun _ _ => ⟨by
            dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, tightSiteD]
            exact le_rfl, fun _ _ => trivial⟩))
        fun ac _ => ?_)
      (fun _ _ => trivial) (ls_b_samp q)
    let ρac : Env (liftCtx (Pt := Pt)
        (CryptoVerification.E2E.Costed.BV256 :: τKrSt :: τKrSt :: τUj :: [τ0])) :=
      Env.cons ac ρ_r2
    refine WSpec.mono
      (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := 400000 * q + 1550000000) (Bk := 300000)
        (cspec_ret
          (espec_finishStartSpkGenE S ℓ qep w n MP hWin hLaw hPtW hP hSpqr hS
            nInst q nSpk hnInst hnSpk
            (.some (.bool bm))
            (drvSetStE
              (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.snd (.var (.succ .zero))))
            (.pair (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
              (.pair (.fst (.var (.succ (.succ .zero))))
                (.pair (.fst (.var (.succ .zero))) (.var .zero))))
            ρac rfl rfl
            (by simp [drvSetStE, liftE2EExpr, qFree])
            (by
              dsimp only [drvSetStE,
                Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
                Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
                Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
                Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
                Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
                eLet,
                v,
                Ext.wk,
                Ext.refl, liftE2EExpr, exprWork])
            rfl rfl
            hs.2.mbPrins_short hs.2.mbBundles_short hs.2.mbOpks_short
            hs.2.mbSends_short hs.2.insts_hdr_short hkr1 hkr2))
        fun finRes _ => ?_)
      (fun _ _ => trivial) (ls_b_fin q)
    let τFinRes : Ty (e2eSig ℓ) :=
      .prod (.opt .nat) (e2eDrvStateTy S ℓ)
    let ρ_fin : Env (liftCtx (Pt := Pt)
        (τFinRes :: CryptoVerification.E2E.Costed.BV256 :: τKrSt :: τKrSt :: τUj :: [τ0])) :=
      Env.cons finRes ρac
    exact cspec_ret (espec_qFree (B := 300000) _ ρ_fin
      (by simp [qFree_extractDrKey32E, liftE2EExpr, qFree]) trivial
      (by
        have hex := exprWork_extractDrKey32E_le MP hWin qcs
          (.fst (.var (.succ (.succ (.succ .zero))))) ρ_fin rfl hkr1
        dsimp only [liftE2EExpr, exprWork, Expr.eval] at hex ⊢
        rcases (liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.extractDrKey32E
            (.fst (.var (.succ (.succ (.succ .zero))))))).eval ρ_fin with _ | _ <;>
          (dsimp only [Option.elim]; omega)))
  · let ρr := Env.cons rOut ρ1
    refine cspec_ret ?_
    refine WSpec.mono
      (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
        (espec_qFree (Q := fun _ => True) (B := 0) _ ρr rfl trivial le_rfl)
        (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
          (espec_qFree (Q := fun _ => True) (B := 0) _ ρr rfl trivial le_rfl)
          (espec_caseOpt (Qe := fun _ => True) (Q := fun _ => True) (Be := 0) (B := 22500000000)
            (espec_qFree (Q := fun _ => True) (B := 0) _ ρr rfl trivial le_rfl)
            (fun _ => WSpec.mono
              (espec_qFree (Q := fun _ => True) (B := 0) _ ρr rfl trivial le_rfl)
              (fun _ _ => trivial) (Nat.zero_le _))
            (fun i0 _ =>
              espec_caseOpt (Qe := fun _ => True) (Q := fun _ => True) (Be := 0) (B := 22500000000)
                (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons i0 ρr) rfl trivial le_rfl)
                (fun _ => WSpec.mono
                  (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons i0 ρr) rfl trivial le_rfl)
                  (fun _ _ => trivial) (Nat.zero_le _))
                (fun pqrK _ => ?_)))
          (fun _ _ _ _ => trivial))
        (fun _ _ _ _ => trivial))
      (fun _ _ => trivial) (by decide)
    dsimp only [snocAtomicE]
    refine WSpec.mono
      (espec_guardQ_binary (fun u v => .appendL (nInst + 1) u v)
        (fun u v => (u ++ v).take (nInst + 1)) rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
        (B₁ := 0) (B₂ := 22500000000 + 0)
        (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons pqrK (.cons i0 ρr)) rfl trivial
          (by simp [exprWork]))
        (espec_cons (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
          (B₁ := 22500000000) (B₂ := 0)
          (espec_initKemFailSessionTrackE2EE ℓ qep w n MP hWin hLaw hPtW hP hSpqr (.var .zero)
            (.cons pqrK (.cons i0 ρr)) rfl rfl)
          (espec_qFree (Q := fun _ => True) (B := 0) .nil (.cons pqrK (.cons i0 ρr)) rfl trivial le_rfl)
          (fun _ _ _ _ => trivial))
        (fun _ _ _ _ => trivial))
      (fun _ _ => trivial) (by decide)

set_option linter.unusedSimpArgs false in
private theorem cspec_promoteSlotKHaltedC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (qSt : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (idxOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat))
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (ρ : Env Γ)
    (hqf_k : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hwk_k : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f kE ρ = 0)
    (hqf_i : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
    (hwk_i : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f idxOptE ρ = 0)
    (hqf_σ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
    (hwk_σ : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f σE ρ = 0) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (promoteSlotKHaltedC qSt kE idxOptE σE))
      ρ (fun _ => True) 300000 := by
  dsimp only [promoteSlotKHaltedC]
  refine WSpec.mono
    (cspec_lift1Comp (a := .prod .nat (.prod (.opt .nat)
        (e2eDrvStateTy S ℓ)))
      (b := .sum (.prod (.opt .nat)
          (e2eDrvStateTy S ℓ))
        (.prod CryptoVerification.E2E.Costed.prefixCtxT
          (.prod (.opt .nat) (e2eDrvStateTy S ℓ))))
      (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
      (.pair kE (.pair idxOptE σE))
      (promoteSlotKC
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) qSt
        (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
      ρ (Qa := fun _ => True) (Q := fun _ => True) (Ba := 0) (Bb := 300000)
      (espec_qFree (B := 0) _ ρ (by simp [qFree, hqf_k, hqf_i, hqf_σ]) trivial
        (by simp [exprWork, hwk_k, hwk_i, hwk_σ]))
      fun v0 _ => ?_)
    (fun _ _ => trivial) (by omega)
  let τarg : Ty (e2eSig ℓ) :=
    .prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
  let ρ0 : Env (liftCtx (Pt := Pt) [τarg]) := .cons v0 .nil
  dsimp only [promoteSlotKC, liftSessionComp, castComp, reSampC]
  refine cspec_ret (espec_qFree (B := 300000) _ ρ0
    (by simp [promoteSlotKE,
      defaultPrefixCtxE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSetInstsAndPausedE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvB,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSetGsE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miIdA,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miIdB,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSpkCoins,
      eLet,
      eCaseOpt,
      v,
      Ext.wk,
      Ext.refl,
      Ext.step,
      qFree_listGetOptE, qFree_listSetE, Expr.v0, liftE2EExpr, qFree])
    trivial ?_)
  let ρ1 : Env (liftCtx (Pt := Pt) [τarg, τarg]) :=
    Env.cons (t := liftTy (ℓ := ℓ) (Pt := Pt) τarg) (v0.1, (v0.2.1, v0.2.2)) ρ0
  have hg := exprWork_listGetOptE_eq_zero (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f qSt
    (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts (.snd (.snd (.var .zero))))
    (.fst (.var .zero)) ρ1 rfl rfl
  dsimp only [promoteSlotKE, eLet, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step, Expr.v0, ρ0, liftE2EExpr,
    exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero, liftVar_succ]
  have hDrv0 : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts (.snd (.snd (.var .zero))))) ρ1 = 0 := rfl
  dsimp only [ρ1, ρ0] at hDrv0 hg
  rw [hDrv0, hg]
  simp only [Nat.zero_add, Nat.add_zero, max_le_iff]
  refine ⟨?_, Nat.zero_le _⟩
  rcases (liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE qSt
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts (.snd (.snd (.var .zero))))
        (.fst (.var .zero)))).eval ρ1 with _ | dVal
  · dsimp only [Option.elim, defaultPrefixCtxE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSetInstsAndPausedE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvB,
      eLet,
      v,
      Ext.wk,
      Ext.refl,
      ρ1, ρ0]
    pureOp_simp []
    dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
      AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig,
      _root_.ReductionDsl.AtomicSort.io, PB, BV256, _root_.ReductionDsl.IdKey, p32_val]
    simp only [List.length_nil]
    omega
  · dsimp only [Option.elim]
    have hsE := exprWork_listSetE_eq (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f qSt
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts (.snd (.snd (.var (.succ .zero)))))
      (.fst (.var (.succ .zero)))
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSetGsE (.var .zero) .none)
      (.cons dVal ρ1) rfl rfl
    dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSetGsE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miIdA,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miIdB,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSpkCoins, eLet, v, Ext.wk, Ext.refl,
      liftE2EExpr, exprWork] at hsE
    dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSetInstsAndPausedE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvB,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSetGsE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miIdA,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miIdB,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSpkCoins, eLet, v, Ext.wk, Ext.refl,
      liftE2EExpr, exprWork]
    rw [hsE]
    omega

set_option linter.unusedSimpArgs false in
/-- **Stage-1 `.ctl` arm `dynX` bound** (`localStartHaltedClampedC ... true` + `promoteSlotKC` +
continue/pause packaging in `prefixHandlePreHalted:494-506`). -/
theorem dynX_prefixHandlePre_ctl_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s)
    (sid : SessionId S) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onlineClampedBudget b
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let Γ_ctl : List (Ty (atomicSig ℓ Pt)) :=
      [sidT S, .sum (keyIndQT S) (sidT S), drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q]
    let ρ_ctl : Env Γ_ctl :=
      .cons (sidV sid) (.cons (.inr (sidV sid)) (.cons s (.cons (.inl (.inr (sidV sid))) .nil)))
    let c_ctl : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIface ℓ Pt) Γ_ctl
        (.sum (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs0))
          (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvHaltedTy subs0)))) :=
      .bind (subs0.localStartHaltedC b_on qStart true .v2 .v0)
        (.bind
          (subs0.promoteSlotKC nInst (.nat (min k nInst)) (.fst .v0) (.fst (.snd .v0)))
          (.caseSum .v0
            (.ret (.inl (.pair (.inl (.inr (.fst .v0)))
              (.pair (.snd .v0) (.snd (.snd .v2))))))
            (.ret (.inr (.pair (.fst .v0)
              (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd (.snd .v2)))))))))
    dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c_ctl)) ρ_ctl ≤
      22000 * min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePost.cost +
        480 * (sessionIOBound ℓ qep n + 1) := by
  intro qcs b_on nInst subs0 Γ_ctl ρ_ctl c_ctl
  let q := b_on.q_total
  suffices hCS : CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c_ctl) ρ_ctl
      (fun _ => True) (1850000 * q + 24900000000) by
    have hLB := redsHalted_prefixRed_handlePre_Post_cost_ge_ki (Pt := Pt)
      S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k
    have hnIO := two_pow_28_le_sessionIOBound ℓ qep n
    have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by decide
    rw [e28] at hnIO
    have h1 : 1850000 * q ≤ 22000 * (151 * (onlineClampedBudget b).q_total + 4) := by
      dsimp only [q, b_on]; omega
    have h2 := Nat.mul_le_mul_left 22000 hLB
    have h3 : 24900000000 ≤ 480 * (sessionIOBound ℓ qep n + 1) := by omega
    exact hCS.2.trans ((Nat.add_le_add (h1.trans h2) h3))
  dsimp only [c_ctl, subs0, prefixSubprogramsHalted, reSampC]
  refine WSpec.mono
    (cspec_bind (Qa := fun _ => True) (Q := fun _ => True)
      (Bc := 1850000 * q + 24600000000) (Bk := 300000)
      (cspec_localStartHaltedClampedC S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS b qStart true
        .v2 .v0 ρ_ctl rfl rfl rfl rfl hs)
      fun lsOut _ => ?_)
    (fun _ _ => trivial) (by omega)
  let ρ1 := Env.cons lsOut ρ_ctl
  refine WSpec.mono
    (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := 300000) (Bk := 0)
      (WSpec.mono
        (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := 0) (Bk := 300000)
          (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρ1 rfl trivial le_rfl))
          fun pArg _ =>
            cspec_ite (Qb := fun _ => True) (Q := fun _ => True) (Bb := 0) (B := 300000)
              (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons pArg ρ1) rfl trivial le_rfl)
              (fun _ => cspec_promoteSlotKHaltedC S ℓ w MP hWin qcs nInst
                (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) (.cons pArg ρ1)
                rfl rfl rfl rfl rfl rfl)
              (fun _ => WSpec.mono
                (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons pArg ρ1) rfl trivial le_rfl))
                (fun _ _ => trivial) (by omega)))
        (fun _ _ => trivial) (by omega))
      fun prOut _ => ?_)
    (fun _ _ => trivial) (by omega)
  exact WSpec.mono
    (cspec_caseSum (Qe := fun _ => True) (Q := fun _ => True) (Be := 0) (B := 0)
      (espec_qFree (Q := fun _ => True) (B := 0) .v0 (.cons prOut ρ1) rfl trivial le_rfl)
      (fun a _ => cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons a (.cons prOut ρ1)) rfl trivial le_rfl))
      (fun b0 _ => cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons b0 (.cons prOut ρ1)) rfl trivial le_rfl)))
    (fun _ _ => trivial) (by omega)

/-- **Stage-2 `.ctl` arm `dynX` bound** (`localStartHaltedClampedC ... false` in
`prefixHandlePostHalted:520-521`). -/
theorem dynX_prefixHandlePost_ctl_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s)
    (sid : SessionId S) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onlineClampedBudget b
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let Γ_ctl : List (Ty (atomicSig ℓ Pt)) :=
      [sidT S, .sum (keyIndQT S) (sidT S), drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q]
    let ρ_ctl : Env Γ_ctl :=
      .cons (sidV sid) (.cons (.inr (sidV sid)) (.cons s (.cons (.inl (.inr (sidV sid))) .nil)))
    let c_ctl : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIface ℓ Pt) Γ_ctl
        (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs0)) :=
      .bind (subs0.localStartHaltedC b_on qStart false .v2 .v0)
        (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))
    dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c_ctl)) ρ_ctl ≤
      22000 * min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePost.cost +
        480 * (sessionIOBound ℓ qep n + 1) := by
  intro qcs b_on subs0 Γ_ctl ρ_ctl c_ctl
  let q := b_on.q_total
  suffices hCS : CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c_ctl) ρ_ctl
      (fun _ => True) (1850000 * q + 24600000000) by
    have hLB := redsHalted_prefixRed_handlePre_Post_cost_ge_ki (Pt := Pt)
      S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k
    have hnIO := two_pow_28_le_sessionIOBound ℓ qep n
    have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by decide
    rw [e28] at hnIO
    have h1 : 1850000 * q ≤ 22000 * (151 * (onlineClampedBudget b).q_total + 4) := by
      dsimp only [q, b_on]; omega
    have h2 := Nat.mul_le_mul_left 22000 hLB
    have h3 : 24600000000 ≤ 480 * (sessionIOBound ℓ qep n + 1) := by omega
    exact hCS.2.trans ((Nat.add_le_add (h1.trans h2) h3))
  dsimp only [c_ctl, subs0, prefixSubprogramsHalted, reSampC]
  exact WSpec.mono
    (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := 1850000 * q + 24600000000) (Bk := 0)
      (cspec_localStartHaltedClampedC S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS b qStart false
        .v2 .v0 ρ_ctl rfl rfl rfl rfl hs)
      fun lsOut _ =>
        cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons lsOut ρ_ctl) rfl trivial le_rfl))
    (fun _ _ => trivial) (by omega)

end StartPureBounds

/-! ## §4. Stage-2 External Promoted-Session `extSmStepHaltedC` `CSpec` / `dynX` Bound -/

section ExtSmBounds

set_option linter.unusedSimpArgs false in
private theorem qFree_bhE2EDrvInstCleanE {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (qSt nCorr : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eDrvStateTy S ℓ))
    (kE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (hσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) σE) = true)
    (hk : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) kE) = true) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt)
        (bhE2EDrvInstCleanE qSt nCorr σE kE)) = true := by
  simp [bhE2EDrvInstCleanE, respNotRevealedE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imIkACorr, isSomeE, eLet, eCaseOpt, eCaseSum, eAny,
    v, Ext.wk, Ext.refl, Ext.step, qFree_listGetOptE, liftE2EExpr, qFree, hσ, hk]

set_option linter.unusedSimpArgs false in
private theorem exprWork_bhE2EDrvInstCleanE_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S) (qSt q : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eDrvStateTy S ℓ))
    (kE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hwk_σ : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) σE) ρ = 0)
    (hwk_k : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) kE) ρ = 0) :
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (bhE2EDrvInstCleanE qSt q σE kE)) ρ ≤
      20000 * q := by
  obtain ⟨hId, hRecv, _, _, _, _⟩ := hS
  let fW := (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
  let p := ((liftE2EExpr (Pt := Pt) σE).eval ρ, (liftE2EExpr (Pt := Pt) kE).eval ρ)
  let ρp : Env (liftCtx (Pt := Pt)
      (.prod (e2eDrvStateTy S ℓ) .nat :: Γ)) :=
    .cons p ρ
  dsimp only [bhE2EDrvInstCleanE, eLet, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr,
    exprWork, Expr.eval]
  simp only [hwk_σ, hwk_k, Nat.zero_add]
  have hg1 := exprWork_listGetOptE_eq_zero (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f qSt
    (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts (.fst (.var .zero)))
    (.snd (.var .zero)) ρp rfl rfl
  dsimp only [ρp, p] at hg1
  rw [hg1, Nat.zero_add]
  rcases (liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE qSt
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts (.fst (.var .zero)))
        (.snd (.var .zero)))).eval ρp with _ | dVal
  · dsimp only [Option.elim]; omega
  · dsimp only [Option.elim]
    have hg2 := exprWork_listGetOptE_eq_zero (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f qSt
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta (.fst (.var (.succ .zero))))
      (.snd (.var (.succ .zero))) (.cons dVal ρp) rfl rfl
    dsimp only [ρp, p] at hg2
    rw [hg2, Nat.zero_add]
    rcases (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE qSt
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta (.fst (.var (.succ .zero))))
          (.snd (.var (.succ .zero))))).eval (.cons dVal ρp) with _ | imVal
    · dsimp only [Option.elim]; omega
    · have hSid0 : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
          (liftE2EExpr (Pt := Pt)
            (isSomeE
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE
                (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid (.var (.succ .zero))))))
          (.cons imVal (.cons dVal ρp)) = 0 := by
        dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid, isSomeE, eCaseOpt, eCaseSum, v,
          Ext.wk, Ext.refl, liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ,
          liftVar_zero, liftVar_succ]
        rcases dVal.1 with _ | _ | _ | _ <;> rfl
      dsimp only [Option.elim, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imIkACorr,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks, respNotRevealedE, eLet, eCaseOpt,
        eAny, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, exprWork, Expr.eval, env_get_zero,
        env_get_succ, liftVar_zero, liftVar_succ, ρp, p]
        at hSid0 ⊢
      rw [hSid0]
      rcases imVal.2.2.1 with _ | u
      · dsimp only [Option.elim]; omega
      · dsimp only [Option.elim]
        rcases imVal.2.2.2.1 with _ | j
        · dsimp only [Option.elim]; omega
        · pureOp_simp [Option.elim, Nat.zero_add]
          refine (workLoopX_le_mul_of_mem q _ _ 20000 fun e _ => ?_).trans (by omega)
          have h1 := tightPureOpW_finEq_le ℓ Pt w hId (e.1, u)
          have h2 := tightPureOpW_finEq_le ℓ Pt w hRecv (e.2, j)
          omega

set_option linter.unusedSimpArgs false in
private theorem qFree_bhE2EInstIkACorrE {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (nCorr nPrins : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eDrvStateTy S ℓ))
    (dE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eModelInstTy S ℓ))
    (hσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) σE) = true)
    (hd : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) dE) = true) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt)
        (bhE2EInstIkACorrE nCorr nPrins σE dE)) = true := by
  simp [bhE2EInstIkACorrE, corrTblE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbPrins,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr, hdrIkA, orE, eLet, eCaseOpt, eCaseSum, eAny,
    v, Ext.wk, Ext.refl, Ext.step, Expr.v0, Expr.v1, liftE2EExpr, qFree, hσ, hd]

private theorem foldrX_le_const {α β : Type} {l : List α} (step : α → β → β) (g : α → β → ℕ) (B : ℕ)
    (hg : ∀ x acc, x ∈ l → g x acc ≤ B) :
    ∀ (z : β), foldrX step g l z ≤ B * l.length := by
  induction l with
  | nil => intro _; simp [foldrX]
  | cons x xs ih =>
      intro z
      dsimp only [foldrX, List.length_cons]
      have hx := hg x (xs.foldr step z) (by simp)
      have hxs := ih (fun x' acc hx' => hg x' acc (List.mem_cons_of_mem _ hx')) z
      nlinarith

set_option linter.unusedSimpArgs false in
private theorem exprWork_bhE2EInstIkACorrE_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S) (q : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eDrvStateTy S ℓ))
    (dE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eModelInstTy S ℓ))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hwk_σ : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) σE) ρ = 0)
    (hwk_d : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) dE) ρ = 0)
    (hPrins : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.1, e.2.length ≤ 32) :
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (bhE2EInstIkACorrE q q σE dE)) ρ ≤
      20000 * q + 10000 := by
  obtain ⟨hId, _, _, _, _, _⟩ := hS
  dsimp only [bhE2EInstIkACorrE, corrTblE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbPrins,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr, hdrIkA, orE, eLet, eCaseOpt, eCaseSum, eAny,
    v, Ext.wk, Ext.refl, Ext.step, Expr.v0, Expr.v1]
  pureOp_simp [hwk_σ, hwk_d, Nat.zero_add]
  refine (Nat.add_le_add
    ((foldrX_le_const _ _ 5000 (fun x _ _ => ?_) _).trans
      (Nat.mul_le_mul_left 5000 (List.length_take_le q _)))
    (Nat.add_le_add (show _ ≤ 5000 from ?_)
      ((workLoopX_le_mul_of_mem q _ _ 10000 fun pe hpe => ?_).trans
        (Nat.mul_comm q 10000).le))).trans (by omega)
  · have := tightPureOpW_finVal_le ℓ Pt w hId x
    omega
  · rcases ((liftE2EExpr (Pt := Pt) dE).eval ρ).1 with ⟨u1, _⟩ | ⟨u1, _⟩ | _ | _
    · pureOp_simp [Sum.elim, Option.elim, Nat.zero_add]
      exact tightPureOpW_finVal_le ℓ Pt w hId u1
    · pureOp_simp [Sum.elim, Option.elim, Nat.zero_add]
      exact tightPureOpW_finVal_le ℓ Pt w hId u1
    · simp only [Sum.elim, Option.elim]; exact Nat.zero_le _
    · simp only [Sum.elim, Option.elim]; exact Nat.zero_le _
  · have h1 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (pe.2, ((liftE2EExpr (Pt := Pt) dE).eval ρ).2.1.1)
      ((Nat.min_le_left pe.2.length _).trans ((hPrins pe (List.mem_of_mem_take hpe)).trans (by decide : 32 ≤ 1568)))
    have h2 := tightPureOpW_finVal_le ℓ Pt w hId pe.1
    omega

set_option linter.unusedSimpArgs false in
private theorem exprWork_hdrEqE_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    {Γ : List (Ty (e2eSig ℓ))}
    (a b : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.hdrT)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (ha : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) a) ρ = 0)
    (hb : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) b) ρ = 0)
    (hShort : HdrShort (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) b).eval ρ)) :
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.hdrEqE a b)) ρ ≤
      40000 := by
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.hdrEqE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.optPu32EqE, hdrIkA, hdrEkA, hdrSpkId, hdrOpkId,
    hdrPqId, hdrKemCt, eLet, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step]
  pureOp_simp []
  rw [ha, hb]
  let av := (liftE2EExpr (Pt := Pt) a).eval ρ
  let bv := (liftE2EExpr (Pt := Pt) b).eval ρ
  have h1 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (av.1, bv.1)
    ((Nat.min_le_right _ _).trans (hShort.1.trans (by decide : 32 ≤ 1568)))
  have h2 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 32 32 (av.2.1, bv.2.1)
    ((Nat.min_le_right _ _).trans (hShort.2.1.trans (by decide : 32 ≤ 1568)))
  have h3 := tightPureOpW_pu32Eq_le ℓ Pt w (av.2.2.1, bv.2.2.1)
  have h4 := tightPureOpW_pu32Eq_le ℓ Pt w (av.2.2.2.2.1, bv.2.2.2.2.1)
  have h5 := tightPureOpW_pbytesEq_short_le ℓ Pt hWin 1568 1568
    (av.2.2.2.2.2, bv.2.2.2.2.2) ((Nat.min_le_right _ _).trans hShort.2.2)
  dsimp only [av, bv] at h1 h2 h3 h4 h5
  rcases hav1 : ((liftE2EExpr (Pt := Pt) a).eval ρ).2.2.2.1 with _ | x1 <;>
    rcases hbv1 : ((liftE2EExpr (Pt := Pt) b).eval ρ).2.2.2.1 with _ | y1
  all_goals pureOp_simp [Option.elim]
  · omega
  · omega
  · omega
  · have h6 := tightPureOpW_pu32Eq_le ℓ Pt w (x1, y1)
    omega

/-- Ciphertext byte-length extracted from a `smQT` value (`0` for `.tr`/`.ch`/`.cr`). -/
private def smQWireCipherLen {ℓ : ℕ} {Pt : Type} : (smQT (ℓ := ℓ) (Pt := Pt)).denote → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (_, c))) => c.length
  | .inr (.inr (.inr (.inl (_, c)))) => c.length
  | .inr (.inr (.inr (.inr _))) => 0

private theorem partneredInnerBytes_len_le (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (c : Bytes) :
    ∀ inner, _root_.ReductionDsl.e2ePartneredInnerBytes bobAcc regIdA hdr c = some inner →
      inner.length ≤ c.length := by
  intro inner h
  unfold _root_.ReductionDsl.e2ePartneredInnerBytes at h
  cases bobAcc
  · simp only [Bool.not_false, ↓reduceIte] at h
    rcases hdec : _root_.ReductionDsl.e2eDecodePreKeyMsg c with _ | m
    · rw [hdec] at h; nomatch h
    · rw [hdec] at h
      dsimp only at h
      have heq := hite_some_left h
      subst heq
      exact List.length_take_le _ _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rcases hdec : _root_.ReductionDsl.e2eDecodePreKeyMsg c with _ | m
    · rw [hdec] at h
      dsimp only at h
      rcases c with _ | ⟨t, body⟩
      · nomatch h
      · dsimp only at h
        have heq := hite_some_left h
        subst heq
        simp
    · rw [hdec] at h
      dsimp only at h
      have heq := hite_some_left h
      subst heq
      exact List.length_take_le _ _

set_option linter.unusedSimpArgs false in
private theorem qFree_filterSmQueryE {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {Γ : List (Ty (e2eSig ℓ))}
    (dE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eModelInstTy S ℓ))
    (imE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eInstMetaTy S ℓ))
    (sqE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (hd : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) dE) = true)
    (him : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) imE) = true)
    (hsq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) sqE) = true) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt)
        (filterSmQueryE dE imE sqE)) = true := by
  simp [filterSmQueryE, filterDeliverE, filterInjectE, mkDeliverSmQE, mkInjectSmQE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhInitRegIdE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.hdrEqE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.optPu32EqE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr, hdrIkA, hdrEkA, hdrSpkId, hdrOpkId, hdrPqId,
    hdrKemCt, optMapE, isSomeE, eLet, eCaseOpt, eCaseSum, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr,
    qFree, hd, him, hsq]

private theorem dl_work_arith (wReg wHdr n : ℕ) (hReg : wReg ≤ 15000) (hHdr : wHdr ≤ 40000) :
    0 + (0 + 0) +
      (0 +
        max
          (0 +
            max (0 + (wReg + (0 + 0)) + (40 * n + 120000) + (0 + 0))
              (0 + (40 * n + 66000) + (wHdr + max (0 + 0) 0)))
          ((0 + (40 * n + 66000) + 0) + max 0 (0 + 0))) ≤
      40 * n + 200000 ∧
    0 + (0 + 0) +
      (0 +
        max
          (0 +
            max (0 + (wReg + (0 + 0)) + (40 * n + 120000) + (0 + 0))
              (0 + (40 * n + 66000) + (0 + 0)))
          ((0 + (40 * n + 66000) + 0) + max 0 (0 + 0))) ≤
      40 * n + 200000 := by omega

private theorem ij_work_arith (wHdr n : ℕ) (hHdr : wHdr ≤ 40000) :
    0 + (0 + 0) +
      (0 +
        max
          (0 +
            max 0
              (0 + (40 * n + 66000) + (wHdr + (0 + 0 + 37) + max (0 + 0) 0)))
          ((0 + (40 * n + 66000) + 0) + max 0 (0 + 0))) ≤
      40 * n + 200000 ∧
    0 + (0 + 0) +
      (0 +
        max
          (0 + max 0 (0 + (40 * n + 66000) + (0 + 0)))
          ((0 + (40 * n + 66000) + 0) + max 0 (0 + 0))) ≤
      40 * n + 200000 := by omega

set_option linter.unusedSimpArgs false in
private theorem exprWork_and_eval_filterSmQueryE {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    (dE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eModelInstTy S ℓ))
    (imE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (e2eInstMetaTy S ℓ))
    (sqE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hwk_d : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) dE) ρ = 0)
    (hwk_im : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) imE) ρ = 0)
    (hwk_sq : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) sqE) ρ = 0)
    (hHdr : HdrShort (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) dE).eval ρ).2.1) :
    let sqv := (liftE2EExpr (Pt := Pt) sqE).eval ρ
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (filterSmQueryE dE imE sqE)) ρ ≤
      40 * smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv + 200000 ∧
    ∀ sq', (liftE2EExpr (Pt := Pt)
        (filterSmQueryE dE imE sqE)).eval ρ = some sq' →
      (sq' = sqv ∨
        (∃ b c', sq' = .inr (.inr (.inl (b, c'))) ∧
          c'.length ≤ smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv ∧
          ∃ b0 c0, sqv = .inr (.inr (.inl (b0, c0))) ∧ c0.length = smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv) ∨
        (∃ b c', sq' = .inr (.inr (.inr (.inl (b, c')))) ∧
          c'.length ≤ smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv ∧
          ∃ b0 c0, sqv = .inr (.inr (.inr (.inl (b0, c0)))) ∧
            c0.length = smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv)) := by
  intro sqv
  obtain ⟨hId, _, _, _, _, _⟩ := hS
  let dv := (liftE2EExpr (Pt := Pt) dE).eval ρ
  let imv := (liftE2EExpr (Pt := Pt) imE).eval ρ
  have hRegId : ∀ {Δ : List (Ty (e2eSig ℓ))}
      (sE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Δ
        (CryptoVerification.E2E.Costed.sidT S))
      (σ0 : Env (liftCtx (Pt := Pt) Δ)),
      exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) sE) σ0 = 0 →
      exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
        (liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhInitRegIdE sE)) σ0 ≤ 15000 := by
    intro Δ sE σ0 hs0
    dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhInitRegIdE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE, eCaseOpt, eCaseSum, v,
      Ext.wk, Ext.refl]
    dsimp only [liftE2EExpr, exprWork, Expr.eval, env_get_zero, env_get_succ, liftVar_zero,
      liftVar_succ]
    rw [hs0]
    rcases (liftE2EExpr (Pt := Pt) sE).eval σ0 with ⟨u1, _⟩ | (⟨u1, _⟩ | (_ | _))
    all_goals pureOp_simp [Sum.elim, Option.elim]
    all_goals dsimp (config := { failIfUnchanged := false }) only [atomicPureOps, AtomicPureOp.eval]
    · have h1 := tightPureOpW_finVal_le ℓ Pt w hId u1
      have h2 := tightPureOpW_u32OfNat_le ℓ Pt w
        (lt_of_lt_of_le u1.isLt (le_trans hId (by decide)))
      omega
    · have h1 := tightPureOpW_finVal_le ℓ Pt w hId u1
      have h2 := tightPureOpW_u32OfNat_le ℓ Pt w
        (lt_of_lt_of_le u1.isLt (le_trans hId (by decide)))
      omega
    · have := tightPureOpW_u32Lit_le ℓ Pt w 0#32; omega
    · have := tightPureOpW_u32Lit_le ℓ Pt w 0#32; omega
  dsimp only [filterSmQueryE, eLet, eCaseSum, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, exprWork,
    Expr.eval, Env.get, env_get_zero, env_get_succ, liftVar]
  simp only [hwk_d, hwk_im, hwk_sq, Nat.zero_add]
  have hsqv_def : (liftE2EExpr (Pt := Pt) sqE).eval ρ = sqv := rfl
  rw [hsqv_def]
  rcases hsqv : sqv with tr0 | (ch0 | (dl0 | (ij0 | cr0)))
  · dsimp only [Sum.elim, smQWireCipherLen]
    exact ⟨by omega, fun _ h => by cases h; exact Or.inl rfl⟩
  · dsimp only [Sum.elim, smQWireCipherLen]
    exact ⟨by omega, fun _ h => by cases h; exact Or.inl rfl⟩
  · rcases dl0 with ⟨pDl, cDl⟩
    let τp : Ty (e2eSig ℓ) := .prod (e2eModelInstTy S ℓ)
      (.prod (e2eInstMetaTy S ℓ) CryptoVerification.E2E.Costed.smQT)
    let τpc : Ty (e2eSig ℓ) := .prod .bool (CryptoVerification.E2E.Costed.B 32)
    let τSub : Ty (e2eSig ℓ) := .prod (e2eModelInstTy S ℓ)
      (.prod (e2eInstMetaTy S ℓ) τpc)
    let τParsed : Ty (e2eSig ℓ) := .prod CryptoVerification.E2E.Costed.U32
      (.prod CryptoVerification.E2E.Costed.hdrT (CryptoVerification.E2E.Costed.B 32))
    let Γ_dl : List (Ty (e2eSig ℓ)) :=
      τSub :: τpc :: (.sum τpc (.sum τpc .bool)) ::
        (.sum (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
            (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))))
          (.sum τpc (.sum τpc .bool))) :: τp :: Γ
    let ρ_dl : Env (liftCtx (Pt := Pt) Γ_dl) :=
      .cons ((liftE2EExpr (Pt := Pt) dE).eval ρ, ((liftE2EExpr (Pt := Pt) imE).eval ρ, (pDl, cDl)))
        (.cons (pDl, cDl)
          (.cons (Sum.inl (pDl, cDl))
            (.cons (Sum.inr (Sum.inl (pDl, cDl)))
              (.cons ((liftE2EExpr (Pt := Pt) dE).eval ρ,
                ((liftE2EExpr (Pt := Pt) imE).eval ρ,
                  Sum.inr (Sum.inr (Sum.inl (pDl, cDl))))) ρ))))
    dsimp only [Sum.elim, smQWireCipherLen, filterDeliverE, mkDeliverSmQE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr, optMapE, isSomeE, eLet, eCaseOpt, v,
      Ext.wk, Ext.refl, Ext.step]
    pureOp_simp []
    refine ⟨?_, ?_⟩
    · have hreg := hRegId (Δ := Γ_dl)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid (.fst (.var .zero))) ρ_dl rfl
      have hreg_eq : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
        (liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhInitRegIdE
            (Expr.fst (Expr.fst (Expr.var
              (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Var.zero))))) ρ_dl ≤ 15000 := hreg
      dsimp only [ρ_dl] at hreg_eq
      generalize hwReg : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
        (liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhInitRegIdE
            (Expr.fst (Expr.fst (Expr.var
              (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Var.zero))))) _ = wReg at hreg_eq ⊢
      clear hreg hRegId
      dsimp only [tightPureOpW, Computational.Proofs.WordRAM.Compile.InlinePartneredInner.partX,
        Computational.Proofs.WordRAM.Compile.InlineParsePreKey.parsePreKeyX, atomicPureOps,
        AtomicPureOp.eval]
      have hpib_ex : ∃ pibOpt, _root_.ReductionDsl.e2ePartneredInnerBytes false
        ((liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhInitRegIdE
            (Expr.fst (Expr.fst (Expr.var
              (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Var.zero))))).eval ρ_dl)
        (_root_.ReductionDsl.hdrOfV ((liftE2EExpr (Pt := Pt) dE).eval ρ).2.1) cDl = pibOpt := ⟨_, rfl⟩
      rcases hpib_ex with ⟨pibOpt, hpib_def⟩
      dsimp only [ρ_dl] at hpib_def
      rw [hpib_def]
      clear hwReg hpib_def dv imv
      rcases pibOpt with _ | _ <;>
        rcases hdec : _root_.ReductionDsl.e2eDecodePreKeyMsg cDl with _ | m
      · dsimp only [Option.map, Option.elim]
        exact (dl_work_arith wReg 0 cDl.length hreg_eq (Nat.zero_le _)).2
      · dsimp only [Option.map, Option.elim]
        let parsedV : (liftTy (ℓ := ℓ) (Pt := Pt) τParsed).denote :=
          (m.regId, (_root_.ReductionDsl.hdrV (_root_.ReductionDsl.e2eHdrOfPreKeyMsg m),
            m.inner.take cDl.length))
        have hhd := exprWork_hdrEqE_le MP hWin qcs (Γ := τParsed :: Γ_dl)
          (.fst (.snd (.var .zero))) (.fst (.snd (.fst (.var (.succ .zero)))))
          (.cons parsedV ρ_dl) rfl rfl hHdr
        dsimp only [liftE2EExpr, parsedV, ρ_dl] at hhd
        exact (dl_work_arith wReg _ cDl.length hreg_eq hhd).1
      · dsimp only [Option.map, Option.elim]
        exact (dl_work_arith wReg 0 cDl.length hreg_eq (Nat.zero_le _)).2
      · dsimp only [Option.map, Option.elim]
        let parsedV : (liftTy (ℓ := ℓ) (Pt := Pt) τParsed).denote :=
          (m.regId, (_root_.ReductionDsl.hdrV (_root_.ReductionDsl.e2eHdrOfPreKeyMsg m),
            m.inner.take cDl.length))
        have hhd := exprWork_hdrEqE_le MP hWin qcs (Γ := τParsed :: Γ_dl)
          (.fst (.snd (.var .zero))) (.fst (.snd (.fst (.var (.succ .zero)))))
          (.cons parsedV ρ_dl) rfl rfl hHdr
        dsimp only [liftE2EExpr, parsedV, ρ_dl] at hhd
        exact (dl_work_arith wReg _ cDl.length hreg_eq hhd).1
    · dsimp only [atomicPureOps, AtomicPureOp.eval]
      cases pDl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro sq' h
        rcases ite_bool_eq_some h with ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h; exact Or.inr (Or.inl ⟨false, cDl, rfl, le_rfl, false, cDl, rfl, rfl⟩)
      · simp only [↓reduceIte]
        intro sq' h
        rcases ite_bool_eq_some h with ⟨_, h⟩ | ⟨_, h⟩
        · let ρ_dl_t : Env (liftCtx (Pt := Pt) Γ_dl) :=
            .cons ((liftE2EExpr (Pt := Pt) dE).eval ρ, ((liftE2EExpr (Pt := Pt) imE).eval ρ, (true, cDl)))
              (.cons (true, cDl)
                (.cons (Sum.inl (true, cDl))
                  (.cons (Sum.inr (Sum.inl (true, cDl)))
                    (.cons ((liftE2EExpr (Pt := Pt) dE).eval ρ,
                      ((liftE2EExpr (Pt := Pt) imE).eval ρ,
                        Sum.inr (Sum.inr (Sum.inl (true, cDl))))) ρ))))
          let regA := (liftE2EExpr (Pt := Pt)
            (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhInitRegIdE
              (.fst (.fst (Expr.var
                (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) .zero))))).eval ρ_dl_t
          rcases hpib : _root_.ReductionDsl.e2ePartneredInnerBytes false regA
              (_root_.ReductionDsl.hdrOfV ((liftE2EExpr (Pt := Pt) dE).eval ρ).2.1) cDl with _ | inner
          · dsimp only [regA, ρ_dl_t, liftE2EExpr] at hpib; rw [hpib] at h; nomatch h
          · dsimp only [regA, ρ_dl_t, liftE2EExpr] at hpib; rw [hpib] at h; cases h
            have hlen := partneredInnerBytes_len_le _ _ _ cDl inner hpib
            exact Or.inr (Or.inl ⟨true, inner, rfl, hlen, true, cDl, rfl, rfl⟩)
        · rcases hdec : _root_.ReductionDsl.e2eDecodePreKeyMsg cDl with _ | m
          · rw [hdec] at h; cases h
            exact Or.inr (Or.inl ⟨true, cDl, rfl, le_rfl, true, cDl, rfl, rfl⟩)
          · rw [hdec] at h
            dsimp only [Option.map] at h
            rcases ite_bool_eq_some h with ⟨_, h⟩ | ⟨_, h⟩
            · cases h
              exact Or.inr (Or.inl ⟨true, m.inner.take cDl.length, rfl,
                List.length_take_le _ _, true, cDl, rfl, rfl⟩)
            · cases h
  · rcases ij0 with ⟨pIj, cIj⟩
    let τp : Ty (e2eSig ℓ) := .prod (e2eModelInstTy S ℓ)
      (.prod (e2eInstMetaTy S ℓ) CryptoVerification.E2E.Costed.smQT)
    let τpc : Ty (e2eSig ℓ) := .prod .bool (CryptoVerification.E2E.Costed.B 32)
    let τSub : Ty (e2eSig ℓ) := .prod (e2eModelInstTy S ℓ)
      (.prod (e2eInstMetaTy S ℓ) τpc)
    let τParsed : Ty (e2eSig ℓ) := .prod CryptoVerification.E2E.Costed.U32
      (.prod CryptoVerification.E2E.Costed.hdrT (CryptoVerification.E2E.Costed.B 32))
    let Γ_ij : List (Ty (e2eSig ℓ)) :=
      τSub :: τpc :: (.sum τpc .bool) ::
        (.sum τpc (.sum τpc .bool)) ::
        (.sum (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
            (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))))
          (.sum τpc (.sum τpc .bool))) :: τp :: Γ
    let ρ_ij : Env (liftCtx (Pt := Pt) Γ_ij) :=
      .cons ((liftE2EExpr (Pt := Pt) dE).eval ρ, ((liftE2EExpr (Pt := Pt) imE).eval ρ, (pIj, cIj)))
        (.cons (pIj, cIj)
          (.cons (Sum.inl (pIj, cIj))
            (.cons (Sum.inr (Sum.inl (pIj, cIj)))
              (.cons (Sum.inr (Sum.inr (Sum.inl (pIj, cIj))))
                (.cons ((liftE2EExpr (Pt := Pt) dE).eval ρ,
                  ((liftE2EExpr (Pt := Pt) imE).eval ρ,
                    Sum.inr (Sum.inr (Sum.inr (Sum.inl (pIj, cIj)))))) ρ)))))
    dsimp only [Sum.elim, smQWireCipherLen, filterInjectE, mkInjectSmQE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr, isSomeE, eLet, eCaseOpt, v, Ext.wk,
      Ext.refl, Ext.step]
    pureOp_simp []
    refine ⟨?_, ?_⟩
    · dsimp only [tightPureOpW, Computational.Proofs.WordRAM.Compile.InlineParsePreKey.parsePreKeyX,
        atomicPureOps, AtomicPureOp.eval]
      clear dv imv
      rcases hdec : _root_.ReductionDsl.e2eDecodePreKeyMsg cIj with _ | m
      · dsimp only [Option.map, Option.elim]
        exact (ij_work_arith 0 cIj.length (Nat.zero_le _)).2
      · dsimp only [Option.map, Option.elim]
        let parsedV : (liftTy (ℓ := ℓ) (Pt := Pt) τParsed).denote :=
          (m.regId, (_root_.ReductionDsl.hdrV (_root_.ReductionDsl.e2eHdrOfPreKeyMsg m),
            m.inner.take cIj.length))
        have hhd := exprWork_hdrEqE_le MP hWin qcs (Γ := τParsed :: Γ_ij)
          (.fst (.snd (.var .zero))) (.fst (.snd (.fst (.var (.succ .zero)))))
          (.cons parsedV ρ_ij) rfl rfl hHdr
        dsimp only [liftE2EExpr, parsedV, ρ_ij] at hhd
        exact (ij_work_arith _ cIj.length hhd).1
    · dsimp only [atomicPureOps, AtomicPureOp.eval]
      cases pIj
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro sq' h
        rcases ite_bool_eq_some h with ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h; exact Or.inr (Or.inr ⟨false, cIj, rfl, le_rfl, false, cIj, rfl, rfl⟩)
      · simp only [↓reduceIte]
        intro sq' h
        rcases ite_bool_eq_some h with ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · rcases hdec : _root_.ReductionDsl.e2eDecodePreKeyMsg cIj with _ | m
          · rw [hdec] at h; cases h
            exact Or.inr (Or.inr ⟨true, cIj, rfl, le_rfl, true, cIj, rfl, rfl⟩)
          · rw [hdec] at h
            dsimp only [Option.map] at h
            rcases ite_bool_eq_some h with ⟨_, h⟩ | ⟨_, h⟩
            · cases h
              exact Or.inr (Or.inr ⟨true, m.inner.take cIj.length, rfl,
                List.length_take_le _ _, true, cIj, rfl, rfl⟩)
            · cases h
  · dsimp only [Sum.elim, smQWireCipherLen]
    exact ⟨by omega, fun _ h => by cases h; exact Or.inl rfl⟩

private theorem encode_party_len (p : _root_.CryptoGames.Party) :
    (BitCodec.encode p).length = 1 := by
  cases p <;> rfl

private theorem bh_sm_encode_bounds {S : Setup} {ℓ : ℕ} (i : ℕ)
    (sq : (SessG ℓ).Domain) (nIO : ℕ)
    (ht : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ nIO) :
    (BitCodec.encode sq).length + 1 ≤ nIO ∧
      9 * smQWireCipherLen (ℓ := ℓ) (Pt := Unit) (smQenc sq) ≤ nIO := by
  have hEq : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length =
      1 + (BitCodec.encode i).length + (BitCodec.encode sq).length := by
    change (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length = _
    simp only [List.length_cons, List.length_append]
    omega
  have hiPos : 1 ≤ (BitCodec.encode i).length := by
    rw [Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length i]
    omega
  refine ⟨by omega, ?_⟩
  rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · simp [smQenc, smQWireCipherLen]
  · simp [smQenc, smQWireCipherLen]
  · have hdl : (BitCodec.encode (.inl (.inl (.inr (p, c))) : (SessG ℓ).Domain)).length =
        3 + (BitCodec.encode p).length + (9 * c.length + 1) := by
      change ([false, false, true] ++ (BitCodec.encode p ++ BitCodec.encode c)).length = _
      simp only [List.length_cons, List.length_nil, List.length_append, encode_bytes_bv8_len]
      omega
    dsimp only [smQenc, smQWireCipherLen]
    omega
  · have hij : (BitCodec.encode (.inl (.inr (p, c)) : (SessG ℓ).Domain)).length =
        2 + (BitCodec.encode p).length + (9 * c.length + 1) := by
      change ([false, true] ++ (BitCodec.encode p ++ BitCodec.encode c)).length = _
      simp only [List.length_cons, List.length_nil, List.length_append, encode_bytes_bv8_len]
      omega
    dsimp only [smQenc, smQWireCipherLen]
    omega
  · simp [smQenc, smQWireCipherLen]

private theorem smQWireCipherLen_smQenc {ℓ : ℕ} {Pt : Type} (sq : (SessG ℓ).Domain) :
    smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sq) =
      smQWireCipherLen (ℓ := ℓ) (Pt := Unit) (smQenc sq) := by
  rcases sq with (((_ | _) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;> rfl

private theorem cspec_forwardExtSmC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (sq'E : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) sq'E) = true)
    (hwk : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f
      (liftE2EExpr (Pt := Pt) sq'E) ρ = 0)
    (sqOrig : (SessG ℓ).Domain)
    (hSqLen : (BitCodec.encode sqOrig).length + 1 ≤ sessionIOBound ℓ qep n)
    (hOrigOrSub :
      (liftE2EExpr (Pt := Pt) sq'E).eval ρ = smQenc sqOrig ∨
      (∃ b c', (liftE2EExpr (Pt := Pt) sq'E).eval ρ = .inr (.inr (.inl (b, c'))) ∧
        c'.length ≤ smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sqOrig)) ∨
      (∃ b c', (liftE2EExpr (Pt := Pt) sq'E).eval ρ = .inr (.inr (.inr (.inl (b, c')))) ∧
        c'.length ≤ smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sqOrig))) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let nIO := sessionIOBound ℓ qep n
    let cLen := smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sqOrig)
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (liftSessionComp (Pt := Pt)
          (forwardExtSmC sq'E)))
      ρ (fun _ => True)
      (382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 10 * w + 3000) := by
  intro qcs nIO cLen
  let Bq := 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 10 * w + 3000
  have hTagQ : ∀ (gS : _root_.ReductionDsl.E2ESessionTag)
      {Δ : List (Ty (atomicSig ℓ Pt))}
      (argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Δ
        ((e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)).dom gS))
      (σ0 : Env Δ),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) argE = true →
      exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f argE σ0 = 0 →
      (98 * (BitCodec.encode (⟨.inl (.inr (.inr gS)), argE.eval σ0⟩ :
          Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
            ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length ≤
        max (98 * nIO) (882 * cLen + 1000)) →
      CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
        (Comp.query (I := e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) gS argE) σ0
        (fun _ => True) Bq := by
    intro gS Δ argE σ0 hqfA hwkA hEncB
    refine WSpec.mono
      (cspec_query
        (I := e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
        (E := modelE ℓ Pt (SessG ℓ))
        (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
        (stbl := noStbl _)
        (A := fun g x y => qcs.A (.inl g) x y)
        (W := tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
        gS (Qe := fun v => v = argE.eval σ0) (Q := fun _ => True) (Be := 0) (Bq := Bq)
        (espec_qFree (Q := fun v => v = argE.eval σ0) (B := 0) argE σ0 hqfA rfl hwkA.le)
        fun v hv => ⟨?_, fun _ _ => trivial⟩)
      (fun _ _ => trivial) (by omega)
    subst hv
    have hXQ := prefixLiftQueryCode_XQ_sess_tight_le ℓ w (9 * ℓ + 2 ^ 23) nIO Pt MP
      (hwPos hWin) (hwFour hWin) gS (argE.eval σ0)
    dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl,
      AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl,
      tightSiteD, qcs, nIO, prefixLiftQueryCodecSpecInst] at hXQ ⊢
    omega
  dsimp only [forwardExtSmC, caseSumV, bindV, v, Ext.wk, Ext.refl, Ext.step, liftSessionComp,
    castComp, liftSessionTag, reSampC]
  refine WSpec.mono
    (cspec_caseSum
      (Qe := fun v => v = (liftE2EExpr (Pt := Pt) sq'E).eval ρ) (Q := fun _ => True) (Be := 0) (B := Bq)
      (espec_qFree (B := 0) _ ρ hqf rfl hwk.le)
      (fun tr htr => ?_)
      (fun s1 hs1 => ?_))
    (fun _ _ => trivial) (by omega)
  · let τTr : Ty (e2eSig ℓ) :=
      .prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.opt CryptoVerification.E2E.Costed.BV512))
    let ρ_tr : Env (liftCtx (Pt := Pt) (τTr :: Γ)) := Env.cons tr ρ
    refine WSpec.mono
      (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := Bq) (Bk := 0)
        (hTagQ .tr _ ρ_tr (qFree_castExpr _ _ (.var .zero)) (exprWork_castExpr _ _ (.var .zero) _) ?_)
        fun r _ => cspec_ret (espec_qFree (B := 0) _ (.cons r ρ_tr) rfl trivial le_rfl))
      (fun _ _ => trivial) (by omega)
    rcases hOrigOrSub with hEq | ⟨_, _, hEq, _⟩ | ⟨_, _, hEq, _⟩
    · rw [← htr] at hEq
      rcases sqOrig with (((⟨p0, m0, r0⟩ | _) | _) | _) | _
      · dsimp only [smQenc] at hEq
        injection hEq with hEq
        dsimp only [ρ_tr, liftE2EExpr, liftVar_zero]
        refine le_of_eq_of_le
          (congrArg (98 * ·)
            (castExpr_var_zero_arg MP hWin .tr _ tr ρ
              (CryptoVerification.E2E.Costed.partyToBool p0, (m0, r0)) (hEq ▸ HEq.rfl))) ?_
        have h1 : (BitCodec.encode (⟨.inl (.inr (.inr .tr)), (CryptoVerification.E2E.Costed.partyToBool p0, (m0, r0))⟩ :
            Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
              ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length =
            (BitCodec.encode (.inl (.inl (.inl (.inl (p0, m0, r0)))) : (SessG ℓ).Domain)).length + 1 := by
          change (true :: ([false, false, false, false] ++
            (BitCodec.encode (_root_.ReductionDsl.boolToParty
              (CryptoVerification.E2E.Costed.partyToBool p0)) ++
              (BitCodec.encode m0 ++ BitCodec.encode r0)))).length = _
          have hp : _root_.ReductionDsl.boolToParty
              (CryptoVerification.E2E.Costed.partyToBool p0) = p0 := by cases p0 <;> rfl
          rw [hp]; rfl
        rw [h1]
        exact (Nat.mul_le_mul_left 98 hSqLen).trans (Nat.le_max_left _ _)
      all_goals { dsimp only [smQenc] at hEq; cases hEq }

    · rw [← htr] at hEq; nomatch hEq
    · rw [← htr] at hEq; nomatch hEq
  · let τCh : Ty (e2eSig ℓ) :=
      .prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512)))
    let τPc : Ty (e2eSig ℓ) := .prod .bool (CryptoVerification.E2E.Costed.B 32)
    let τS3 : Ty (e2eSig ℓ) := .sum τPc .bool
    let τS2 : Ty (e2eSig ℓ) := .sum τPc τS3
    let τS1 : Ty (e2eSig ℓ) := .sum τCh τS2
    let ρ_s1 : Env (liftCtx (Pt := Pt) (τS1 :: Γ)) := Env.cons s1 ρ
    refine WSpec.mono
      (cspec_caseSum (Q := fun _ => True) (Qe := fun v => v = s1) (Be := 0) (B := Bq)
        (espec_qFree (B := 0) (.var .zero) ρ_s1 rfl rfl le_rfl)
        (fun ch hch => ?_)
        (fun s2 hs2 => ?_))
      (fun _ _ => trivial) (by omega)
    · let ρ_ch : Env (liftCtx (Pt := Pt) (τCh :: τS1 :: Γ)) := Env.cons ch ρ_s1
      refine WSpec.mono
        (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := Bq) (Bk := 0)
          (hTagQ .ch _ ρ_ch (qFree_castExpr _ _ (.var .zero)) (exprWork_castExpr _ _ (.var .zero) _) ?_)
          fun r _ => cspec_ret (espec_qFree (B := 0) _ (.cons r ρ_ch) rfl trivial le_rfl))
        (fun _ _ => trivial) (by omega)
      dsimp only [ρ_ch, liftE2EExpr, liftVar_zero]
      subst hch
      rcases hOrigOrSub with hEq | ⟨_, _, hEq, _⟩ | ⟨_, _, hEq, _⟩
      · rw [← hs1] at hEq
        rcases sqOrig with (((_ | ⟨p0, m0, m1, r0⟩) | _) | _) | _
        · dsimp only [smQenc] at hEq; cases hEq
        · dsimp only [smQenc] at hEq
          injection hEq with hEq; injection hEq with hEq
          refine le_of_eq_of_le
            (congrArg (98 * ·)
              (castExpr_var_zero_arg MP hWin .ch _ ch ρ_s1
                (CryptoVerification.E2E.Costed.partyToBool p0, (m0, (m1, r0))) (hEq ▸ HEq.rfl))) ?_
          have h1 : (BitCodec.encode (⟨.inl (.inr (.inr .ch)),
              (CryptoVerification.E2E.Costed.partyToBool p0, (m0, (m1, r0)))⟩ :
              Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
                ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length =
              (BitCodec.encode (.inl (.inl (.inl (.inr (p0, m0, m1, r0)))) :
                (SessG ℓ).Domain)).length + 1 := by
            change (true :: ([false, false, false, true] ++
              (BitCodec.encode (_root_.ReductionDsl.boolToParty
                (CryptoVerification.E2E.Costed.partyToBool p0)) ++
                (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r0))))).length = _
            have hp : _root_.ReductionDsl.boolToParty
                (CryptoVerification.E2E.Costed.partyToBool p0) = p0 := by cases p0 <;> rfl
            rw [hp]; rfl
          rw [h1]
          exact (Nat.mul_le_mul_left 98 hSqLen).trans (Nat.le_max_left _ _)
        all_goals { dsimp only [smQenc] at hEq; cases hEq }
      · rw [← hs1] at hEq; nomatch hEq
      · rw [← hs1] at hEq; nomatch hEq
    · let ρ_s2 : Env (liftCtx (Pt := Pt) (τS2 :: τS1 :: Γ)) := Env.cons s2 ρ_s1
      refine WSpec.mono
        (cspec_caseSum (Q := fun _ => True) (Qe := fun v => v = s2) (Be := 0) (B := Bq)
          (espec_qFree (B := 0) (.var .zero) ρ_s2 rfl rfl le_rfl)
          (fun dl hdl => ?_)
          (fun s3 hs3 => ?_))
        (fun _ _ => trivial) (by omega)
      · let ρ_dl : Env (liftCtx (Pt := Pt) (τPc :: τS2 :: τS1 :: Γ)) := Env.cons dl ρ_s2
        refine WSpec.mono
          (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := Bq) (Bk := 0)
            (hTagQ .dl _ ρ_dl (qFree_castExpr _ _ (.var .zero)) (exprWork_castExpr _ _ (.var .zero) _) ?_)
            fun r _ => cspec_ret (espec_qFree (B := 0) _
              (.cons r ρ_dl) rfl trivial le_rfl))
          (fun _ _ => trivial) (by omega)
        dsimp only [ρ_dl, liftE2EExpr, liftVar_zero]
        refine le_of_eq_of_le
          (congrArg (98 * ·) (castExpr_var_zero_arg MP hWin .dl _ dl ρ_s2 dl HEq.rfl)) ?_
        subst hdl; subst hs2
        have hDlC : dl.2.length ≤ cLen := by
          rcases hOrigOrSub with hEq | ⟨b', c', hEq, hc'⟩ | ⟨_, _, hEq, _⟩
          · rw [← hs1] at hEq
            rcases sqOrig with (((_ | _) | ⟨p0, c0⟩) | _) | _
            · dsimp only [smQenc] at hEq; cases hEq
            · dsimp only [smQenc] at hEq; cases hEq
            · dsimp only [smQenc] at hEq
              injection hEq with hEq; injection hEq with hEq; injection hEq with hEq
              rw [hEq]; exact le_rfl
            · dsimp only [smQenc] at hEq; injection hEq with hEq; injection hEq with hEq; cases hEq
            · dsimp only [smQenc] at hEq; injection hEq with hEq; injection hEq with hEq; cases hEq
          · rw [← hs1] at hEq
            injection hEq with hEq; injection hEq with hEq; injection hEq with hEq
            subst hEq; exact hc'
          · rw [← hs1] at hEq; nomatch hEq
        have h1 : (BitCodec.encode (⟨.inl (.inr (.inr .dl)), dl⟩ :
            Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
              ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length =
            9 * dl.2.length + 6 := by
          change (true :: ([false, false, true] ++
            (BitCodec.encode (_root_.ReductionDsl.boolToParty dl.1) ++
              BitCodec.encode dl.2))).length = _
          simp only [List.length_cons, List.length_nil, List.length_append, encode_party_len]
          have hb8 := encode_bytes_bv8_len dl.2
          omega
        rw [h1]
        exact le_trans (by omega) (Nat.le_max_right _ _)
      · let ρ_s3 : Env (liftCtx (Pt := Pt) (τS3 :: τS2 :: τS1 :: Γ)) := Env.cons s3 ρ_s2
        refine WSpec.mono
          (cspec_caseSum (Q := fun _ => True) (Qe := fun v => v = s3) (Be := 0) (B := Bq)
            (espec_qFree (B := 0) (.var .zero) ρ_s3 rfl rfl le_rfl)
            (fun ij hij => ?_)
            (fun cr hcr => ?_))
          (fun _ _ => trivial) (by omega)
        · let ρ_ij : Env (liftCtx (Pt := Pt) (τPc :: τS3 :: τS2 :: τS1 :: Γ)) := Env.cons ij ρ_s3
          refine WSpec.mono
            (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := Bq) (Bk := 0)
              (hTagQ .ij _ ρ_ij (qFree_castExpr _ _ (.var .zero)) (exprWork_castExpr _ _ (.var .zero) _) ?_)
              fun r _ => cspec_ret (espec_qFree (B := 0) _
                (.cons r ρ_ij) rfl trivial le_rfl))
            (fun _ _ => trivial) (by omega)
          dsimp only [ρ_ij, liftE2EExpr, liftVar_zero]
          refine le_of_eq_of_le
            (congrArg (98 * ·) (castExpr_var_zero_arg MP hWin .ij _ ij ρ_s3 ij HEq.rfl)) ?_
          subst hij; subst hs3; subst hs2
          have hIjC : ij.2.length ≤ cLen := by
            rcases hOrigOrSub with hEq | ⟨_, _, hEq, _⟩ | ⟨b', c', hEq, hc'⟩
            · rw [← hs1] at hEq
              rcases sqOrig with (((_ | _) | _) | ⟨p0, c0⟩) | _
              · dsimp only [smQenc] at hEq; cases hEq
              · dsimp only [smQenc] at hEq; cases hEq
              · dsimp only [smQenc] at hEq; injection hEq with hEq; injection hEq with hEq; cases hEq
              · dsimp only [smQenc] at hEq
                injection hEq with hEq; injection hEq with hEq; injection hEq with hEq
                injection hEq with hEq; rw [hEq]; exact le_rfl
              · dsimp only [smQenc] at hEq
                injection hEq with hEq; injection hEq with hEq; injection hEq with hEq
                cases hEq
            · rw [← hs1] at hEq; nomatch hEq
            · rw [← hs1] at hEq
              injection hEq with hEq; injection hEq with hEq; injection hEq with hEq
              injection hEq with hEq; subst hEq; exact hc'
          have h1 : (BitCodec.encode (⟨.inl (.inr (.inr .ij)), ij⟩ :
              Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
                ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length =
              9 * ij.2.length + 5 := by
            change (true :: ([false, true] ++
              (BitCodec.encode (_root_.ReductionDsl.boolToParty ij.1) ++
                BitCodec.encode ij.2))).length = _
            simp only [List.length_cons, List.length_nil, List.length_append, encode_party_len]
            have hb8 := encode_bytes_bv8_len ij.2
            omega
          rw [h1]
          exact le_trans (by omega) (Nat.le_max_right _ _)
        · let ρ_cr : Env (liftCtx (Pt := Pt) (.bool :: τS3 :: τS2 :: τS1 :: Γ)) := Env.cons cr ρ_s3
          refine WSpec.mono
            (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := Bq) (Bk := 0)
              (hTagQ .cr _ ρ_cr (qFree_castExpr _ _ (.var .zero)) (exprWork_castExpr _ _ (.var .zero) _) ?_)
              fun r _ => cspec_ret (espec_qFree (B := 0) _
                (.cons r ρ_cr) rfl trivial le_rfl))
            (fun _ _ => trivial) (by omega)
          dsimp only [ρ_cr, liftE2EExpr, liftVar_zero]
          refine le_of_eq_of_le
            (congrArg (98 * ·) (castExpr_var_zero_arg MP hWin .cr _ cr ρ_s3 cr HEq.rfl)) ?_
          subst hcr; subst hs3; subst hs2
          have h1 : (BitCodec.encode (⟨.inl (.inr (.inr .cr)), cr⟩ :
              Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
                ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length ≤ 10 := by
            change (true :: (true :: BitCodec.encode (_root_.ReductionDsl.boolToParty cr))).length ≤ 10
            simp only [List.length_cons, encode_party_len]
            omega
          exact le_trans (Nat.mul_le_mul_left 98 h1) (le_trans (by omega) (Nat.le_max_right _ _))

private theorem ext_b_top (B : ℕ) : (0 + B) + 0 ≤ B := by omega
private theorem ext_b_clean (q c n : ℕ) :
    20000 * q + (40000 * q + 40 * c + 382 * n + max (98 * n) (882 * c + 1000) + 300000) ≤
      60000 * q + 40 * c + 382 * n + max (98 * n) (882 * c + 1000) + 300000 := by omega
private theorem ext_b_corr (q c n : ℕ) :
    (20000 * q + 10000) + (20000 * q + 40 * c + 382 * n + max (98 * n) (882 * c + 1000) + 280000) ≤
      40000 * q + 40 * c + 382 * n + max (98 * n) (882 * c + 1000) + 300000 := by omega
private theorem ext_b_filt (q c n : ℕ) :
    (40 * c + 200000) + (20000 * q + 382 * n + max (98 * n) (882 * c + 1000) + 50000) ≤
      20000 * q + 40 * c + 382 * n + max (98 * n) (882 * c + 1000) + 280000 := by omega
private theorem ext_b_fwd (q c n w : ℕ) (hw : w ≤ 192) :
    (382 * n + max (98 * n) (882 * c + 1000) + 10 * w + 3000) + (20000 * q + 10000) ≤
      20000 * q + 382 * n + max (98 * n) (882 * c + 1000) + 50000 := by omega

set_option linter.unusedSimpArgs false in
/-- **Stage-2 external promoted-session arm `dynX` bound** (`extSmStepHaltedC` + packaging in
`prefixHandlePostHalted:523-524`), bounded by `22000 * min Pre.cost Post.cost + 485 * nIO` (leaving
`+ 485` constant slack inside `485 * (nIO + 1)` for `qEncBundle32OkPureE`!). -/
theorem dynX_prefixHandlePost_extSm_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S)
    (b : QueryBudget) (qStart qDR qInst k i i_clamped : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s)
    (sq : (SessG ℓ).Domain)
    (ht : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onlineClampedBudget b
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let Γ_sm : List (Ty (atomicSig ℓ Pt)) :=
      [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q]
    let ρ_sm : Env Γ_sm :=
      .cons (i_clamped, smQenc sq) (.cons s (.cons (.inr (i_clamped, smQenc sq)) .nil))
    let c_ext : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIface ℓ Pt) Γ_sm
        (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs0)) :=
      .bind (subs0.extSmStepC b_on qStart (.nat (min k nInst)) (.fst .v1) (.snd .v0))
        (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2))))
    dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c_ext)) ρ_sm ≤
      22000 * min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePost.cost +
        485 * sessionIOBound ℓ qep n := by
  intro qcs b_on nInst subs0 Γ_sm ρ_sm c_ext
  let q := b_on.q_total
  let nIO := sessionIOBound ℓ qep n
  let cLen := smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sq)
  obtain ⟨hSqLen, hcLen9⟩ := bh_sm_encode_bounds i sq nIO ht
  rw [← smQWireCipherLen_smQenc (Pt := Pt) sq] at hcLen9
  have hw2 : w ≤ 192 := hWin.2
  have hnIO_min := two_pow_28_le_sessionIOBound ℓ qep n
  have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by decide
  rw [e28] at hnIO_min
  let B_ext := 60000 * q + 40 * cLen + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 300000
  suffices hCS : CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c_ext) ρ_sm
      (fun _ => True) B_ext by
    have hLB := redsHalted_prefixRed_handlePre_Post_cost_ge_ki (Pt := Pt)
      S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k
    have h1 : 60000 * q ≤ 22000 * (151 * (onlineClampedBudget b).q_total + 4) := by
      dsimp only [q, b_on]; omega
    have h2 := Nat.mul_le_mul_left 22000 hLB
    have h3 : 40 * cLen + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 300000 ≤ 485 * nIO := by
      have hArith : ∀ (N c : ℕ), 9 * c ≤ N → 276824064 ≤ N →
          40 * c + 382 * N + max (98 * N) (882 * c + 1000) + 300000 ≤ 485 * N := by
        intro N c hc hN
        omega
      exact hArith nIO cLen hcLen9 hnIO_min
    have hsum : B_ext = 60000 * q + (40 * cLen + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 300000) := by
      have hAssoc : ∀ a b c d e : ℕ, a + b + c + d + e = a + (b + c + d + e) := by intros; omega
      exact hAssoc (60000 * q) (40 * cLen) (382 * nIO) (max (98 * nIO) (882 * cLen + 1000)) 300000
    rw [hsum] at hCS
    exact hCS.2.trans (Nat.add_le_add (h1.trans h2) h3)
  dsimp only [c_ext, subs0, prefixSubprogramsHalted, extSmStepHaltedC]
  rw [reSampC_bind]
  refine WSpec.mono
    (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := 0 + B_ext) (Bk := 0)
      (show CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
          (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
            (lift1Comp
              (a := .prod .nat (.prod
                (e2eDrvStateTy S ℓ)
                CryptoVerification.E2E.Costed.smQT))
              (b := .prod
                (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
                (e2eDrvStateTy S ℓ))
              (.pair (.nat (min k nInst)) (.pair (.fst .v1) (.snd .v0)))
              (extSmStepC nInst q q
                (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))))
          ρ_sm (fun _ => True) (0 + B_ext) from
        cspec_lift1Comp
          (a := .prod .nat (.prod
            (e2eDrvStateTy S ℓ)
            CryptoVerification.E2E.Costed.smQT))
          (b := .prod
            (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
            (e2eDrvStateTy S ℓ))
          (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
          (.pair (.nat (min k nInst)) (.pair (.fst .v1) (.snd .v0)))
          (extSmStepC nInst q q
            (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
          ρ_sm (Qa := fun v0 => v0 = (min k nInst, (s.1, smQenc sq))) (Q := fun _ => True)
          (Ba := 0) (Bb := B_ext)
          (espec_qFree (B := 0) _ ρ_sm rfl rfl (by simp [Expr.v0, Expr.v1, Expr.v2, exprWork]))
          fun v0 hv0 => ?_)
      fun extOut _ =>
        cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons extOut ρ_sm) rfl trivial
          (by simp [Expr.v0, Expr.v1, Expr.v2, exprWork])))
    (fun _ _ => trivial) (ext_b_top B_ext)
  subst hv0
  let τarg : Ty (e2eSig ℓ) :=
    .prod .nat (.prod (e2eDrvStateTy S ℓ)
      CryptoVerification.E2E.Costed.smQT)
  let ρ0 : Env (liftCtx (Pt := Pt) [τarg]) := .cons (min k nInst, (s.1, smQenc sq)) .nil
  change CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)))
    (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
    (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
      (liftSessionComp (Pt := Pt)
        (extSmStepC nInst q q
          (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))))
    ρ0 (fun _ => True) B_ext
  dsimp only [extSmStepC, letV, caseOptV, bindV, Expr.v0, liftSessionComp, castComp, reSampC]
  refine WSpec.mono
    (cspec_bind (Qa := fun p => p = (min k nInst, (s.1, smQenc sq))) (Q := fun _ => True) (Bc := 0) (Bk := B_ext)
      (cspec_ret (espec_qFree (B := 0) _ ρ0 rfl rfl le_rfl))
      fun p hp => ?_)
    (fun _ _ => trivial) (Nat.zero_add B_ext).le
  subst hp
  let ρ1 : Env (liftCtx (Pt := Pt) (τarg :: [τarg])) :=
    Env.cons (min k nInst, (s.1, smQenc sq)) ρ0
  refine WSpec.mono
    (cspec_ite (Qb := fun _ => True) (Q := fun _ => True) (Bb := 20000 * q)
      (B := 40000 * q + 40 * cLen + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 300000)
      (espec_qFree (Q := fun _ => True) (B := 20000 * q) _ ρ1
        (by simp [v,
          Ext.wk,
          Ext.refl,
          qFree_bhE2EDrvInstCleanE, liftE2EExpr, qFree]) trivial
        (by
          dsimp only [v, Ext.wk, Ext.refl, liftE2EExpr, exprWork]
          exact exprWork_bhE2EDrvInstCleanE_le MP hWin qcs hS nInst q
            (.fst (.snd (.var .zero))) (.fst (.var .zero)) ρ1 rfl rfl))
      (fun _ => WSpec.mono
        (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρ1 rfl trivial le_rfl))
        (fun _ _ => trivial) (Nat.zero_le _))
      (fun _ => ?_))
    (fun _ _ => trivial) (ext_b_clean q cLen nIO)
  -- Helper showing `listGetOptE nInst s.1.2.2.2.1 idx = some d` implies `d ∈ s.1.2.2.2.1`
  have hGetMem : ∀ (d0 : (liftTy (Pt := Pt)
      (e2eModelInstTy S ℓ)).denote),
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE nInst
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts
            (.fst (.snd (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) .zero))))
          (.fst (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) .zero)))).eval ρ1 = some d0 →
      HdrShort (ℓ := ℓ) (Pt := Pt) d0.2.1 := by
    intro d0 hd0
    dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts, eLet, v, Ext.wk, Ext.refl, Expr.v0,
      Expr.v1, Expr.v2, liftE2EExpr, Expr.eval, Env.get, env_get_zero, env_get_succ, liftVar] at hd0
    have hfold : ∀ (xs : List (liftTy (Pt := Pt)
        (e2eModelInstTy S ℓ)).denote) (idx tot : ℕ),
        ∀ y, (List.foldr (fun x (acc : ℕ × Option _) =>
          (acc.1 + 1, if decide (idx + (acc.1 + 1) = tot) = true then some x else acc.2))
          (0, none) xs).2 = some y → y ∈ xs := by
      intro xs idx tot
      induction xs with
      | nil => intro _ h; nomatch h
      | cons x xs ih =>
          intro y h
          dsimp only [List.foldr] at h
          split_ifs at h
          · cases h; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih y h)
    exact hs.2.insts_hdr_short d0 (List.mem_of_mem_take (hfold _ _ _ d0 hd0))
  refine WSpec.mono
    (cspec_caseOpt
      (Qe := fun optD => ∀ d0 ∈ optD, HdrShort (ℓ := ℓ) (Pt := Pt) d0.2.1)
      (Q := fun _ => True)
      (Be := 0)
      (B := 40000 * q + 40 * cLen + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 300000)
      (espec_qFree (B := 0) _ ρ1
        (qFree_listGetOptE nInst _ _ rfl rfl)
        (fun d0 hd0 => hGetMem d0 hd0)
        (exprWork_listGetOptE_eq_zero (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f nInst _ _ ρ1 rfl rfl).le)
      (fun _ => WSpec.mono
        (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρ1 rfl trivial le_rfl))
        (fun _ _ => trivial) (Nat.zero_le _))
      (fun d0 hd0 => ?_))
    (fun _ _ => trivial) (Nat.zero_add _).le
  have hdHdr := hd0 d0 (by simp)
  let ρ2 : Env (liftCtx (Pt := Pt)
      (e2eModelInstTy S ℓ :: τarg :: [τarg])) :=
    Env.cons d0 ρ1
  refine WSpec.mono
    (cspec_caseOpt (Qe := fun _ => True) (Q := fun _ => True) (Be := 0)
      (B := 40000 * q + 40 * cLen + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 300000)
      (espec_qFree (Q := fun _ => True) (B := 0) _ ρ2
        (qFree_listGetOptE nInst _ _ rfl rfl) trivial
        (exprWork_listGetOptE_eq_zero (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f nInst _ _ ρ2 rfl rfl).le)
      (fun _ => WSpec.mono
        (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρ2 rfl trivial le_rfl))
        (fun _ _ => trivial) (Nat.zero_le _))
      (fun im0 _ => ?_))
    (fun _ _ => trivial) (Nat.zero_add _).le
  let ρ3 : Env (liftCtx (Pt := Pt)
      (e2eInstMetaTy S ℓ ::
        e2eModelInstTy S ℓ :: τarg :: [τarg])) :=
    Env.cons im0 ρ2
  have hIsBob0 : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (isBobRecvSmQE
          (.snd (.snd (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.succ (.succ .zero))))))) ρ3 = 0 := by
    dsimp only [isBobRecvSmQE, eCaseSum, v, Ext.wk, Ext.refl, ρ3, ρ2, ρ1, ρ0, liftE2EExpr, exprWork,
      Expr.eval, Env.get, env_get_zero, env_get_succ, liftVar]
    rcases (smQenc (ℓ := ℓ) (Pt := Pt) sq) with _ | (_ | (_ | (_ | _))) <;> rfl
  refine WSpec.mono
    (cspec_ite (Qb := fun _ => True) (Q := fun _ => True) (Bb := 20000 * q + 10000)
      (B := 20000 * q + 40 * cLen + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 280000)
      (espec_qFree (B := 20000 * q + 10000) _ ρ3
        (by simp [isBobRecvSmQE,
          Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted,
          eCaseSum,
          v,
          Ext.wk,
          Ext.refl,
          qFree_bhE2EInstIkACorrE, liftE2EExpr, qFree])
        trivial
        (by
          have hcorr := exprWork_bhE2EInstIkACorrE_le MP hWin qcs hS q
            (.fst (.snd (.var (.succ (.succ .zero))))) (.var (.succ .zero)) ρ3 rfl rfl
            hs.2.mbPrins_short
          dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted, v, Ext.wk, Ext.refl, liftE2EExpr, exprWork] at hIsBob0 hcorr ⊢
          omega))
      (fun _ => WSpec.mono
        (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρ3
          (by simp [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSetInstMetaE,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
            Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
            eLet,
            v,
            Ext.wk,
            Ext.refl,
            qFree_listSetE, liftE2EExpr, qFree])
          trivial
          (by
            have hsE := exprWork_listSetE_eq (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f nInst
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta
                (.fst (.snd (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                  (.succ (.succ .zero))))))
              (.fst (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                (.succ (.succ .zero))))
              (.pair (.bool true) (.pair (.bool true)
                (.snd (.snd (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) .zero))))) ρ3 rfl rfl
            dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSetInstMetaE,
              Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
              Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
              Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
              Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
              Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts, eLet, v, Ext.wk, Ext.refl,
              liftE2EExpr, exprWork] at hsE ⊢
            rw [hsE])))
        (fun _ _ => trivial) (Nat.zero_le _))
      (fun _ => ?_))
    (fun _ _ => trivial) (ext_b_corr q cLen nIO)
  have hFilt := exprWork_and_eval_filterSmQueryE MP hWin qcs hS
    (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))
    ρ3 rfl rfl rfl hdHdr
  refine WSpec.mono
    (cspec_caseOpt
      (Qe := fun optSq' => ∀ sq', optSq' = some sq' →
        sq' = smQenc sq ∨
        (∃ b0 c', sq' = .inr (.inr (.inl (b0, c'))) ∧ c'.length ≤ cLen) ∨
        (∃ b0 c', sq' = .inr (.inr (.inr (.inl (b0, c')))) ∧ c'.length ≤ cLen))
      (Q := fun _ => True)
      (Be := 40 * cLen + 200000)
      (B := 20000 * q + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 50000)
      (espec_qFree (B := 40 * cLen + 200000) _ ρ3
        (qFree_filterSmQueryE _ _ _ rfl rfl rfl)
        (fun sq' hsq' => by
          rcases hFilt.2 sq' hsq' with h1 | ⟨b0, c', h1, h2, _⟩ | ⟨b0, c', h1, h2, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨b0, c', h1, h2⟩)
          · exact Or.inr (Or.inr ⟨b0, c', h1, h2⟩))
        hFilt.1)
      (fun _ => WSpec.mono
        (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρ3 rfl trivial le_rfl))
        (fun _ _ => trivial) (Nat.zero_le _))
      (fun sq' hsq' => ?_))
    (fun _ _ => trivial) (ext_b_filt q cLen nIO)
  have hsq'Sub := hsq' sq' rfl
  let ρ4 : Env (liftCtx (Pt := Pt)
      (CryptoVerification.E2E.Costed.smQT ::
        e2eInstMetaTy S ℓ ::
          e2eModelInstTy S ℓ :: τarg :: [τarg])) :=
    Env.cons sq' ρ3
  refine WSpec.mono
    (cspec_bind (Qa := fun _ => True) (Q := fun _ => True)
      (Bc := 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 10 * w + 3000)
      (Bk := 20000 * q + 10000)
      (cspec_forwardExtSmC ℓ qep w n MP hWin hLaw hPtW hP hSpqr (.var .zero) ρ4 rfl rfl
        sq hSqLen hsq'Sub)
      fun sr _ => ?_)
    (fun _ _ => trivial) (ext_b_fwd q cLen nIO w hw2)
  let ρ5 : Env (liftCtx (Pt := Pt)
      (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT ::
        CryptoVerification.E2E.Costed.smQT ::
          e2eInstMetaTy S ℓ ::
            e2eModelInstTy S ℓ :: τarg :: [τarg])) :=
    Env.cons sr ρ4
  have hAccept0 : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt)
        (isBobAcceptSmRE
          (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (.succ .zero))
          (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) .zero))) ρ5 = 0 := by
    dsimp only [isBobAcceptSmRE, isBobRecvSmQE, eCaseOpt, eCaseSum, v, Ext.wk, Ext.refl, ρ5, ρ4, ρ3,
      ρ2, ρ1, ρ0, liftE2EExpr, exprWork, Expr.eval, Env.get, env_get_zero, env_get_succ, liftVar]
    rcases sq' with _ | (_ | (_ | (_ | _))) <;> rcases sr.2.1 with _ | (_ | _) <;> rfl
  exact cspec_ret (espec_qFree (Q := fun _ => True) (B := 20000 * q + 10000) _ ρ5
    (by simp [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSetInstMetaE,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta,
      Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted,
      isBobAcceptSmRE,
      isBobRecvSmQE,
      eLet,
      eCaseOpt,
      eCaseSum,
      v,
      Ext.wk,
      Ext.refl,
      qFree_listSetE, qFree_bhE2EInstIkACorrE, liftE2EExpr, qFree])
    trivial
    (by
      have hsE := exprWork_listSetE_eq (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f nInst
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta
          (.fst (.snd (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.succ (.succ (.succ (.succ .zero))))))))
        (.fst (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (.succ (.succ (.succ (.succ .zero))))))
        (.ite (.and (.not (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted
            (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
              (.succ (.succ .zero)))))
            (isBobAcceptSmRE
              (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (.succ .zero))
              (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) .zero)))
          (.pair (.bool true)
            (.pair (bhE2EInstIkACorrE q q
              (.fst (.snd (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                (.succ (.succ (.succ (.succ .zero)))))))
              (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                (.succ (.succ (.succ .zero)))))
              (.snd (.snd (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                (.succ (.succ .zero)))))))
          (Expr.var (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.succ (.succ .zero)))) ρ5 rfl rfl
      have hcorr := exprWork_bhE2EInstIkACorrE_le MP hWin qcs hS q
        (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
        (.var (.succ (.succ (.succ .zero)))) ρ5 rfl rfl hs.2.mbPrins_short
      dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSetInstMetaE,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts,
        Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted, eLet, v, Ext.wk, Ext.refl,
        liftE2EExpr, exprWork] at hsE hAccept0 hcorr ⊢
      rw [hsE]
      omega))

end ExtSmBounds

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXStartExt
