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
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRawTbl modelRawTbl)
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
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (OpFreeExpr
  exprWork_eq_zero_of_opFree qFree_of_opFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (CSpec CSpecE2E
  DrKeyShort E2EComp E2EExpr ESpec ESpecE2E HdrShort PrefixTrackAInv WSpec castComp_eq_self
  castDen_eq_self castExpr_eq_self cspecE2E_bind cspecE2E_bindV cspecE2E_caseOptV_max
  cspecE2E_caseOptV_opFree cspecE2E_caseSumV_opFree cspecE2E_ite_max cspecE2E_ite_opFree
  cspecE2E_le cspecE2E_letV_opFree cspecE2E_ret cspecE2E_ret_opFree cspec_bind
  cspec_caseOpt_max cspec_caseSum_opFree cspec_ite_opFree cspec_let_opFree cspec_lift1Comp cspec_query
  cspec_reSamp_cast_sample cspec_ret cspec_sample_noStbl env_get_succ env_get_zero
  especE2E_andT especE2E_cons especE2E_eAny_opFree especE2E_eCaseOpt_max
  especE2E_eCaseOpt_opFree especE2E_eCaseSum_opFree especE2E_eFind_opFree especE2E_eLet
  especE2E_eLet_opFree especE2E_eqNT especE2E_finEq especE2E_finVal especE2E_fst
  especE2E_idKeyOfPbytes especE2E_inrT especE2E_iteT especE2E_ite_opFree especE2E_le
  especE2E_leT especE2E_mono especE2E_notT especE2E_opFree especE2E_opFree_true especE2E_orE especE2E_pair
  especE2E_pairT especE2E_pbytesEq_pair_left especE2E_pbytesEq_pair_right especE2E_pbytesLen32
  especE2E_pbytesLit32 especE2E_pbytesToBv256 especE2E_pu32Eq especE2E_pu32OfNat32
  especE2E_pu32ToNat especE2E_pureOp especE2E_snd especE2E_some especE2E_someT especE2E_u32Lit
  especE2E_u32OfNat espec_caseOpt_max espec_caseOpt_opFree espec_castExpr espec_cons
  espec_guardQ_binary espec_ite espec_letE_opFree espec_opFree espec_opFree_true espec_op_some
  espec_pair espec_qFree espec_snd eval_castExpr exprWork_castExpr foldrX_le_const liftVar_zero
  lift_eval_v_cons lift_eval_v_refl qFree_castExpr siteDInl siteDInlR siteDPureE2E
  tightLiftSiteD0 tightPureOpW tightPureOpW_finVal_le tightSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  prefixLiftQueryCode_XQ_sess_tight_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  e2eSessionWireBijR isNonHmacE2EOp prefixLiftIface prefixWireBij)

local macro "ev_dsimp" : tactic => `(tactic|
  dsimp only [v, Ext.wk, Ext.step, Ext.refl, liftE2EExpr, liftCtx, liftVar, Expr.eval,
    lift_eval_v_cons, lift_eval_v_refl, Env.get, env_get_zero, env_get_succ])

local macro "ev_dsimp" "at" hs:ident+ : tactic => `(tactic|
  dsimp only [v, Ext.wk, Ext.step, Ext.refl, liftE2EExpr, liftCtx, liftVar, Expr.eval,
    lift_eval_v_cons, lift_eval_v_refl, Env.get, env_get_zero, env_get_succ] at $hs:ident*)

/-! ## §1. Static Cost Lower Bounds & Helper Combinators -/

section StaticLBAndHelpers

private theorem p32_val : (32 : ℕ+).val = 32 := rfl

private theorem lb_initIk {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (dsE : Expr (e2eOps ℓ P C K decT encT) Γ (E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy S ℓ))
    (bndE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.bundleT) :
    151 * nPrins ≤ (E2E.Dsl.E2EStateRepr.bhDrvInitiateIkOkE nPrins dsE bndE).cost := by
  simp only [E2E.Dsl.E2EStateRepr.bhDrvInitiateIkOkE, E2E.Dsl.E2EStateRepr.mbPrins, bndIkB, eLet, eAny, v, Ext.wk, Expr.cost,
    cost_e2ePureOp, CryptoVerification.E2E.Costed.E2EPureOp.cost, cost_e2eCryptoOp,
    CryptoVerification.E2E.Costed.E2ECryptoOp.cost, p32_val, Nat.reduceAdd]
  omega

private theorem lb_kiOk {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)) :
    151 * nPrins ≤ (E2E.Dsl.E2EStateRepr.kiQueryOkE nPrins qStart σE kqE).cost := by
  cost_lb_walk unfold [E2E.Dsl.E2EStateRepr.kiQueryOkE, E2E.Dsl.E2EStateRepr.bhDrvKiQueryOkE]
    [lb_initIk (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (Pt := Pt)
      (decT := decT) (encT := encT) nPrins _ _]

/-- Both `((redsHalted ...).prefixRed k).handlePre.cost` and `.handlePost.cost` are bounded below
by `151 * (onlineClampedBudget b).q_total + 4` via the shared `.ki` arm. -/
theorem redsHalted_prefixRed_handlePre_Post_cost_ge_ki {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget)
    (qStart qDR qInst k : ℕ) :
    151 * (onlineClampedBudget b).q_total + 4 ≤
      min ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePre.cost
          ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePost.cost := by
  cost_lb_walk unfold [redsHalted, prefixRedHalted, prefixHandlePreHalted, prefixHandlePostHalted,
      prefixKiStepHaltedC, prefixSubprogramsHalted, kiStepHaltedClampedC, kiStepBodyClampedC]
    [lb_kiOk (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (Pt := Pt) (decT := decT) (encT := encT)
      (onlineClampedBudget b).q_total
      (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) (.fst .v0) (.snd .v0)]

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
  cases h; cases eq_of_heq hy; rfl

private theorem hite_some_left {α : Type} {P : Prop} [Decidable P] {x v : α}
    (h : (if P then some x else none) = some v) : x = v := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at h; injection h
  · simp only [hP, ↓reduceIte] at h; cases h

private theorem reSampC_bind {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} (fn : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I₀)
    {Γ : List (Ty S₀)} {a b : Ty S₀} (c : Comp O₀ I₀ Γ a) (k : Comp O₀ I₀ (a :: Γ) b) :
    reSampC fn (.bind c k) = .bind (reSampC fn c) (reSampC fn k) := rfl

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

private theorem tightPureOpW_bv256Lit_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (u : BitVec 256) :
    tightPureOpW ℓ Pt w (.bv256Lit u) () ≤ 50000 := by
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, BV256]
  omega

section E2ECombs

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

private theorem ofT {t : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ t}
    (hof : OpFreeExpr (liftE2EExpr (Pt := Pt) e) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs e ρ (fun _ => True) 0 :=
  especE2E_opFree_true hof

private theorem retOF0 {t : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ t}
    (hof : OpFreeExpr (liftE2EExpr (Pt := Pt) e) = true := by rfl) :
    CSpecE2E ℓ w MP hWin qcs (.ret e) ρ (fun _ => True) 0 :=
  cspecE2E_ret_opFree hof

private theorem especE2E_bv256Lit (u : BitVec 256) :
    ESpecE2E ℓ w MP hWin qcs (e2ePureOp (.bv256Lit u) .unit) ρ (fun _ => True) 50000 :=
  especE2E_le (especE2E_pureOp (.bv256Lit u) (ofT rfl) fun _ _ =>
    ⟨trivial, tightPureOpW_bv256Lit_le ℓ Pt w u⟩) (by omega)

private theorem especE2E_ite {t : Ty (e2eSig ℓ)} {c : E2EExpr ℓ MP Γ .bool}
    {a b : E2EExpr ℓ MP Γ t} {Q : (liftTy (Pt := Pt) t).denote → Prop}
    {Bc Ba Bb : ℕ}
    (hc : ESpecE2E ℓ w MP hWin qcs c ρ (fun _ => True) Bc)
    (ha : True → ESpecE2E ℓ w MP hWin qcs a ρ Q Ba)
    (hb : True → ESpecE2E ℓ w MP hWin qcs b ρ Q Bb) :
    ESpecE2E ℓ w MP hWin qcs (.ite c a b) ρ Q (Bc + max Ba Bb) :=
  espec_ite hc (ha trivial) (hb trivial) (fun _ _ h => h) (fun _ _ h => h)

private theorem especE2E_fstT {t₁ t₂ : Ty (e2eSig ℓ)} {a : E2EExpr ℓ MP Γ (.prod t₁ t₂)}
    {Qa : (liftTy (Pt := Pt) (.prod t₁ t₂)).denote → Prop} {B : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ Qa B) :
    ESpecE2E ℓ w MP hWin qcs (.fst a) ρ (fun _ => True) B :=
  especE2E_fst ha fun _ _ => trivial

private theorem especE2E_sndT {t₁ t₂ : Ty (e2eSig ℓ)} {a : E2EExpr ℓ MP Γ (.prod t₁ t₂)}
    {Qa : (liftTy (Pt := Pt) (.prod t₁ t₂)).denote → Prop} {B : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ Qa B) :
    ESpecE2E ℓ w MP hWin qcs (.snd a) ρ (fun _ => True) B :=
  especE2E_snd ha fun _ _ => trivial

private theorem especE2E_pair_snd {t₁ t₂ : Ty (e2eSig ℓ)}
    {a : E2EExpr ℓ MP Γ t₁} {b : E2EExpr ℓ MP Γ t₂}
    {Qa : (liftTy (Pt := Pt) t₁).denote → Prop}
    {Qb : (liftTy (Pt := Pt) t₂).denote → Prop} {Ba Bb : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ Qa Ba)
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ Qb Bb) :
    ESpecE2E ℓ w MP hWin qcs (.pair a b) ρ (fun p => Qb p.2) (Ba + Bb) :=
  especE2E_pair ha hb fun _ _ _ h => h

private theorem especE2E_pair_and {t₁ t₂ : Ty (e2eSig ℓ)}
    {a : E2EExpr ℓ MP Γ t₁} {b : E2EExpr ℓ MP Γ t₂}
    {Qa : (liftTy (Pt := Pt) t₁).denote → Prop}
    {Qb : (liftTy (Pt := Pt) t₂).denote → Prop} {Ba Bb : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs a ρ Qa Ba)
    (hb : ESpecE2E ℓ w MP hWin qcs b ρ Qb Bb) :
    ESpecE2E ℓ w MP hWin qcs (.pair a b) ρ (fun p => Qa p.1 ∧ Qb p.2) (Ba + Bb) :=
  especE2E_pair ha hb fun _ _ h1 h2 => ⟨h1, h2⟩

private theorem especE2E_tgetT {t : Ty (e2eSig ℓ)} {tE : E2EExpr ℓ MP Γ (.tbl t)}
    {iE : E2EExpr ℓ MP Γ .nat} {Qt : (ℕ → (liftTy (Pt := Pt) t).denote) → Prop}
    {Qi : ℕ → Prop} {Bt Bi : ℕ}
    (ht : ESpecE2E ℓ w MP hWin qcs tE ρ Qt Bt)
    (hi : ESpecE2E ℓ w MP hWin qcs iE ρ Qi Bi) :
    ESpecE2E ℓ w MP hWin qcs (.tget tE iE) ρ (fun _ => True) (Bt + Bi) :=
  espec_guardQ_binary (fun t i => .tget t i) (fun t i => t i) rfl
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ht hi (fun _ _ _ _ => trivial)

private theorem especE2E_defaultPrefixCtxE :
    ESpecE2E ℓ w MP hWin qcs (defaultPrefixCtxE (ℓ := ℓ) (Pt := Pt)) ρ (fun _ => True) 410000 := by
  dsimp only [defaultPrefixCtxE]
  apply especE2E_le
  · apply especE2E_pairT
    · exact especE2E_idKeyOfPbytes (especE2E_pbytesLit32 [] (by decide))
    · apply especE2E_pairT
      · exact especE2E_idKeyOfPbytes (especE2E_pbytesLit32 [] (by decide))
      · exact especE2E_bv256Lit 0#256
  · omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem opFree_listGetOptE (K : ℕ) {τ : Ty (e2eSig ℓ)}
    {l : E2EExpr ℓ MP Γ (.list τ)} {idx : E2EExpr ℓ MP Γ .nat}
    (hl : OpFreeExpr (liftE2EExpr (Pt := Pt) l) = true := by rfl)
    (hi : OpFreeExpr (liftE2EExpr (Pt := Pt) idx) = true := by rfl) :
    OpFreeExpr (liftE2EExpr (Pt := Pt) (E2E.Dsl.StartAndExtSmAux.listGetOptE K l idx)) = true := by
  simp only [E2E.Dsl.StartAndExtSmAux.listGetOptE, eLet, v, Ext.wk, Expr.v0, Expr.v1, Expr.v2,
    liftE2EExpr, OpFreeExpr, hl, hi, Bool.and_self]

private theorem foldr_listGetOpt_mem {α : Type} (xs : List α) (idx tot : ℕ) :
    ∀ y, (List.foldr (fun x (acc : ℕ × Option α) =>
      (acc.1 + 1, if decide (idx + (acc.1 + 1) = tot) = true then some x else acc.2))
      (0, none) xs).2 = some y → y ∈ xs := by
  induction xs with
  | nil => intro _ h; nomatch h
  | cons x xs ih =>
      intro y h; dsimp only [List.foldr] at h; split_ifs at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih y h)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem eval_listGetOptE_mem (K : ℕ) {τ : Ty (e2eSig ℓ)}
    (l : E2EExpr ℓ MP Γ (.list τ)) (idx : E2EExpr ℓ MP Γ .nat)
    {x : (liftTy (Pt := Pt) τ).denote}
    (h : (liftE2EExpr (Pt := Pt) (E2E.Dsl.StartAndExtSmAux.listGetOptE K l idx)).eval ρ = some x) :
    x ∈ (liftE2EExpr (Pt := Pt) l).eval ρ := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.listGetOptE, eLet, v, Ext.wk, Ext.refl, Expr.v0, Expr.v1, Expr.v2,
    liftE2EExpr, Expr.eval, Env.get, env_get_zero, env_get_succ, liftVar] at h
  exact List.mem_of_mem_take (foldr_listGetOpt_mem _ _ _ x h)

private theorem especE2E_listSetE (K : ℕ) {τ : Ty (e2eSig ℓ)}
    {l : E2EExpr ℓ MP Γ (.list τ)} {idx : E2EExpr ℓ MP Γ .nat} {val : E2EExpr ℓ MP Γ τ}
    {Bv : ℕ}
    (hl : OpFreeExpr (liftE2EExpr (Pt := Pt) l) = true := by rfl)
    (hi : OpFreeExpr (liftE2EExpr (Pt := Pt) idx) = true := by rfl)
    (hv : ESpecE2E ℓ w MP hWin qcs val ρ (fun _ => True) Bv) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.listSetE K l idx val) ρ (fun _ => True) Bv := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.listSetE]
  apply especE2E_le
  · apply especE2E_eLet (Qx := fun _ => True)
    · exact especE2E_pairT (ofT hl) (especE2E_pairT (ofT hi)
        (especE2E_pairT hv (ofT (by simp only [liftE2EExpr, OpFreeExpr, hl]))))
    · exact fun _ _ => ofT rfl
  · omega

private theorem especE2E_drvSetInstMetaE {S : Setup}
    {σE : E2EExpr ℓ MP Γ (e2eDrvStateTy S ℓ)}
    {mE : E2EExpr ℓ MP Γ (.list (e2eInstMetaTy S ℓ))} {Bm : ℕ}
    (hσ : OpFreeExpr (liftE2EExpr (Pt := Pt) σE) = true := by rfl)
    (hm : ESpecE2E ℓ w MP hWin qcs mE ρ (fun _ => True) Bm) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.drvSetInstMetaE σE mE) ρ (fun _ => True) Bm := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.drvSetInstMetaE]
  apply especE2E_le
  · apply especE2E_eLet (Qx := fun _ => True)
    · exact especE2E_pairT (ofT hσ) hm
    · exact fun _ _ => ofT rfl
  · omega

private theorem especE2E_optMapE {a b : Ty (e2eSig ℓ)}
    {e : E2EExpr ℓ MP Γ (.opt a)} {f : Var (a :: Γ) a → E2EExpr ℓ MP (a :: Γ) b}
    {Qe : Option (liftTy (Pt := Pt) a).denote → Prop}
    {Q : Option (liftTy (Pt := Pt) b).denote → Prop} {Be Bf : ℕ}
    (he : ESpecE2E ℓ w MP hWin qcs e ρ Qe Be)
    (hn : Qe none → Q none)
    (hf : ∀ x, Qe (some x) → ESpecE2E ℓ w MP hWin qcs (f .zero) (.cons x ρ) (fun y => Q (some y)) Bf) :
    ESpecE2E ℓ w MP hWin qcs (optMapE e f) ρ Q (Be + Bf) := by
  dsimp only [optMapE]
  apply especE2E_le
  · apply especE2E_eCaseOpt_max he
    · exact fun h => especE2E_opFree rfl (hn h)
    · exact fun x hx => especE2E_some (hf x hx) (fun _ hy => hy)
  · omega

private theorem cspecE2E_caseOpt_max {a t : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ (.opt a)}
    {n : E2EComp ℓ MP Γ t} {s : E2EComp ℓ MP (a :: Γ) t}
    {Qe : Option (liftTy (Pt := Pt) a).denote → Prop} {Q : (liftTy (Pt := Pt) t).denote → Prop}
    {Be Bn Bs : ℕ}
    (he : ESpecE2E ℓ w MP hWin qcs e ρ Qe Be) (hn : Qe none → CSpecE2E ℓ w MP hWin qcs n ρ Q Bn)
    (hs : ∀ v0, Qe (some v0) → CSpecE2E ℓ w MP hWin qcs s (.cons v0 ρ) Q Bs) :
    CSpecE2E ℓ w MP hWin qcs (.caseOpt e n s) ρ Q (Be + max Bn Bs) :=
  cspec_caseOpt_max he hn hs

private theorem especE2E_caseOpt_max {a t : Ty (e2eSig ℓ)} {e : E2EExpr ℓ MP Γ (.opt a)}
    {n : E2EExpr ℓ MP Γ t} {s : E2EExpr ℓ MP (a :: Γ) t}
    {Qe : Option (liftTy (Pt := Pt) a).denote → Prop} {Q : (liftTy (Pt := Pt) t).denote → Prop}
    {Be Bn Bs : ℕ}
    (he : ESpecE2E ℓ w MP hWin qcs e ρ Qe Be) (hn : Qe none → ESpecE2E ℓ w MP hWin qcs n ρ Q Bn)
    (hs : ∀ v0, Qe (some v0) → ESpecE2E ℓ w MP hWin qcs s (.cons v0 ρ) Q Bs) :
    ESpecE2E ℓ w MP hWin qcs (.caseOpt e n s) ρ Q (Be + max Bn Bs) :=
  espec_caseOpt_max he hn hs

private theorem especE2E_parsePreKeyWire
    {aE : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.B 32)} {n : ℕ}
    {Q : (liftTy (Pt := Pt) ((e2ePureOps ℓ).cod .parsePreKeyWire)).denote → Prop}
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) aE) = true)
    (hlen : ((liftE2EExpr (Pt := Pt) aE).eval ρ).length = n)
    (hQ : ∀ o, (∀ p ∈ o, p.2.2.length ≤ n) → Q o) :
    ESpecE2E ℓ w MP hWin qcs (e2ePureOp .parsePreKeyWire aE) ρ Q (40 * n + 66000) := by
  apply especE2E_le
  · refine especE2E_pureOp (Bo := 40 * n + 66000) .parsePreKeyWire
      (especE2E_opFree (Q := fun (bs : Bytes) => bs.length = n) ha hlen) fun bs hbs => ?_
    refine ⟨hQ _ ?_, ?_⟩
    · change ∀ p ∈ Option.map (fun m =>
          (m.regId, _root_.ReductionDsl.hdrV (_root_.ReductionDsl.e2eHdrOfPreKeyMsg m),
            m.inner.take bs.length)) (_root_.ReductionDsl.e2eDecodePreKeyMsg bs), p.2.2.length ≤ n
      rcases _root_.ReductionDsl.e2eDecodePreKeyMsg bs with _ | m
      · intro _ h; nomatch h
      · intro p hp; cases hp; subst hbs; exact List.length_take_le _ _
    · change tightPureOpW ℓ Pt w .parsePreKeyWire bs ≤ 40 * n + 66000
      dsimp only [tightPureOpW, Computational.Proofs.WordRAM.Compile.InlineParsePreKey.parsePreKeyX]
      rw [hbs]
  · omega

private theorem especE2E_checkShortCiphertext
    {aE : E2EExpr ℓ MP Γ (.prod (CryptoVerification.E2E.Costed.B 32) (.opt (CryptoVerification.E2E.Costed.B 32)))}
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) aE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs (e2ePureOp .checkShortCiphertext aE) ρ (fun _ => True) 37 := by
  apply especE2E_le
  · exact especE2E_pureOp (Bo := 37) .checkShortCiphertext (ofT ha) fun _ _ => ⟨trivial, le_rfl⟩
  · omega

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
    · rw [hdec] at h; dsimp only at h
      have heq := hite_some_left h; subst heq; exact List.length_take_le _ _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rcases hdec : _root_.ReductionDsl.e2eDecodePreKeyMsg c with _ | m
    · rw [hdec] at h; dsimp only at h
      rcases c with _ | ⟨t, body⟩
      · nomatch h
      · dsimp only at h; have heq := hite_some_left h; subst heq; simp
    · rw [hdec] at h; dsimp only at h
      have heq := hite_some_left h; subst heq; exact List.length_take_le _ _

private theorem especE2E_partneredInnerBytes
    {aE : E2EExpr ℓ MP Γ (.prod .bool (.prod CryptoVerification.E2E.Costed.U32
      (.prod CryptoVerification.E2E.Costed.hdrT (CryptoVerification.E2E.Costed.B 32))))}
    {Ba n : ℕ} {Q : (liftTy (Pt := Pt) ((e2ePureOps ℓ).cod .partneredInnerBytes)).denote → Prop}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ (fun x => x.2.2.2.length = n) Ba)
    (hQ : ∀ o, (∀ inner ∈ o, inner.length ≤ n) → Q o) :
    ESpecE2E ℓ w MP hWin qcs (e2ePureOp .partneredInnerBytes aE) ρ Q (Ba + (40 * n + 120000)) := by
  refine especE2E_pureOp (Bo := 40 * n + 120000) .partneredInnerBytes ha fun x hx => ?_
  refine ⟨hQ _ ?_, ?_⟩
  · change ∀ inner ∈ _root_.ReductionDsl.e2ePartneredInnerBytes x.1 x.2.1 (_root_.ReductionDsl.hdrOfV x.2.2.1) x.2.2.2,
      inner.length ≤ n
    intro inner hin; rw [← hx]; exact partneredInnerBytes_len_le _ _ _ _ inner hin
  · change tightPureOpW ℓ Pt w .partneredInnerBytes x ≤ 40 * n + 120000
    dsimp only [tightPureOpW, Computational.Proofs.WordRAM.Compile.InlinePartneredInner.partX]
    rw [hx]

private theorem especE2E_pair4_snd {t₁ t₂ t₃ t₄ : Ty (e2eSig ℓ)}
    {e₁ : E2EExpr ℓ MP Γ t₁} {e₂ : E2EExpr ℓ MP Γ t₂}
    {e₃ : E2EExpr ℓ MP Γ t₃} {e₄ : E2EExpr ℓ MP Γ t₄}
    {Q₁ : (liftTy (Pt := Pt) t₁).denote → Prop} {Q₂ : (liftTy (Pt := Pt) t₂).denote → Prop}
    {Q₃ : (liftTy (Pt := Pt) t₃).denote → Prop} {Q₄ : (liftTy (Pt := Pt) t₄).denote → Prop}
    {Q : (liftTy (Pt := Pt) (.prod t₁ (.prod t₂ (.prod t₃ t₄)))).denote → Prop}
    {B₁ B₂ B₃ B₄ : ℕ}
    (h₁ : ESpecE2E ℓ w MP hWin qcs e₁ ρ Q₁ B₁) (h₂ : ESpecE2E ℓ w MP hWin qcs e₂ ρ Q₂ B₂)
    (h₃ : ESpecE2E ℓ w MP hWin qcs e₃ ρ Q₃ B₃) (h₄ : ESpecE2E ℓ w MP hWin qcs e₄ ρ Q₄ B₄)
    (hQ : ∀ x, Q₄ x.2.2.2 → Q x) :
    ESpecE2E ℓ w MP hWin qcs (.pair e₁ (.pair e₂ (.pair e₃ e₄))) ρ Q (B₁ + (B₂ + (B₃ + B₄))) :=
  especE2E_mono (especE2E_pair_snd h₁ (especE2E_pair_snd h₂ (especE2E_pair_snd h₃ h₄))) hQ le_rfl

end E2ECombs

end StaticLBAndHelpers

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
  dsimp only [qcs, prefixLiftQueryCodecSpecInst]; omega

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
  dsimp only [qcs, prefixLiftQueryCodecSpecInst]; omega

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
        have hl : SessionPrim.spqrOpList.length = 12 := rfl; omega)
      have hb : (BitCodec.encode isA).length = 1 := by cases isA <;> rfl
      omega
    dsimp only [qcs, prefixLiftQueryCodecSpecInst]; omega
  · have hShort := hAns rfl
    unfold _root_.MainSecurity.ShortAnsAt at hShort
    change (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
        (.inl (.inl ⟨o0, rfl⟩)) (isA, k0)) ++ BitCodec.encode rawOut).length ≤
      (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
        (.inl (.inl ⟨o0, rfl⟩)) (isA, k0))).length + 2 ^ 16 at hShort
    rw [List.length_append, encode_bytes_bv8_len rawOut] at hShort; omega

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
      have hl : SessionPrim.spqrOpList.length = 12 := rfl; omega)
    dsimp only at hx; omega
  dsimp only [qcs, prefixLiftQueryCodecSpecInst]; omega

private theorem especE2E_sessionKeyPairGen {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))} (a : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.BV256)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) a) = true := by rfl) :
    ESpecE2E ℓ w MP hWin (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
      (e2eCryptoOp .sessionKeyPairGen a) ρ (fun _ => True) 20000000 := by
  unfold ESpecE2E; dsimp only [e2eCryptoOp, liftE2EExpr]
  refine (castExpr_eq_self _ _).symm ▸ WSpec.mono
    (espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (.inr (.inr (.inl .sessionKeyPairGen))) rfl
      (Qa := fun _ => True) (Q := fun _ => True) (Ba := 0) (Bq := 20000000) (Bp := 0)
      (espec_castExpr _ _ ρ (espec_opFree_true _ ρ ha))
      (fun x _ => xq_sessionKeyPairGen_le ℓ qep w n MP hWin hLaw hPtW hP hSpqr x)
      (fun _ _ _ _ => ⟨trivial, le_rfl⟩))
    (fun _ _ => trivial) (by omega)

private theorem especE2E_sessionRootCreateChain {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : E2EExpr ℓ MP Γ (.prod CryptoVerification.E2E.Costed.BV256
      (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.BV256)))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) a) = true := by rfl) :
    ESpecE2E ℓ w MP hWin (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
      (e2eCryptoOp .sessionRootCreateChain a) ρ (fun _ => True) 20000000 := by
  unfold ESpecE2E; dsimp only [e2eCryptoOp, liftE2EExpr]
  refine (castExpr_eq_self _ _).symm ▸ WSpec.mono
    (espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (.inr (.inr (.inl .sessionRootCreateChain))) rfl
      (Qa := fun _ => True) (Q := fun _ => True) (Ba := 0) (Bq := 20000000) (Bp := 0)
      (espec_castExpr _ _ ρ (espec_opFree_true _ ρ ha))
      (fun x _ => xq_sessionRootCreateChain_le ℓ qep w n MP hWin hLaw hPtW hP hSpqr x)
      (fun _ _ _ _ => ⟨trivial, le_rfl⟩))
    (fun _ _ => trivial) (by omega)

private theorem especE2E_spqrV1InitOp {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (a : E2EExpr ℓ MP Γ (.prod .bool CryptoVerification.E2E.Costed.BV256))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) a) = true := by rfl) :
    ESpecE2E ℓ w MP hWin (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
      (e2eCryptoOp .spqrV1InitOp a) ρ (fun (pqSt : Bytes) => pqSt.length ≤ 8200) 670000000 := by
  unfold ESpecE2E; dsimp only [e2eCryptoOp, liftE2EExpr]
  refine (castExpr_eq_self _ _).symm ▸ WSpec.mono
    (espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (.inr (.inr (.inr (.inl .spqrV1InitOp)))) rfl
      (Qa := fun _ => True) (Q := fun (pqSt : Bytes) => pqSt.length ≤ 8200)
      (Ba := 0) (Bq := 670000000) (Bp := 0)
      (espec_castExpr _ _ ρ (espec_opFree_true _ ρ ha))
      (fun x _ => (xq_and_ans_spqrV1InitOp ℓ qep w n MP hWin hLaw hPtW hP hSpqr x).1)
      (fun x rawOut _ hAns => by
        dsimp only [modelRawTbl, e2eRawTbl, Expr.eval, Env.get]
        exact ⟨(xq_and_ans_spqrV1InitOp ℓ qep w n MP hWin hLaw hPtW hP hSpqr x).2 rawOut hAns, le_rfl⟩))
    (fun _ h => h) (by omega)

private theorem especE2E_ghostStateJoin_init {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
    {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    {Γ : List (Ty (e2eSig ℓ))}
    {aE : E2EExpr ℓ MP Γ ((e2ePureOps ℓ).dom .ghostStateJoin)}
    {ρ : Env (liftCtx (Pt := Pt) Γ)} {Ba : ℕ}
    (ha : ESpecE2E ℓ w MP hWin qcs aE ρ
      (fun x => x.2.2.2.2.2.2.2.1 = 0 ∧
        (x.2.2.2.2.2.2.2.2.1 = [] ∨ x.2.2.2.2.2.2.2.2.1 = [0]) ∧
        (x.2.2.2.2.2.2.2.2.2.2.1 = [] ∨ ∃ pk ck?, x.2.2.2.2.2.2.2.2.2.2.1 = [(pk, (ck?, []))]) ∧
        x.2.2.2.2.2.2.2.2.2.2.2.length ≤ 8200) Ba) :
    ESpecE2E ℓ w MP hWin qcs (e2ePureOp .ghostStateJoin aE) ρ (fun _ => True) (Ba + 1200000) := by
  refine especE2E_pureOp .ghostStateJoin ha fun x ⟨h0, hE, hR, hP⟩ => ⟨trivial, ?_⟩
  rcases x with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, n0, cEps, sc?, rcs, pqSt⟩
  dsimp only at h0 hE hR hP; subst h0
  exact tightPureOpW_ghostStateJoin_init_le ℓ Pt w isB ver locId remId? rk prevCtr pend
    cEps hE sc? rcs hR pqSt hP

private theorem especE2E_ghostStateJoin_12 {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
    {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {e1 : E2EExpr ℓ MP Γ .bool} {e2 : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.U32}
    {e3 : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.IdKey}
    {e4 : E2EExpr ℓ MP Γ (.opt CryptoVerification.E2E.Costed.IdKey)}
    {e5 : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.BV256}
    {e6 : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.U32}
    {e7 : E2EExpr ℓ MP Γ .bool} {e8 : E2EExpr ℓ MP Γ .nat} {e9 : E2EExpr ℓ MP Γ (.list .nat)}
    {e10 : E2EExpr ℓ MP Γ (.opt CryptoVerification.E2E.Costed.drSenderChainT)}
    {e11 : E2EExpr ℓ MP Γ (.list CryptoVerification.E2E.Costed.drRecvChainT)}
    {e12 : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.B 32)}
    {B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 : ℕ}
    (h1 : ESpecE2E ℓ w MP hWin qcs e1 ρ (fun _ => True) B1)
    (h2 : ESpecE2E ℓ w MP hWin qcs e2 ρ (fun _ => True) B2)
    (h3 : ESpecE2E ℓ w MP hWin qcs e3 ρ (fun _ => True) B3)
    (h4 : ESpecE2E ℓ w MP hWin qcs e4 ρ (fun _ => True) B4)
    (h5 : ESpecE2E ℓ w MP hWin qcs e5 ρ (fun _ => True) B5)
    (h6 : ESpecE2E ℓ w MP hWin qcs e6 ρ (fun _ => True) B6)
    (h7 : ESpecE2E ℓ w MP hWin qcs e7 ρ (fun _ => True) B7)
    (h8 : ESpecE2E ℓ w MP hWin qcs e8 ρ (fun x => x = 0) B8)
    (h9 : ESpecE2E ℓ w MP hWin qcs e9 ρ (fun xs => xs = [] ∨ xs = [0]) B9)
    (h10 : ESpecE2E ℓ w MP hWin qcs e10 ρ (fun _ => True) B10)
    (h11 : ESpecE2E ℓ w MP hWin qcs e11 ρ (fun rs => rs = [] ∨ ∃ pk ck?, rs = [(pk, (ck?, []))]) B11)
    (h12 : ESpecE2E ℓ w MP hWin qcs e12 ρ (fun bs => bs.length ≤ 8200) B12) :
    ESpecE2E ℓ w MP hWin qcs (e2ePureOp .ghostStateJoin
      (.pair e1 (.pair e2 (.pair e3 (.pair e4 (.pair e5 (.pair e6 (.pair e7
        (.pair e8 (.pair e9 (.pair e10 (.pair e11 e12)))))))))))) ρ (fun _ => True)
      ((B1 + (B2 + (B3 + (B4 + (B5 + (B6 + (B7 + (B8 + (B9 + (B10 + (B11 + B12))))))))))) + 1200000) :=
  especE2E_ghostStateJoin_init
    (especE2E_pair_snd h1 (especE2E_pair_snd h2 (especE2E_pair_snd h3
      (especE2E_pair_snd h4 (especE2E_pair_snd h5 (especE2E_pair_snd h6
        (especE2E_pair_snd h7 (especE2E_pair_and h8 (especE2E_pair_and h9
          (especE2E_pair_snd h10 (especE2E_pair_and h11 h12)))))))))))

private theorem especE2E_initFixedSpkBobE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (idsE : E2EExpr ℓ MP Γ (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : E2EExpr ℓ MP Γ (.prod CryptoVerification.E2E.Costed.BV256
      (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
        CryptoVerification.E2E.Costed.BV256)))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hi : OpFreeExpr (liftE2EExpr (Pt := Pt) idsE) = true := by rfl)
    (hk : OpFreeExpr (liftE2EExpr (Pt := Pt) keysE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
      (E2E.Dsl.StartAndExtSmAux.initFixedSpkBobE idsE keysE) ρ (fun _ => True) 700000000 := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.initFixedSpkBobE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hi, hk, Bool.and_self])
    apply especE2E_eLet (Qx := fun _ => True)
    · exact especE2E_sessionKeyPairGen ℓ qep w n MP hWin hLaw hPtW hP hSpqr _ _ rfl
    · intro _ _
      apply especE2E_eLet (Qx := fun (pqSt : Bytes) => pqSt.length ≤ 8200)
      · exact especE2E_spqrV1InitOp ℓ qep w n MP hWin hLaw hPtW hP hSpqr _ _ rfl
      · intro pqSt hpq
        refine especE2E_ghostStateJoin_12 (ofT rfl) (especE2E_u32Lit _) (ofT rfl) (ofT rfl)
          (ofT rfl) (especE2E_u32Lit _) (ofT rfl)
          (especE2E_opFree rfl rfl) (especE2E_opFree rfl (Or.inl rfl))
          (especE2E_someT (especE2E_pairT (ofT rfl) (especE2E_pairT (ofT rfl) (especE2E_u32Lit _))))
          (especE2E_opFree rfl (Or.inl rfl)) (especE2E_opFree rfl hpq)
  · omega

private theorem especE2E_initFixedSpkAliceE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (idsE : E2EExpr ℓ MP Γ (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : E2EExpr ℓ MP Γ (.prod CryptoVerification.E2E.Costed.BV256
      (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
        (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256))))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hi : OpFreeExpr (liftE2EExpr (Pt := Pt) idsE) = true := by rfl)
    (hk : OpFreeExpr (liftE2EExpr (Pt := Pt) keysE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
      (E2E.Dsl.StartAndExtSmAux.initFixedSpkAliceE idsE keysE) ρ (fun _ => True) 740000000 := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.initFixedSpkAliceE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hi, hk, Bool.and_self])
    apply especE2E_eLet
      (Qx := fun (mid : PublicKey × (PublicKey × BitVec 256) × Bytes) => mid.2.2.length ≤ 8200)
    · exact especE2E_pair_snd
        (especE2E_fstT (especE2E_sessionKeyPairGen ℓ qep w n MP hWin hLaw hPtW hP hSpqr _ _ rfl))
        (especE2E_pair_snd
          (especE2E_sessionKeyPairGen ℓ qep w n MP hWin hLaw hPtW hP hSpqr _ _ rfl)
          (especE2E_spqrV1InitOp ℓ qep w n MP hWin hLaw hPtW hP hSpqr _ _ rfl))
    · intro mid hmid
      apply especE2E_eCaseOpt_max
      · exact especE2E_sessionRootCreateChain ℓ qep w n MP hWin hLaw hPtW hP hSpqr _ _ rfl
      · intro _
        refine especE2E_ghostStateJoin_12 (B11 := 5000) (ofT rfl) (especE2E_u32Lit _) (ofT rfl) (ofT rfl)
          (ofT rfl) (especE2E_u32Lit _) (ofT rfl)
          (especE2E_opFree rfl rfl) (especE2E_opFree rfl (Or.inr rfl)) (ofT rfl)
          ?_ (especE2E_opFree rfl hmid)
        apply especE2E_le
        · refine especE2E_cons (B₁ := 0 + (0 + 5000 + 0)) (B₂ := 0)
            (Q₁ := fun (e : (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drRecvChainT).denote) => e.2.2 = [])
            (Q₂ := fun rs => rs = []) ?_ (especE2E_opFree rfl rfl)
            fun ⟨pk, ck?, ms⟩ _ he hnil => by change ms = [] at he; subst he; subst hnil; exact Or.inr ⟨pk, ck?, rfl⟩
          refine especE2E_pair (Q₁ := fun _ => True) (Q₂ := fun (x : _ × _) => x.2 = []) (ofT rfl) ?_ (fun _ _ _ h => h)
          exact especE2E_pair (Q₁ := fun _ => True) (Q₂ := fun rs => rs = [])
            (especE2E_someT (especE2E_pairT (ofT rfl) (especE2E_u32Lit _)))
            (especE2E_opFree rfl rfl) (fun _ _ _ h => h)
        · omega
      · intro _ _
        refine especE2E_ghostStateJoin_12 (B11 := 5000) (ofT rfl) (especE2E_u32Lit _) (ofT rfl) (ofT rfl)
          (ofT rfl) (especE2E_u32Lit _) (ofT rfl)
          (especE2E_opFree rfl rfl) (especE2E_opFree rfl (Or.inr rfl))
          (especE2E_someT (especE2E_pairT (ofT rfl) (especE2E_pairT (ofT rfl) (especE2E_u32Lit _))))
          ?_ (especE2E_opFree rfl hmid)
        apply especE2E_le
        · refine especE2E_cons (B₁ := 0 + (0 + 5000 + 0)) (B₂ := 0)
            (Q₁ := fun (e : (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drRecvChainT).denote) => e.2.2 = [])
            (Q₂ := fun rs => rs = []) ?_ (especE2E_opFree rfl rfl)
            fun ⟨pk, ck?, ms⟩ _ he hnil => by change ms = [] at he; subst he; subst hnil; exact Or.inr ⟨pk, ck?, rfl⟩
          refine especE2E_pair (Q₁ := fun _ => True) (Q₂ := fun (x : _ × _) => x.2 = []) (ofT rfl) ?_ (fun _ _ _ h => h)
          exact especE2E_pair (Q₁ := fun _ => True) (Q₂ := fun rs => rs = [])
            (especE2E_someT (especE2E_pairT (ofT rfl) (especE2E_u32Lit _)))
            (especE2E_opFree rfl rfl) (fun _ _ _ h => h)
        · omega
  · omega

private theorem especE2E_initFixedSpkGsE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))}
    (idsE : E2EExpr ℓ MP Γ (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (argE : E2EExpr ℓ MP Γ (.prod CryptoVerification.E2E.Costed.BV256
      (.prod (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
        (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)) .bool)))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hi : OpFreeExpr (liftE2EExpr (Pt := Pt) idsE) = true := by rfl)
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) argE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
      (E2E.Dsl.StartAndExtSmAux.initFixedSpkGsE idsE argE) ρ (fun _ => True) 1450000000 := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.initFixedSpkGsE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hi, ha, Bool.and_self])
    apply especE2E_pairT
    · apply especE2E_pairT
      · exact especE2E_initFixedSpkAliceE ℓ qep w n MP hWin hLaw hPtW hP hSpqr _ _ _ rfl rfl
      · exact especE2E_initFixedSpkBobE ℓ qep w n MP hWin hLaw hPtW hP hSpqr _ _ _ rfl rfl
    · exact ofT rfl
  · omega

private theorem espec_initV1BraidStE2EE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (isAlice : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    (pqrKeyE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (BV256 (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ) (hqf : OpFreeExpr pqrKeyE = true := by rfl) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (initV1BraidStE2EE isAlice pqrKeyE) ρ (fun _ => True) 11200000000 := by
  intro qcs
  dsimp only [initV1BraidStE2EE, Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2eSpqrE]
  have hNil : ∀ {Δ} (σ0 : Env Δ),
      ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE (.bytesLit 32 []) .unit)
        σ0 (fun _ => True) 80000 := fun σ0 =>
    espec_qFree (B := 80000) _ σ0 rfl trivial (by
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE, exprWork,
        tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl,
        AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl,
        tightSiteD, tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
        AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, B,
        p32_val, List.length_nil]
      omega)
  refine WSpec.mono (espec_caseOpt_max (Qe := fun _ => True) (Q := fun _ => True)
    (Be := 11100000000) (Bn := 80000) (Bs := 80000) ?_
    (fun _ => hNil ρ)
    (fun o1 _ => WSpec.mono (espec_caseOpt_opFree (Q := fun _ => True) (Bn := 80000) (Bs := 0) rfl
      (fun _ => hNil (.cons o1 ρ)) (fun v1 _ => espec_opFree_true _ _ rfl))
      (fun _ _ => trivial) (by omega)))
    (fun _ _ => trivial) (by omega)
  refine WSpec.mono (espec_snd (Qa := fun _ => True) (Q := fun _ => True) (B := 100000 + (11000000000 + 0)) ?_ (fun _ _ => trivial))
    (fun _ _ => trivial) (by omega)
  refine espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (.inr (.inr (.inr (.inl .spqrNegotiateInit)))) rfl
    (Qa := fun (x : BitVec 8 × (BitVec 32 × Bytes)) => x.2.2.length ≤ 32)
    (Q := fun _ => True) (Ba := 100000) (Bq := 11000000000) (Bp := 0) ?_
    (fun x hx => xq_spqrNegotiateInit_le ℓ qep w n MP hWin hLaw hPtW hP hSpqr x hx)
    (fun _ _ _ _ => ⟨trivial, le_rfl⟩)
  refine espec_qFree (B := 100000) _ ρ
    (by
      change (true && true && (true && true && (true && qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) pqrKeyE))) = true
      rw [qFree_of_opFree _ _ hqf]; rfl)
    (by change (CryptoGames.HMAC.keyToBytes32 (pqrKeyE.eval ρ)).length ≤ 32; simp [CryptoGames.HMAC.keyToBytes32])
    ?_
  have hwk0 := exprWork_eq_zero_of_opFree (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f pqrKeyE ρ hqf
  change 0 + tightPureOpW ℓ Pt w (.u8Lit 1#8) () +
    (0 + tightPureOpW ℓ Pt w (.u32Lit (if isAlice then 0#32 else 1#32)) () +
      (exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f pqrKeyE ρ +
        tightPureOpW ℓ Pt w .bv256ToBytes32 (pqrKeyE.eval ρ))) ≤ 100000
  rw [hwk0]
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, U8, U32, B, Ty.io, Sig.io, atomicSig,
    AtomicSort.io, BV256, p32_val]
  have hklen : (CryptoGames.HMAC.keyToBytes32 (pqrKeyE.eval ρ)).length = 32 := by
    simp [CryptoGames.HMAC.keyToBytes32]
  rw [hklen]; omega

private theorem espec_initKemFailSessionTrackE2EE {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (pqrKeyE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (BV256 (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ) (hqf : OpFreeExpr pqrKeyE = true := by rfl) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (initKemFailSessionTrackE2EE pqrKeyE) ρ (fun _ => True) 22500000000 := by
  intro qcs
  dsimp only [initKemFailSessionTrackE2EE, initKemTrackE2EE]
  refine WSpec.mono (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
    (B₁ := 22450000000) (B₂ := 0) ?_
    (espec_opFree_true _ ρ rfl) (fun _ _ _ _ => trivial)) (fun _ _ => trivial) (by omega)
  refine espec_letE_opFree hqf ?_
  refine WSpec.mono (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
    (B₁ := 30000) (B₂ := 22400000000) ?_ ?_
    (fun _ _ _ _ => trivial)) (fun _ _ => trivial) (by omega)
  · refine espec_qFree (B := 30000) _ _ rfl trivial ?_
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE, exprWork,
      tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, AutoCompHaltedPrefixDynXCoreBase.siteDInlR,
      AutoCompHaltedPrefixDynXCoreBase.siteDInl, tightSiteD, tightPureOpW, compSz, atomicPureOps,
      AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io,
      Sig.io, atomicSig, AtomicSort.io, U32]
    omega
  · refine WSpec.mono (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
      (espec_opFree_true _ _ rfl)
      (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
        (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
          (espec_initV1BraidStE2EE ℓ qep w n MP hWin hLaw hPtW hP hSpqr true (.var .zero) _ rfl)
          (espec_initV1BraidStE2EE ℓ qep w n MP hWin hLaw hPtW hP hSpqr false (.var .zero) _ rfl)
          (fun _ _ _ _ => trivial))
        (espec_opFree_true _ _ rfl)
        (fun _ _ _ _ => trivial))
      (fun _ _ _ _ => trivial)) (fun _ _ => trivial) (by omega)

end StartPrimSpecs

/-! ## §3. Compositional `ESpecE2E` Bounds for Guards, `localStartHaltedClampedC`, & `promoteSlotKC` -/

section StartPureBounds

section GuardE2E

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {S : Setup} {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

private theorem especE2E_start_e2eSidEqE (hS : SetupFits32 S)
    {a b : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.sidT S)}
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) a) = true := by rfl)
    (hb : OpFreeExpr (liftE2EExpr (Pt := Pt) b) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.e2eSidEqE a b) ρ (fun _ => True) 35000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  dsimp only [E2E.Dsl.StartAndExtSmAux.e2eSidEqE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, ha, hb, Bool.and_self])
    apply especE2E_eCaseSum_opFree rfl
    · intro _ _; apply especE2E_eCaseSum_opFree rfl
      · intro _ _; exact especE2E_andT (especE2E_finEq hId ofT) (especE2E_finEq hSOpk ofT)
      · exact fun _ _ => ofT rfl
    · intro _ _; apply especE2E_eCaseSum_opFree rfl
      · exact fun _ _ => ofT rfl
      · intro _ _; apply especE2E_eCaseSum_opFree rfl
        · intro _ _; apply especE2E_eCaseSum_opFree rfl
          · intro _ _; exact especE2E_andT (especE2E_finEq hId ofT) (especE2E_finEq hSNo ofT)
          · exact fun _ _ => ofT rfl
        · intro _ _; apply especE2E_eCaseSum_opFree rfl
          · exact fun _ _ => ofT rfl
          · intro _ _; apply especE2E_eCaseSum_opFree rfl
            · intro _ _; apply especE2E_eCaseSum_opFree rfl
              · intro _ _
                exact especE2E_andT (especE2E_finEq hId ofT)
                  (especE2E_andT (especE2E_finEq hRecv ofT) (especE2E_finEq hOpk ofT))
              · exact fun _ _ => ofT rfl
            · intro _ _; apply especE2E_eCaseSum_opFree rfl
              · exact fun _ _ => ofT rfl
              · intro _ _
                exact especE2E_andT (especE2E_finEq hId ofT)
                  (especE2E_andT (especE2E_finEq hRecv ofT) (especE2E_finEq hNoOpk ofT))
  · omega

private theorem especE2E_repr_e2eSidEqE (hS : SetupFits32 S)
    {a b : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.sidT S)}
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) a) = true := by rfl)
    (hb : OpFreeExpr (liftE2EExpr (Pt := Pt) b) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.E2EStateRepr.e2eSidEqE a b) ρ (fun _ => True) 130000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  have hKey : ∀ {Δ} (xE : E2EExpr ℓ MP Δ (CryptoVerification.E2E.Costed.sidT S)) (σ0 : Env (liftCtx (Pt := Pt) Δ)),
      OpFreeExpr (liftE2EExpr (Pt := Pt) xE) = true →
      ESpecE2E ℓ w MP hWin qcs
        (sidKeyE (mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)) xE) σ0 (fun _ => True) 16000 := by
    intro Δ xE σ0 hx
    dsimp only [sidKeyE, finValE, mkStepAPqxdhHooks]
    apply especE2E_le
    · apply especE2E_eCaseSum_opFree hx
      · intro _ _; exact especE2E_pairT ofT (especE2E_pairT (especE2E_finVal hId ofT)
          (especE2E_pairT (especE2E_finVal hSOpk ofT) ofT))
      · intro _ _; apply especE2E_eCaseSum_opFree rfl
        · intro _ _; exact especE2E_pairT ofT (especE2E_pairT (especE2E_finVal hId ofT)
            (especE2E_pairT (especE2E_finVal hSNo ofT) ofT))
        · intro _ _; apply especE2E_eCaseSum_opFree rfl
          · intro _ _; exact especE2E_pairT ofT (especE2E_pairT (especE2E_finVal hId ofT)
              (especE2E_pairT (especE2E_finVal hRecv ofT) (especE2E_finVal hOpk ofT)))
          · intro _ _; exact especE2E_pairT ofT (especE2E_pairT (especE2E_finVal hId ofT)
              (especE2E_pairT (especE2E_finVal hRecv ofT) (especE2E_finVal hNoOpk ofT)))
    · omega
  dsimp only [E2E.Dsl.E2EStateRepr.e2eSidEqE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, ha, hb, Bool.and_self])
    dsimp only [sidEqE, nat4EqE, nat3EqE, nat2EqE]
    exact especE2E_andT
      (especE2E_eqNT (especE2E_fstT (hKey _ _ rfl)) (especE2E_fstT (hKey _ _ rfl)))
      (especE2E_andT
        (especE2E_eqNT (especE2E_fstT (especE2E_sndT (hKey _ _ rfl))) (especE2E_fstT (especE2E_sndT (hKey _ _ rfl))))
        (especE2E_andT
          (especE2E_eqNT (especE2E_fstT (especE2E_sndT (especE2E_sndT (hKey _ _ rfl))))
            (especE2E_fstT (especE2E_sndT (especE2E_sndT (hKey _ _ rfl)))))
          (especE2E_eqNT (especE2E_sndT (especE2E_sndT (especE2E_sndT (hKey _ _ rfl))))
            (especE2E_sndT (especE2E_sndT (especE2E_sndT (hKey _ _ rfl)))))))
  · omega

private theorem especE2E_start_guardFindBundleE (hS : SetupFits32 S) (nSpk : ℕ)
    {bE : E2EExpr ℓ MP Γ (.list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBundleEntryTy S))}
    {bndE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.bundleT}
    {hdrE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.hdrT}
    (hb : OpFreeExpr (liftE2EExpr (Pt := Pt) bE) = true := by rfl)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true := by rfl)
    (hhdr : OpFreeExpr (liftE2EExpr (Pt := Pt) hdrE) = true := by rfl)
    (hBundles : ∀ e ∈ (liftE2EExpr (Pt := Pt) bE).eval ρ, e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.guardFindBundleE nSpk bE bndE hdrE) ρ (fun _ => True) (55000 * nSpk) := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.guardFindBundleE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hb, hbnd, hhdr, Bool.and_self])
    apply especE2E_optMapE (Qe := fun _ => True)
    · apply especE2E_mono (especE2E_eFind_opFree nSpk rfl (Bp := 55000) fun e he => ?_) (fun _ _ => trivial) le_rfl
      have heb := hBundles e (List.mem_of_mem_take he)
      apply especE2E_le
      · apply especE2E_andT
        · apply especE2E_andT
          · exact especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
              (especE2E_opFree rfl (by ev_dsimp; exact heb.1)) ofT
          · exact especE2E_pbytesEq_pair_left 1568 1568 (cap := 1568) (by decide)
              (especE2E_opFree rfl (by ev_dsimp; exact heb.2)) ofT
        · apply especE2E_andT
          · exact especE2E_pu32Eq (especE2E_pairT ofT (especE2E_pu32OfNat32 (especE2E_finVal hS.2.1 ofT)))
          · exact especE2E_pu32Eq (especE2E_pairT ofT (especE2E_pu32OfNat32 (especE2E_finVal hS.2.1 ofT)))
      · omega
    · exact fun _ => trivial
    · exact fun _ _ => ofT rfl
  · omega

private theorem especE2E_start_guardCheckPrinOpkE (hS : SetupFits32 S) (nP nO : ℕ)
    {baseE : E2EExpr ℓ MP Γ (e2eMirrorBaseTy S ℓ)}
    {ujE : E2EExpr ℓ MP Γ (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv))}
    {bndE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.bundleT}
    (hbase : OpFreeExpr (liftE2EExpr (Pt := Pt) baseE) = true := by rfl)
    (huj : OpFreeExpr (liftE2EExpr (Pt := Pt) ujE) = true := by rfl)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true := by rfl)
    (hPrins : ∀ e ∈ ((liftE2EExpr (Pt := Pt) baseE).eval ρ).1, e.2.length ≤ 32)
    (hOpks : ∀ e ∈ ((liftE2EExpr (Pt := Pt) baseE).eval ρ).2.2.1, e.2.length ≤ 32) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.guardCheckPrinOpkE nP nO baseE ujE bndE) ρ (fun _ => True)
      (15000 * nP + 110000 * nO) := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.guardCheckPrinOpkE, E2E.Dsl.StartAndExtSmAux.bhBaseOpkOkE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hbase, huj, hbnd, Bool.and_self])
    apply especE2E_andT
    · apply especE2E_eAny_opFree nP rfl (Bp := 15000); intro e he
      apply especE2E_le
      · exact especE2E_andT (especE2E_finEq hS.1 ofT)
          (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
            (especE2E_opFree rfl (by ev_dsimp; exact hPrins e (List.mem_of_mem_take he))) ofT)
      · omega
    · apply especE2E_eLet_opFree rfl
      apply especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl)
      intro _ _
      apply especE2E_eAny_opFree nO rfl (Bp := 110000); intro e he
      apply especE2E_le
      · apply especE2E_andT
        · exact especE2E_andT (especE2E_finEq hS.1 ofT) (especE2E_finEq hS.2.1 ofT)
        · apply especE2E_andT
          · apply especE2E_andT
            · exact especE2E_pu32Eq (especE2E_pairT (especE2E_pu32OfNat32 (especE2E_finVal hS.2.2.1 ofT)) ofT)
            · exact especE2E_eqNT (especE2E_finVal hS.2.2.1 ofT) (especE2E_pu32ToNat ofT)
          · exact especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
              (especE2E_opFree rfl (by ev_dsimp; exact hOpks e (List.mem_of_mem_take he))) ofT
      · omega
  · omega

private theorem especE2E_start_guardOpkAvailableE (hS : SetupFits32 S) (nInst nCons : ℕ)
    {metaE : E2EExpr ℓ MP Γ (.list (e2eInstMetaTy S ℓ))}
    {consE : E2EExpr ℓ MP Γ (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv) (CryptoVerification.E2E.Costed.FinT S.N_opk))))}
    {ujE : E2EExpr ℓ MP Γ (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv))}
    {bndE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.bundleT}
    (hm : OpFreeExpr (liftE2EExpr (Pt := Pt) metaE) = true := by rfl)
    (hc : OpFreeExpr (liftE2EExpr (Pt := Pt) consE) = true := by rfl)
    (huj : OpFreeExpr (liftE2EExpr (Pt := Pt) ujE) = true := by rfl)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.guardOpkAvailableE nInst nCons metaE consE ujE bndE) ρ
      (fun _ => True) (29000 * nInst + 80000 * nCons) := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.guardOpkAvailableE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hm, hc, huj, hbnd, bndOpkB, Bool.and_self])
    apply especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl)
    intro _ _
    apply especE2E_andT
    · apply especE2E_notT
      apply especE2E_eAny_opFree nInst rfl (Bp := 29000); intro _ _
      apply especE2E_le
      · apply especE2E_andT
        · apply especE2E_andT
          · exact especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl) fun _ _ => especE2E_finEq hS.1 ofT
          · exact especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl) fun _ _ => especE2E_finEq hS.2.1 ofT
        · exact especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl) fun _ _ => especE2E_pu32Eq ofT
      · omega
    · apply especE2E_notT
      apply especE2E_eAny_opFree nCons rfl (Bp := 80000); intro _ _
      apply especE2E_le
      · apply especE2E_andT
        · exact especE2E_andT (especE2E_finEq hS.1 ofT) (especE2E_finEq hS.2.1 ofT)
        · exact especE2E_eqNT (especE2E_finVal hS.2.2.1 ofT) (especE2E_pu32ToNat ofT)
      · omega
  · omega

private theorem especE2E_start_guardCorrOkE (hS : SetupFits32 S) (nCorr : ℕ)
    {corrE : E2EExpr ℓ MP Γ (.list (CryptoVerification.E2E.Costed.FinT S.N_id))}
    {uE : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {bndE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.bundleT}
    (hc : OpFreeExpr (liftE2EExpr (Pt := Pt) corrE) = true := by rfl)
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true := by rfl)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.guardCorrOkE nCorr corrE uE bndE) ρ (fun _ => True)
      (10000 * nCorr) := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.guardCorrOkE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hc, hu, hbnd, bndOpkB, Bool.and_self])
    apply especE2E_eCaseOpt_opFree rfl
    · intro _
      apply especE2E_notT
      exact especE2E_eAny_opFree nCorr rfl (Bp := 10000) fun _ _ =>
        especE2E_le (especE2E_finEq hS.1 ofT) (by omega)
    · exact fun _ _ => ofT rfl
  · omega

private theorem especE2E_start_bhE2EGuardE (hS : SetupFits32 S)
    (nInst q nSpk : ℕ) (hnInst : nInst ≤ q) (hnSpk : nSpk ≤ q)
    {σE : E2EExpr ℓ MP Γ (e2eDrvStateTy S ℓ)}
    {sidE : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.sidT S)}
    (hσ : OpFreeExpr (liftE2EExpr (Pt := Pt) σE) = true := by rfl)
    (hs : OpFreeExpr (liftE2EExpr (Pt := Pt) sidE) = true := by rfl)
    (hPrins : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.1, e.2.length ≤ 32)
    (hBundles : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.1,
      e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568)
    (hOpks : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.1, e.2.length ≤ 32)
    (hSends : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.2,
      e.2.1.1.length ≤ 32 ∧ e.2.1.2.2.1.length ≤ 32 ∧
      (∀ opk ∈ e.2.1.2.2.2.2.1, opk.2.length ≤ 32) ∧ HdrShort (ℓ := ℓ) (Pt := Pt) e.2.2)
    (hInstHdr : ∀ d ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1,
      HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.bhE2EGuardE nInst q nSpk q q σE sidE) ρ
      (fun optG => ∀ gHit ∈ optG, gHit.1.1.length ≤ 32 ∧ gHit.2.1.1.length ≤ 32)
      (400000 * q + 10000) := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.bhE2EGuardE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hσ, hs, Bool.and_self])
    apply especE2E_ite
    · exact especE2E_eAny_opFree nInst rfl (Bp := 35000) fun _ _ => especE2E_start_e2eSidEqE hS
    · exact fun _ => especE2E_opFree rfl (fun _ h => nomatch h)
    · intro _
      apply especE2E_eCaseOpt_max
      · exact especE2E_eFind_opFree q rfl (Bp := 35000) fun _ _ => especE2E_start_e2eSidEqE hS
      · exact fun _ => especE2E_opFree rfl (fun _ h => nomatch h)
      · intro sbh hsbh0
        have hsbh := hSends sbh (List.mem_of_mem_take (hsbh0 sbh rfl))
        apply especE2E_ite
        · exact especE2E_eAny_opFree nInst rfl (Bp := 3500) fun d hd =>
            especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
              (especE2E_opFree rfl (by dsimp only [E2E.Dsl.StartAndExtSmAux.miHdr, hdrEkA]; ev_dsimp; exact (hInstHdr d (List.mem_of_mem_take hd)).2.1))
              ofT
        · exact fun _ => especE2E_opFree rfl (fun _ h => nomatch h)
        · intro _
          apply especE2E_eCaseOpt_max
          · exact especE2E_start_guardFindBundleE hS nSpk rfl rfl rfl (by dsimp only [E2E.Dsl.StartAndExtSmAux.mbBundles, E2E.Dsl.StartAndExtSmAux.drvBase]; ev_dsimp; exact hBundles)
          · exact fun _ => especE2E_opFree rfl (fun _ h => nomatch h)
          · intro _ _
            apply especE2E_ite
            · apply especE2E_andT
              · apply especE2E_andT
                · exact especE2E_start_guardCheckPrinOpkE hS q q rfl rfl rfl
                    (by dsimp only [E2E.Dsl.StartAndExtSmAux.drvBase]; ev_dsimp; exact hPrins)
                    (by dsimp only [E2E.Dsl.StartAndExtSmAux.drvBase]; ev_dsimp; exact hOpks)
                · exact especE2E_start_guardOpkAvailableE hS nInst q
              · exact especE2E_start_guardCorrOkE hS q
            · exact fun _ => especE2E_opFree rfl (fun _ hg => by ev_dsimp at hg; cases hg; exact ⟨hsbh.2.2.2.1, hsbh.1⟩)
            · exact fun _ => especE2E_opFree rfl (fun _ h => nomatch h)
  · omega

private theorem especE2E_repr_guardFindBundleE (hS : SetupFits32 S) (nSpk : ℕ)
    {bE : E2EExpr ℓ MP Γ (.list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBundleEntryTy S))}
    {bndE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.bundleT}
    {hdrE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.hdrT}
    (hb : OpFreeExpr (liftE2EExpr (Pt := Pt) bE) = true := by rfl)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true := by rfl)
    (hhdr : OpFreeExpr (liftE2EExpr (Pt := Pt) hdrE) = true := by rfl)
    (hBundles : ∀ e ∈ (liftE2EExpr (Pt := Pt) bE).eval ρ, e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.E2EStateRepr.guardFindBundleE nSpk bE bndE hdrE) ρ (fun _ => True) (55000 * nSpk) := by
  dsimp only [E2E.Dsl.E2EStateRepr.guardFindBundleE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hb, hbnd, hhdr, Bool.and_self])
    apply especE2E_optMapE (Qe := fun _ => True)
    · apply especE2E_mono (especE2E_eFind_opFree nSpk rfl (Bp := 55000) fun e he => ?_) (fun _ _ => trivial) le_rfl
      have heb := hBundles e (List.mem_of_mem_take he)
      apply especE2E_le
      · apply especE2E_andT
        · apply especE2E_andT
          · apply especE2E_andT
            · exact especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
                (especE2E_opFree rfl (by ev_dsimp; exact heb.1)) ofT
            · exact especE2E_pbytesEq_pair_left 1568 1568 (cap := 1568) (by decide)
                (especE2E_opFree rfl (by ev_dsimp; exact heb.2)) ofT
          · exact especE2E_pu32Eq (especE2E_pairT ofT (especE2E_pu32OfNat32 (especE2E_finVal hS.2.1 ofT)))
        · exact especE2E_pu32Eq (especE2E_pairT ofT (especE2E_pu32OfNat32 (especE2E_finVal hS.2.1 ofT)))
      · omega
    · exact fun _ => trivial
    · exact fun _ _ => ofT rfl
  · omega

private theorem especE2E_repr_guardCheckPrinOpkE (hS : SetupFits32 S) (nP nO : ℕ)
    {baseE : E2EExpr ℓ MP Γ (e2eMirrorBaseTy S ℓ)}
    {ujE : E2EExpr ℓ MP Γ (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv))}
    {bndE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.bundleT}
    (hbase : OpFreeExpr (liftE2EExpr (Pt := Pt) baseE) = true := by rfl)
    (huj : OpFreeExpr (liftE2EExpr (Pt := Pt) ujE) = true := by rfl)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true := by rfl)
    (hPrins : ∀ e ∈ ((liftE2EExpr (Pt := Pt) baseE).eval ρ).1, e.2.length ≤ 32)
    (hOpks : ∀ e ∈ ((liftE2EExpr (Pt := Pt) baseE).eval ρ).2.2.1, e.2.length ≤ 32) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE nP nO baseE ujE bndE) ρ (fun _ => True)
      (15000 * nP + 110000 * nO) := by
  dsimp only [E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE, E2E.Dsl.E2EStateRepr.bhBaseOpkOkE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hbase, huj, hbnd, Bool.and_self])
    apply especE2E_andT
    · apply especE2E_eAny_opFree nP rfl (Bp := 15000); intro e he
      apply especE2E_le
      · exact especE2E_andT (especE2E_finEq hS.1 ofT)
          (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
            (especE2E_opFree rfl (by ev_dsimp; exact hPrins e (List.mem_of_mem_take he))) ofT)
      · omega
    · apply especE2E_eLet_opFree rfl
      apply especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl)
      intro _ _
      apply especE2E_eAny_opFree nO rfl (Bp := 110000); intro e he
      apply especE2E_le
      · apply especE2E_andT
        · apply especE2E_andT
          · apply especE2E_andT
            · exact especE2E_andT (especE2E_finEq hS.1 ofT) (especE2E_finEq hS.2.1 ofT)
            · exact especE2E_pu32Eq (especE2E_pairT (especE2E_pu32OfNat32 (especE2E_finVal hS.2.2.1 ofT)) ofT)
          · exact especE2E_eqNT (especE2E_finVal hS.2.2.1 ofT) (especE2E_pu32ToNat ofT)
        · exact especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
            (especE2E_opFree rfl (by ev_dsimp; exact hOpks e (List.mem_of_mem_take he))) ofT
      · omega
  · omega

private theorem especE2E_repr_guardOpkAvailableE (hS : SetupFits32 S) (nInst nCons : ℕ)
    {metaE : E2EExpr ℓ MP Γ (.list (e2eInstMetaTy S ℓ))}
    {consE : E2EExpr ℓ MP Γ (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv) (CryptoVerification.E2E.Costed.FinT S.N_opk))))}
    {ujE : E2EExpr ℓ MP Γ (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv))}
    {bndE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.bundleT}
    (hm : OpFreeExpr (liftE2EExpr (Pt := Pt) metaE) = true := by rfl)
    (hc : OpFreeExpr (liftE2EExpr (Pt := Pt) consE) = true := by rfl)
    (huj : OpFreeExpr (liftE2EExpr (Pt := Pt) ujE) = true := by rfl)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.E2EStateRepr.guardOpkAvailableE nInst nCons metaE consE ujE bndE) ρ
      (fun _ => True) (29000 * nInst + 80000 * nCons) := by
  dsimp only [E2E.Dsl.E2EStateRepr.guardOpkAvailableE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hm, hc, huj, hbnd, bndOpkB, Bool.and_self])
    apply especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl)
    intro _ _
    apply especE2E_andT
    · apply especE2E_notT
      apply especE2E_eAny_opFree nInst rfl (Bp := 29000); intro _ _
      apply especE2E_le
      · apply especE2E_andT
        · apply especE2E_andT
          · exact especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl) fun _ _ => especE2E_finEq hS.1 ofT
          · exact especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl) fun _ _ => especE2E_finEq hS.2.1 ofT
        · exact especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl) fun _ _ => especE2E_pu32Eq ofT
      · omega
    · apply especE2E_notT
      apply especE2E_eAny_opFree nCons rfl (Bp := 80000); intro _ _
      apply especE2E_le
      · apply especE2E_andT
        · exact especE2E_andT (especE2E_finEq hS.1 ofT) (especE2E_finEq hS.2.1 ofT)
        · exact especE2E_eqNT (especE2E_finVal hS.2.2.1 ofT) (especE2E_pu32ToNat ofT)
      · omega
  · omega

private theorem especE2E_repr_guardCorrOkE (hS : SetupFits32 S) (nCorr : ℕ)
    {corrE : E2EExpr ℓ MP Γ (.list (CryptoVerification.E2E.Costed.FinT S.N_id))}
    {uE : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {bndE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.bundleT}
    (hc : OpFreeExpr (liftE2EExpr (Pt := Pt) corrE) = true := by rfl)
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true := by rfl)
    (hbnd : OpFreeExpr (liftE2EExpr (Pt := Pt) bndE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.E2EStateRepr.guardCorrOkE nCorr corrE uE bndE) ρ (fun _ => True)
      (10000 * nCorr) := by
  dsimp only [E2E.Dsl.E2EStateRepr.guardCorrOkE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hc, hu, hbnd, bndOpkB, Bool.and_self])
    apply especE2E_eCaseOpt_opFree rfl
    · intro _
      apply especE2E_notT
      exact especE2E_eAny_opFree nCorr rfl (Bp := 10000) fun _ _ =>
        especE2E_le (especE2E_finEq hS.1 ofT) (by omega)
    · exact fun _ _ => ofT rfl
  · omega

private theorem especE2E_repr_prepStartSpkE (hS : SetupFits32 S)
    (nInst q nSpk : ℕ) (hnInst : nInst ≤ q) (hnSpk : nSpk ≤ q)
    {σE : E2EExpr ℓ MP Γ (e2eDrvStateTy S ℓ)}
    {sidE : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.sidT S)}
    (hσ : OpFreeExpr (liftE2EExpr (Pt := Pt) σE) = true := by rfl)
    (hs : OpFreeExpr (liftE2EExpr (Pt := Pt) sidE) = true := by rfl)
    (hPrins : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.1, e.2.length ≤ 32)
    (hBundles : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.1,
      e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568)
    (hOpks : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.1, e.2.length ≤ 32)
    (hInstHdr : ∀ d ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1,
      HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.E2EStateRepr.prepStartSpkE nInst q nSpk q q σE sidE) ρ
      (fun _ => True) (600000 * q + 10000) := by
  dsimp only [E2E.Dsl.E2EStateRepr.prepStartSpkE, E2E.Dsl.E2EStateRepr.bhE2EGuardE]
  apply especE2E_le
  · apply especE2E_optMapE (Qe := fun _ => True)
    · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hσ, hs, Bool.and_self])
      apply especE2E_iteT
      · exact especE2E_eAny_opFree nInst rfl (Bp := 130000) fun _ _ => especE2E_repr_e2eSidEqE hS
      · exact ofT rfl
      · apply especE2E_eCaseOpt_max
        · exact especE2E_eFind_opFree q rfl (Bp := 130000) fun _ _ => especE2E_repr_e2eSidEqE hS
        · exact fun _ => ofT rfl
        · intro _ _
          apply especE2E_iteT
          · exact especE2E_eAny_opFree nInst rfl (Bp := 3500) fun d hd =>
              especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
                (especE2E_opFree rfl (by dsimp only [E2E.Dsl.E2EStateRepr.miHdr, hdrEkA]; ev_dsimp; exact (hInstHdr d (List.mem_of_mem_take hd)).2.1))
                ofT
          · exact ofT rfl
          · apply especE2E_eCaseOpt_max
            · exact especE2E_repr_guardFindBundleE hS nSpk rfl rfl rfl (by dsimp only [E2E.Dsl.E2EStateRepr.mbBundles, E2E.Dsl.E2EStateRepr.drvBase]; ev_dsimp; exact hBundles)
            · exact fun _ => ofT rfl
            · intro _ _
              apply especE2E_iteT
              · apply especE2E_andT
                · apply especE2E_andT
                  · exact especE2E_repr_guardCheckPrinOpkE hS q q rfl rfl rfl
                      (by dsimp only [E2E.Dsl.E2EStateRepr.drvBase]; ev_dsimp; exact hPrins)
                      (by dsimp only [E2E.Dsl.E2EStateRepr.drvBase]; ev_dsimp; exact hOpks)
                  · exact especE2E_repr_guardOpkAvailableE hS nInst q
                · exact especE2E_repr_guardCorrOkE hS q
              · exact ofT rfl
              · exact ofT rfl
    · exact fun _ => trivial
    · exact fun _ _ => ofT rfl
  · omega

private def Kr1Short {ℓ : ℕ} {Pt : Type} (kr : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ∀ dk, kr = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) →
    DrKeyShort (ℓ := ℓ) (Pt := Pt) dk

private def Kr2Short {ℓ : ℕ} {Pt : Type} (kr : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ∀ sk, kr = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) →
    sk.length ≤ 32

private theorem especE2E_extractDrKey32E
    {krE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.keyIndRT}
    (hkr : OpFreeExpr (liftE2EExpr (Pt := Pt) krE) = true := by rfl)
    (hShort : Kr1Short (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) krE).eval ρ)) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.extractDrKey32E krE) ρ (fun _ => True) 300000 := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.extractDrKey32E]
  apply especE2E_le
  · apply especE2E_eCaseSum_opFree hkr (fun _ _ => ofT rfl); intro _ h1
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h2
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h3
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h4
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h5
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h6
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h7
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h8
    apply especE2E_eCaseSum_opFree rfl
    · intro dk hdk0
      ev_dsimp at h1 h2 h3 h4 h5 h6 h7 h8 hdk0
      have hdk := hShort dk (by rw [h1, h2, h3, h4, h5, h6, h7, h8, hdk0])
      apply especE2E_iteT
      · exact especE2E_andT
          (especE2E_andT
            (especE2E_eqNT (especE2E_pbytesLen32 (especE2E_opFree rfl hdk.1)) ofT)
            (especE2E_eqNT (especE2E_pbytesLen32 (especE2E_opFree rfl hdk.2.1)) ofT))
          (especE2E_eqNT (especE2E_pbytesLen32 (especE2E_opFree rfl hdk.2.2)) ofT)
      · exact especE2E_someT (especE2E_pairT
          (especE2E_pairT (especE2E_pbytesToBv256 (especE2E_opFree rfl hdk.1))
            (especE2E_pbytesToBv256 (especE2E_opFree rfl hdk.2.1)))
          (especE2E_pbytesToBv256 (especE2E_opFree rfl hdk.2.2)))
      · exact ofT rfl
    · exact fun _ _ => ofT rfl
  · omega

private theorem especE2E_extractSpkSk32E
    {krE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.keyIndRT}
    (hkr : OpFreeExpr (liftE2EExpr (Pt := Pt) krE) = true := by rfl)
    (hShort : Kr2Short (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) krE).eval ρ)) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.extractSpkSk32E krE) ρ (fun _ => True) 100000 := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.extractSpkSk32E]
  apply especE2E_le
  · apply especE2E_eCaseSum_opFree hkr (fun _ _ => ofT rfl); intro _ h1
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h2
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h3
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h4
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h5
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h6
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h7
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h8
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro _ h9
    apply especE2E_eCaseSum_opFree rfl (fun _ _ => ofT rfl); intro sk hsk0
    ev_dsimp at h1 h2 h3 h4 h5 h6 h7 h8 h9 hsk0
    have hsk := hShort sk (by rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, hsk0])
    apply especE2E_iteT
    · exact especE2E_eqNT (especE2E_pbytesLen32 (especE2E_opFree rfl hsk)) ofT
    · exact especE2E_someT (especE2E_pbytesToBv256 (especE2E_opFree rfl hsk))
    · exact ofT rfl
  · omega

end GuardE2E

private theorem especE2E_finishStartSpkGenE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (nInst q nSpk : ℕ) (hnInst : nInst ≤ q) (hnSpk : nSpk ≤ q)
    {Γ : List (Ty (e2eSig ℓ))}
    (bModeE : E2EExpr ℓ MP Γ (.opt .bool))
    (σE : E2EExpr ℓ MP Γ (e2eDrvStateTy S ℓ))
    (argsE : E2EExpr ℓ MP Γ (.prod (CryptoVerification.E2E.Costed.sidT S)
      (.prod CryptoVerification.E2E.Costed.keyIndRT
        (.prod CryptoVerification.E2E.Costed.keyIndRT CryptoVerification.E2E.Costed.BV256))))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hb : OpFreeExpr (liftE2EExpr (Pt := Pt) bModeE) = true)
    (hσ : OpFreeExpr (liftE2EExpr (Pt := Pt) σE) = true)
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) argsE) = true)
    (hPrins : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.1, e.2.length ≤ 32)
    (hBundles : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.1,
      e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568)
    (hOpks : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.1, e.2.length ≤ 32)
    (hSends : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.2,
      e.2.1.1.length ≤ 32 ∧ e.2.1.2.2.1.length ≤ 32 ∧
      (∀ opk ∈ e.2.1.2.2.2.2.1, opk.2.length ≤ 32) ∧ HdrShort (ℓ := ℓ) (Pt := Pt) e.2.2)
    (hInstHdr : ∀ d ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1,
      HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1)
    (hKr1 : Kr1Short (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) argsE).eval ρ).2.1)
    (hKr2 : Kr2Short (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) argsE).eval ρ).2.2.1) :
    ESpecE2E ℓ w MP hWin (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
      (E2E.Dsl.StartAndExtSmAux.finishStartSpkGenE nInst q nSpk q q bModeE σE argsE) ρ
      (fun _ => True) (400000 * q + 1550000000) := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.finishStartSpkGenE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hb, hσ, ha, Bool.and_self])
    apply especE2E_eCaseOpt_max
    · exact especE2E_start_bhE2EGuardE hS nInst q nSpk hnInst hnSpk rfl rfl
        hPrins hBundles hOpks hSends hInstHdr
    · exact fun _ => ofT rfl
    · intro gHit hgHit
      have hg32 := hgHit gHit rfl
      apply especE2E_eCaseOpt_max (Qe := fun _ => True)
      · dsimp only [E2E.Dsl.StartAndExtSmAux.finishStartSlotE]
        apply especE2E_eLet_opFree rfl
        apply especE2E_eCaseOpt_max (Qe := fun _ => True)
        · exact especE2E_extractDrKey32E rfl (by ev_dsimp; exact hKr1)
        · exact fun _ => ofT rfl
        · intro _ _
          apply especE2E_eCaseOpt_max (Qe := fun _ => True)
          · exact especE2E_extractSpkSk32E rfl (by ev_dsimp; exact hKr2)
          · exact fun _ => ofT rfl
          · intro _ _
            apply especE2E_eLet (Qx := fun _ => True)
            · exact especE2E_pairT
                (especE2E_pairT
                  (especE2E_idKeyOfPbytes (especE2E_opFree rfl (by dsimp only [hdrIkA]; ev_dsimp; exact hg32.1)))
                  (especE2E_idKeyOfPbytes (especE2E_opFree rfl (by dsimp only [bndIkB]; ev_dsimp; exact hg32.2))))
                ofT
            · intro _ _
              exact especE2E_someT (especE2E_pairT
                (especE2E_pairT ofT (especE2E_pairT ofT (especE2E_pairT ofT (especE2E_pairT ofT
                  (especE2E_pairT ofT (especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl) fun _ _ =>
                    especE2E_someT (especE2E_initFixedSpkGsE ℓ qep w n MP hWin hLaw hPtW hP hSpqr _ _ _ rfl rfl)))))))
                ofT)
      · exact fun _ => ofT rfl
      · exact fun _ _ => ofT (by
          simp only [E2E.Dsl.StartAndExtSmAux.drvSetInstsAndMetaE, E2E.Dsl.StartAndExtSmAux.drvBase, E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
            E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed, E2E.Dsl.StartAndExtSmAux.drvInsts, E2E.Dsl.StartAndExtSmAux.drvInstMeta,
            E2E.Dsl.StartAndExtSmAux.listSnocE, eLet, v, Ext.wk, liftE2EExpr, OpFreeExpr, Bool.and_self])
  · dynx_arith

private theorem cspec_pqxdhTestStepC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S) (q : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S))
    (sidE : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hst : OpFreeExpr (liftE2EExpr (Pt := Pt) stE) = true)
    (hsid : OpFreeExpr (liftE2EExpr (Pt := Pt) sidE) = true)
    (hSpkSk : ∀ b ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.1, b.2.1.length ≤ 32)
    (hSessDr : ∀ ie ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hRespDr : ∀ re ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.1 ∧
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.2.1) :
    CSpecE2E ℓ w MP hWin qcs
      (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepC (Pt := Pt) ℓ S MP.P MP.sp.C MP.sp.K
        MP.sp.decT MP.sp.encT (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q stE sidE)
      ρ (fun out => Kr1Short (ℓ := ℓ) (Pt := Pt) out.1 ∧ ∀ b ∈ out.2.2.2.1, b.2.1.length ≤ 32)
      (800000 * q + 10000) :=
  HaltedPrefixDynXKi.cspec_pqxdhTestStepC (hWin := hWin) hS q stE sidE ρ
    (qFree_of_opFree _ _ hst) (exprWork_eq_zero_of_opFree _ _ _ hst)
    (qFree_of_opFree _ _ hsid) (exprWork_eq_zero_of_opFree _ _ _ hsid)
    hSpkSk hSessDr hRespDr

private theorem cspec_pqxdhRevealSpkStepC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hS : SetupFits32 S) (q : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S))
    (uE : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hst : OpFreeExpr (liftE2EExpr (Pt := Pt) stE) = true)
    (hu : OpFreeExpr (liftE2EExpr (Pt := Pt) uE) = true)
    (hj : OpFreeExpr (liftE2EExpr (Pt := Pt) jE) = true)
    (hSpkSk : ∀ b ∈ ((liftE2EExpr (Pt := Pt) stE).eval ρ).2.2.1, b.2.1.length ≤ 32) :
    CSpecE2E ℓ w MP hWin qcs
      (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepC (Pt := Pt) ℓ S MP.P MP.sp.C
        MP.sp.K MP.sp.decT MP.sp.encT (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
        q stE uE jE)
      ρ (fun out => Kr2Short (ℓ := ℓ) (Pt := Pt) out.1) 30000 :=
  HaltedPrefixDynXKi.cspec_pqxdhRevealSpkStepC (hWin := hWin) hS q stE uE jE ρ
    (qFree_of_opFree _ _ hst) (exprWork_eq_zero_of_opFree _ _ _ hst)
    (qFree_of_opFree _ _ hu) (exprWork_eq_zero_of_opFree _ _ _ hu)
    (qFree_of_opFree _ _ hj) (exprWork_eq_zero_of_opFree _ _ _ hj)
    hSpkSk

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
  refine WSpec.mono (cspec_bind (Qa := fun p0 => p0 = (σHE.eval ρ, sidE.eval ρ))
    (Q := fun _ => True) (Bc := 0) (Bk := 1850000 * q + 24600000000)
    (cspec_ret (espec_qFree (B := 0) _ ρ (by simp [qFree, hqf_σ, hqf_sid]) rfl
      (by simp [qcs, exprWork, hwk_σ, hwk_sid])))
    fun p0 hp0 => ?_) (fun _ _ => trivial) (Nat.zero_add _).le
  subst hp0
  rw [reSampC_bind]
  refine WSpec.mono (cspec_bind (Qa := fun _ => True) (Q := fun _ => True)
    (Bc := 0 + (1850000 * q + 2000000000))
    (Bk := 22500000000) ?_ fun rOut _ => ?_) (fun _ _ => trivial) (by dynx_arith)
  · refine cspec_lift1Comp (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
      (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (localStartBodyClampedC (Pt := Pt) b_on qStart bm) _
      (Qa := fun v0 => v0 = ((σHE.eval ρ).1, sidE.eval ρ)) (Q := fun _ => True)
      (Ba := 0) (Bb := 1850000 * q + 2000000000)
      (espec_opFree _ _ rfl rfl) fun v0 hv0 => ?_
    subst hv0
    change CSpecE2E ℓ w MP hWin qcs (localStartBodyClampedC (Pt := Pt) b_on qStart bm)
      (.cons ((σHE.eval ρ).1, sidE.eval ρ) .nil) (fun _ => True) (1850000 * q + 2000000000)
    dsimp only [localStartBodyClampedC]
    apply cspecE2E_le
    · apply cspecE2E_caseOpt_max (Qe := fun _ => True)
      · exact especE2E_repr_prepStartSpkE hS nInst q nSpk hnInst hnSpk rfl rfl
          hs.2.mbPrins_short hs.2.mbBundles_short hs.2.mbOpks_short hs.2.insts_hdr_short
      · exact fun _ => retOF0
      · intro _ _
        apply cspecE2E_bind
        · exact cspec_pqxdhTestStepC S ℓ w MP hWin qcs hS q _ _ _ rfl rfl hSpkSk0 hSessDr0 hRespDr0
        · rintro _ ⟨hkr1, hSpkSk1⟩
          apply cspecE2E_ite_opFree (by
            simp only [Computational.Proofs.E2E.Dsl.M3Interfaces.krIsDrKeyRespE, Expr.v0,
              liftE2EExpr, OpFreeExpr, Bool.and_self])
          · intro _
            apply cspecE2E_bind
            · exact cspec_pqxdhRevealSpkStepC S ℓ w MP hWin qcs hS q _ _ _ _ rfl rfl rfl hSpkSk1
            · intro _ hkr2
              apply cspecE2E_bind
              · unfold CSpecE2E
                dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.sampleBv256C, liftSessionComp]
                refine cspec_reSamp_cast_sample _ _ _ _ _ _
                  (WSpec.mono (cspec_sample_noStbl
                    (I := e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
                    (E := modelE ℓ Pt (SessG ℓ)) (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
                    (A := fun g x y => qcs.A (.inl g) x y) (W := tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
                    (_root_.ReductionDsl.UniformSamplerTag.base _root_.ReductionDsl.AtomicBaseUnif.bv256)
                    (espec_opFree_true _ _ rfl)
                    (fun _ _ => ⟨by
                      dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, tightSiteD]; exact le_rfl,
                      fun _ _ => trivial⟩))
                    (fun _ _ => trivial) (Nat.zero_add _).le)
              · intro _ _
                apply cspecE2E_bind
                · dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.finishStartSpkC]
                  apply cspecE2E_ret
                  exact especE2E_finishStartSpkGenE S ℓ qep w n MP hWin hLaw hPtW hP hSpqr hS
                    nInst q nSpk hnInst hnSpk _ _ _ _ rfl
                    (by simp only [drvSetStE, liftE2EExpr, OpFreeExpr, Bool.and_self]) rfl
                    hs.2.mbPrins_short hs.2.mbBundles_short hs.2.mbOpks_short
                    hs.2.mbSends_short hs.2.insts_hdr_short hkr1 hkr2
                · intro _ _
                  apply cspecE2E_ret
                  apply especE2E_pairT ofT
                  apply especE2E_caseOpt_max (Qe := fun _ => True)
                  · exact especE2E_extractDrKey32E rfl hkr1
                  · exact fun _ => ofT rfl
                  · exact fun _ _ => ofT rfl
          · exact fun _ => retOF0 (by simp only [drvSetStE, liftE2EExpr, OpFreeExpr, Bool.and_self])
    · dynx_arith
  · refine cspec_ret (WSpec.mono (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
      (espec_opFree_true _ _ rfl)
      (espec_pair (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
        (espec_opFree_true _ _ rfl)
        (espec_caseOpt_opFree (Q := fun _ => True) (Bn := 0) (Bs := 22500000000) rfl
          (fun _ => espec_opFree_true _ _ rfl)
          fun _ _ => espec_caseOpt_opFree (Q := fun _ => True) (Bn := 0) (Bs := 22500000000) rfl
            (fun _ => espec_opFree_true _ _ rfl)
            fun _ _ => by
              dsimp only [snocAtomicE]
              refine WSpec.mono (espec_guardQ_binary (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
                (fun u v => .appendL (nInst + 1) u v)
                (fun u v => (u ++ v).take (nInst + 1)) rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                (espec_opFree_true _ _ rfl)
                (espec_cons (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
                  (espec_initKemFailSessionTrackE2EE ℓ qep w n MP hWin hLaw hPtW hP hSpqr
                    (.var .zero) _ rfl) (espec_opFree_true _ _ rfl) (fun _ _ _ _ => trivial))
                (fun _ _ _ _ => trivial)) (fun _ _ => trivial) (by omega))
        (fun _ _ _ _ => trivial)) (fun _ _ _ _ => trivial)) (fun _ _ => trivial) (by omega))

private theorem cspec_promoteSlotKHaltedC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (qSt : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (idxOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat))
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (ρ : Env Γ)
    (hk : OpFreeExpr kE = true := by rfl)
    (hi : OpFreeExpr idxOptE = true := by rfl)
    (hσ : OpFreeExpr σE = true := by rfl) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (promoteSlotKHaltedC qSt kE idxOptE σE))
      ρ (fun _ => True) 450000 := by
  dsimp only [promoteSlotKHaltedC]
  refine WSpec.mono (B := 0 + 450000) (Q := fun _ => True) ?_ (fun _ _ => trivial) (by omega)
  refine cspec_lift1Comp (a := .prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))
    (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
    (.pair kE (.pair idxOptE σE))
    (promoteSlotKC (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) qSt
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) ρ
    (Qa := fun _ => True) (Q := fun _ => True) (Ba := 0) (Bb := 450000)
    (espec_opFree_true _ ρ (by simp only [OpFreeExpr, hk, hi, hσ, Bool.and_self]))
    fun v0 _ => ?_
  change CSpecE2E (Γ := [.prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))]) ℓ w MP hWin qcs
    (promoteSlotKC (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) qSt
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) (.cons v0 .nil) (fun _ => True) 450000
  dsimp only [promoteSlotKC, promoteSlotKE]
  apply cspecE2E_ret
  apply especE2E_le
  · apply especE2E_eLet_opFree rfl
    apply especE2E_ite_opFree rfl
    · apply especE2E_eCaseOpt_opFree (opFree_listGetOptE qSt rfl rfl)
      · intro _
        exact especE2E_inrT (especE2E_pairT especE2E_defaultPrefixCtxE (especE2E_pairT ofT (ofT (by
          simp only [E2E.Dsl.StartAndExtSmAux.drvSetInstsAndPausedE, E2E.Dsl.StartAndExtSmAux.drvBase, E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
            E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed, E2E.Dsl.StartAndExtSmAux.drvInsts, E2E.Dsl.StartAndExtSmAux.drvInstMeta,
            E2E.Dsl.StartAndExtSmAux.drvSt, E2E.Dsl.StartAndExtSmAux.drvB, eLet, v, Ext.wk, liftE2EExpr, OpFreeExpr,
            Bool.and_self]))))
      · intro _ _
        exact ofT (by
          simp only [E2E.Dsl.StartAndExtSmAux.drvSetInstsAndPausedE, E2E.Dsl.StartAndExtSmAux.drvBase, E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
            E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed, E2E.Dsl.StartAndExtSmAux.drvInsts, E2E.Dsl.StartAndExtSmAux.drvInstMeta,
            E2E.Dsl.StartAndExtSmAux.drvSt, E2E.Dsl.StartAndExtSmAux.drvB, E2E.Dsl.StartAndExtSmAux.miSetGsE, E2E.Dsl.StartAndExtSmAux.miSid, E2E.Dsl.StartAndExtSmAux.miHdr,
            E2E.Dsl.StartAndExtSmAux.miIdA, E2E.Dsl.StartAndExtSmAux.miIdB, E2E.Dsl.StartAndExtSmAux.miSpkCoins, E2E.Dsl.StartAndExtSmAux.listSetE, eLet, v, Ext.wk,
            Expr.v0, Expr.v1, Expr.v2, liftE2EExpr, OpFreeExpr, Bool.and_self])
    · exact ofT rfl
  · omega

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
    exact hCS.2.trans (Nat.add_le_add (h1.trans (Nat.mul_le_mul_left 22000 hLB)) (by omega))
  dsimp only [c_ctl, subs0, prefixSubprogramsHalted, reSampC]
  refine WSpec.mono (cspec_bind (Q := fun _ => True) (Bc := 1850000 * q + 24600000000) (Bk := 450000)
    (cspec_localStartHaltedClampedC S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS b qStart true
      .v2 .v0 ρ_ctl rfl rfl rfl rfl hs) fun lsOut _ => ?_) (fun _ _ => trivial) (by omega)
  refine WSpec.mono (cspec_bind (Q := fun _ => True) (Bc := 450000) (Bk := 0)
    (cspec_let_opFree rfl (WSpec.mono (cspec_ite_opFree (Q := fun _ => True) (Bc := 450000) (Bd := 0) rfl
      (fun _ => cspec_promoteSlotKHaltedC S ℓ w MP hWin qcs nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) _)
      (fun _ => cspec_ret (espec_opFree_true _ _ rfl))) (fun _ _ => trivial) (by omega)))
    fun _ _ => WSpec.mono (cspec_caseSum_opFree (Q := fun _ => True) (Bl := 0) (Br := 0) rfl
      (fun _ _ => cspec_ret (espec_opFree_true _ _ rfl))
      (fun _ _ => cspec_ret (espec_opFree_true _ _ rfl))) (fun _ _ => trivial) (by omega))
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
    exact hCS.2.trans (Nat.add_le_add (h1.trans (Nat.mul_le_mul_left 22000 hLB)) (by omega))
  dsimp only [c_ctl, subs0, prefixSubprogramsHalted, reSampC]
  exact WSpec.mono (cspec_bind (Q := fun _ => True) (Bc := 1850000 * q + 24600000000) (Bk := 0)
    (cspec_localStartHaltedClampedC S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS b qStart false
      .v2 .v0 ρ_ctl rfl rfl rfl rfl hs)
    fun _ _ => cspec_ret (espec_opFree_true _ _ rfl)) (fun _ _ => trivial) (by omega)

end StartPureBounds

/-! ## §4. Stage-2 External Promoted-Session `extSmStepHaltedC` `CSpec` / `dynX` Bound -/

section ExtSmBounds

/-- Ciphertext byte-length extracted from a `smQT` value (`0` for `.tr`/`.ch`/`.cr`). -/
private def smQWireCipherLen {ℓ : ℕ} {Pt : Type} : (smQT (ℓ := ℓ) (Pt := Pt)).denote → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (_, c))) => c.length
  | .inr (.inr (.inr (.inl (_, c)))) => c.length
  | .inr (.inr (.inr (.inr _))) => 0

section ExtHelpers

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {S : Setup} {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

private theorem especE2E_bhE2EDrvInstCleanE (hS : SetupFits32 S) (qSt q : ℕ)
    {σE : E2EExpr ℓ MP Γ (e2eDrvStateTy S ℓ)} {kE : E2EExpr ℓ MP Γ .nat}
    (hσ : OpFreeExpr (liftE2EExpr (Pt := Pt) σE) = true := by rfl)
    (hk : OpFreeExpr (liftE2EExpr (Pt := Pt) kE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs (bhE2EDrvInstCleanE qSt q σE kE) ρ (fun _ => True) (20000 * q) := by
  dsimp only [bhE2EDrvInstCleanE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hσ, hk, Bool.and_self])
    apply especE2E_eCaseOpt_opFree (opFree_listGetOptE qSt rfl rfl) (fun _ => ofT rfl); intro _ _
    apply especE2E_eCaseOpt_opFree (opFree_listGetOptE qSt rfl rfl) (fun _ => ofT rfl); intro _ _
    apply especE2E_andT
    · exact ofT (by simp only [isSomeE, E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE, E2E.Dsl.StartAndExtSmAux.miSid,
        E2E.Dsl.StartAndExtSmAux.imIkACorr, eCaseSum, v, Ext.wk, liftE2EExpr, OpFreeExpr, Bool.and_self])
    · dsimp only [respNotRevealedE]
      apply especE2E_eLet_opFree rfl
      apply especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl); intro _ _
      apply especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl); intro _ _
      apply especE2E_ite_opFree rfl (ofT rfl)
      apply especE2E_notT
      apply especE2E_eAny_opFree q rfl (Bp := 20000); intro _ _
      apply especE2E_le
      · exact especE2E_andT (especE2E_finEq hS.1 ofT) (especE2E_finEq hS.2.1 ofT)
      · omega
  · omega

private theorem exprWork_castExpr_eq {S₀ : Sig} {O₀ : Ops S₀}
    {f : (o : O₀.Op) → (O₀.dom o).denote → ℕ}
    {Δ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O₀ Δ t₁) (ρ : Env Δ) :
    exprWork f (castExpr h e) ρ = exprWork f e ρ := by
  cases h; rfl

private theorem qFree_cast_op_pure {S₀ : Sig} {O₀ : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl O₀ T'} {Δ : List (Ty S₀)} {tD tC : Ty S₀} (o : O₀.Op) (ho : (tbl o).isSome = false)
    (hd : tD = O₀.dom o) (hc : O₀.cod o = tC) (a : Expr O₀ Δ tD) (ha : qFree tbl a = true) :
    qFree tbl (castExpr hc (.op o (castExpr hd a))) = true := by
  cases hd; cases hc; dsimp only [castExpr, qFree]; rw [ho, ha]; rfl

private theorem exprWork_liftE2E_finVal {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt}
    {hWin : RAMWordWindow w} {capS : ℕ} {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
    {S : Setup} (hS : S.N_id ≤ 2 ^ 32) {Δ : List (Ty (e2eSig ℓ))}
    (x : Fin S.N_id) (ρ0 : Env (liftCtx (Pt := Pt) Δ)) :
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) (e2ePureOp (.finVal S.N_id) (Expr.v0 (Γ := Δ))))
      (.cons x ρ0 : Env (liftCtx (Pt := Pt) (CryptoVerification.E2E.Costed.FinT S.N_id :: Δ))) ≤ 5000 := by
  have hfv := tightPureOpW_finVal_le ℓ Pt w hS x
  change 0 + tightPureOpW ℓ Pt w (.finVal S.N_id) x ≤ 5000
  omega

private theorem especE2E_corrTblE (hS : SetupFits32 S) (q : ℕ)
    {cE : E2EExpr ℓ MP Γ (.list (CryptoVerification.E2E.Costed.FinT S.N_id))}
    (hc : OpFreeExpr (liftE2EExpr (Pt := Pt) cE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs (corrTblE q cE) ρ (fun _ => True) (5000 * q) := by
  refine espec_qFree (B := 5000 * q) _ ρ
    (by
      dsimp only [corrTblE, Expr.v1, e2ePureOp, liftE2EExpr, qFree]
      rw [qFree_of_opFree _ _ hc]
      simp only [Bool.true_and, Bool.and_true]
      exact qFree_cast_op_pure (O₀ := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (liftE2EOp (Pt := Pt) (.inl (.finVal S.N_id))) rfl
        (liftE2EOp_dom (Pt := Pt) (.inl (.finVal S.N_id)))
        (liftE2EOp_cod (Pt := Pt) (.inl (.finVal S.N_id))).symm _ rfl)
    trivial ?_
  dsimp only [corrTblE, liftE2EExpr, exprWork]
  rw [exprWork_eq_zero_of_opFree _ _ _ hc]
  simp only [Nat.zero_add]
  refine (foldrX_le_const _ _ 5000 (fun x acc => ?_) _ _).trans
    ((Nat.mul_le_mul_right 5000 (List.length_take_le q _)).trans (by omega))
  have hfv := exprWork_liftE2E_finVal (hWin := hWin) (qcs := qcs) (Δ := .tbl .bool :: Γ) hS.1 x (.cons acc ρ)
  dsimp only [exprWork, Expr.v1, liftE2EExpr]
  omega

private theorem especE2E_bhE2EInstIkACorrE (hS : SetupFits32 S) (q : ℕ)
    {σE : E2EExpr ℓ MP Γ (e2eDrvStateTy S ℓ)} {dE : E2EExpr ℓ MP Γ (e2eModelInstTy S ℓ)}
    (hσ : OpFreeExpr (liftE2EExpr (Pt := Pt) σE) = true := by rfl)
    (hd : OpFreeExpr (liftE2EExpr (Pt := Pt) dE) = true := by rfl)
    (hPrins : ∀ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.1, e.2.length ≤ 32) :
    ESpecE2E ℓ w MP hWin qcs (bhE2EInstIkACorrE q q σE dE) ρ (fun _ => True) (20000 * q + 10000) := by
  dsimp only [bhE2EInstIkACorrE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hσ, hd, Bool.and_self])
    apply especE2E_eLet (Qx := fun _ => True)
    · exact especE2E_corrTblE hS q rfl
    · intro _ _
      apply especE2E_orE
      · apply especE2E_eCaseOpt_opFree
          (by simp only [E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE, E2E.Dsl.StartAndExtSmAux.miSid, eCaseSum, v, Ext.wk,
            liftE2EExpr, OpFreeExpr, Bool.and_self]) (fun _ => ofT rfl)
        intro _ _
        exact especE2E_tgetT ofT (especE2E_finVal hS.1 ofT)
      · apply especE2E_eAny_opFree q rfl (Bp := 10000); intro pe hpe
        apply especE2E_le
        · apply especE2E_andT
          · exact especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
              (especE2E_opFree rfl (by ev_dsimp; exact hPrins pe (List.mem_of_mem_take hpe))) ofT
          · exact especE2E_tgetT ofT (especE2E_finVal hS.1 ofT)
        · omega
  · omega

private theorem especE2E_hdrEqE
    {a b : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.hdrT}
    (ha : OpFreeExpr (liftE2EExpr (Pt := Pt) a) = true := by rfl)
    (hb : OpFreeExpr (liftE2EExpr (Pt := Pt) b) = true := by rfl)
    (hShort : HdrShort (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) b).eval ρ)) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.hdrEqE a b) ρ (fun _ => True) 40000 := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.hdrEqE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, ha, hb, Bool.and_self])
    apply especE2E_andT
    · apply especE2E_andT
      · exact especE2E_pbytesEq_pair_right 32 32 (cap := 32) (by decide) ofT
          (especE2E_opFree rfl (by dsimp only [hdrIkA]; ev_dsimp; exact hShort.1))
      · exact especE2E_pbytesEq_pair_right 32 32 (cap := 32) (by decide) ofT
          (especE2E_opFree rfl (by dsimp only [hdrEkA]; ev_dsimp; exact hShort.2.1))
    · apply especE2E_andT
      · apply especE2E_andT
        · exact especE2E_pu32Eq ofT
        · dsimp only [E2E.Dsl.StartAndExtSmAux.optPu32EqE]
          apply especE2E_eLet_opFree rfl
          apply especE2E_eCaseOpt_opFree rfl
          · exact fun _ => especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl) (fun _ _ => ofT rfl)
          · exact fun _ _ => especE2E_eCaseOpt_opFree rfl (fun _ => ofT rfl) (fun _ _ => especE2E_pu32Eq ofT)
      · apply especE2E_andT
        · exact especE2E_pu32Eq ofT
        · exact especE2E_pbytesEq_pair_right 1568 1568 (cap := 1568) (by decide) ofT
            (especE2E_opFree rfl (by dsimp only [hdrKemCt]; ev_dsimp; exact hShort.2.2))
  · omega

private theorem especE2E_bhInitRegIdE (hS : SetupFits32 S)
    {sE : E2EExpr ℓ MP Γ (CryptoVerification.E2E.Costed.sidT S)}
    (hs : OpFreeExpr (liftE2EExpr (Pt := Pt) sE) = true := by rfl) :
    ESpecE2E ℓ w MP hWin qcs (E2E.Dsl.StartAndExtSmAux.bhInitRegIdE sE) ρ (fun _ => True) 15000 := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.bhInitRegIdE]
  apply especE2E_le
  · apply especE2E_eCaseOpt_opFree
      (by simp only [E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE, eCaseSum, v, Ext.wk,
        liftE2EExpr, OpFreeExpr, hs, Bool.and_self])
    · exact fun _ => especE2E_u32Lit 0#32
    · exact fun _ _ => especE2E_u32OfNat
        (especE2E_mono (especE2E_finVal hS.1 (ofT rfl)) (fun _ h => lt_trans h (by decide : 2 ^ 32 < 2 ^ 64)) le_rfl)
  · omega

private def FiltPost {ℓ : ℕ} {Pt : Type} (sqv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (optSq' : Option (smQT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ∀ sq' ∈ optSq',
    sq' = sqv ∨
    (∃ b c', sq' = .inr (.inr (.inl (b, c'))) ∧ c'.length ≤ smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv) ∨
    (∃ b c', sq' = .inr (.inr (.inr (.inl (b, c')))) ∧ c'.length ≤ smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv)

private theorem especE2E_filterSmQueryE (hS : SetupFits32 S)
    {dE : E2EExpr ℓ MP Γ (e2eModelInstTy S ℓ)}
    {imE : E2EExpr ℓ MP Γ (e2eInstMetaTy S ℓ)}
    {sqE : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.smQT}
    {sqv : (smQT (ℓ := ℓ) (Pt := Pt)).denote}
    (hd : OpFreeExpr (liftE2EExpr (Pt := Pt) dE) = true)
    (him : OpFreeExpr (liftE2EExpr (Pt := Pt) imE) = true)
    (hsq : OpFreeExpr (liftE2EExpr (Pt := Pt) sqE) = true)
    (hsqv : (liftE2EExpr (Pt := Pt) sqE).eval ρ = sqv)
    (hHdr : HdrShort (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) dE).eval ρ).2.1) :
    ESpecE2E ℓ w MP hWin qcs (filterSmQueryE dE imE sqE) ρ
      (FiltPost (ℓ := ℓ) (Pt := Pt) sqv)
      (40 * smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv + 200000) := by
  let cLen := smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv
  dsimp only [filterSmQueryE]
  apply especE2E_le
  · apply especE2E_eLet_opFree (by simp only [liftE2EExpr, OpFreeExpr, hd, him, hsq, Bool.and_self])
    apply especE2E_eCaseSum_opFree rfl
    · exact fun _ _ => especE2E_opFree rfl (fun _ h => by ev_dsimp at h; cases h; exact Or.inl hsqv)
    · intro _ h1; apply especE2E_eCaseSum_opFree rfl
      · exact fun _ _ => especE2E_opFree rfl (fun _ h => by ev_dsimp at h; cases h; exact Or.inl hsqv)
      · intro _ h2; apply especE2E_eCaseSum_opFree rfl
        · intro dl hdl
          ev_dsimp at h1 h2 hdl
          have hsqEq : sqv = .inr (.inr (.inl dl)) := by rw [← hsqv, h1, h2, hdl]
          have hLen : cLen = dl.2.length := by dsimp only [cLen]; rw [hsqEq]; rfl
          dsimp only [filterDeliverE]
          apply especE2E_eLet_opFree rfl
          apply especE2E_ite_opFree rfl
          · apply especE2E_ite_opFree rfl
            · apply especE2E_optMapE (Qe := fun o => ∀ inner ∈ o, inner.length ≤ cLen)
              · refine especE2E_partneredInnerBytes (qcs := qcs) (hWin := hWin) (Ba := 0 + (15000 + (0 + 0))) (n := cLen) ?_ ?_
                · refine especE2E_pair4_snd (qcs := qcs) (hWin := hWin)
                    (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q₃ := fun _ => True)
                    (Q₄ := fun (c : Bytes) => c.length = cLen) ?_ ?_ ?_ ?_ ?_
                  · exact ofT rfl
                  · exact especE2E_bhInitRegIdE hS rfl
                  · exact ofT rfl
                  · apply especE2E_opFree
                    · rfl
                    · ev_dsimp; exact hLen.symm
                  · exact fun _ h => h
                · exact fun _ h => h
              · exact fun _ _ h => nomatch h
              · exact fun inner hin => especE2E_opFree rfl fun _ h => by
                  dsimp only [mkDeliverSmQE] at h; ev_dsimp at h; cases h
                  exact Or.inr (Or.inl ⟨true, inner, rfl, hin inner rfl⟩)
            · apply especE2E_eCaseOpt_max (Qe := fun o => ∀ p ∈ o, p.2.2.length ≤ cLen)
              · refine especE2E_parsePreKeyWire (qcs := qcs) (hWin := hWin) (n := cLen) ?_ ?_ ?_
                · rfl
                · ev_dsimp; exact hLen.symm
                · exact fun _ h => h
              · exact fun _ => especE2E_opFree rfl fun _ h => by
                  dsimp only [mkDeliverSmQE] at h; ev_dsimp at h; cases h
                  exact Or.inr (Or.inl ⟨true, dl.2, rfl, hLen ▸ le_rfl⟩)
              · intro parsed hparsed
                apply especE2E_ite
                · exact especE2E_hdrEqE rfl rfl (by dsimp only [E2E.Dsl.StartAndExtSmAux.miHdr]; ev_dsimp; exact hHdr)
                · exact fun _ => especE2E_opFree rfl fun _ h => by
                    dsimp only [mkDeliverSmQE] at h; ev_dsimp at h; cases h
                    exact Or.inr (Or.inl ⟨true, parsed.2.2, rfl, hparsed parsed rfl⟩)
                · exact fun _ => especE2E_opFree rfl fun _ h => nomatch h
          · apply especE2E_ite
            · dsimp only [isSomeE]
              apply especE2E_caseOpt_max (Qe := fun o => ∀ p ∈ o, p.2.2.length ≤ cLen)
              · refine especE2E_parsePreKeyWire (qcs := qcs) (hWin := hWin) (n := cLen) ?_ ?_ ?_
                · rfl
                · ev_dsimp; exact hLen.symm
                · exact fun _ h => h
              · exact fun _ => ofT rfl
              · exact fun _ _ => ofT rfl
            · exact fun _ => especE2E_opFree rfl fun _ h => nomatch h
            · exact fun _ => especE2E_opFree rfl fun _ h => by
                dsimp only [mkDeliverSmQE] at h; ev_dsimp at h; cases h
                exact Or.inr (Or.inl ⟨false, dl.2, rfl, hLen ▸ le_rfl⟩)
        · intro _ h3; apply especE2E_eCaseSum_opFree rfl
          · intro ij hij
            ev_dsimp at h1 h2 h3 hij
            have hsqEq : sqv = .inr (.inr (.inr (.inl ij))) := by rw [← hsqv, h1, h2, h3, hij]
            have hLen : cLen = ij.2.length := by dsimp only [cLen]; rw [hsqEq]; rfl
            dsimp only [filterInjectE]
            apply especE2E_eLet_opFree rfl
            apply especE2E_ite_opFree rfl
            · apply especE2E_ite_opFree rfl (especE2E_opFree rfl fun _ h => nomatch h)
              apply especE2E_eCaseOpt_max (Qe := fun o => ∀ p ∈ o, p.2.2.length ≤ cLen)
              · refine especE2E_parsePreKeyWire (qcs := qcs) (hWin := hWin) (n := cLen) ?_ ?_ ?_
                · rfl
                · ev_dsimp; exact hLen.symm
                · exact fun _ h => h
              · exact fun _ => especE2E_opFree rfl fun _ h => by
                  dsimp only [mkInjectSmQE] at h; ev_dsimp at h; cases h
                  exact Or.inr (Or.inr ⟨true, ij.2, rfl, hLen ▸ le_rfl⟩)
              · intro parsed hparsed
                apply especE2E_ite
                · exact especE2E_andT
                    (especE2E_hdrEqE rfl rfl (by dsimp only [E2E.Dsl.StartAndExtSmAux.miHdr]; ev_dsimp; exact hHdr))
                    (especE2E_checkShortCiphertext rfl)
                · exact fun _ => especE2E_opFree rfl fun _ h => by
                    dsimp only [mkInjectSmQE] at h; ev_dsimp at h; cases h
                    exact Or.inr (Or.inr ⟨true, parsed.2.2, rfl, hparsed parsed rfl⟩)
                · exact fun _ => especE2E_opFree rfl fun _ h => nomatch h
            · apply especE2E_ite
              · dsimp only [isSomeE]
                apply especE2E_caseOpt_max (Qe := fun o => ∀ p ∈ o, p.2.2.length ≤ cLen)
                · refine especE2E_parsePreKeyWire (qcs := qcs) (hWin := hWin) (n := cLen) ?_ ?_ ?_
                  · rfl
                  · ev_dsimp; exact hLen.symm
                  · exact fun _ h => h
                · exact fun _ => ofT rfl
                · exact fun _ _ => ofT rfl
              · exact fun _ => especE2E_opFree rfl fun _ h => nomatch h
              · exact fun _ => especE2E_opFree rfl fun _ h => by
                  dsimp only [mkInjectSmQE] at h; ev_dsimp at h; cases h
                  exact Or.inr (Or.inr ⟨false, ij.2, rfl, hLen ▸ le_rfl⟩)
          · exact fun _ _ => especE2E_opFree rfl (fun _ h => by ev_dsimp at h; cases h; exact Or.inl hsqv)
  · change _ ≤ 40 * cLen + 200000; dynx_arith

end ExtHelpers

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
    simp only [List.length_cons, List.length_append]; omega
  have hiPos : 1 ≤ (BitCodec.encode i).length := by
    rw [Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length i]; omega
  refine ⟨by omega, ?_⟩
  rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · simp [smQenc, smQWireCipherLen]
  · simp [smQenc, smQWireCipherLen]
  · have hdl : (BitCodec.encode (.inl (.inl (.inr (p, c))) : (SessG ℓ).Domain)).length =
        3 + (BitCodec.encode p).length + (9 * c.length + 1) := by
      change ([false, false, true] ++ (BitCodec.encode p ++ BitCodec.encode c)).length = _
      simp only [List.length_cons, List.length_nil, List.length_append, encode_bytes_bv8_len]; omega
    dsimp only [smQenc, smQWireCipherLen]; omega
  · have hij : (BitCodec.encode (.inl (.inr (p, c)) : (SessG ℓ).Domain)).length =
        2 + (BitCodec.encode p).length + (9 * c.length + 1) := by
      change ([false, true] ++ (BitCodec.encode p ++ BitCodec.encode c)).length = _
      simp only [List.length_cons, List.length_nil, List.length_append, encode_bytes_bv8_len]; omega
    dsimp only [smQenc, smQWireCipherLen]; omega
  · simp [smQenc, smQWireCipherLen]

private theorem smQWireCipherLen_smQenc {ℓ : ℕ} {Pt : Type} (sq : (SessG ℓ).Domain) :
    smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sq) =
      smQWireCipherLen (ℓ := ℓ) (Pt := Unit) (smQenc sq) := by
  rcases sq with (((_ | _) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;> rfl

private theorem reSampC_castComp {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    {Δ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I Δ t₁) :
    reSampC f (castComp h c) = castComp h (reSampC f c) := by
  cases h; rfl

private theorem cspec_castComp_true {S₀ : Sig} {O₀ : Ops S₀} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S₀ T} {E : Computational.Proofs.ReductionDsl.OpQuery.TEmbed T T'}
    {tbl : OpQTbl O₀ T'}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred
      (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I E tbl (noStbl I))}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O₀
      (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I E tbl (noStbl I))}
    {Δ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I Δ t₁) (ρ : Env Δ) {B : ℕ}
    (hc : CSpec I E tbl (noStbl I) A W c ρ (fun _ => True) B) :
    CSpec I E tbl (noStbl I) A W (castComp h c) ρ (fun _ => True) B := by
  cases h; exact hc

private theorem cspecE2E_forwardExtSmC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))} (sq'E : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.smQT)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hsq' : OpFreeExpr (liftE2EExpr (Pt := Pt) sq'E) = true)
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
    CSpecE2E ℓ w MP hWin qcs (forwardExtSmC sq'E) ρ (fun _ => True)
      (382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 10 * w + 3000) := by
  intro qcs nIO cLen
  let Bq := 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 10 * w + 3000
  have hArm : ∀ (gS : E2ESessionTag) {Δ : List (Ty (e2eSig ℓ))} {tR : Ty (e2eSig ℓ)}
      (x : (liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).dom gS)).denote)
      (σ0 : Env (liftCtx (Pt := Pt) Δ))
      (k : Var ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).cod gS ::
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).dom gS :: Δ)
          ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).cod gS) →
        E2EComp ℓ MP ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).cod gS ::
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).dom gS :: Δ) tR)
      (hk : ∀ r, CSpecE2E ℓ w MP hWin qcs (k .zero) (.cons r (.cons x σ0)) (fun _ => True) 0)
      (y : ((e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)).dom (liftSessionTag gS)).denote) (hy : HEq x y)
      (hEncB : 98 * (BitCodec.encode (⟨.inl (.inr (.inr (liftSessionTag gS))), y⟩ :
        Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
          ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length ≤
        max (98 * nIO) (882 * cLen + 1000)),
      CSpecE2E (Γ := (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).dom gS :: Δ)
        ℓ w MP hWin qcs
        (bindV (.query (I := CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) gS
          (v (Var.zero : Var ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).dom gS :: Δ) _))) k)
        (.cons x σ0) (fun _ => True) Bq := by
    intro gS Δ tR x σ0 k hk y hy hEncB
    refine WSpec.mono (cspecE2E_bindV (Qa := fun _ => True) (Bc := Bq) (Bk := 0) ?_ fun r _ => hk r)
      (fun _ _ => trivial) (Nat.add_zero Bq).le
    unfold CSpecE2E
    dsimp only [v, Ext.wk, liftSessionComp]
    rw [reSampC_castComp]
    refine cspec_castComp_true _ _ _ ?_
    dsimp only [reSampC, liftE2EExpr, liftVar]
    have hD : liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).dom gS) =
        (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)).dom (liftSessionTag gS) := by
      cases gS <;> rfl
    let argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).dom gS) :: liftCtx (Pt := Pt) Δ)
        ((e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)).dom (liftSessionTag gS)) :=
      castExpr hD (.var .zero)
    refine WSpec.mono (B := 0 + Bq) (Q := fun _ => True) ?_ (fun _ _ => trivial) (Nat.zero_add Bq).le
    refine cspec_query (I := e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (liftSessionTag gS)
      (Qe := fun v => v = argE.eval (.cons x σ0))
      (Q := fun _ => True) (Be := 0) (Bq := Bq) ?_ fun v hv => ⟨?_, fun _ _ => trivial⟩
    · exact espec_qFree (B := 0) _ _ (qFree_castExpr _ _ _) rfl
        (exprWork_castExpr_eq hD (.var .zero) (.cons x σ0)).le
    · subst hv
      have hXQ := prefixLiftQueryCode_XQ_sess_tight_le ℓ w (9 * ℓ + 2 ^ 23) nIO Pt MP
        (hwPos hWin) (hwFour hWin) (liftSessionTag gS) (argE.eval (.cons x σ0))
      have hEqL := castExpr_var_zero_arg MP hWin (liftSessionTag gS) hD x σ0 y hy
      dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl,
        AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl,
        tightSiteD, qcs, nIO, prefixLiftQueryCodecSpecInst, Bq, argE] at hXQ ⊢
      omega
  dsimp only [forwardExtSmC]
  apply cspecE2E_le
  · apply cspecE2E_caseSumV_opFree hsq'
    · intro tr htr
      refine hArm .tr tr ρ _ (fun _ => retOF0) tr HEq.rfl ?_
      rcases hOrigOrSub with hEq | ⟨_, _, hEq, _⟩ | ⟨_, _, hEq, _⟩
      · rw [htr] at hEq
        rcases sqOrig with (((⟨p0, m0, r0⟩ | _) | _) | _) | _
        · dsimp only [smQenc] at hEq; injection hEq with hEq
          have h1 : (BitCodec.encode (⟨.inl (.inr (.inr .tr)), tr⟩ :
              Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
                ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length =
              (BitCodec.encode (.inl (.inl (.inl (.inl (p0, m0, r0)))) : (SessG ℓ).Domain)).length + 1 := by
            rw [hEq]; change (true :: ([false, false, false, false] ++
              (BitCodec.encode (_root_.ReductionDsl.boolToParty (CryptoVerification.E2E.Costed.partyToBool p0)) ++
                (BitCodec.encode m0 ++ BitCodec.encode r0)))).length = _
            have hp : _root_.ReductionDsl.boolToParty (CryptoVerification.E2E.Costed.partyToBool p0) = p0 := by
              cases p0 <;> rfl
            rw [hp]; rfl
          dsimp only [liftSessionTag]; rw [h1]; exact (Nat.mul_le_mul_left 98 hSqLen).trans (Nat.le_max_left _ _)
        all_goals { dsimp only [smQenc] at hEq; cases hEq }
      · rw [htr] at hEq; nomatch hEq
      · rw [htr] at hEq; nomatch hEq
    · intro s1 hs1
      apply cspecE2E_caseSumV_opFree rfl
      · intro ch hch; ev_dsimp at hch; subst hch
        refine hArm .ch ch _ _ (fun _ => retOF0) ch HEq.rfl ?_
        rcases hOrigOrSub with hEq | ⟨_, _, hEq, _⟩ | ⟨_, _, hEq, _⟩
        · rw [hs1] at hEq
          rcases sqOrig with (((_ | ⟨p0, m0, m1, r0⟩) | _) | _) | _
          · dsimp only [smQenc] at hEq; cases hEq
          · dsimp only [smQenc] at hEq; injection hEq with hEq; injection hEq with hEq
            have h1 : (BitCodec.encode (⟨.inl (.inr (.inr .ch)), ch⟩ :
                Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
                  ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length =
                (BitCodec.encode (.inl (.inl (.inl (.inr (p0, m0, m1, r0)))) : (SessG ℓ).Domain)).length + 1 := by
              rw [hEq]; change (true :: ([false, false, false, true] ++
                (BitCodec.encode (_root_.ReductionDsl.boolToParty (CryptoVerification.E2E.Costed.partyToBool p0)) ++
                  (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r0))))).length = _
              have hp : _root_.ReductionDsl.boolToParty (CryptoVerification.E2E.Costed.partyToBool p0) = p0 := by
                cases p0 <;> rfl
              rw [hp]; rfl
            dsimp only [liftSessionTag]; rw [h1]; exact (Nat.mul_le_mul_left 98 hSqLen).trans (Nat.le_max_left _ _)
          all_goals { dsimp only [smQenc] at hEq; cases hEq }
        · rw [hs1] at hEq; nomatch hEq
        · rw [hs1] at hEq; nomatch hEq
      · intro s2 hs2; ev_dsimp at hs2; subst hs2
        apply cspecE2E_caseSumV_opFree rfl
        · intro dl hdl; ev_dsimp at hdl; subst hdl
          refine hArm .dl dl _ _ (fun _ => retOF0) dl HEq.rfl ?_
          have hDlC : dl.2.length ≤ cLen := by
            rcases hOrigOrSub with hEq | ⟨_, _, hEq, hc'⟩ | ⟨_, _, hEq, _⟩
            · rw [hs1] at hEq
              rcases sqOrig with (((_ | _) | ⟨_, _⟩) | _) | _
              · dsimp only [smQenc] at hEq; cases hEq
              · dsimp only [smQenc] at hEq; cases hEq
              · dsimp only [smQenc] at hEq
                injection hEq with hEq; injection hEq with hEq; injection hEq with hEq; rw [hEq]; exact le_rfl
              · dsimp only [smQenc] at hEq; injection hEq with hEq; injection hEq with hEq; cases hEq
              · dsimp only [smQenc] at hEq; injection hEq with hEq; injection hEq with hEq; cases hEq
            · rw [hs1] at hEq
              injection hEq with hEq; injection hEq with hEq; injection hEq with hEq; rw [hEq]; exact hc'
            · rw [hs1] at hEq; nomatch hEq
          have h1 : (BitCodec.encode (⟨.inl (.inr (.inr .dl)), dl⟩ :
              Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
                ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length = 9 * dl.2.length + 6 := by
            change (true :: ([false, false, true] ++
              (BitCodec.encode (_root_.ReductionDsl.boolToParty dl.1) ++ BitCodec.encode dl.2))).length = _
            have hbl := encode_bytes_bv8_len dl.2
            simp only [List.length_cons, List.length_nil, List.length_append, encode_party_len]; omega
          dsimp only [liftSessionTag]; rw [h1]; exact le_trans (by omega) (Nat.le_max_right _ _)
        · intro s3 hs3; ev_dsimp at hs3; subst hs3
          apply cspecE2E_caseSumV_opFree rfl
          · intro ij hij; ev_dsimp at hij; subst hij
            refine hArm .ij ij _ _ (fun _ => retOF0) ij HEq.rfl ?_
            have hIjC : ij.2.length ≤ cLen := by
              rcases hOrigOrSub with hEq | ⟨_, _, hEq, _⟩ | ⟨_, _, hEq, hc'⟩
              · rw [hs1] at hEq
                rcases sqOrig with (((_ | _) | _) | ⟨_, _⟩) | _
                · dsimp only [smQenc] at hEq; cases hEq
                · dsimp only [smQenc] at hEq; cases hEq
                · dsimp only [smQenc] at hEq; injection hEq with hEq; injection hEq with hEq; cases hEq
                · dsimp only [smQenc] at hEq
                  injection hEq with hEq; injection hEq with hEq; injection hEq with hEq
                  injection hEq with hEq; rw [hEq]; exact le_rfl
                · dsimp only [smQenc] at hEq
                  injection hEq with hEq; injection hEq with hEq; injection hEq with hEq; cases hEq
              · rw [hs1] at hEq; nomatch hEq
              · rw [hs1] at hEq
                injection hEq with hEq; injection hEq with hEq; injection hEq with hEq
                injection hEq with hEq; rw [hEq]; exact hc'
            have h1 : (BitCodec.encode (⟨.inl (.inr (.inr .ij)), ij⟩ :
                Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
                  ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length = 9 * ij.2.length + 5 := by
              change (true :: ([false, true] ++
                (BitCodec.encode (_root_.ReductionDsl.boolToParty ij.1) ++ BitCodec.encode ij.2))).length = _
              have hbl := encode_bytes_bv8_len ij.2
              simp only [List.length_cons, List.length_nil, List.length_append, encode_party_len]; omega
            dsimp only [liftSessionTag]; rw [h1]; exact le_trans (by omega) (Nat.le_max_right _ _)
          · intro cr hcr; ev_dsimp at hcr; subst hcr
            refine hArm .cr cr _ _ (fun _ => retOF0) cr HEq.rfl ?_
            have h1 : (BitCodec.encode (⟨.inl (.inr (.inr .cr)), cr⟩ :
                Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
                  ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length ≤ 10 := by
              change (true :: (true :: BitCodec.encode (_root_.ReductionDsl.boolToParty cr))).length ≤ 10
              simp only [List.length_cons, encode_party_len]; omega
            dsimp only [liftSessionTag]
            exact le_trans (Nat.mul_le_mul_left 98 h1) (le_trans (by omega) (Nat.le_max_right _ _))
  · simp only [Nat.max_self]; exact le_rfl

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
    have h3 : 40 * cLen + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 300000 ≤ 485 * nIO := by
      omega
    have hsum : B_ext = 60000 * q + (40 * cLen + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 300000) := by
      dsimp only [B_ext]; omega
    rw [hsum] at hCS
    exact hCS.2.trans (Nat.add_le_add (h1.trans (Nat.mul_le_mul_left 22000 hLB)) h3)
  dsimp only [c_ext, subs0, prefixSubprogramsHalted, extSmStepHaltedC]
  rw [reSampC_bind]
  refine WSpec.mono (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := 0 + B_ext) (Bk := 0) ?_
    fun _ _ => cspec_ret (espec_opFree_true _ _ rfl)) (fun _ _ => trivial) (by rw [Nat.zero_add, Nat.add_zero])
  refine cspec_lift1Comp (a := .prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT))
    (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
    (.pair (.nat (min k nInst)) (.pair (.fst .v1) (.snd .v0)))
    (extSmStepC nInst q q (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) ρ_sm
    (Qa := fun v0 => v0 = (min k nInst, (s.1, smQenc sq))) (Q := fun _ => True)
    (Ba := 0) (Bb := B_ext) (espec_opFree _ ρ_sm rfl rfl) fun v0 hv0 => ?_
  subst hv0
  change CSpecE2E (Γ := [.prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)])
    ℓ w MP hWin qcs
    (extSmStepC nInst q q (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
    (.cons (min k nInst, (s.1, smQenc sq)) .nil) (fun _ => True) B_ext
  dsimp only [extSmStepC]
  apply cspecE2E_le
  · apply cspecE2E_letV_opFree rfl
    apply cspecE2E_ite_max
    · exact especE2E_notT (especE2E_bhE2EDrvInstCleanE hS nInst q rfl rfl)
    · exact fun _ => retOF0
    · intro _
      apply cspecE2E_caseOptV_opFree (opFree_listGetOptE nInst rfl rfl) (fun _ => retOF0)
      intro d0 hd0
      have hdHdr : HdrShort (ℓ := ℓ) (Pt := Pt) d0.2.1 :=
        hs.2.insts_hdr_short d0 (eval_listGetOptE_mem nInst _ _ hd0)
      apply cspecE2E_caseOptV_opFree (opFree_listGetOptE nInst rfl rfl) (fun _ => retOF0)
      intro _ _
      apply cspecE2E_ite_max
      · exact especE2E_andT
          (ofT (by simp only [E2E.Dsl.StartAndExtSmAux.imBobAccepted, isBobRecvSmQE, eCaseSum, v, Ext.wk,
            liftE2EExpr, OpFreeExpr, Bool.and_self]))
          (especE2E_bhE2EInstIkACorrE hS q rfl rfl hs.2.mbPrins_short)
      · exact fun _ => retOF0 (by
          simp only [E2E.Dsl.StartAndExtSmAux.drvSetInstMetaE, E2E.Dsl.StartAndExtSmAux.drvBase, E2E.Dsl.StartAndExtSmAux.drvCorrPrins,
            E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed, E2E.Dsl.StartAndExtSmAux.drvInsts, E2E.Dsl.StartAndExtSmAux.drvInstMeta,
            E2E.Dsl.StartAndExtSmAux.listSetE, eLet, v, Ext.wk, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr,
            OpFreeExpr, Bool.and_self])
      · intro _
        apply cspecE2E_caseOptV_max (Qe := FiltPost (ℓ := ℓ) (Pt := Pt) (smQenc sq))
        · refine especE2E_filterSmQueryE hS ?_ ?_ ?_ ?_ ?_
          · rfl
          · rfl
          · rfl
          · rfl
          · exact hdHdr
        · exact fun _ => retOF0
        · intro sq' hsq'
          apply cspecE2E_bindV (Qa := fun _ => True)
          · exact cspecE2E_forwardExtSmC ℓ qep w n MP hWin hLaw hPtW hP hSpqr (.var .zero) _ rfl
              sq hSqLen (hsq' sq' rfl)
          · intro _ _
            apply cspecE2E_ret
            apply especE2E_pairT ofT
            apply especE2E_drvSetInstMetaE rfl
            apply especE2E_listSetE nInst rfl rfl
            apply especE2E_ite_opFree
              (by simp only [E2E.Dsl.StartAndExtSmAux.imBobAccepted, isBobAcceptSmRE, isBobRecvSmQE, eCaseOpt,
                eCaseSum, v, Ext.wk, liftE2EExpr, OpFreeExpr, Bool.and_self])
            · exact especE2E_pairT ofT (especE2E_pairT
                (especE2E_bhE2EInstIkACorrE hS q rfl rfl hs.2.mbPrins_short) ofT)
            · exact ofT rfl
  · have hnInst : nInst ≤ q := (min_le_right _ _).trans (min_le_left _ _)
    clear hnIO_min e28 hSqLen hcLen9
    dsimp only [B_ext, nIO, cLen]
    simp only [Nat.zero_add, Nat.add_zero, Nat.zero_max, Nat.max_zero]
    generalize max (98 * sessionIOBound ℓ qep n) (882 * smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sq) + 1000) = M
    omega

end ExtSmBounds

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXStartExt
