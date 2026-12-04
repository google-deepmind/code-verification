/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryCost  -- proof-setup: allow-public-import liftRed_totalCost_le_add/ovC appear in pureToSessOps cost bounds
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import reSampI/reSampR/unifSampR/atomicBaseRand appear in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompileSess  -- proof-setup: allow-public-import WireBijIso/LiftCompileJ/OpQuerySessBij/HeadlineRAM appear in public signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEq appears in public ReSamp theorem signatures
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.WordRAM.Form1.ModelRunSim

/-!
# Lift-and-compile onto Session wires with `ptStbl`, `noStbl` (`atomicPureOps`), and 1-stage `runCoin`

Untrusted, proofs only. Provides the three single-stage lift-and-compile bridges needed by the
Session SPK cone (`spkLeakRed`, `spkLeakRedU`, `hop2PrgRedK`, `hop2PrfRedK`) and outer coin
distinguishers (`epoch0Red`, `uniformStartRed`):

1. **Zero-overhead `Ops.inl` and `atomicPureOps → atomicSessionOps` embedding** (`inlOpsRed`,
   `pureToSessOps`), with `liftRed_pureToSessOps_totalCost_le` proving that lifting a pure-ops
   reduction under `sessTbl` adds **zero** `totalCost` overhead (`ovC = 0`).
2. **Assumption target (`unifSpec + W`) with `sessTblL` + `ptStbl`** (`sessPtIface`,
   `sessPtWireBij`, `ansOK_sessPt_simAdv`, `advRedOK_sessPtCompileB`, `runAdv_sessPtCompileB_sim`),
   routing `.sample (.base .pt)` on `atomicSamplers ℓ Pt` to `⟨.samplePt, ()⟩` in
   `sessPrimSpec ℓ Pt` so `RAMMacros.none` obligations remain satisfiable over universally
   quantified `Pt`, and removing `capQ` along `P.simAdv W`-simulated branches (no `advDflt` guard).
3. **Assumption target (`unifSpec + W`) with `sessTblL` + `noStbl` + `sampRest`**
   (`ansOK_sessBase_simAdv`, `runAdv_sessBaseCompileB_sim`) for `atomicBaseSamplers` reductions
   such as `spkLeakRedU` (arbitrary `rIn` and `aIn`, e.g. `aIn = BV256`).
4. **1-stage coin target (`coinOnlyIface ℓ Pt` → `unifSpec + sessPrimSpec ℓ Pt`) with `ptStbl`**
   (`sessCoinPtIface`, `sessCoinPtWireBij`, `ansOK_sessCoinPt_simCoin`,
   `coinRedOK_sessCoinPtCompileB`, `runCoin_sessCoinPtCompileB_sim`) for `hop2PrgRedK`,
   `epoch0Red`, and `uniformStartRed`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (AdvRedOK CoinRedOK SessPrimArgs advCls advWire coinCls coinWire
  runAdv runCoin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec CanonBitCodec GameWireCodec LawfulBitCodec RAMHandleChainHaltsWithin
  RAMMacros RAMSnapshot ramLiftCoins)
open MainSecurity.RAMBound (ramBudget ramTime unifBridge)
open ReductionDsl (AtomicBaseUnif AtomicGroupOp AtomicSpqrKemOp AtomicSymOp AtomicUnifBase Comp
  CostedReduction Env Expr GameCodec Iface Ops Sig Ty UniformSamplerTag Var atomicBaseSamplers
  atomicCurveCheckOps atomicFig8Ops atomicFsOps atomicGroupOps atomicPtDecOps atomicPtEncOps
  atomicPureOps atomicSamplers atomicSessionOps atomicSig atomicSpqrKemOps atomicSymOps
  coinOnlyIface handlerImpl isGameQuery liftRen unifSamplers)
open SessionPrim (SessPrimQuery isSessPrimSample sessPrimImpl sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (AnsOK OpQTbl SampQTbl TEmbed WireBij guardQ inlRed
  inlRed_totalQueries liftC liftE liftRed liftRed_finish liftRed_handle liftRed_init
  liftRed_totalCost_le_add liftRed_totalQueries_le_totalCost ovC ovE ovE_of_qFree ovG qFree
  simulateQ_liftRed_eval withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (PrimDet TblOK grpIn grpInv grpInv_grpIn
  grpOut grpOutInv grpOutInv_grpOut grpOut_grpOutInv grpIn_grpInv noStbl sampRest sessIface
  sessPrimBij sessTbl sessTblL sessTbl_ok sessWireBij spqrIn spqrInv spqrIn_spqrInv spqrInv_spqrIn
  spqrOut spqrOutInv spqrOutInv_spqrOut spqrOut_spqrOutInv symIn symIn_symInv symInv symInv_symIn
  symOut symOutInv symOutInv_symOut symOut_symOutInv)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedHolesRB compileRedB
  compileRedB_eval_eqR_stateful phaseOverhead)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireBridge wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR
  totalCost_reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim isQueryBoundP_of_bind_mem_support
  run_simulateQ_cntSim_query_bind simBound_of_isQueryBoundP simulateQ_capQ_eq_of_simBound)
open Computational.Proofs.WordRAM.Session.LiftCompile (BridgeCompat 
 liftCompileB_eval_wire wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ compileJ_bounded
  compileJ_eval_wire liftRestRed liftRestRed_eval)

open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.WireBijIso.WireIso (ofBij ofBij_bridge)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

namespace Computational.Proofs.WordRAM.Session.LiftCompileSessPt

/-! ## 1. Zero-overhead `Ops.inl` and `atomicPureOps → atomicSessionOps` embedding -/

section InlOps

variable {S : Sig} {O₁ O₂ : Ops S}

/-- Embed a pure expression over `O₁` into `Ops.sum O₁ O₂` along `.inl`. -/
@[expose] def inlOpsE : {Γ : List (Ty S)} → {t : Ty S} → Expr O₁ Γ t → Expr (Ops.sum O₁ O₂) Γ t
  | _, _, .var v => .var v
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (inlOpsE a) (inlOpsE b)
  | _, _, .sub a b => .sub (inlOpsE a) (inlOpsE b)
  | _, _, .mulK k a => .mulK k (inlOpsE a)
  | _, _, .divK k a => .divK k (inlOpsE a)
  | _, _, .modK k a => .modK k (inlOpsE a)
  | _, _, .lt a b => .lt (inlOpsE a) (inlOpsE b)
  | _, _, .eqN a b => .eqN (inlOpsE a) (inlOpsE b)
  | _, _, .not a => .not (inlOpsE a)
  | _, _, .and a b => .and (inlOpsE a) (inlOpsE b)
  | _, _, .ite c a b => .ite (inlOpsE c) (inlOpsE a) (inlOpsE b)
  | _, _, .pair a b => .pair (inlOpsE a) (inlOpsE b)
  | _, _, .fst a => .fst (inlOpsE a)
  | _, _, .snd a => .snd (inlOpsE a)
  | _, _, .inl a => .inl (inlOpsE a)
  | _, _, .inr a => .inr (inlOpsE a)
  | _, _, .none => .none
  | _, _, .some a => .some (inlOpsE a)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsE e) (inlOpsE n) (inlOpsE s)
  | _, _, .caseSum e l r => .caseSum (inlOpsE e) (inlOpsE l) (inlOpsE r)
  | _, _, .letE e b => .letE (inlOpsE e) (inlOpsE b)
  | _, _, .op o a => .op (Sum.inl o) (inlOpsE a)
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (inlOpsE x) (inlOpsE l)
  | _, _, .len l => .len (inlOpsE l)
  | _, _, .take n l => .take (inlOpsE n) (inlOpsE l)
  | _, _, .appendL K a b => .appendL K (inlOpsE a) (inlOpsE b)
  | _, _, .findB K l p => .findB K (inlOpsE l) (inlOpsE p)
  | _, _, .anyB K l p => .anyB K (inlOpsE l) (inlOpsE p)
  | _, _, .mapB K l f => .mapB K (inlOpsE l) (inlOpsE f)
  | _, _, .foldrB K l z f => .foldrB K (inlOpsE l) (inlOpsE z) (inlOpsE f)
  | _, _, .tconst a => .tconst (inlOpsE a)
  | _, _, .tget m i => .tget (inlOpsE m) (inlOpsE i)
  | _, _, .tset m i a => .tset (inlOpsE m) (inlOpsE i) (inlOpsE a)

theorem inlOpsE_eval {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (ρ : Env Γ) :
    (inlOpsE (O₂ := O₂) e).eval ρ = e.eval ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    simp only [inlOpsE, Expr.eval, iha ρ, ihb ρ]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih =>
    simp only [inlOpsE, Expr.eval, ih ρ]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [inlOpsE, Expr.eval, ihc ρ, iha ρ, ihb ρ]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [inlOpsE, Expr.eval, ihe ρ]
    cases e.eval ρ with
    | none => exact ihn ρ
    | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihe ihl ihr =>
    simp only [inlOpsE, Expr.eval, ihe ρ]
    cases e.eval ρ with
    | inl x => exact ihl (.cons x ρ)
    | inr y => exact ihr (.cons y ρ)
  | letE e _ ihe ihb =>
    simp only [inlOpsE, Expr.eval, ihe ρ, ihb (.cons (e.eval ρ) ρ)]
  | op o a ih => exact congrArg (O₁.eval o) (ih ρ)
  | findB _ _ p ihl ihp =>
    have hp : (fun x => (inlOpsE (O₂ := O₂) p).eval (.cons x ρ)) =
        fun x => p.eval (.cons x ρ) := funext fun x => ihp (.cons x ρ)
    simp only [inlOpsE, Expr.eval, ihl ρ, hp]
  | anyB _ _ p ihl ihp =>
    have hp : (fun x => (inlOpsE (O₂ := O₂) p).eval (.cons x ρ)) =
        fun x => p.eval (.cons x ρ) := funext fun x => ihp (.cons x ρ)
    simp only [inlOpsE, Expr.eval, ihl ρ, hp]
  | mapB _ _ f ihl ihf =>
    have hf : (fun x => (inlOpsE (O₂ := O₂) f).eval (.cons x ρ)) =
        fun x => f.eval (.cons x ρ) := funext fun x => ihf (.cons x ρ)
    simp only [inlOpsE, Expr.eval, ihl ρ, hf]
  | foldrB _ _ _ f ihl ihz ihf =>
    have hf : (fun x acc => (inlOpsE (O₂ := O₂) f).eval (.cons x (.cons acc ρ))) =
        fun x acc => f.eval (.cons x (.cons acc ρ)) :=
      funext fun x => funext fun acc => ihf (.cons x (.cons acc ρ))
    simp only [inlOpsE, Expr.eval, ihl ρ, ihz ρ, hf]

theorem inlOpsE_cost {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) :
    (inlOpsE (O₂ := O₂) e).cost = e.cost := by
  induction e <;> simp_all [inlOpsE, Expr.cost, Ops.sum]

/-- Embed a computation over `O₁` into `Ops.sum O₁ O₂` along `.inl`. -/
@[expose] def inlOpsC {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O₁ I Γ t → Comp (Ops.sum O₁ O₂) I Γ t
  | _, _, .ret e => .ret (inlOpsE e)
  | _, _, .bind c k => .bind (inlOpsC c) (inlOpsC k)
  | _, _, .ite b c d => .ite (inlOpsE b) (inlOpsC c) (inlOpsC d)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsE e) (inlOpsC n) (inlOpsC s)
  | _, _, .caseSum e l r => .caseSum (inlOpsE e) (inlOpsC l) (inlOpsC r)
  | _, _, .sample s e => .sample s (inlOpsE e)
  | _, _, .query g e => .query g (inlOpsE e)
  | _, _, .iter n e body => .iter n (inlOpsE e) (inlOpsC body)
  | _, _, .findM K l p => .findM K (inlOpsE l) (inlOpsC p)
  | _, _, .anyM K l p => .anyM K (inlOpsE l) (inlOpsC p)
  | _, _, .mapM K l f => .mapM K (inlOpsE l) (inlOpsC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K (inlOpsE l) (inlOpsC p) (inlOpsE mk)
  | _, _, .foldM K l z f => .foldM K (inlOpsE l) (inlOpsE z) (inlOpsC f)

theorem inlOpsC_eval {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O₁ I Γ t) (ρ : Env Γ) :
    (inlOpsC (O₂ := O₂) c).eval ρ = c.eval ρ := by
  induction c with
  | ret _ => simp only [inlOpsC, Comp.eval, inlOpsE_eval]
  | bind _ _ ihc ihk =>
    simp only [inlOpsC, Comp.eval, ihc ρ]
    exact bind_congr fun x => ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    simp only [inlOpsC, Comp.eval, inlOpsE_eval]
    split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [inlOpsC, Comp.eval, inlOpsE_eval]
    cases e.eval ρ with
    | none => exact ihn ρ
    | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [inlOpsC, Comp.eval, inlOpsE_eval]
    cases e.eval ρ with
    | inl x => exact ihl (.cons x ρ)
    | inr y => exact ihr (.cons y ρ)
  | sample _ _ => simp only [inlOpsC, Comp.eval, inlOpsE_eval]
  | query _ e =>
    dsimp only [inlOpsC, Comp.eval]
    rw [inlOpsE_eval e ρ]
  | iter _ _ body ih =>
    have hb : (fun a => (inlOpsC (O₂ := O₂) body).eval (.cons a ρ)) =
        fun a => body.eval (.cons a ρ) := funext fun a => ih (.cons a ρ)
    simp only [inlOpsC, Comp.eval, inlOpsE_eval, hb]
  | findM _ _ p ih =>
    have hp : (fun x => (inlOpsC (O₂ := O₂) p).eval (.cons x ρ)) =
        fun x => p.eval (.cons x ρ) := funext fun x => ih (.cons x ρ)
    simp only [inlOpsC, Comp.eval, inlOpsE_eval, hp]
  | anyM _ _ p ih =>
    have hp : (fun x => (inlOpsC (O₂ := O₂) p).eval (.cons x ρ)) =
        fun x => p.eval (.cons x ρ) := funext fun x => ih (.cons x ρ)
    simp only [inlOpsC, Comp.eval, inlOpsE_eval, hp]
  | mapM _ _ f ih =>
    have hf : (fun x => (inlOpsC (O₂ := O₂) f).eval (.cons x ρ)) =
        fun x => f.eval (.cons x ρ) := funext fun x => ih (.cons x ρ)
    simp only [inlOpsC, Comp.eval, inlOpsE_eval, hf]
  | consumeFirstM _ _ p _ ih =>
    have hp : (fun x => (inlOpsC (O₂ := O₂) p).eval (.cons x ρ)) =
        fun x => p.eval (.cons x ρ) := funext fun x => ih (.cons x ρ)
    simp only [inlOpsC, Comp.eval, inlOpsE_eval, hp]
  | foldM _ _ _ f ih =>
    have hf : (fun x acc => (inlOpsC (O₂ := O₂) f).eval (.cons x (.cons acc ρ))) =
        fun x acc => f.eval (.cons x (.cons acc ρ)) :=
      funext fun x => funext fun acc => ih (.cons x (.cons acc ρ))
    simp only [inlOpsC, Comp.eval, inlOpsE_eval, hf]

theorem inlOpsC_cost {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O₁ I Γ t) :
    (inlOpsC (O₂ := O₂) c).cost = c.cost := by
  induction c <;> simp_all [inlOpsC, Comp.cost, inlOpsE_cost]

/-- Embed a single-stage `CostedReduction` over `O₁` into `Ops.sum O₁ O₂` along `.inl`. -/
@[expose] def inlOpsRed {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O₁ I G Cd rIn aIn aOut out) :
    CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out where
  σ := R.σ
  init := inlOpsC R.init
  handle := inlOpsC R.handle
  finish := inlOpsC R.finish

theorem inlOpsRed_eval {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O₁ I G Cd rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (inlOpsRed (O₂ := O₂) R).eval A x = R.eval A x := by
  have himpl : (inlOpsRed (O₂ := O₂) R).impl = R.impl := by
    funext q
    cases q with
    | inl _ => rfl
    | inr t =>
      ext s
      simp only [CostedReduction.impl, handlerImpl, inlOpsRed, inlOpsC_eval]
  rw [CostedReduction.eval, CostedReduction.eval, himpl]
  dsimp only [inlOpsRed]
  rw [inlOpsC_eval]
  exact bind_congr fun _ => bind_congr fun _ => inlOpsC_eval R.finish _

theorem inlOpsRed_totalCost {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O₁ I G Cd rIn aIn aOut out) (q : ℕ) :
    (inlOpsRed (O₂ := O₂) R).totalCost q = R.totalCost q := by
  simp only [CostedReduction.totalCost, inlOpsRed, inlOpsC_cost]

/-- Embed an `atomicPureOps` reduction into `atomicSessionOps` (four left-injections). -/
@[expose] def pureToSessOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I G Cd rIn aIn aOut out :=
  inlOpsRed (inlOpsRed (inlOpsRed (inlOpsRed R)))

theorem pureToSessOps_eval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (pureToSessOps C K Dh encPt encT decT lam R).eval A x = R.eval A x :=
  (inlOpsRed_eval _ A x).trans ((inlOpsRed_eval _ A x).trans
    ((inlOpsRed_eval _ A x).trans (inlOpsRed_eval R A x)))

theorem pureToSessOps_totalCost {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out) (q : ℕ) :
    (pureToSessOps C K Dh encPt encT decT lam R).totalCost q = R.totalCost q :=
  (inlOpsRed_totalCost _ q).trans ((inlOpsRed_totalCost _ q).trans
    ((inlOpsRed_totalCost _ q).trans (inlOpsRed_totalCost R q)))

/-- Lifting `pureToSessOps R` under `sessTbl` adds **zero** `totalCost` overhead because every
`atomicPureOps` operator is untabled in `sessTbl`. -/
theorem liftRed_pureToSessOps_totalCost_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface (atomicSig ℓ Pt) T} {Emb : TEmbed T T'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} {stbl : SampQTbl I T'}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed I Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
        (pureToSessOps C K Dh encPt encT decT lam R)).totalCost q ≤
      R.totalCost q := by
  let tbl := sessTbl ℓ Pt pe C K Dh encPt encT decT lam
  have h0 : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicPureOps ℓ Pt) I Δ u),
      ovC tbl (inlOpsC (inlOpsC (inlOpsC (inlOpsC c)))) = 0 := fun c => by
    have hq : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))} {u' : Ty (atomicSig ℓ Pt)}
        (e : Expr (atomicPureOps ℓ Pt) Δ' u'),
        qFree tbl (inlOpsE (inlOpsE (inlOpsE (inlOpsE e)))) = true := by
      intro Δ' u' e
      induction e with
      | op o _ ih => exact ih
      | _ => simp_all [inlOpsE, qFree]
    have hoe : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))} {u' : Ty (atomicSig ℓ Pt)}
        (e : Expr (atomicPureOps ℓ Pt) Δ' u'),
        ovE tbl (inlOpsE (inlOpsE (inlOpsE (inlOpsE e)))) = 0 := fun e => ovE_of_qFree _ (hq e)
    induction c <;> simp_all [inlOpsC, ovC, ovG]
  refine (liftRed_totalCost_le_add (I := I) (E := Emb) (tbl := tbl) (stbl := stbl)
    (pureToSessOps C K Dh encPt encT decT lam R) q).trans ?_
  rw [pureToSessOps_totalCost]
  dsimp only [pureToSessOps, inlOpsRed]
  rw [h0 R.init, h0 R.handle, h0 R.finish]
  omega

end InlOps

/-! ## 2. Shared `cntSim` helpers and `atomicSessionOps` tabled-op positivity -/

section Helpers

private theorem fst_run_simulateQ_cntSim {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} (ps : ι → Bool) (sim : QueryImpl spec (OracleComp spec'))
    {α : Type} (X : OracleComp spec α) (s : ℕ) :
    Prod.fst <$> (simulateQ (cntSim ps sim) X).run s = simulateQ sim X := by
  induction X using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind t k ih =>
    rw [run_simulateQ_cntSim_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun u => ih u _

private theorem answersInSInv_cntSim {S : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} {J : Iface S T} (ps : ι → Bool)
    (impl : QueryImpl T (OracleComp spec')) (A : AnsPred J)
    (himpl : ∀ g x u, u ∈ support (impl (J.enc g x)) → A g x (J.dec g x u)) :
    AnswersInSInv (cntSim ps impl ∘ₛ wireBridge J) A (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ => trivial, fun g x s _ p hp => ⟨?_, trivial⟩⟩
  change p ∈ support ((simulateQ (cntSim ps impl)
    (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _))).run s) at hp
  have hp1 : p.1 ∈ support (Prod.fst <$> (simulateQ (cntSim ps impl)
      (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _))).run s) := by
    rw [support_map]
    exact ⟨p, hp, rfl⟩
  rw [fst_run_simulateQ_cntSim, simulateQ_map, simulateQ_spec_query, support_map] at hp1
  obtain ⟨u, hu, hup⟩ := hp1
  exact hup ▸ himpl g x u hu

private theorem simulateQ_inl_eq_liftM {ιW : Type} (W : OracleSpec ιW) {α : Type}
    (p : ProbComp α) :
    simulateQ
      (fun n => (liftM ((unifSpec + W).query (.inl n)) :
        OracleComp (unifSpec + W) (unifSpec.Range n)) : QueryImpl unifSpec _) p =
      (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    refine bind_congr fun u => ih u

private def wQ (ιW : Type) : ℕ ⊕ ιW → Prop
  | .inl _ => False
  | .inr _ => True

private instance instDecidablePredWQ (ιW : Type) : DecidablePred (wQ ιW)
  | .inl _ => isFalse id
  | .inr _ => isTrue trivial

private theorem simBound_advCls0_of_sim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) {n : ℕ}
    (h : IsQueryBoundP (simulateQ (P.simAdv W) X) (wQ ιW) n) :
    SimBound X (P.simAdv W) (advCls ℓ Pt ιW 0) n := by
  suffices H : ∀ s,
      ∀ z ∈ support ((simulateQ (cntSim (advCls ℓ Pt ιW 0) (P.simAdv W)) X).run s),
        z.2 ≤ s + n by
    intro z hz; simpa using H 0 z hz
  induction X using OracleComp.inductionOn generalizing n with
  | pure _ => intro s z hz; simp at hz; subst hz; simp
  | query_bind t k ih =>
    intro s z hz
    rw [run_simulateQ_cntSim_query_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨u, hu, hz⟩ := hz
    simp only [simulateQ_bind, simulateQ_spec_query] at h
    rcases t with v | (pq | t')
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inl v)) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      exact ih u (by simpa [wQ] using h'.2 u) s z (by simpa [advCls] using hz)
    · exact ih u (isQueryBoundP_of_bind_mem_support h hu) s z (by simpa [advCls] using hz)
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inr t')) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      have hn : 0 < n := by simpa [wQ] using h'.1
      have := ih u (by simpa [wQ] using h'.2 u) (s + 1) z (by simpa [advCls] using hz)
      omega

/-- Every operator tabled by `sessTbl` has positive `atomicSessionOps` step cost (`≥ 1`). -/
theorem atomicSessionOps_tabled_cost_pos {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (ho : (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = true) :
    1 ≤ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o := by
  rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact nomatch ho
  · simp [atomicSessionOps, atomicFig8Ops, atomicFsOps, atomicPtEncOps, Ops.sum]
  · cases o <;>
      simp [atomicSessionOps, atomicFig8Ops, atomicFsOps, atomicSymOps, AtomicSymOp.cost, Ops.sum]
    all_goals omega
  · cases o <;>
      simp [atomicSessionOps, atomicFig8Ops, atomicGroupOps, AtomicGroupOp.cost, Ops.sum]
  · simp [atomicSessionOps, atomicPtDecOps, Ops.sum]
  · simp [atomicSessionOps, atomicCurveCheckOps, Ops.sum]
  · simp [atomicSessionOps, atomicCurveCheckOps, Ops.sum]
  · cases o <;>
      simp [atomicSessionOps, atomicSpqrKemOps, AtomicSpqrKemOp.cost, Ops.sum]

theorem primDet_simAdv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) :
    PrimDet ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W)
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam (P.simAdv W) := by
  rintro ⟨o, x⟩ hq
  cases o with
  | samplePt => simp [isSessPrimSample] at hq
  | sym _ | grp _ | spqr _ | ptEnc | ptDec | curve _ =>
    simp [TEmbed.primL, SessPrimArgs.simAdv, SessPrimArgs.impl, sessPrimImpl]

end Helpers

/-! ## 3. Assumption target (`unifSpec + W`) with `sessTblL` + `ptStbl` -/

section SessPtAdv

/-- View an interface over `atomicSig ℓ Pt` with sampler table fixed to `atomicSamplers ℓ Pt`
(definitionally equal to `I` on `extractPtPrfIface`, `coinOnlyIface`, and all Fig. 8 interfaces). -/
@[expose, reducible] def withAtomicSmp {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {ι : Type}
    {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) : Iface (atomicSig ℓ Pt) T :=
  { I with smp := atomicSamplers ℓ Pt }

/-- Sampler-as-query table routing `.base .pt` on `atomicSamplers ℓ Pt` to `⟨.samplePt, ()⟩` in
`sessPrimSpec ℓ Pt`. -/
@[expose] def ptStbl (ℓ : ℕ) (Pt : Type) [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    SampQTbl (withAtomicSmp I) (unifSpec + (sessPrimSpec ℓ Pt + W))
  | UniformSamplerTag.base .pt => some
      { q := fun _ => .inr (.inl ⟨.samplePt, ()⟩)
        dec := fun _ a => a }
  | UniformSamplerTag.bool => none
  | UniformSamplerTag.index _ => none
  | UniformSamplerTag.base .bv128 => none
  | UniformSamplerTag.base .bv256 => none
  | UniformSamplerTag.base .bv512 => none

/-- The lifted Session interface with `sessTblL` and `ptStbl`. -/
abbrev sessPtIface (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    Iface (atomicSig ℓ Pt) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)

section Bij

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hI : WireBij W I)

@[expose] def sessPtToQ : (g : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
    ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote →
    SessPrimQuery ℓ Pt ⊕ ιW
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, x => .inl ⟨.ptEnc, x⟩
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, x => .inl ⟨.sym o, symIn ℓ Pt o x⟩
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, x => .inl ⟨.grp o, grpIn ℓ Pt o x⟩
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, x => .inl ⟨.ptDec, x⟩
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, x => .inl ⟨.curve .decEncCheck, x⟩
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, x =>
      .inl ⟨.curve .checkRatchetKeyOnCurve, x⟩
  | Sum.inl ⟨.inr o, _⟩, x => .inl ⟨.spqr o, spqrIn ℓ Pt o x⟩
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => .inl ⟨.samplePt, ()⟩
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.index _, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), x => .inr (hI.toQ g x)

@[expose] def sessPtOfQ : SessPrimQuery ℓ Pt ⊕ ιW →
    Σ g : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote
  | .inl ⟨.sym o, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), rfl⟩, symInv ℓ Pt o x⟩
  | .inl ⟨.grp o, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inr o)), rfl⟩, grpInv ℓ Pt o x⟩
  | .inl ⟨.spqr o, x⟩ => ⟨Sum.inl ⟨.inr o, rfl⟩, spqrInv ℓ Pt o x⟩
  | .inl ⟨.ptEnc, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩, x⟩
  | .inl ⟨.ptDec, x⟩ => ⟨Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), rfl⟩, x⟩
  | .inl ⟨.curve .decEncCheck, x⟩ => ⟨Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), rfl⟩, x⟩
  | .inl ⟨.curve .checkRatchetKeyOnCurve, x⟩ =>
      ⟨Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), rfl⟩, x⟩
  | .inl ⟨.samplePt, ()⟩ => ⟨Sum.inr (Sum.inl ⟨.base .pt, rfl⟩), ()⟩
  | .inr w => ⟨Sum.inr (Sum.inr (hI.ofQ w).1), (hI.ofQ w).2⟩

@[expose] def sessPtAnsBack : (g : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
    (x : ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) →
    (sessPrimSpec ℓ Pt + W) (sessPtToQ ℓ Pt W C K Dh encPt encT decT lam I hI g x) →
    ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).denote
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, _ => fun a => symOut ℓ Pt o a
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, _ => fun a => grpOut ℓ Pt o a
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inr o, _⟩, _ => fun a => spqrOut ℓ Pt o a
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => fun a => a
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.index _, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), x => hI.ansBack g x

@[expose] def sessPtAnsFwd : (g : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
    (x : ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) →
    ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).denote →
    (sessPrimSpec ℓ Pt + W) (sessPtToQ ℓ Pt W C K Dh encPt encT decT lam I hI g x)
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, _ => fun a => symOutInv ℓ Pt o a
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, _ => fun a => grpOutInv ℓ Pt o a
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inr o, _⟩, _ => fun a => spqrOutInv ℓ Pt o a
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => fun a => a
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.index _, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), x => hI.ansFwd g x

set_option hygiene false in
local macro "sessPt_split" : tactic =>
  `(tactic| rintro (⟨(((p | ⟨⟩ | o) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | ⟨s, h⟩ | g))

/-- **`WireBij (sessPrimSpec ℓ Pt + W)` for `sessPtIface`.** -/
@[expose] def sessPtWireBij :
    WireBij (sessPrimSpec ℓ Pt + W) (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) where
  toQ := sessPtToQ ℓ Pt W C K Dh encPt encT decT lam I hI
  enc_eq := by
    sessPt_split
    · exact fun _ => nomatch h
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · intro _; rfl
    · intro x
      change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g x) = _
      rw [hI.enc_eq g x]
      rfl
  ofQ := sessPtOfQ ℓ Pt W C K Dh encPt encT decT lam I hI
  ofQ_toQ := by
    sessPt_split
    · exact fun _ => nomatch h
    · intro _; rfl
    · intro x; exact congrArg (Sigma.mk _) (symInv_symIn ℓ Pt o x)
    · intro x; exact congrArg (Sigma.mk _) (grpInv_grpIn ℓ Pt o x)
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro x; exact congrArg (Sigma.mk _) (spqrInv_spqrIn ℓ Pt o x)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · rintro ⟨⟩; rfl
    · intro x
      exact congrArg
        (fun p : Σ g₀ : I.Tag, (I.dom g₀).denote =>
          (⟨Sum.inr (Sum.inr p.1), p.2⟩ :
            Σ g' : (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
              ((sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).dom g').denote))
        (hI.ofQ_toQ g x)
  toQ_ofQ := by
    rintro (⟨(o | o | o | _ | _ | (_ | _) | _), x⟩ | w)
    · exact congrArg Sum.inl (congrArg (Sigma.mk _) (symIn_symInv ℓ Pt o x))
    · exact congrArg Sum.inl (congrArg (Sigma.mk _) (grpIn_grpInv ℓ Pt o x))
    · exact congrArg Sum.inl (congrArg (Sigma.mk _) (spqrIn_spqrInv ℓ Pt o x))
    · rfl
    · rfl
    · rfl
    · rfl
    · cases x; rfl
    · exact congrArg Sum.inr (hI.toQ_ofQ w)
  ansBack := sessPtAnsBack ℓ Pt W C K Dh encPt encT decT lam I hI
  dec_heq := by
    sessPt_split
    · exact fun _ => nomatch h
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · intro _; exact HEq.rfl
    · intro x
      exact TEmbed.mid_heq (I.enc g x) (hI.toQ g x) (hI.enc_eq g x) (I.dec g x)
        (hI.ansBack g x) (hI.dec_heq g x)
  ansFwd := sessPtAnsFwd ℓ Pt W C K Dh encPt encT decT lam I hI
  back_fwd := by
    sessPt_split
    · exact fun _ _ => nomatch h
    · intro _ _; rfl
    · intro _ b; exact symOut_symOutInv ℓ Pt o b
    · intro _ b; exact grpOut_grpOutInv ℓ Pt o b
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ b; exact spqrOut_spqrOutInv ℓ Pt o b
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · intro _ _; rfl
    · intro x b; exact hI.back_fwd g x b
  fwd_back := by
    sessPt_split
    · exact fun _ _ => nomatch h
    · intro _ _; rfl
    · intro _ a; exact symOutInv_symOut ℓ Pt o a
    · intro _ a; exact grpOutInv_grpOut ℓ Pt o a
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ a; exact spqrOutInv_spqrOut ℓ Pt o a
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · intro _ _; rfl
    · intro x a; exact hI.fwd_back g x a

end Bij

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}

omit [BitCodec Pt] [Inhabited Pt] in
/-- **Unconditional `AnsOK` for `sessTblL` + `ptStbl` under `P.simAdv W`**. -/
theorem ansOK_sessPt_simAdv (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u))) :
    AnsOK (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (ptStbl ℓ Pt W I)
      (P.simAdv W) where
  emb i := by rcases i with u | w <;> simp [TEmbed.mid, SessPrimArgs.simAdv]
  op := TblOK.ansOp (sessTbl_ok (primDet_simAdv P W))
  samp s hs x := by
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · dsimp only [ptStbl, Option.get, SessPrimArgs.simAdv, SessPrimArgs.impl, sessPrimImpl,
        Iface.liftP, withAtomicSmp, atomicSamplers, unifSamplers, AtomicUnifBase.sort]
      have hf : (fun n => I.fwdU n : QueryImpl unifSpec (OracleComp (unifSpec + W))) =
          fun n => (liftM ((unifSpec + W).query (.inl n)) :
            OracleComp (unifSpec + W) (unifSpec.Range n)) := funext hIU
      rw [hf, simulateQ_inl_eq_liftM]
      simp

end SessPtAdv

/-! ## 4. Assumption target (`unifSpec + W`) with `sessTblL` + `noStbl` + `sampRest` -/

section SessBaseAdv

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}

omit [BitCodec Pt] [Inhabited Pt] in
/-- **Unconditional `AnsOK` for `sessTblL` + `noStbl` under `P.simAdv W`**. -/
theorem ansOK_sessBase_simAdv (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    AnsOK I (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (noStbl I)
      (P.simAdv W) where
  emb i := by rcases i with u | w <;> simp [TEmbed.mid, SessPrimArgs.simAdv]
  op := TblOK.ansOp (sessTbl_ok (primDet_simAdv P W))
  samp _ hs := nomatch hs

end SessBaseAdv

/-! ## 5. 1-Stage coin target (`coinOnlyIface ℓ Pt` → `unifSpec + sessPrimSpec ℓ Pt`) with `ptStbl` -/

section SessPtCoin

/-- Coins as the left summand of `unifSpec + P`. -/
@[expose] def coinEmb {ιP : Type} (P : OracleSpec ιP) : TEmbed unifSpec (unifSpec + P) where
  emb u := .inl u
  cast _ a := a

/-- `P` as the right summand of `unifSpec + P`. -/
@[expose] def primEmbR {ιP : Type} (P : OracleSpec ιP) : TEmbed P (unifSpec + P) where
  emb q := .inr q
  cast _ a := a

/-- `sessTbl` through `primEmbR (sessPrimSpec ℓ Pt)`. -/
abbrev sessTblC (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) :
    OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (unifSpec + sessPrimSpec ℓ Pt) :=
  sessTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C K Dh encPt encT decT lam

/-- Sampler-as-query table on `coinOnlyIface ℓ Pt` routing `.base .pt` to `.inr ⟨.samplePt, ()⟩`. -/
@[expose] def ptStblC (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    SampQTbl (coinOnlyIface ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt)
  | UniformSamplerTag.base .pt => some
      { q := fun _ => .inr ⟨.samplePt, ()⟩
        dec := fun _ a => a }
  | UniformSamplerTag.bool => none
  | UniformSamplerTag.index _ => none
  | UniformSamplerTag.base .bv128 => none
  | UniformSamplerTag.base .bv256 => none
  | UniformSamplerTag.base .bv512 => none

/-- The lifted coin-target interface over `unifSpec + sessPrimSpec ℓ Pt`. -/
abbrev sessCoinPtIface (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Iface (atomicSig ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt) :=
  withOpQ (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)

section CoinBij

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

@[expose] def sessCoinPtToQ :
    (g : (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).Tag) →
    ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).dom g).denote →
    SessPrimQuery ℓ Pt
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, x => ⟨.ptEnc, x⟩
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, x => ⟨.sym o, symIn ℓ Pt o x⟩
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, x => ⟨.grp o, grpIn ℓ Pt o x⟩
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, x => ⟨.ptDec, x⟩
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, x => ⟨.curve .decEncCheck, x⟩
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, x => ⟨.curve .checkRatchetKeyOnCurve, x⟩
  | Sum.inl ⟨.inr o, _⟩, x => ⟨.spqr o, spqrIn ℓ Pt o x⟩
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => ⟨.samplePt, ()⟩
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.index _, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), _ => nomatch g

@[expose] def sessCoinPtOfQ : SessPrimQuery ℓ Pt →
    Σ g : (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).Tag,
      ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).dom g).denote
  | ⟨.sym o, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), rfl⟩, symInv ℓ Pt o x⟩
  | ⟨.grp o, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inr o)), rfl⟩, grpInv ℓ Pt o x⟩
  | ⟨.spqr o, x⟩ => ⟨Sum.inl ⟨.inr o, rfl⟩, spqrInv ℓ Pt o x⟩
  | ⟨.ptEnc, x⟩ => ⟨Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩, x⟩
  | ⟨.ptDec, x⟩ => ⟨Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), rfl⟩, x⟩
  | ⟨.curve .decEncCheck, x⟩ => ⟨Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), rfl⟩, x⟩
  | ⟨.curve .checkRatchetKeyOnCurve, x⟩ =>
      ⟨Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), rfl⟩, x⟩
  | ⟨.samplePt, ()⟩ => ⟨Sum.inr (Sum.inl ⟨.base .pt, rfl⟩), ()⟩

@[expose] def sessCoinPtAnsBack :
    (g : (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).Tag) →
    (x : ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).dom g).denote) →
    sessPrimSpec ℓ Pt (sessCoinPtToQ ℓ Pt C K Dh encPt encT decT lam g x) →
    ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).cod g).denote
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, _ => fun a => symOut ℓ Pt o a
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, _ => fun a => grpOut ℓ Pt o a
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inr o, _⟩, _ => fun a => spqrOut ℓ Pt o a
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => fun a => a
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.index _, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), _ => nomatch g

@[expose] def sessCoinPtAnsFwd :
    (g : (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).Tag) →
    (x : ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).dom g).denote) →
    ((sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam).cod g).denote →
    sessPrimSpec ℓ Pt (sessCoinPtToQ ℓ Pt C K Dh encPt encT decT lam g x)
  | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, _ => fun a => symOutInv ℓ Pt o a
  | Sum.inl ⟨.inl (.inl (.inr o)), _⟩, _ => fun a => grpOutInv ℓ Pt o a
  | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, _ => fun a => a
  | Sum.inl ⟨.inr o, _⟩, _ => fun a => spqrOutInv ℓ Pt o a
  | Sum.inr (Sum.inl ⟨.base .pt, _⟩), _ => fun a => a
  | Sum.inr (Sum.inl ⟨.bool, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.index _, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv128, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv256, h⟩), _ => nomatch h
  | Sum.inr (Sum.inl ⟨.base .bv512, h⟩), _ => nomatch h
  | Sum.inr (Sum.inr g), _ => nomatch g

set_option hygiene false in
local macro "sessCoinPt_split" : tactic =>
  `(tactic| rintro (⟨(((p | ⟨⟩ | o) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | ⟨s, h⟩ | g))

/-- **`WireBij (sessPrimSpec ℓ Pt)` for `sessCoinPtIface`.** -/
@[expose] def sessCoinPtWireBij :
    WireBij (sessPrimSpec ℓ Pt) (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) where
  toQ := sessCoinPtToQ ℓ Pt C K Dh encPt encT decT lam
  enc_eq := by
    sessCoinPt_split
    · exact fun _ => nomatch h
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · intro _; rfl
    · exact nomatch g
  ofQ := sessCoinPtOfQ ℓ Pt C K Dh encPt encT decT lam
  ofQ_toQ := by
    sessCoinPt_split
    · exact fun _ => nomatch h
    · intro _; rfl
    · intro x; exact congrArg (Sigma.mk _) (symInv_symIn ℓ Pt o x)
    · intro x; exact congrArg (Sigma.mk _) (grpInv_grpIn ℓ Pt o x)
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro x; exact congrArg (Sigma.mk _) (spqrInv_spqrIn ℓ Pt o x)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · rintro ⟨⟩; rfl
    · exact nomatch g
  toQ_ofQ := by
    rintro ⟨(o | o | o | _ | _ | (_ | _) | _), x⟩
    · exact congrArg (Sigma.mk _) (symIn_symInv ℓ Pt o x)
    · exact congrArg (Sigma.mk _) (grpIn_grpInv ℓ Pt o x)
    · exact congrArg (Sigma.mk _) (spqrIn_spqrInv ℓ Pt o x)
    · rfl
    · rfl
    · rfl
    · rfl
    · cases x; rfl
  ansBack := sessCoinPtAnsBack ℓ Pt C K Dh encPt encT decT lam
  dec_heq := by
    sessCoinPt_split
    · exact fun _ => nomatch h
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · intro _; exact HEq.rfl
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · exact fun _ => nomatch h
      · intro _; exact HEq.rfl
    · exact nomatch g
  ansFwd := sessCoinPtAnsFwd ℓ Pt C K Dh encPt encT decT lam
  back_fwd := by
    sessCoinPt_split
    · exact fun _ _ => nomatch h
    · intro _ _; rfl
    · intro _ b; exact symOut_symOutInv ℓ Pt o b
    · intro _ b; exact grpOut_grpOutInv ℓ Pt o b
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ b; exact spqrOut_spqrOutInv ℓ Pt o b
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · intro _ _; rfl
    · exact nomatch g
  fwd_back := by
    sessCoinPt_split
    · exact fun _ _ => nomatch h
    · intro _ _; rfl
    · intro _ a; exact symOutInv_symOut ℓ Pt o a
    · intro _ a; exact grpOutInv_grpOut ℓ Pt o a
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ a; exact spqrOutInv_spqrOut ℓ Pt o a
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · exact fun _ _ => nomatch h
      · intro _ _; rfl
    · exact nomatch g

end CoinBij

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

omit [BitCodec Pt] [Inhabited Pt] in
theorem primDet_simCoin (P : SessPrimArgs ℓ Pt) :
    PrimDet ℓ Pt (primEmbR (sessPrimSpec ℓ Pt))
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam P.simCoin := by
  rintro ⟨o, x⟩ hq
  cases o with
  | samplePt => simp [isSessPrimSample] at hq
  | sym _ | grp _ | spqr _ | ptEnc | ptDec | curve _ =>
    simp [primEmbR, SessPrimArgs.simCoin, SessPrimArgs.impl, sessPrimImpl]

private theorem simulateQ_coinOnly_fwdU_eq (ℓ : ℕ) (Pt : Type) [SampleableType Pt]
    {α : Type} (p : ProbComp α) :
    simulateQ (fun n => (coinOnlyIface ℓ Pt).fwdU n) p = p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun u => ih u

omit [BitCodec Pt] [Inhabited Pt] in
/-- **Unconditional `AnsOK` for `sessTblC` + `ptStblC` under `P.simCoin`**. -/
theorem ansOK_sessCoinPt_simCoin (P : SessPrimArgs ℓ Pt) :
    AnsOK (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (ptStblC ℓ Pt)
      P.simCoin where
  emb u := by simp [coinEmb, SessPrimArgs.simCoin]
  op := TblOK.ansOp (sessTbl_ok (primDet_simCoin P))
  samp s hs x := by
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · dsimp only [ptStblC, Option.get, SessPrimArgs.simCoin, SessPrimArgs.impl, sessPrimImpl,
        Iface.liftP, coinOnlyIface, atomicSamplers, unifSamplers, AtomicUnifBase.sort]
      rw [simulateQ_coinOnly_fwdU_eq ℓ Pt]
      simp

end SessPtCoin

/-! ## 6. Base-sampler narrowing (`withBaseSmp`) and macro-free `reSampR` `AdvEq` / `=ᵈ` bridges -/

section ReSampBridges

/-- View an interface over `atomicSig ℓ Pt` with sampler table narrowed to `atomicBaseSamplers ℓ Pt`
(dropping the `.base .pt` sampler tag once `ptStbl` / `ptStblC` has rewritten it into `samplePt`). -/
@[expose, reducible] def withBaseSmp {ℓ : ℕ} {Pt : Type} {ι : Type}
    {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) : Iface (atomicSig ℓ Pt) T :=
  { I with smp := atomicBaseSamplers ℓ Pt }

/-- `true` iff `c` contains no `.sample s` node with `bad s = true`. -/
@[expose] def noSamp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {J : Iface S T}
    (bad : J.smp.Samp → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O J Γ t → Bool
  | _, _, .ret _ => true
  | _, _, .bind c k => noSamp bad c && noSamp bad k
  | _, _, .ite _ c d => noSamp bad c && noSamp bad d
  | _, _, .caseOpt _ n s => noSamp bad n && noSamp bad s
  | _, _, .caseSum _ l r => noSamp bad l && noSamp bad r
  | _, _, .sample s _ => !bad s
  | _, _, .query _ _ => true
  | _, _, .iter _ _ body => noSamp bad body
  | _, _, .findM _ _ p => noSamp bad p
  | _, _, .anyM _ _ p => noSamp bad p
  | _, _, .mapM _ _ f => noSamp bad f
  | _, _, .consumeFirstM _ _ p _ => noSamp bad p
  | _, _, .foldM _ _ _ f => noSamp bad f

private theorem noSamp_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (bad : J.smp.Samp → Bool) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O J Γ t) :
    noSamp bad (c.renameM ξ) = noSamp bad c := by
  induction c generalizing Δ <;> simp_all [Comp.renameM, noSamp]

private theorem noSamp_guardQ {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {ι' : Type} {T' : OracleSpec ι'} (bad : J.smp.Samp → Bool)
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O J Γ t)
    (hc : noSamp bad c = true) :
    noSamp bad (guardQ tbl e c) = true := by
  unfold guardQ
  split_ifs
  · rfl
  · exact hc

private theorem noSamp_liftE {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (bad : (withOpQ I Emb tbl stbl).smp.Samp → Bool)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    noSamp (J := withOpQ I Emb tbl stbl) bad (liftE I Emb tbl stbl e) = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      simp only [noSamp, ih, Bool.and_self]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      exact noSamp_guardQ bad tbl _ _ (by simp only [noSamp, ih, Bool.and_self])
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    exact noSamp_guardQ bad tbl _ _ (by simp only [noSamp, ih, Bool.and_self])
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 =>
    exact noSamp_guardQ bad tbl _ _
      (by simp only [noSamp, Comp.wk1, noSamp_renameM, ih1, ih2, Bool.and_self])
  | letE _ _ ih1 ih2 =>
    exact noSamp_guardQ bad tbl _ _ (by simp only [noSamp, ih1, ih2, Bool.and_self])
  | ite _ _ _ ih1 ih2 ih3 =>
    exact noSamp_guardQ bad tbl _ _
      (by simp only [noSamp, Comp.wk1, noSamp_renameM, ih1, ih2, ih3, Bool.and_self])
  | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
    exact noSamp_guardQ bad tbl _ _
      (by simp only [noSamp, Comp.wk1, noSamp_renameM, ih1, ih2, ih3, Bool.and_self])
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
    exact noSamp_guardQ bad tbl _ _
      (by simp only [noSamp, noSamp_renameM, ih1, ih2, Bool.and_self])
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    exact noSamp_guardQ bad tbl _ _
      (by simp only [noSamp, Comp.wk2, noSamp_renameM, ih1, ih2, ih3, Bool.and_self])
  | tset _ _ _ ih1 ih2 ih3 =>
    exact noSamp_guardQ bad tbl _ _
      (by simp only [noSamp, Comp.wk1, noSamp_renameM, ih1, ih2, ih3, Bool.and_self])

private theorem noSamp_liftC {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (bad : (withOpQ I Emb tbl stbl).smp.Samp → Bool)
    (hbad : ∀ s : I.smp.Samp, bad s = true → (stbl s).isSome = true)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    noSamp (J := withOpQ I Emb tbl stbl) bad (liftC I Emb tbl stbl c) = true := by
  induction c with
  | ret e => exact noSamp_liftE I Emb tbl stbl bad e
  | bind _ _ ih1 ih2 => simp only [liftC, noSamp, ih1, ih2, Bool.and_self]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 =>
    simp only [liftC]
    split_ifs
    · simp only [noSamp, ih1, ih2, Bool.and_self]
    · simp only [noSamp, Comp.wk1, noSamp_renameM, noSamp_liftE, ih1, ih2, Bool.and_self]
  | caseSum _ _ _ ih1 ih2 =>
    simp only [liftC]
    split_ifs
    · simp only [noSamp, ih1, ih2, Bool.and_self]
    · simp only [noSamp, noSamp_renameM, noSamp_liftE, ih1, ih2, Bool.and_self]
  | sample s e =>
    simp only [liftC]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte]; rfl
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, noSamp, noSamp_liftE, Bool.and_self]
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      have hb : bad s = false := Bool.eq_false_iff.mpr fun h => hs (hbad s h)
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, noSamp, hb, Bool.not_false]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, noSamp, noSamp_liftE, hb, Bool.not_false,
          Bool.and_self]
  | query _ e =>
    simp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte]; rfl
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, noSamp, noSamp_liftE, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    simp only [liftC]
    split_ifs
    · simp only [noSamp, ih]
    · simp only [noSamp, noSamp_renameM, noSamp_liftE, ih, Bool.and_self]
  | foldM _ _ _ _ ih =>
    simp only [liftC]
    split_ifs
    · simp only [noSamp, ih]
    · simp only [noSamp, Comp.wk1, noSamp_renameM, noSamp_liftE, ih, Bool.and_self]

/-- Predicate selecting the `.base .pt` tag of `atomicSamplers`. -/
@[expose] def isSamplePt : UniformSamplerTag AtomicUnifBase → Bool
  | .base .pt => true
  | .bool => false
  | .index _ => false
  | .base .bv128 => false
  | .base .bv256 => false
  | .base .bv512 => false

/-- Map a non-`.pt` `.sample` node from `withAtomicSmp J` onto `withBaseSmp J`. -/
@[expose] def dropSamplePtSamp {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} :
    (s : UniformSamplerTag AtomicUnifBase) →
      Expr O Γ ((withAtomicSmp J).smp.sDom s) →
      (!isSamplePt s) = true →
      Comp O (withBaseSmp J) Γ ((withAtomicSmp J).smp.sTy s)
  | .bool, e, _ => .sample (I := withBaseSmp J) .bool e
  | .index n, e, _ => .sample (I := withBaseSmp J) (.index n) e
  | .base .bv128, e, _ => .sample (I := withBaseSmp J) (.base .bv128) e
  | .base .bv256, e, _ => .sample (I := withBaseSmp J) (.base .bv256) e
  | .base .bv512, e, _ => .sample (I := withBaseSmp J) (.base .bv512) e
  | .base .pt, _, h => nomatch h

/-- Narrow a `noSamp isSamplePt` computation from `withAtomicSmp J` to `withBaseSmp J`. -/
@[expose] def dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      (c : Comp O (withAtomicSmp J) Γ t) → noSamp isSamplePt c = true →
      Comp O (withBaseSmp J) Γ t
  | _, _, .ret e, _ => .ret e
  | _, _, .bind c k, h =>
    .bind (dropSamplePtC c (Bool.and_eq_true_iff.mp h).1)
      (dropSamplePtC k (Bool.and_eq_true_iff.mp h).2)
  | _, _, .ite b c d, h =>
    .ite b (dropSamplePtC c (Bool.and_eq_true_iff.mp h).1)
      (dropSamplePtC d (Bool.and_eq_true_iff.mp h).2)
  | _, _, .caseOpt e n s, h =>
    .caseOpt e (dropSamplePtC n (Bool.and_eq_true_iff.mp h).1)
      (dropSamplePtC s (Bool.and_eq_true_iff.mp h).2)
  | _, _, .caseSum e l r, h =>
    .caseSum e (dropSamplePtC l (Bool.and_eq_true_iff.mp h).1)
      (dropSamplePtC r (Bool.and_eq_true_iff.mp h).2)
  | _, _, .sample s e, h => dropSamplePtSamp s e h
  | _, _, .query g e, _ => .query (I := withBaseSmp J) g e
  | _, _, .iter n e body, h => .iter n e (dropSamplePtC body h)
  | _, _, .findM K l p, h => .findM K l (dropSamplePtC p h)
  | _, _, .anyM K l p, h => .anyM K l (dropSamplePtC p h)
  | _, _, .mapM K l f, h => .mapM K l (dropSamplePtC f h)
  | _, _, .consumeFirstM K l p mk, h => .consumeFirstM K l (dropSamplePtC p h) mk
  | _, _, .foldM K l z f, h => .foldM K l z (dropSamplePtC f h)

theorem dropSamplePtC_eval {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) (ρ : Env Γ) :
    (dropSamplePtC c h).eval ρ = c.eval ρ := by
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ =>
    rcases s with _ | _ | (_ | _ | _ | _)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact nomatch h
  | bind _ _ ihc ihk =>
    simp only [dropSamplePtC, Comp.eval, ihc _ ρ]
    exact bind_congr fun x => ihk _ (.cons x ρ)
  | ite _ _ _ ihc ihd =>
    simp only [dropSamplePtC, Comp.eval, ihc _ ρ, ihd _ ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [dropSamplePtC, Comp.eval]
    cases e.eval ρ with
    | none => exact ihn _ ρ
    | some x => exact ihs _ (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [dropSamplePtC, Comp.eval]
    cases e.eval ρ with
    | inl x => exact ihl _ (.cons x ρ)
    | inr y => exact ihr _ (.cons y ρ)
  | iter _ _ _ ih =>
    have hb := funext fun a => ih h (.cons a ρ)
    simp only [dropSamplePtC, Comp.eval, hb]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    have hp := funext fun x => ih h (.cons x ρ)
    simp only [dropSamplePtC, Comp.eval, hp]
  | foldM _ _ _ _ ih =>
    have hf := funext fun x => funext fun acc => ih h (.cons x (.cons acc ρ))
    simp only [dropSamplePtC, Comp.eval, hf]

theorem dropSamplePtC_cost {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) :
    (dropSamplePtC c h).cost = c.cost := by
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ =>
    rcases s with _ | _ | (_ | _ | _ | _)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [dropSamplePtC, Comp.cost, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
    simp only [dropSamplePtC, Comp.cost, ih h]

theorem dropSamplePtC_queries {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (wTag : J.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) :
    (dropSamplePtC c h).queries (I := withBaseSmp J) wTag (fun _ => 0) =
      c.queries (I := withAtomicSmp J) wTag (fun _ => 0) := by
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ =>
    rcases s with _ | _ | (_ | _ | _ | _)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [dropSamplePtC, Comp.queries, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
    simp only [dropSamplePtC, Comp.queries, ih h]

/-- View `EC : ExtCodeC O J` over `reSampI J f` (whose tags, domains, codomains, and costs are
definitionally identical to `J`'s). -/
@[expose] def reSampEC {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (EC : ExtCodeC O J) : ExtCodeC O (reSampI J f) where
  ite := EC.ite
  iteLen := EC.iteLen
  iteReq := EC.iteReq
  caseOpt := EC.caseOpt
  caseOptLen := EC.caseOptLen
  caseOptReq := EC.caseOptReq
  caseSum := EC.caseSum
  caseSumLen := EC.caseSumLen
  caseSumReq := EC.caseSumReq
  sample := EC.sample
  sampleLen := EC.sampleLen
  sampleReq := EC.sampleReq
  query := EC.query
  queryLen := EC.queryLen
  queryReq := EC.queryReq
  iter := EC.iter
  iterLen := EC.iterLen
  iterReq := EC.iterReq
  findM := EC.findM
  findMLen := EC.findMLen
  findMReq := EC.findMReq
  anyM := EC.anyM
  anyMLen := EC.anyMLen
  anyMReq := EC.anyMReq
  mapM := EC.mapM
  mapMLen := EC.mapMLen
  mapMReq := EC.mapMReq
  consumeFirstM := EC.consumeFirstM
  consumeFirstMLen := EC.consumeFirstMLen
  consumeFirstMReq := EC.consumeFirstMReq
  foldM := EC.foldM
  foldMLen := EC.foldMLen
  foldMReq := EC.foldMReq
  sampX := EC.sampX
  queryX := EC.queryX

private theorem compLen_reSampC {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compLen E (reSampEC f EC) (reSampC f cm) = compLen E EC cm := by
  induction cm <;> simp_all [reSampC, compLen, compileComp.compLen] <;> rfl

private theorem compileComp_reSampC {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compileComp w E (reSampEC f EC) (reSampC f cm) = compileComp w E EC cm := by
  have hlen : ∀ {Γ' : List (Ty S)} {t' : Ty S} (c : Comp O J Γ' t'),
      compileComp.compLen E (reSampEC f EC) (reSampC f c) = compileComp.compLen E EC c :=
    fun c => compLen_reSampC f E EC c
  induction cm <;> simp_all [reSampC, compileComp] <;> rfl

/-- Re-implementing samplers (`reSampR`) leaves the compiled `OracleRAMTransducer` unchanged. -/
theorem compileRedB_reSampR {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O J)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (rc : RedCode) :
    compileRedB B w E (reSampEC f EC) (reSampR f R) rc = compileRedB B w E EC R rc := by
  simp only [compileRedB, reSampR, compilePhase, compileComp_reSampC, phaseFuel, cost_reSampC]

/-- Weight counting only original base-interface (`I.Tag`) queries in `withOpQ`. -/
@[expose] def wBaseQ {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ) : (withOpQ I Emb tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) w₀)

@[simp] private theorem wBaseQ_inl {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ) (g : {o : O.Op // (tbl o).isSome = true}) :
    wBaseQ I Emb tbl stbl w₀ (.inl g) = 0 := rfl

@[simp] private theorem wBaseQ_inr_inl {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ) (g : {s : I.smp.Samp // (stbl s).isSome = true}) :
    wBaseQ I Emb tbl stbl w₀ (.inr (.inl g)) = 0 := rfl

@[simp] private theorem wBaseQ_inr_inr {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ) (g : I.Tag) :
    wBaseQ I Emb tbl stbl w₀ (.inr (.inr g)) = w₀ g := rfl

private theorem liftE_queries_wBaseQ_zero {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries (wBaseQ I Emb tbl stbl w₀) (fun _ => 0) = 0 := by
  induction e with
  | op o a iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · simp [h, Comp.queries, iha]
    · simp only [h, ↓reduceDIte, Bool.false_eq_true, guardQ]
      split_ifs <;> simp [Comp.queries, iha]
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals
      simp [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, *]

/-- `liftC` with arbitrary `stbl` preserves base-interface query counts under zero sampler weight. -/
theorem liftC_queries_wBaseQ_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries (wBaseQ I Emb tbl stbl w₀) (fun _ => 0) =
      c.queries w₀ (fun _ => 0) := by
  induction c with
  | ret e =>
    simpa only [liftC, Comp.queries] using liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ e
  | bind c k ihc ihk =>
    simp only [liftC, Comp.queries, ihc, ihk]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ b
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, Comp.renameM_queries, hb, ihc, ihd]
  | sample s e =>
    have he := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ e
    simp only [liftC]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true <;> simp [hq, Comp.queries, he]
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true <;> simp [hq, Comp.queries, he]
  | query g e =>
    have he := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ e
    simp only [liftC]
    by_cases hq : qFree tbl e = true <;> simp [hq, Comp.queries, he]
  | iter n e body ihb =>
    have he := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ e
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, he, ihb]
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    have hl := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ l
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, hl, ihp]
  | consumeFirstM K l p mk ihp =>
    have hl := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ l
    have hmk := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ mk
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, hl, hmk, ihp]
  | foldM K l z f ihf =>
    have hl := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ l
    have hz := liftE_queries_wBaseQ_zero I Emb tbl stbl w₀ z
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, Comp.renameM_queries, hl, hz, ihf]

theorem liftRed_totalQueries_wBaseQ_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w₀ : I.Tag → ℕ)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed I Emb tbl stbl R).totalQueries (wBaseQ I Emb tbl stbl w₀) (fun _ => 0) q =
      R.totalQueries w₀ (fun _ => 0) q := by
  dsimp only [CostedReduction.totalQueries, liftRed]
  rw [liftC_queries_wBaseQ_eq, liftC_queries_wBaseQ_eq, liftC_queries_wBaseQ_eq]

/-! ### 6.1 Assumption target (`sessPtIface` → `sessBaseIface` + `reSampR`) for `spkLeakRed` / `hop2PrfRedK` -/

/-- `sessPtIface` with `.smp` narrowed from `atomicSamplers ℓ Pt` to `atomicBaseSamplers ℓ Pt`. -/
abbrev sessBaseIface (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    Iface (atomicSig ℓ Pt) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  withBaseSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)

/-- `WireBij` for `sessBaseIface` (identical query tags, domains, codomains, and codecs to `sessPtIface`). -/
@[expose] def sessBaseWireBij (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hI : WireBij W I) :
    WireBij (sessPrimSpec ℓ Pt + W) (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) where
  toQ := (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
  enc_eq := (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).enc_eq
  ofQ := (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ofQ
  ofQ_toQ := (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ofQ_toQ
  toQ_ofQ := (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ_ofQ
  ansBack := (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansBack
  dec_heq := (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).dec_heq
  ansFwd := (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd
  back_fwd := (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).back_fwd
  fwd_back := (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).fwd_back

theorem noSamplePt_sessPt_liftC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    noSamp (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) isSamplePt
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) = true :=
  noSamp_liftC (withAtomicSmp I) _ _ (ptStbl ℓ Pt W I) isSamplePt
    (by rintro (_ | _ | (_ | _ | _ | _)) h <;> simp [isSamplePt, ptStbl] at h ⊢) c

/-- Lift a single-stage reduction over `withAtomicSmp I` onto `sessBaseIface`. -/
@[expose] def liftSessBaseRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) G Cd rIn aIn aOut out where
  σ := R.σ
  init := dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).init
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I R.init)
  handle := dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).handle
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I R.handle)
  finish := dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).finish
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I R.finish)

theorem liftSessBaseRed_eval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).eval Adv x =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).eval Adv x := by
  have hi : ∀ ρ, (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).init.eval ρ =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).init.eval ρ :=
    dropSamplePtC_eval (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _
  have hh : ∀ ρ, (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).handle.eval ρ =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).handle.eval ρ :=
    dropSamplePtC_eval (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _
  have hf : ∀ ρ, (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).finish.eval ρ =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).finish.eval ρ :=
    dropSamplePtC_eval (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _
  have himpl : (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).impl =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).impl := by
    funext q
    cases q with
    | inl _ => rfl
    | inr _ =>
      ext s
      simp only [CostedReduction.impl, handlerImpl, hh]
      rfl
  simp only [CostedReduction.eval, himpl, hi, hf]
  rfl

theorem liftSessBaseRed_totalCost {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) (q : ℕ) :
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).totalCost q =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalCost q := by
  have hi : (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).init.cost =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).init.cost :=
    dropSamplePtC_cost (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _
  have hh : (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).handle.cost =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).handle.cost :=
    dropSamplePtC_cost (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _
  have hf : (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).finish.cost =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).finish.cost :=
    dropSamplePtC_cost (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _
  simp only [CostedReduction.totalCost, hi, hh, hf]

theorem liftSessBaseRed_totalQueries {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (wTag : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) (q : ℕ) :
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).totalQueries wTag (fun _ => 0) q =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalQueries
          wTag (fun _ => 0) q := by
  let J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let R' := liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R
  have hi := dropSamplePtC_queries (J := J) wTag R'.init
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I R.init)
  have hh := dropSamplePtC_queries (J := J) wTag R'.handle
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I R.handle)
  have hf := dropSamplePtC_queries (J := J) wTag R'.finish
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I R.finish)
  show (dropSamplePtC (J := J) R'.init _).queries (I := withBaseSmp J) wTag (fun _ => 0) +
      q * (dropSamplePtC (J := J) R'.handle _).queries (I := withBaseSmp J) wTag (fun _ => 0) +
      (dropSamplePtC (J := J) R'.finish _).queries (I := withBaseSmp J) wTag (fun _ => 0) =
    R'.init.queries (I := withAtomicSmp J) wTag (fun _ => 0) +
      q * R'.handle.queries (I := withAtomicSmp J) wTag (fun _ => 0) +
      R'.finish.queries (I := withAtomicSmp J) wTag (fun _ => 0)
  rw [hi, hh, hf]

/-- Word-by-word uniform sampler function on `sessBaseIface` for `0 < w`. -/
@[expose] def sessBaseReSampFn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) :
    SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) s

/-- `WireBij` for `reSampI (sessBaseIface …) (sessBaseReSampFn … w hw0)`. -/
@[expose] def sessBaseReSampWireBij (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (hI : WireBij W I) :
    WireBij (sessPrimSpec ℓ Pt + W)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessBaseReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) where
  toQ := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
  enc_eq := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).enc_eq
  ofQ := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ofQ
  ofQ_toQ := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ofQ_toQ
  toQ_ofQ := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ_ofQ
  ansBack := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansBack
  dec_heq := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).dec_heq
  ansFwd := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd
  back_fwd := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).back_fwd
  fwd_back := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).fwd_back

private theorem deqS_simAdv_of_fwdU {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (P : SessPrimArgs ℓ Pt)
    {coin : QueryImpl unifSpec (OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)))}
    (hcoin : ∀ n, coin n = ramLiftCoins (sessPrimSpec ℓ Pt + W) n)
    {α : Type} {U V : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α}
    (hUV : DEqS coin U V) :
    AdvEq (simulateQ (P.simAdv W) U) (simulateQ (P.simAdv W) V) := by
  intro σ impl hc s
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine hUV σ (impl ∘ₛ P.simAdv W) (fun n s' => ?_) s
  rw [hcoin n, QueryImpl.simulateQ_compose]
  simpa [SessPrimArgs.simAdv, ramLiftCoins, MapsCongr.advCoin] using hc n s'

/-- **`AdvRedOK` for `compileRedB` on `liftSessBaseRed`** (`RAMMacros.none`). -/
theorem advRedOK_sessBaseCompileB {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {B : ℕ} (hB35 : B ≤ 35) (w : ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    [iD : BitCodec (Σ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote)]
    [iP : BitCodec (Σ q : (Σ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote),
      (wireSpec (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)).Range q)]
    (hI : WireBij W I)
    (hiD : iD = (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec)
    (hiP : iP = (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (g : GameWireCodec G) (dIn : rIn.denote) (dA : aIn.denote)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool)
    (rc : RedCode) {n qF c cX cW c0 : ℕ}
    (hL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hC : CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q))
    (hD : (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc).descBits <
      2 ^ 64)
    (hover : phaseOverhead rc.init + qF * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * c + cW * (qF + 1) * (n + 1) + c0)
    (hcost : (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalCost qF ≤ c)
    (hcX : 35 + cX ≤ 1024) (hcW : cW ≤ 1024) (hc0 : c0 ≤ 1024)
    (hS : (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc).tStep ≤
      ramTime c qF n)
    (hCh : RAMHandleChainHaltsWithin
      ((advWire ℓ Pt W g dIn dA).withBridge
        (wireBridgeT (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)))
      (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc)
      w RAMMacros.none qF n (ramBudget w n (ramTime c qF n)).space) :
    AdvRedOK (ℓ := ℓ) (Pt := Pt) W g dIn dA w n qF c
      (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc) := by
  subst hiD hiP
  let _ := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec
  let _ := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec
  exact compileJ_bounded hB35 w RAMMacros.none E EC
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc
    (ofBij (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI))
    (advWire ℓ Pt W g dIn dA) hL hC hD hover
    ((liftSessBaseRed_totalCost R qF).trans_le hcost) hcX hcW hc0 hS hCh

/-- Word-by-word uniform sampler function on `sessIface … (withBaseSmp I)` for `0 < w`. -/
@[expose] def sessRestReSampFn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) :
    SampFn (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I)) :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) s

/-- `WireBij` for `reSampI (sessIface … (withBaseSmp I)) (sessRestReSampFn … w hw0)`. -/
@[expose] def sessRestReSampWireBij (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w)
    (hI : WireBij W (withBaseSmp I)) :
    WireBij (sessPrimSpec ℓ Pt + W)
      (reSampI (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
        (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) where
  toQ := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).toQ
  enc_eq := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).enc_eq
  ofQ := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).ofQ
  ofQ_toQ := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).ofQ_toQ
  toQ_ofQ := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).toQ_ofQ
  ansBack := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).ansBack
  dec_heq := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).dec_heq
  ansFwd := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).ansFwd
  back_fwd := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).back_fwd
  fwd_back := (sessWireBij ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I) hI).fwd_back

/-- `sessCoinPtIface` with `.smp` narrowed from `atomicSamplers ℓ Pt` to `atomicBaseSamplers ℓ Pt`. -/
abbrev sessCoinBaseIface (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Iface (atomicSig ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt) :=
  withBaseSmp (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)

/-- `WireBij (sessPrimSpec ℓ Pt)` for `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseWireBij (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    WireBij (sessPrimSpec ℓ Pt) (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) where
  toQ := (sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam).toQ
  enc_eq := (sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam).enc_eq
  ofQ := (sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam).ofQ
  ofQ_toQ := (sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam).ofQ_toQ
  toQ_ofQ := (sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam).toQ_ofQ
  ansBack := (sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam).ansBack
  dec_heq := (sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam).dec_heq
  ansFwd := (sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam).ansFwd
  back_fwd := (sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam).back_fwd
  fwd_back := (sessCoinPtWireBij ℓ Pt C K Dh encPt encT decT lam).fwd_back

theorem noSamplePt_sessCoinPt_liftC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    noSamp (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) isSamplePt
      (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c) = true :=
  noSamp_liftC (coinOnlyIface ℓ Pt) _ _ (ptStblC ℓ Pt) isSamplePt
    (by rintro (_ | _ | (_ | _ | _ | _)) h <;> simp [isSamplePt, ptStblC] at h ⊢) c

/-- Lift a single-stage `coinOnlyIface ℓ Pt` reduction onto `sessCoinBaseIface`. -/
@[expose] def liftSessCoinBaseRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) G Cd rIn aIn aOut out where
  σ := R.σ
  init := dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).init
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam R.init)
  handle := dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).handle
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam R.handle)
  finish := dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).finish
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam R.finish)

theorem liftSessCoinBaseRed_eval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).eval Adv x =
      (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).eval Adv x := by
  have hi : ∀ ρ, (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).init.eval ρ =
      (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).init.eval ρ :=
    dropSamplePtC_eval (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) _ _
  have hh : ∀ ρ, (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).handle.eval ρ =
      (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).handle.eval ρ :=
    dropSamplePtC_eval (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) _ _
  have hf : ∀ ρ, (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).finish.eval ρ =
      (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).finish.eval ρ :=
    dropSamplePtC_eval (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) _ _
  have himpl : (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).impl =
      (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).impl := by
    funext q
    cases q with
    | inl _ => rfl
    | inr _ =>
      ext s
      simp only [CostedReduction.impl, handlerImpl, hh]
      rfl
  simp only [CostedReduction.eval, himpl, hi, hf]
  rfl

theorem liftSessCoinBaseRed_totalQueries {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (wTag : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag → ℕ)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out) (q : ℕ) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).totalQueries wTag (fun _ => 0) q =
      (liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R).totalQueries
          wTag (fun _ => 0) q := by
  let J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam
  let R' := liftRed (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) R
  have hi := dropSamplePtC_queries (J := J) wTag R'.init
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam R.init)
  have hh := dropSamplePtC_queries (J := J) wTag R'.handle
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam R.handle)
  have hf := dropSamplePtC_queries (J := J) wTag R'.finish
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam R.finish)
  show (dropSamplePtC (J := J) R'.init _).queries (I := withBaseSmp J) wTag (fun _ => 0) +
      q * (dropSamplePtC (J := J) R'.handle _).queries (I := withBaseSmp J) wTag (fun _ => 0) +
      (dropSamplePtC (J := J) R'.finish _).queries (I := withBaseSmp J) wTag (fun _ => 0) =
    R'.init.queries (I := withAtomicSmp J) wTag (fun _ => 0) +
      q * R'.handle.queries (I := withAtomicSmp J) wTag (fun _ => 0) +
      R'.finish.queries (I := withAtomicSmp J) wTag (fun _ => 0)
  rw [hi, hh, hf]

/-- Word-by-word uniform sampler function on `sessCoinBaseIface` for `0 < w`. -/
@[expose] def sessCoinBaseReSampFn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    SampFn (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) s

/-- `WireBij` for `reSampI (sessCoinBaseIface …) (sessCoinBaseReSampFn … w hw0)`. -/
@[expose] def sessCoinBaseReSampWireBij (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    WireBij (sessPrimSpec ℓ Pt)
      (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)) where
  toQ := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).toQ
  enc_eq := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).enc_eq
  ofQ := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).ofQ
  ofQ_toQ := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).ofQ_toQ
  toQ_ofQ := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).toQ_ofQ
  ansBack := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).ansBack
  dec_heq := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).dec_heq
  ansFwd := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).ansFwd
  back_fwd := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).back_fwd
  fwd_back := (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).fwd_back

end ReSampBridges

end Computational.Proofs.WordRAM.Session.LiftCompileSessPt
