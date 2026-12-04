/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Session.StatementComposed  -- proof-setup: allow-public-import Fig8CostedReds and SessionCostedReductions appear in exported compile signatures
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import DEqS, reSampI, and reSampR appear in exported simulation hole and agreement signatures
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import unifSampR and atomicBaseRand appear in exported simulation hole signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import concrete WireBij instances appear in exported compile hole structures
public import Computational.Proofs.WordRAM.Session.LiftCompileSess  -- proof-setup: allow-public-import WireBijIso, LiftCompileJ, OpQuerySess, and HeadlineRAM types appear in exported signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEq, AdvEqW, and WFits appear in exported simulation hole and agreement signatures
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.WordRAM.Form1.AdvTransfer
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Lift-and-compile assembly for Figure 8, outer Session simulators, and `DeliverForge` (SC3)

**Not trusted.** Compiles the Figure 8 reduction bundle (`Fig8CostedReds` → `Fig8RAMReds`), the
outer Session-to-Figure 8 simulators (`simFig8`, `simDeliverForge`), and the seven top-level
`DeliverForge` reductions (`challSimDF`, `B_cka`, `B_prng`, `B_fs`, `B_cka_u`, `B_prng_u`,
`B_fs_u`) onto the trusted Session word-RAM wires (`HeadlineRAM.lean`), using the concrete
two-sided `WireBij` instances from `Session/Fig8WireBij.lean`:

* **§1 Zero-overhead `Ops.inl` embedding** (`inlOpsE`, `inlOpsC`, `inlOpsRed`, `fig8ToSessOps`):
  embeds `atomicFig8Ops` reductions into `atomicSessionOps` with exact `.eval` and `.totalCost`
  preservation, so all 19 reductions share a uniform `atomicSessionOps` lift-and-compile pipeline.
* **§2 `sessTblL` + `ptStbl` lift, `sessBaseIface` narrowing, and `DEqS` / `CoinPathSub` simulation**
  (`ptStbl`, `sessPtIface`, `sessBaseIface`, `sessBaseWireBij`, `liftSessBaseRed`,
  `sessReSampFn`, `runAdv_sessBaseCompileB_eq_reSamp`, `runAdv_sessBaseCompileB_deqS`,
  `runAdv_sessBaseCompileB_coinPathSub`, `advRedOK_sessBaseCompileB`):
  routes `.sample (.base .pt)` on `atomicSamplers ℓ Pt` to `⟨.samplePt, ()⟩` in `sessPrimSpec ℓ Pt`,
  strips the unused `.base .pt` sampler tag down to `atomicBaseSamplers ℓ Pt` (`sessBaseIface`) so
  `UnifSampRandAtomic.atomicSampCodeR` applies directly at `RAMMacros.none`, and relates `runAdv`
  to `R.eval` via `ReSampDist.DEqS (ramLiftCoins W)` (together with `CoinPathSub` path inclusion).
  **Why `DEqS` instead of syntactic `=`**: `SessionSecureRAM` quantifies `∀ w, RAMWordWindow w`
  (`64 ≤ w ≤ 128`) at `RAMMacros.none`; at `w = 64`, word-RAM `.rand` only issues `unifSpec` coin
  queries `< 2 ^ 64`, whereas `R.eval` samples 128/256/512-bit coins as single `unifSpec` draws, so
  syntactic equality in `OracleComp (unifSpec + W)` is unsatisfiable at `w = 64`.
* **§3 Target-wire codec laws** (`cka_primAdd_*`, `prng_primAdd_*`, `fs_primAdd_*`,
  `fig8_primAdd_*`, `fig8DF_primAdd_*`) from `LawfulBitCodec Pt`.
* **§4 Generic single-reduction compile packaging** (`SessRedParams`, `compileSessAdv`,
  `compileFig8Adv`, `SessAdvBoundHoles`, `SessAdvSimHoles`, `compileSessAdv_ok`,
  `compileSessAdv_runAdv`, `compileSessAdv_coinPathSub`, `compileFig8Adv_runAdv`,
  `compileFig8Adv_coinPathSub`).
* **§5 Bundle assembly** (`compileFig8Reds`, `fig8RAMRedsOK_compile`, `Fig8CompileAgree`,
  `fig8CompileAgree_of_holes`, `Fig8CompilePathSub`, `fig8CompilePathSub_of_holes`,
  `OuterDFCompiled`, `compileOuterDF`, `outerDF_advRedOK_compile`, `OuterDFCompileAgree`,
  `outerDFCompileAgree_of_holes`, `OuterDFCompilePathSub`, `outerDFCompilePathSub_of_holes`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec CanonBitCodec OracleRAMTransducer RAMMacros RAMSnapshot
  RAMHandleChainHaltsWithin GameWireCodec capDec capQ ramLiftCoins)
open MainSecurity.RAMBound (ramBudget ramTime unifBridge)
open ReductionDsl (Sig Ty Var Env Ops Iface GameCodec Expr Comp CostedReduction handlerImpl
  iterM findML anyML mapML consumeFirstML foldML UniformSamplerTag unifSamplers AtomicBaseUnif
  atomicBaseSamplers AtomicUnifBase atomicSamplers atomicSig atomicPtEncOps atomicPtDecOps
  atomicCurveCheckOps atomicSymOps AtomicSymOp atomicGroupOps AtomicGroupOp atomicSpqrKemOps
  AtomicSpqrKemOp atomicFsOps atomicFig8Ops atomicSessionOps ckaTargetIface prngTargetIface
  fsaeadHeaderIface fig8SmIface fig8SmIfaceDF isGameQuery)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl withOpQ guardQ liftE liftC
  liftRed AnsOK WireBij simulateQ_liftRed_eval liftRed_totalQueries_le_totalCost)
open Computational.Proofs.ReductionDsl.OpQuerySess (TblOK sessTbl sessTblL fsTbl fig8Tbl
  PrimDet sessTbl_ok symIn symOut symInv symOutInv symIn_symInv symInv_symIn symOut_symOutInv
  symOutInv_symOut grpIn grpOut grpInv grpOutInv grpIn_grpInv grpInv_grpIn grpOut_grpOutInv
  grpOutInv_grpOut spqrIn spqrOut spqrInv spqrOutInv spqrIn_spqrInv spqrInv_spqrIn
  spqrOut_spqrOutInv spqrOutInv_spqrOut)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries
  AnswersInSInvQ answersInSInvQ_comp_wireBridge compQFit phaseOverhead
  compileRedB_eval_eqR_stateful compileRedB_eval_eqR_stateful_q)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR cost_reSampC
  totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS run_simulateQ_capQ)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW ImplWFit WFits advCoin
  advEqW_true_iff)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (cntSim run_simulateQ_cntSim_query_bind
  SimBound simBound_of_isQueryBoundP isQueryBoundP_of_bind_mem_support
  simulateQ_capQ_eq_of_simBound wQ)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_primAdd_domain
  canon_primAdd_sigma)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ compileJ_eval_wire
  compileJ_bounded)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij ckaTarget_fwdU prngWireBij
  prngTarget_fwdU fsaeadHeaderWireBij fsaeadHeader_fwdU fig8SmWireBij fig8Sm_fwdU fig8SmDFWireBij
  fig8SmDF_fwdU)
open SessionPrim (SessPrimQuery sessPrimSpec isSessPrimSample sessPrimImpl)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (Fig8CostedReds)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes SessAdv Fig8AdvDF Fig8Maps SessionCostedReductions
  ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (SessPrimArgs runAdv advWire advCls advDflt AdvRedOK Fig8RAMReds
  Fig8RAMRedsOK SessG Fig8G Fig8DFG FsG CkaG PrngG gameOf lawful_ckaG_domain lawful_ckaG_sigma
  lawful_prngG_domain lawful_prngG_sigma lawful_fsG_domain lawful_fsG_sigma lawful_fig8G_domain
  canon_fig8G_sigma lawful_fig8DFG_domain canon_fig8DFG_sigma)

namespace Computational.Proofs.WordRAM.Session.Fig8Compile

/-! ## 1. Zero-overhead `Ops.inl` embedding (`O₁ → Ops.sum O₁ O₂`) -/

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
  | var _ | unit | bool _ | nat _ | none | nil => simp only [inlOpsE, Expr.eval]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    simp only [inlOpsE, Expr.eval, iha ρ, ihb ρ]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih =>
    simp only [inlOpsE, Expr.eval, ih ρ]
  | ite _ _ _ ihc iha ihb =>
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
  | tconst _ ih =>
    funext _
    exact ih ρ
  | tset _ _ _ ihm ihi iha =>
    funext j
    simp only [inlOpsE, Expr.eval, ihm ρ, ihi ρ, iha ρ]

theorem inlOpsE_cost {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) :
    (inlOpsE (O₂ := O₂) e).cost = e.cost := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb =>
    simp only [inlOpsE, Expr.cost, iha, ihb]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih =>
    simp only [inlOpsE, Expr.cost, ih]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp only [inlOpsE, Expr.cost, ih1, ih2, ih3]
  | op o _ ih => exact congrArg (· + O₁.cost o) ih

/-- Embed a monadic DSL computation over `O₁` into `Ops.sum O₁ O₂` along `.inl`. -/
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
  | ret e => simp only [inlOpsC, Comp.eval, inlOpsE_eval]
  | bind _ _ ihc ihk =>
    simp only [inlOpsC, Comp.eval, ihc ρ]
    exact bind_congr fun x => ihk (.cons x ρ)
  | ite _ _ _ ihc ihd =>
    simp only [inlOpsC, Comp.eval, inlOpsE_eval, ihc ρ, ihd ρ]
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
  induction c with
  | ret _ | sample _ _ | query _ _ => simp only [inlOpsC, Comp.cost, inlOpsE_cost]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [inlOpsC, Comp.cost, inlOpsE_cost, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
    simp only [inlOpsC, Comp.cost, inlOpsE_cost, ih]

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

/-- Embed an `atomicFig8Ops` reduction into `atomicSessionOps` (two left-injections). -/
@[expose] def fig8ToSessOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I G Cd rIn aIn aOut out) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I G Cd rIn aIn aOut out :=
  inlOpsRed (inlOpsRed R)

theorem fig8ToSessOps_eval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I G Cd rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (fig8ToSessOps K decT R).eval A x = R.eval A x :=
  (inlOpsRed_eval _ A x).trans (inlOpsRed_eval R A x)

theorem fig8ToSessOps_totalCost {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I G Cd rIn aIn aOut out)
    (q : ℕ) :
    (fig8ToSessOps K decT R).totalCost q = R.totalCost q :=
  (inlOpsRed_totalCost _ q).trans (inlOpsRed_totalCost R q)

end InlOps

/-! ## 2. `sessTblL` + `ptStbl` lift, `sessBaseIface` narrowing, and `DEqS` / `CoinPathSub` -/

section SessBaseLift

/-- View an interface over `atomicSig ℓ Pt` with sampler table fixed to `atomicSamplers ℓ Pt`.
Definitionally equal (`rfl`) to `I` on `ckaTargetIface`, `prngTargetIface`, `fsaeadHeaderIface`,
`fig8SmIface`, `fig8SmIfaceDF`, `ptPrfTargetIface`, and `coinOnlyIface`. -/
@[expose, reducible] def withAtomicSmp {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {ι : Type}
    {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) : Iface (atomicSig ℓ Pt) T :=
  { I with smp := atomicSamplers ℓ Pt }

/-- View an interface over `atomicSig ℓ Pt` with sampler table narrowed to `atomicBaseSamplers ℓ Pt`
(dropping the `.base .pt` sampler tag once `ptStbl` has rewritten it into `⟨.samplePt, ()⟩`). -/
@[expose, reducible] def withBaseSmp {ℓ : ℕ} {Pt : Type} {ι : Type}
    {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) : Iface (atomicSig ℓ Pt) T :=
  { I with smp := atomicBaseSamplers ℓ Pt }

/-- Sampler-as-query table routing `.base .pt` on `atomicSamplers ℓ Pt` to `⟨.samplePt, ()⟩` in
`sessPrimSpec ℓ Pt`, leaving bitvector, bit, and index samplers coin-only. -/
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

/-- The lifted Session interface with `sessTblL` and `ptStbl` (no `RestQ` needed: all 7 `SessOp`
constructors are covered directly by `withOpQ`). -/
abbrev sessPtIface (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    Iface (atomicSig ℓ Pt) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)

/-- `sessPtIface` with `.smp` narrowed from `atomicSamplers ℓ Pt` to `atomicBaseSamplers ℓ Pt`
(eliminating the unused `.base .pt` tag so `UnifSampRandAtomic.atomicSampCodeR` applies directly
under `RAMMacros.none`). -/
abbrev sessBaseIface (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    Iface (atomicSig ℓ Pt) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  withBaseSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)

section WireBijPt

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hI : WireBij W I)

/-- Query renaming from `sessPtIface` onto `sessPrimSpec ℓ Pt + W`. -/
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

/-- Inverse query renaming from `sessPrimSpec ℓ Pt + W` onto `sessPtIface`. -/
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

/-- Answer decoding on `sessPtIface`. -/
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

/-- Answer encoding on `sessPtIface`. -/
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
/-- Splits a `sessPtIface` tag into its constructor cases. -/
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

/-- **`WireBij (sessPrimSpec ℓ Pt + W)` for `sessBaseIface`** (definitionally identical query tags,
domains, codomains, encodings, and decodings to `sessPtIface`). -/
@[expose] def sessBaseWireBij :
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

end WireBijPt

/-! ### Stripping the unused `.base .pt` sampler tag after `liftRed` with `ptStbl` -/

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
  induction c generalizing Δ <;> simp only [Comp.renameM, noSamp, *]

private theorem noSamp_guardQ {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {J : Iface S T}
    (bad : J.smp.Samp → Bool) (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (c : Comp O J Γ t) (hc : noSamp bad c = true) :
    noSamp bad (guardQ tbl e c) = true := by
  unfold guardQ
  split_ifs
  · rfl
  · exact hc

private theorem noSamp_liftE {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (bad : (withOpQ I Emb tbl stbl).smp.Samp → Bool) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) :
    noSamp (J := withOpQ I Emb tbl stbl) bad (liftE I Emb tbl stbl e) = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih =>
    simp only [liftE]
    split_ifs
    · simp only [noSamp, ih, Bool.and_self]
    · exact noSamp_guardQ bad tbl _ _ (by simp only [noSamp, ih, Bool.and_self])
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
  | ite _ _ _ ih1 ih2 =>
    rename_i ih3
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
      (by simp only [noSamp, Comp.wk1, Comp.wk2, noSamp_renameM, ih1, ih2, ih3, Bool.and_self])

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
  | ite _ _ _ ih1 ih2 =>
    simp only [liftC]
    split_ifs
    · simp only [noSamp, ih1, ih2, Bool.and_self]
    · simp only [noSamp, Comp.wk1, noSamp_renameM, noSamp_liftE, ih1, ih2, Bool.and_self]
  | caseOpt _ _ _ ih1 ih2 =>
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
      by_cases hq : Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e = true
      · simp only [hq, ↓reduceIte]; rfl
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, noSamp, noSamp_liftE, Bool.and_self]
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      have hb : bad s = false := Bool.eq_false_iff.mpr fun h => hs (hbad s h)
      by_cases hq : Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e = true
      · simp only [hq, ↓reduceIte, noSamp, hb, Bool.not_false]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, noSamp, noSamp_liftE, hb, Bool.not_false,
          Bool.and_self]
  | query _ e =>
    simp only [liftC]
    by_cases hq : Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e = true
    · simp only [hq, ↓reduceIte]; rfl
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, noSamp, noSamp_liftE, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    simp only [liftC]
    split_ifs
    · simp only [noSamp, ih]
    · simp only [noSamp, noSamp_renameM, noSamp_liftE, ih, Bool.and_self]
  | consumeFirstM _ _ _ _ ih =>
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

theorem noSamplePt_liftC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp I) Γ t) :
    noSamp (J := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl
        (ptStbl ℓ Pt W I)) isSamplePt
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (ptStbl ℓ Pt W I) c) =
      true :=
  noSamp_liftC (withAtomicSmp I) _ tbl (ptStbl ℓ Pt W I) isSamplePt
    (by rintro (_ | _ | (_ | _ | _ | _)) h <;> simp [isSamplePt, ptStbl] at h ⊢) c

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
  | findM _ _ _ ih =>
    have hp := funext fun x => ih h (.cons x ρ)
    simp only [dropSamplePtC, Comp.eval, hp]
  | anyM _ _ _ ih =>
    have hp := funext fun x => ih h (.cons x ρ)
    simp only [dropSamplePtC, Comp.eval, hp]
  | mapM _ _ _ ih =>
    have hf := funext fun x => ih h (.cons x ρ)
    simp only [dropSamplePtC, Comp.eval, hf]
  | consumeFirstM _ _ _ _ ih =>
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

/-- Lift an `atomicSessionOps` reduction via `sessTblL` + `ptStbl` and narrow its sampler table
from `atomicSamplers ℓ Pt` to `atomicBaseSamplers ℓ Pt` (`sessBaseIface`). -/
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
  init := dropSamplePtC
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).init
    (noSamplePt_liftC W I _ R.init)
  handle := dropSamplePtC
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).handle
    (noSamplePt_liftC W I _ R.handle)
  finish := dropSamplePtC
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).finish
    (noSamplePt_liftC W I _ R.finish)

theorem liftSessBaseRed_eval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).eval A x =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).eval A x := by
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
    | inr t =>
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
    [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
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
  have hi := dropSamplePtC_queries (J := J) wTag R'.init (noSamplePt_liftC W I _ R.init)
  have hh := dropSamplePtC_queries (J := J) wTag R'.handle (noSamplePt_liftC W I _ R.handle)
  have hf := dropSamplePtC_queries (J := J) wTag R'.finish (noSamplePt_liftC W I _ R.finish)
  show (dropSamplePtC (J := J) R'.init (noSamplePt_liftC W I _ R.init)).queries
        (I := withBaseSmp J) wTag (fun _ => 0) +
      q * (dropSamplePtC (J := J) R'.handle (noSamplePt_liftC W I _ R.handle)).queries
        (I := withBaseSmp J) wTag (fun _ => 0) +
      (dropSamplePtC (J := J) R'.finish (noSamplePt_liftC W I _ R.finish)).queries
        (I := withBaseSmp J) wTag (fun _ => 0) =
    R'.init.queries (I := withAtomicSmp J) wTag (fun _ => 0) +
      q * R'.handle.queries (I := withAtomicSmp J) wTag (fun _ => 0) +
      R'.finish.queries (I := withAtomicSmp J) wTag (fun _ => 0)
  rw [hi, hh, hf]

/-! ### `reSampEC` and invariance of `compileRedB` under `reSampR` -/

/-- View `EC : ExtCodeC O J` over `reSampI J f` (whose sampler tags, domains, codomains, query
tags, and costs are definitionally identical to `J`'s). -/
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

/-- Word-by-word uniform sampler table on `sessBaseIface` for positive word width `0 < w`:
`reSampI (sessBaseIface …) (sessReSampFn … w hw0)` has `.smp` definitionally equal to
`unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0)`. -/
@[expose] def sessReSampFn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) :
    SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) s

private theorem sessReSampFn_support_sub {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {w : ℕ} (hw0 : 0 < w)
    (s : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.Samp)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.sDom s).denote) :
    ∀ v ∈ support (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0 s x),
      v ∈ support ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.samp s x) := by
  rcases s with _ | _ | (_ | _ | _)
  · exact fun _ hv => hv
  · exact fun _ hv => hv
  · intro v _; simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers,
      AtomicBaseUnif.sort]; exact Set.mem_univ _
  · intro v _; simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers,
      AtomicBaseUnif.sort]; exact Set.mem_univ _
  · intro v _; simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers,
      AtomicBaseUnif.sort]; exact Set.mem_univ _

/-! ### `CoinPathSub`: continuation-passing `IsQueryBoundP` and `AllGameQueries` transfer -/

/-- Continuation-passing coin-path inclusion on `OracleComp (unifSpec + W)`: every non-coin
`IsQueryBoundP` and every `AllGameQueries` predicate holding on `b >>= k` also holds on `a >>= k`.
Holds whenever `a` replaces coin sub-computations `q` in `b` by `p` with `support p ⊆ support q`. -/
structure CoinPathSub {ιW : Type} {W : OracleSpec ιW} {α : Type}
    (a b : OracleComp (unifSpec + W) α) : Prop where
  run : ∀ {β : Type} (k : α → OracleComp (unifSpec + W) β),
    (∀ (P : (unifSpec + W).Domain → Prop) [DecidablePred P],
      (∀ u, ¬ P (.inl u)) → ∀ n, IsQueryBoundP (b >>= k) P n → IsQueryBoundP (a >>= k) P n) ∧
    (∀ Q_in : W.Domain → Prop, AllGameQueries Q_in (b >>= k) → AllGameQueries Q_in (a >>= k))

theorem CoinPathSub.refl {ιW : Type} {W : OracleSpec ιW} {α : Type}
    (a : OracleComp (unifSpec + W) α) : CoinPathSub a a :=
  ⟨fun _ => ⟨fun _ _ _ _ h => h, fun _ h => h⟩⟩

theorem CoinPathSub.trans {ιW : Type} {W : OracleSpec ιW} {α : Type}
    {a b c : OracleComp (unifSpec + W) α} (h₁ : CoinPathSub a b) (h₂ : CoinPathSub b c) :
    CoinPathSub a c :=
  ⟨fun k => ⟨fun P _ hP n h => (h₁.run k).1 P hP n ((h₂.run k).1 P hP n h),
    fun Q h => (h₁.run k).2 Q ((h₂.run k).2 Q h)⟩⟩

theorem CoinPathSub.isQueryBoundP {ιW : Type} {W : OracleSpec ιW} {α : Type}
    {a b : OracleComp (unifSpec + W) α} (h : CoinPathSub a b)
    (P : (unifSpec + W).Domain → Prop) [DecidablePred P] (hP : ∀ u, ¬ P (.inl u)) {n : ℕ}
    (hb : IsQueryBoundP b P n) : IsQueryBoundP a P n := by
  simpa only [bind_pure] using (h.run pure).1 P hP n (by simpa only [bind_pure] using hb)


private theorem isQueryBoundP_bind_mono_right {ι : Type} {sp : OracleSpec ι} {α β : Type}
    (oa : OracleComp sp α) {f g : α → OracleComp sp β}
    {P : sp.Domain → Prop} [DecidablePred P]
    (hfg : ∀ x n, IsQueryBoundP (g x) P n → IsQueryBoundP (f x) P n) :
    ∀ n, IsQueryBoundP (oa >>= g) P n → IsQueryBoundP (oa >>= f) P n := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro n h
    simpa only [pure_bind] using hfg x n (by simpa only [pure_bind] using h)
  | query_bind t m ih =>
    intro n h
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h ⊢
    exact ⟨h.1, fun u => ih u _ (h.2 u)⟩

private theorem allGameQueries_bind_mono_right {ιW : Type} {W : OracleSpec ιW} {α β : Type}
    (oa : OracleComp (unifSpec + W) α) {f g : α → OracleComp (unifSpec + W) β}
    {Q_in : W.Domain → Prop}
    (hfg : ∀ x, AllGameQueries Q_in (g x) → AllGameQueries Q_in (f x)) :
    AllGameQueries Q_in (oa >>= g) → AllGameQueries Q_in (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro h
    simpa only [pure_bind] using hfg x (by simpa only [pure_bind] using h)
  | query_bind q m ih =>
    rcases q with u | t
    · intro h
      simp only [bind_assoc, AllGameQueries] at h ⊢
      exact fun r => ih r (h r)
    · intro h
      simp only [bind_assoc, AllGameQueries] at h ⊢
      exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem CoinPathSub.bind {ιW : Type} {W : OracleSpec ιW} {α γ : Type}
    {a b : OracleComp (unifSpec + W) α} {f g : α → OracleComp (unifSpec + W) γ}
    (h : CoinPathSub a b) (hfg : ∀ x, CoinPathSub (f x) (g x)) :
    CoinPathSub (a >>= f) (b >>= g) := by
  refine ⟨fun {β} k => ⟨fun P _ hP n hb => ?_, fun Q_in hb => ?_⟩⟩
  · rw [bind_assoc] at hb ⊢
    exact isQueryBoundP_bind_mono_right a (fun x n' hn' => ((hfg x).run k).1 P hP n' hn') n
      ((h.run (fun x => g x >>= k)).1 P hP n hb)
  · rw [bind_assoc] at hb ⊢
    exact allGameQueries_bind_mono_right a (fun x hx => ((hfg x).run k).2 Q_in hx)
      ((h.run (fun x => g x >>= k)).2 Q_in hb)

theorem CoinPathSub.map {ιW : Type} {W : OracleSpec ιW} {α γ : Type}
    {a b : OracleComp (unifSpec + W) α} (h : CoinPathSub a b) (f : α → γ) :
    CoinPathSub (f <$> a) (f <$> b) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun _ => CoinPathSub.refl _

private theorem isQueryBoundP_ramLiftCoins_bind_iff {ιW : Type} {W : OracleSpec ιW}
    {α β : Type} (p : ProbComp α) (k : α → OracleComp (unifSpec + W) β)
    (P : (unifSpec + W).Domain → Prop) [DecidablePred P] (hP : ∀ u, ¬ P (.inl u))
    (n : ℕ) :
    IsQueryBoundP (simulateQ (ramLiftCoins W) p >>= k) P n ↔
      ∀ x ∈ support p, IsQueryBoundP (k x) P n := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u mp ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ramLiftCoins, bind_assoc,
      support_bind, support_query, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    change IsQueryBoundP (liftM ((unifSpec + W).query (.inl u)) >>=
        fun r => simulateQ (ramLiftCoins W) (mp r) >>= k) P n ↔ _
    rw [isQueryBoundP_query_bind_iff]
    simp only [hP u, not_false_eq_true, true_or, true_and]
    exact ⟨fun h x ⟨r, hx⟩ => (ih r).mp (h r) x hx,
      fun h r => (ih r).mpr fun x hx => h x ⟨r, hx⟩⟩

private theorem allGameQueries_ramLiftCoins_bind_iff {ιW : Type} {W : OracleSpec ιW}
    {α β : Type} (p : ProbComp α) (k : α → OracleComp (unifSpec + W) β)
    (Q_in : W.Domain → Prop) :
    AllGameQueries Q_in (simulateQ (ramLiftCoins W) p >>= k) ↔
      ∀ x ∈ support p, AllGameQueries Q_in (k x) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [AllGameQueries]
  | query_bind u mp ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ramLiftCoins, bind_assoc,
      AllGameQueries, support_bind, support_query, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨fun h x ⟨r, hx⟩ => (ih r).mp (h r) x hx,
      fun h r => (ih r).mpr fun x hx => h x ⟨r, hx⟩⟩

private theorem CoinPathSub.simCoin {ιW : Type} {W : OracleSpec ιW} {α : Type}
    {p q : ProbComp α} (hsupp : ∀ x ∈ support p, x ∈ support q) :
    CoinPathSub (simulateQ (ramLiftCoins W) p) (simulateQ (ramLiftCoins W) q) :=
  ⟨fun k =>
    ⟨fun P _ hP n hb =>
      (isQueryBoundP_ramLiftCoins_bind_iff p k P hP n).mpr fun x hx =>
        (isQueryBoundP_ramLiftCoins_bind_iff q k P hP n).mp hb x (hsupp x hx),
     fun Q_in hb =>
      (allGameQueries_ramLiftCoins_bind_iff p k Q_in).mpr fun x hx =>
        (allGameQueries_ramLiftCoins_bind_iff q k Q_in).mp hb x (hsupp x hx)⟩⟩

private theorem CoinPathSub.sim_iterM {ιT ιW : Type} {T' : OracleSpec ιT} {W : OracleSpec ιW}
    (sim : QueryImpl T' (OracleComp (unifSpec + W))) {α : Type}
    {f g : α → OracleComp T' α}
    (h : ∀ a, CoinPathSub (simulateQ sim (f a)) (simulateQ sim (g a))) :
    ∀ (n : ℕ) (a : α),
      CoinPathSub (simulateQ sim (iterM f n a)) (simulateQ sim (iterM g n a))
  | 0, _ => by simp only [ReductionDsl.iterM, simulateQ_pure]; exact CoinPathSub.refl _
  | n + 1, a => by
    simp only [ReductionDsl.iterM, simulateQ_bind]
    exact (h a).bind fun b => CoinPathSub.sim_iterM sim h n b

private theorem CoinPathSub.sim_findML {ιT ιW : Type} {T' : OracleSpec ιT} {W : OracleSpec ιW}
    (sim : QueryImpl T' (OracleComp (unifSpec + W))) {α : Type}
    {p q : α → OracleComp T' Bool}
    (h : ∀ a, CoinPathSub (simulateQ sim (p a)) (simulateQ sim (q a))) :
    ∀ l : List α,
      CoinPathSub (simulateQ sim (findML p l)) (simulateQ sim (findML q l))
  | [] => by simp only [ReductionDsl.findML, simulateQ_pure]; exact CoinPathSub.refl _
  | x :: xs => by
    simp only [ReductionDsl.findML, simulateQ_bind]
    refine (h x).bind fun b => ?_
    cases b
    · simpa using CoinPathSub.sim_findML sim h xs
    · simpa using CoinPathSub.refl _

private theorem CoinPathSub.sim_anyML {ιT ιW : Type} {T' : OracleSpec ιT} {W : OracleSpec ιW}
    (sim : QueryImpl T' (OracleComp (unifSpec + W))) {α : Type}
    {p q : α → OracleComp T' Bool}
    (h : ∀ a, CoinPathSub (simulateQ sim (p a)) (simulateQ sim (q a))) :
    ∀ l : List α,
      CoinPathSub (simulateQ sim (anyML p l)) (simulateQ sim (anyML q l))
  | [] => by simp only [ReductionDsl.anyML, simulateQ_pure]; exact CoinPathSub.refl _
  | x :: xs => by
    simp only [ReductionDsl.anyML, simulateQ_bind]
    refine (h x).bind fun b => ?_
    cases b
    · simpa using CoinPathSub.sim_anyML sim h xs
    · simpa using CoinPathSub.refl _

private theorem CoinPathSub.sim_mapML {ιT ιW : Type} {T' : OracleSpec ιT} {W : OracleSpec ιW}
    (sim : QueryImpl T' (OracleComp (unifSpec + W))) {α γ : Type}
    {f g : α → OracleComp T' γ}
    (h : ∀ a, CoinPathSub (simulateQ sim (f a)) (simulateQ sim (g a))) :
    ∀ l : List α,
      CoinPathSub (simulateQ sim (mapML f l)) (simulateQ sim (mapML g l))
  | [] => by simp only [ReductionDsl.mapML, simulateQ_pure]; exact CoinPathSub.refl _
  | x :: xs => by
    simp only [ReductionDsl.mapML, simulateQ_bind, simulateQ_pure]
    exact (h x).bind fun _ => (CoinPathSub.sim_mapML sim h xs).bind fun _ => CoinPathSub.refl _

private theorem CoinPathSub.sim_consumeFirstML {ιT ιW : Type} {T' : OracleSpec ιT}
    {W : OracleSpec ιW} (sim : QueryImpl T' (OracleComp (unifSpec + W))) {α : Type}
    {p q : α → OracleComp T' Bool} (mark : α → α)
    (h : ∀ a, CoinPathSub (simulateQ sim (p a)) (simulateQ sim (q a))) :
    ∀ l : List α,
      CoinPathSub (simulateQ sim (consumeFirstML p mark l))
        (simulateQ sim (consumeFirstML q mark l))
  | [] => by simp only [ReductionDsl.consumeFirstML, simulateQ_pure]; exact CoinPathSub.refl _
  | x :: xs => by
    simp only [ReductionDsl.consumeFirstML, simulateQ_bind]
    refine (h x).bind fun b => ?_
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_pure]
      exact (CoinPathSub.sim_consumeFirstML sim mark h xs).bind fun _ => CoinPathSub.refl _
    · simpa using CoinPathSub.refl _

private theorem CoinPathSub.sim_foldML {ιT ιW : Type} {T' : OracleSpec ιT} {W : OracleSpec ιW}
    (sim : QueryImpl T' (OracleComp (unifSpec + W))) {α γ : Type}
    {f g : α → γ → OracleComp T' γ}
    (h : ∀ a b, CoinPathSub (simulateQ sim (f a b)) (simulateQ sim (g a b))) :
    ∀ (b : γ) (l : List α),
      CoinPathSub (simulateQ sim (foldML f b l)) (simulateQ sim (foldML g b l))
  | _, [] => by simp only [ReductionDsl.foldML, simulateQ_pure]; exact CoinPathSub.refl _
  | b, x :: xs => by
    simp only [ReductionDsl.foldML, simulateQ_bind]
    exact (h x b).bind fun b' => CoinPathSub.sim_foldML sim h b' xs

private theorem CoinPathSub.sim_simulateQ_run {ιT ιW κ' : Type} {T' : OracleSpec ιT}
    {W : OracleSpec ιW} {G' : OracleSpec κ'} {σ' : Type}
    (sim : QueryImpl T' (OracleComp (unifSpec + W)))
    {impl₁ impl₂ : QueryImpl G' (StateT σ' (OracleComp T'))}
    (h : ∀ q s, CoinPathSub (simulateQ sim ((impl₁ q).run s)) (simulateQ sim ((impl₂ q).run s)))
    {α : Type} (oa : OracleComp G' α) (s : σ') :
    CoinPathSub (simulateQ sim ((simulateQ impl₁ oa).run s))
      (simulateQ sim ((simulateQ impl₂ oa).run s)) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => exact CoinPathSub.refl _
  | query_bind t _ ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    exact (h t s).bind fun p => ih p.1 p.2

/-- Projecting out the counter of `cntSim` recovers the underlying `simulateQ` computation. -/
private theorem fst_run_simulateQ_cntSim {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} (ps : ι → Bool) (sim : QueryImpl spec (OracleComp spec')) {α : Type}
    (Y : OracleComp spec α) (s : ℕ) :
    Prod.fst <$> (simulateQ (cntSim ps sim) Y).run s = simulateQ sim Y := by
  induction Y using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind t k ih =>
    rw [run_simulateQ_cntSim_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun u => ih u _

/-- `cntSim` preserves answer invariants (`True`) whenever `impl` answers inside `A`. -/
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

/-- Forwarding `unifSpec` coins via `liftM ((unifSpec + W).query (.inl n))` agrees with `liftM`
from `ProbComp` into `OracleComp (unifSpec + W)`. -/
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

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}

omit [BitCodec Pt] [Inhabited Pt] in
private theorem simAdv_comp_sessBaseFwdU (P : SessPrimArgs ℓ Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {α : Type} (p : ProbComp α) :
    simulateQ (P.simAdv W)
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).liftP p) =
      simulateQ (ramLiftCoins W) p := by
  change simulateQ (P.simAdv W)
    (simulateQ (fun n => simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU n)) p) = _
  rw [← QueryImpl.simulateQ_compose]
  refine congrFun (congrArg (fun f => simulateQ f) (funext fun n => ?_)) p
  change simulateQ (P.simAdv W) (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU n)) = _
  rw [hIU n]
  simp [TEmbed.impl, TEmbed.mid, SessPrimArgs.simAdv, ramLiftCoins]

omit [BitCodec Pt] [Inhabited Pt] in
private theorem coinPathSub_simAdv_reSampC (P : SessPrimArgs ℓ Pt)
    {O : Ops (atomicSig ℓ Pt)} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hsupp : ∀ s x, ∀ v ∈ support (f s x),
      v ∈ support ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.samp s x))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) Γ t) (ρ : Env Γ) :
    CoinPathSub
      (simulateQ (P.simAdv W) ((reSampC f c).eval ρ))
      (simulateQ (P.simAdv W) (c.eval ρ)) := by
  induction c with
  | ret _ => exact CoinPathSub.refl _
  | bind _ _ ihc ihk =>
    simp only [reSampC, Comp.eval, simulateQ_bind]
    exact (ihc ρ).bind fun x => ihk (.cons x ρ)
  | ite _ _ _ ihc ihd =>
    simp only [reSampC, Comp.eval]
    split
    · exact ihc ρ
    · exact ihd ρ
  | caseOpt _ _ _ ihn ihs =>
    simp only [reSampC, Comp.eval]
    split
    · exact ihn ρ
    · exact ihs _
  | caseSum _ _ _ ihl ihr =>
    simp only [reSampC, Comp.eval]
    split
    · exact ihl _
    · exact ihr _
  | sample s e =>
    have hL : simulateQ (P.simAdv W)
        ((reSampC f (Comp.sample s e)).eval ρ) =
        simulateQ (ramLiftCoins W) (f s (e.eval ρ)) :=
      simAdv_comp_sessBaseFwdU (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) P I hIU (f s (e.eval ρ))
    have hR : simulateQ (P.simAdv W) ((Comp.sample s e).eval ρ) =
        simulateQ (ramLiftCoins W)
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.samp s (e.eval ρ)) :=
      simAdv_comp_sessBaseFwdU (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) P I hIU _
    rw [hL, hR]
    exact CoinPathSub.simCoin (hsupp s (e.eval ρ))
  | query _ _ => exact CoinPathSub.refl _
  | iter n e _ ih =>
    exact CoinPathSub.sim_iterM (P.simAdv W) (fun a => ih (.cons a ρ)) n (e.eval ρ)
  | findM _ _ _ ih =>
    exact CoinPathSub.sim_findML (P.simAdv W) (fun x => ih (.cons x ρ)) _
  | anyM _ _ _ ih =>
    exact CoinPathSub.sim_anyML (P.simAdv W) (fun x => ih (.cons x ρ)) _
  | mapM _ _ _ ih =>
    exact CoinPathSub.sim_mapML (P.simAdv W) (fun x => ih (.cons x ρ)) _
  | consumeFirstM _ _ _ _ ih =>
    exact CoinPathSub.sim_consumeFirstML (P.simAdv W) _ (fun x => ih (.cons x ρ)) _
  | foldM _ _ _ _ ih =>
    exact CoinPathSub.sim_foldML (P.simAdv W) (fun x acc => ih (.cons x (.cons acc ρ))) _ _

omit [BitCodec Pt] [Inhabited Pt] in
theorem coinPathSub_simAdv_reSampR (P : SessPrimArgs ℓ Pt)
    {O : Ops (atomicSig ℓ Pt)} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hsupp : ∀ s x, ∀ v ∈ support (f s x),
      v ∈ support ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.samp s x))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction O (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    CoinPathSub
      (simulateQ (P.simAdv W) ((reSampR f R).eval Adv x))
      (simulateQ (P.simAdv W) (R.eval Adv x)) := by
  unfold CostedReduction.eval
  simp only [reSampR, simulateQ_bind]
  refine (coinPathSub_simAdv_reSampC P hIU f hsupp R.init _).bind fun p => ?_
  rcases p with ⟨a, s⟩
  refine (CoinPathSub.sim_simulateQ_run (P.simAdv W) ?_ (Adv a) s).bind fun p' => ?_
  · intro q s₀
    rcases q with u | t
    · exact CoinPathSub.refl _
    · dsimp only [CostedReduction.impl, handlerImpl, reSampR]
      simp only [StateT.run_mk, simulateQ_bind, simulateQ_pure]
      exact (coinPathSub_simAdv_reSampC P hIU f hsupp R.handle _).bind fun _ =>
        CoinPathSub.refl _
  · rcases p' with ⟨b, s'⟩
    exact coinPathSub_simAdv_reSampC P hIU f hsupp R.finish _

omit [BitCodec Pt] [Inhabited Pt] in
/-- Push `DEqS` on `sessBaseIface` through `simulateQ (P.simAdv W)` onto `DEqS (ramLiftCoins W)`. -/
theorem deqS_simAdv_of_deqS (P : SessPrimArgs ℓ Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {α : Type} {U V : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α}
    (hUV : DEqS (fun n => (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).fwdU n) U V) :
    DEqS (ramLiftCoins W) (simulateQ (P.simAdv W) U) (simulateQ (P.simAdv W) V) := by
  intro σ impl hc s
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine hUV σ (impl ∘ₛ P.simAdv W) (fun n s' => ?_) s
  have hfwd : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).fwdU n =
      ramLiftCoins (sessPrimSpec ℓ Pt + W) n := by
    change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU n) = _
    rw [hIU n]
    simp [TEmbed.impl, TEmbed.mid, ramLiftCoins]
  dsimp only
  rw [hfwd, QueryImpl.simulateQ_compose]
  simpa [SessPrimArgs.simAdv, ramLiftCoins] using hc n s'

omit [BitCodec Pt] [Inhabited Pt] in
/-- `P.simAdv W` deterministically evaluates every non-sampling `sessPrimSpec` query via
`SessOp.eval`. -/
theorem primDet_simAdv (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) :
    PrimDet ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W)
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam (P.simAdv W) := by
  rintro ⟨o, x⟩ hq
  cases o with
  | samplePt => simp [isSessPrimSample] at hq
  | sym _ | grp _ | spqr _ | ptEnc | ptDec | curve _ =>
    simp [TEmbed.primL, SessPrimArgs.simAdv, SessPrimArgs.impl, sessPrimImpl]

omit [BitCodec Pt] [Inhabited Pt] in
/-- **Unconditional `AnsOK` for `sessTblL` + `ptStbl` under `P.simAdv W`**, whenever `I` forwards
coins verbatim. -/
theorem ansOK_sessPt_simAdv (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u))) :
    AnsOK (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (ptStbl ℓ Pt W I)
      (P.simAdv W) where
  emb i := by
    rcases i with u | w <;> simp [TEmbed.mid, SessPrimArgs.simAdv]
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

omit [Inhabited Pt] in
/-- `WireBij` for `reSampI (sessBaseIface …) (sessReSampFn … w hw0)`: identical wire tags,
domains, codomains, and codecs to `sessBaseWireBij`, typed directly over `reSampI`. -/
@[expose] def sessReSampWireBij (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (hI : WireBij W I) :
    WireBij (sessPrimSpec ℓ Pt + W)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) where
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

omit [Inhabited Pt] in
/-- **Bridge compatibility of `sessReSampWireBij`** with the trusted `unifBridge`. -/
theorem sessReSamp_bridgeCompat {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {w : ℕ} (hw0 : 0 < w) (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u))) :
    @BridgeCompatJ _ _ _
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
      (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec _ _ _ _
      (Computational.Proofs.WordRAM.Session.WireBijIso.WireIso.ofBij
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI))
      (unifBridge (sessPrimSpec ℓ Pt + W)) :=
  Computational.Proofs.WordRAM.Session.WireBijIso.WireIso.ofBij_bridge _ _
    (fun u => by
      show _ = simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)
      rw [hIU u]
      simp [unifBridge, TEmbed.impl, TEmbed.mid])
    (fun _ => rfl)

omit [BitCodec Pt] [Inhabited Pt] in
/-- Class `0` (`W` queries) along `P.simAdv W`-branches is bounded by `.inr` queries of the
simulated run (`Session` counterpart of `ModelRunSim.simBound_modelCls0_of_sim`). -/
private theorem simBound_advCls0_of_sim (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) {n : ℕ}
    (h : IsQueryBoundP (simulateQ (P.simAdv W) X) (wQ ιW) n) :
    SimBound X (P.simAdv W) (advCls ℓ Pt ιW 0) n := by
  suffices H : ∀ s,
      ∀ z ∈ support ((simulateQ (cntSim (advCls ℓ Pt ιW 0) (P.simAdv W)) X).run s),
        z.2 ≤ s + n by
    intro z hz; simpa using H 0 z hz
  induction X using OracleComp.inductionOn generalizing n with
  | pure x => intro s z hz; simp at hz; subst hz; simp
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
      exact ih u (by simpa using h'.2 u) s z (by simpa [advCls] using hz)
    · exact ih u (isQueryBoundP_of_bind_mem_support h hu) s z (by simpa [advCls] using hz)
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inr t')) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      have hn : 0 < n := by simpa using h'.1
      have := ih u (by simpa using h'.2 u) (s + 1) z (by simpa [advCls] using hz)
      omega

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
/-- Every operator tabled by `sessTblL` has positive `atomicSessionOps` step cost (`≥ 1`). -/
theorem atomicSessionOps_tabled_cost_pos {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (ho : (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true) :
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


omit [Inhabited Pt] in
/-- **`AdvRedOK` of a `liftSessBaseRed` compiled reduction.** -/
theorem advRedOK_sessBaseCompileB {B : ℕ} (hB35 : B ≤ 35) (w : ℕ) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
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
    (hD : (compileRedB B w E EC
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc).descBits < 2 ^ 64)
    (hover : phaseOverhead rc.init + qF * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * c + cW * (qF + 1) * (n + 1) + c0)
    (hcost : (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalCost qF ≤ c)
    (hcX : 35 + cX ≤ 1024) (hcW : cW ≤ 1024) (hc0 : c0 ≤ 1024)
    (hS : (compileRedB B w E EC
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc).tStep ≤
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
    (Computational.Proofs.WordRAM.Session.WireBijIso.WireIso.ofBij
      (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI))
    (advWire ℓ Pt W g dIn dA) hL hC hD hover
    (by rw [liftSessBaseRed_totalCost]; exact hcost) hcX hcW hc0 hS hCh


omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem comp_queries_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t) :
    c.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction c <;> simp [Comp.queries, *]

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem totalQueries_zero {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (qF : ℕ) :
    R.totalQueries (fun _ => 0) (fun _ => 0) qF ≤ 0 := by
  simp [CostedReduction.totalQueries, comp_queries_zero]

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem support_simulateQ_liftM_probComp
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) {α : Type} (oa : ProbComp α) :
    ∀ (s : σ), Inv s →
      ∀ q ∈ support ((simulateQ impl (liftM oa : OracleComp (unifSpec + W) α)).run s),
        q.1 ∈ support (liftM oa : OracleComp (unifSpec + W) α) ∧ Inv q.2 := by
  rw [← simulateQ_inl_eq_liftM W oa]
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs q hq
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq ⊢
    subst hq
    exact ⟨rfl, hs⟩
  | query_bind n k ih =>
    intro s hs q hq
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, support_bind,
      Set.mem_iUnion, exists_prop] at hq ⊢
    obtain ⟨z, hz, hqk⟩ := hq
    obtain ⟨hq1, hq2⟩ := ih z.1 z.2 (hFit.coin_inv n s hs z hz) q hqk
    exact ⟨⟨z.1, by simp, hq1⟩, hq2⟩

omit [BitCodec Pt] [Inhabited Pt] in
private theorem sessBase_enc_inl_is_prim {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g₁ : {o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op //
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true})
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)).denote) :
    ∃ pq : SessPrimQuery ℓ Pt,
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inl g₁) x' = .inr (.inl pq) := by
  rcases g₁ with ⟨((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o), h⟩
  · exact nomatch h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

omit [BitCodec Pt] [Inhabited Pt] in
private theorem sessBase_enc_smp_is_prim {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g₂ : {s : (withAtomicSmp I).smp.Samp // (ptStbl ℓ Pt W I s).isSome = true})
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inr (.inl g₂))).denote) :
    ∃ pq : SessPrimQuery ℓ Pt,
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inr (.inl g₂)) x' =
        .inr (.inl pq) := by
  rcases g₂ with ⟨(_ | _ | (_ | _ | _ | _)), h⟩
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact ⟨_, rfl⟩

omit [BitCodec Pt] [Inhabited Pt] in
private theorem simAdv_prim_fit (P : SessPrimArgs ℓ Pt)
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {pq : SessPrimQuery ℓ Pt}
    (hi : i = .inr (.inl pq))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α}
    {A_pred : α → Prop}
    (hPrim : ∀ u ∈ support (P.simAdv W i), A_pred (dec u))
    {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) :
    A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi
  have hsim : P.simAdv W (.inr (.inl pq)) = liftM (P.impl pq) := rfl
  rw [hsim] at hq hPrim
  obtain ⟨hq1, hq2⟩ := support_simulateQ_liftM_probComp hFit (P.impl pq) s hs q hq
  exact ⟨hPrim q.1 hq1, hq2⟩

omit [BitCodec Pt] [Inhabited Pt] in
private theorem simAdv_chal_fit (P : SessPrimArgs ℓ Pt)
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {t : W.Domain}
    (hi : i = .inr (.inr t))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α}
    {ansBack : W.Range t → α}
    (hdec : HEq dec ansBack)
    {A_pred : α → Prop}
    (hChal : ∀ y : W.Range t, WFit t y → A_pred (ansBack y))
    {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) :
    A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi
  cases hdec
  have hsim : P.simAdv W (.inr (.inr t)) = liftM ((unifSpec + W).query (.inr t)) := rfl
  rw [hsim, simulateQ_spec_query] at hq
  obtain ⟨hwf, hinv⟩ := hFit.chal_fit t s hs q hq
  exact ⟨hChal q.1 hwf, hinv⟩

omit [BitCodec Pt] in
/-- `capChalS` over `impl ∘ₛ P.simAdv W` satisfies `AnswersInSInvQ` on reachable queries `Q`
whenever `impl` satisfies `ImplWFit WFit`. -/
private theorem answersInSInvQ_sessCapChalS {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} [∀ t, Inhabited (W t)]
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {Q : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop}
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (hdflt : ∀ g' x', Q g' x' →
      A g' x' ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec g' x'
        (advDflt ℓ Pt W ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc g' x'))))
    (hPrimInl : ∀ g₁ x', Q (.inl g₁) x' →
      ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inl g₁) x')),
        A (.inl g₁) x' ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec (.inl g₁) x' u))
    (hPrimSmp : ∀ g₂ x', Q (.inr (.inl g₂)) x' →
      ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inr (.inl g₂)) x')),
        A (.inr (.inl g₂)) x'
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec (.inr (.inl g₂)) x' u))
    (hChal : ∀ g₀ x', Q (.inr (.inr g₀)) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) :
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
    AnswersInSInvQ (I := reSampI J f) (chal ∘ₛ wireBridge (reSampI J f)) Q (fun _ => 0) A
      (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) := by
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  refine answersInSInvQ_comp_wireBridge (I := reSampI J f) chal Q (fun _ => 0) A
    (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) ?_ ?_
  · intro _ u bs hbs p hp
    have hfwd : (reSampI J f).fwdU u =
        (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) :
          OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) (unifSpec.Range u)) := by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u) = _
      rw [hIU u]
      simp [TEmbed.impl, TEmbed.mid]
    rw [hfwd, simulateQ_spec_query] at hp
    have hnc : ¬ ∃ j : Fin 2, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 := by
      rintro ⟨j, hj, -⟩
      fin_cases j <;> simp [advCls] at hj
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 then
        pure (advDflt ℓ Pt W (.inl u), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (.inl u) bs.1, q.2))) <$>
        ((impl ∘ₛ P.simAdv W) (.inl u)).run bs.2)) at hp
    simp only [hnc, ↓reduceIte, support_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [QueryImpl.apply_compose] at hq
    change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run bs.2) at hq
    rw [simulateQ_spec_query] at hq
    exact hFit.coin_inv u bs.2 hbs q hq
  · intro _ g' x' bs _ hqx hbs p hp
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (J.enc g' x') = true ∧ bs.1 j = 0 then
        pure (advDflt ℓ Pt W (J.enc g' x'), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (J.enc g' x') bs.1, q.2))) <$>
        ((impl ∘ₛ P.simAdv W) (J.enc g' x')).run bs.2)) at hp
    split_ifs at hp with hblk
    · simp only [support_pure] at hp
      subst hp
      exact ⟨hdflt g' x' hqx, hbs⟩
    · rw [support_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [QueryImpl.apply_compose] at hq
      rcases g' with g₁ | (g₂ | g₀)
      · obtain ⟨pq, hpq⟩ := sessBase_enc_inl_is_prim g₁ x'
        exact simAdv_prim_fit P hFit hpq (hPrimInl g₁ x' hqx) hbs hq
      · obtain ⟨pq, hpq⟩ := sessBase_enc_smp_is_prim g₂ x'
        exact simAdv_prim_fit P hFit hpq (hPrimSmp g₂ x' hqx) hbs hq
      · have he : J.enc (.inr (.inr g₀)) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _
          rw [hI.enc_eq g₀ x']
          rfl
        have hdec : HEq (J.dec (.inr (.inr g₀)) x') (hI.ansBack g₀ x') :=
          (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).dec_heq (.inr (.inr g₀)) x'
        exact simAdv_chal_fit P hFit he hdec (hChal g₀ x' hqx) hbs hq

/-- **`AdvEqW WFit` simulation agreement for `liftSessBaseRed` compiled reductions via
`compileRedB_eval_eqR_stateful_q`.** -/
theorem runAdv_sessBaseCompileB_advEqW {B w : ℕ} (hw0 : 0 < w) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    [iD : BitCodec (Σ g : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag,
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).dom g).denote)]
    [iP : BitCodec (Σ q : (Σ g : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag,
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).dom g).denote),
      (wireSpec (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))).Range q)]
    (hI : WireBij W I)
    (hiD : iD = (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec)
    (hiP : iP = (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : G.Domain → Prop}
    {Q : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop}
    {E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)}
    {EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (g : GameWireCodec G) (dIn : rIn.denote) (dA : aIn.denote) (qOut c : ℕ)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool)
    (rc : RedCode)
    (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : ℕ → R.σ.denote → Prop)
    (x : rIn.denote) (qF : ℕ)
    (h : RedHolesRB
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      B w RAMMacros.none enc A Q_in E
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) EC)
      (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) rc
      ((advWire ℓ Pt W g dIn dA).withBridge
        (wireBridgeT (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))) InvN Reach x qF)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hQinit : compQFit (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) A Q
      (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).init (.cons x .nil))
    (hQstep : ∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
      compQFit (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) A Q
        (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
          (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).handle
        (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ n s b, n ≤ qF → Reach n s →
      compQFit (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) A Q
        (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
          (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).finish
        (.cons s (.cons b .nil)))
    (hdflt : ∀ g' x', Q g' x' →
      A g' x' ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec g' x'
        (advDflt ℓ Pt W ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc g' x'))))
    (hPrimInl : ∀ g₁ x', Q (.inl g₁) x' →
      ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inl g₁) x')),
        A (.inl g₁) x' ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec (.inl g₁) x' u))
    (hPrimSmp : ∀ g₂ x', Q (.inr (.inl g₂)) x' →
      ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inr (.inl g₂)) x')),
        A (.inr (.inl g₂)) x'
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec (.inr (.inl g₂)) x' u))
    (hChal : ∀ g₀ x', Q (.inr (.inr g₀)) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (Adv : aIn.denote → OracleComp (unifSpec + G) Bool)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qF)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    (hW : IsQueryBoundP (R.eval Adv x) (fun q => q.isRight = true) qOut)
    (hPrimCap : IsQueryBoundP
      ((reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).eval Adv x)
      (fun i => advCls ℓ Pt ιW 1 i = true) c) :
    AdvEqW WFit
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn dA w qF qOut c
        (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc)
        Adv x)
      (R.eval Adv x) := by
  subst hiD hiP
  let _ := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
  let _ := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let R_base := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
  let R_re := reSampR f R_base
  let wt := advWire ℓ Pt W g dIn dA
  let T_re := compileRedB B w E (reSampEC f EC) R_re rc
  have hTeq : compileRedB B w E EC R_base rc = T_re :=
    (compileRedB_reSampR f B w E EC R_base rc).symm
  have hXwire : T_re.eval w RAMMacros.none wt Adv x qF =
      T_re.eval w RAMMacros.none (wt.withBridge (wireBridgeT (reSampI J f))) Adv x qF :=
    compileJ_eval_wire (J := reSampI J f) R_re rc
      (Computational.Proofs.WordRAM.Session.WireBijIso.WireIso.ofBij
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI)) wt
      (sessReSamp_bridgeCompat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hI hIU) Adv x qF
  have hbase_sim : simulateQ (P.simAdv W) (R_base.eval Adv x) = R.eval Adv x := by
    rw [liftSessBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessPt_simAdv P W I hIU)]
  have hsub : CoinPathSub (simulateQ (P.simAdv W) (R_re.eval Adv x)) (R.eval Adv x) :=
    hbase_sim ▸ coinPathSub_simAdv_reSampR P hIU f (sessReSampFn_support_sub hw0) R_base Adv x
  have hSim0 : SimBound (R_re.eval Adv x) (P.simAdv W) (advCls ℓ Pt ιW 0) qOut := by
    refine simBound_advCls0_of_sim P W _ ?_
    exact hsub.isQueryBoundP (wQ ιW) (fun _ => by simp [wQ])
      (hW.of_imp fun q hq => by rcases q with _ | _ <;> simp [wQ] at hq ⊢)
  have hSim1 : SimBound (R_re.eval Adv x) (P.simAdv W) (advCls ℓ Pt ιW 1) c :=
    simBound_of_isQueryBoundP (P.simAdv W) hPrimCap
  have : ∀ t, Nonempty ((unifSpec + W).Range t) := by
    rintro (n | t)
    · exact ⟨(0 : Fin (n + 1))⟩
    · exact ⟨default⟩
  have hcap_re : simulateQ (P.simAdv W)
      (capQ (advCls ℓ Pt ιW) ![qOut, c] (advDflt ℓ Pt W) (R_re.eval Adv x)) =
      simulateQ (P.simAdv W) (R_re.eval Adv x) :=
    simulateQ_capQ_eq_of_simBound (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (P.simAdv W) _ ![qOut, c]
      (Fin.forall_fin_two.2 ⟨hSim0, hSim1⟩)
  have hdeq : DEqS (advCoin W) (simulateQ (P.simAdv W) (R_re.eval Adv x)) (R.eval Adv x) := by
    rw [← hbase_sim]
    exact deqS_simAdv_of_deqS (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) P hIU
      (eval_reSampR (I := J) f (fun s x' => atomicSampR_deq w hw0 s x') R_base Adv x)
  intro σ impl Inv hc hFit s₀ hs₀
  rw [hTeq]
  unfold runAdv
  rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ, hXwire,
    compileRedB_eval_eqR_stateful_q R_re rc _ InvN Reach x qF 0 Q (fun _ => 0) (fun _ => 0)
      h hB hw (wireBridgeT_toQueryImpl (reSampI J f)) hQinit hQstep hQfin
      (totalQueries_zero R_re qF) Adv hQ hG
      (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W))
      (fun _ bs => Inv bs.2)
      (answersInSInvQ_sessCapChalS hI hIU f hdflt hPrimInl hPrimSmp hChal hFit)
      (![qOut, c], s₀) hs₀,
    ← run_simulateQ_capQ, QueryImpl.simulateQ_compose, hcap_re]
  exact hdeq σ impl hc s₀

end SessBaseLift

/-! ## 3. Target-wire codec laws from `LawfulBitCodec Pt` -/

section CodecLaws

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]

theorem cka_primAdd_domain (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (sessPrimSpec ℓ Pt + CkaG Pt).Domain :=
  lawful_primAdd_domain ℓ Pt (CkaG Pt) hPt (lawful_ckaG_domain Pt hPt)

theorem cka_primAdd_canon (hPt : LawfulBitCodec Pt) :
    CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt + CkaG Pt).Domain,
      (sessPrimSpec ℓ Pt + CkaG Pt).Range q) :=
  canon_primAdd_sigma ℓ Pt (CkaG Pt) hPt (lawful_ckaG_sigma Pt hPt).canon

theorem prng_primAdd_domain (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (sessPrimSpec ℓ Pt + PrngG Pt).Domain :=
  lawful_primAdd_domain ℓ Pt (PrngG Pt) hPt (lawful_prngG_domain Pt hPt)

theorem prng_primAdd_canon (hPt : LawfulBitCodec Pt) :
    CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt + PrngG Pt).Domain,
      (sessPrimSpec ℓ Pt + PrngG Pt).Range q) :=
  canon_primAdd_sigma ℓ Pt (PrngG Pt) hPt (lawful_prngG_sigma Pt hPt).canon

theorem fs_primAdd_domain (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
  lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hPt (lawful_fsG_domain Pt ℓ hPt)

theorem fs_primAdd_canon (hPt : LawfulBitCodec Pt) :
    CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain,
      (sessPrimSpec ℓ Pt + FsG Pt ℓ).Range q) :=
  canon_primAdd_sigma ℓ Pt (FsG Pt ℓ) hPt (lawful_fsG_sigma Pt ℓ hPt).canon

theorem fig8_primAdd_domain (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
  lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hPt (lawful_fig8G_domain Pt ℓ hPt)

theorem fig8_primAdd_canon (hPt : LawfulBitCodec Pt) :
    CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain,
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Range q) :=
  canon_primAdd_sigma ℓ Pt (Fig8G Pt ℓ) hPt (canon_fig8G_sigma Pt ℓ hPt)

theorem fig8DF_primAdd_domain (hPt : LawfulBitCodec Pt) :
    LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
  lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hPt (lawful_fig8DFG_domain Pt ℓ hPt)

theorem fig8DF_primAdd_canon (hPt : LawfulBitCodec Pt) :
    CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain,
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Range q) :=
  canon_primAdd_sigma ℓ Pt (Fig8DFG Pt ℓ) hPt (canon_fig8DFG_sigma Pt ℓ hPt)

end CodecLaws

/-! ## 4. Generic single-reduction compile parameters, resource holes, and simulation holes -/

section SingleRed

/-- Compiler code parameters (`Type`-level data, independent of `Prop` side conditions) for a
1-stage reduction compiled through `sessBaseIface` (`sessTblL` + `ptStbl` narrowed to
`atomicBaseSamplers ℓ Pt`). -/
structure SessRedParams (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) where
  B : ℕ
  E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
  EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
  rc : RedCode

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]

/-- Compile an `atomicSessionOps` reduction over `withAtomicSmp I` into an `OracleRAMTransducer`
via `liftSessBaseRed` (`sessTblL` + `ptStbl` narrowed to `atomicBaseSamplers ℓ Pt`). -/
@[expose] def compileSessAdv (w : ℕ)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool) : OracleRAMTransducer :=
  compileRedB p.B w p.E p.EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) p.rc

/-- Compile an `atomicFig8Ops` reduction over `withAtomicSmp I` into an `OracleRAMTransducer` via
`fig8ToSessOps` and `liftSessBaseRed`. -/
@[expose] def compileFig8Adv (w : ℕ)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool) :
    OracleRAMTransducer :=
  compileSessAdv w p (fig8ToSessOps K decT R₀)

/-- Named resource-bound compiler holes for `compileSessAdv` at `(w, n, qF, c)` under a concrete
`hI : WireBij W I`. -/
structure SessAdvBoundHoles (hI : WireBij W I) (g : GameWireCodec G) (dIn : rIn.denote)
    (dA : aIn.denote) (w n qF c : ℕ)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool) : Prop where
  hB35 : p.B ≤ 35
  hDesc : (compileSessAdv w p R).descBits < 2 ^ 64
  hover : ∃ cX cW c0 : ℕ, 35 + cX ≤ 1024 ∧ cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead p.rc.init + qF * phaseOverhead p.rc.step + phaseOverhead p.rc.fin ≤
      cX * c + cW * (qF + 1) * (n + 1) + c0
  hcost : (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalCost qF ≤ c
  htStep : (compileSessAdv w p R).tStep ≤ ramTime c qF n
  hHalts : @RAMHandleChainHaltsWithin _ _ _ _ _ _ _ _ _ _
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec
    ((advWire ℓ Pt W g dIn dA).withBridge
      (wireBridgeT (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)))
    (compileSessAdv w p R) w RAMMacros.none qF n (ramBudget w n (ramTime c qF n)).space


/-- Named simulation holes for `compileSessAdv` on unit-input reductions (`rIn = .unit`,
`aIn = .unit`) over an adversary class `AdvOK : OracleComp (unifSpec + G) Bool → Prop` and
`W`-answer invariant `WFit : ∀ t : W.Domain, W.Range t → Prop`.

### Satisfiability at word size `w = 64` (`RAMWordWindow w`, `RAMMacros.none`)
1. **Multi-word coin sampling (`AdvEqW` / `DEqS`)**: `RedHolesRB` is stated on
   `reSampR (sessReSampFn … w hw0) (liftSessBaseRed … R)`, whose sampler table is definitionally
   `unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0)` (`atomicSampCodeR_ok35'`);
   syntactic `=` on `OracleComp (unifSpec + W)` is unsatisfiable at `w = 64` because 128/256/512-bit
   coins require multiple `w`-bit `.rand` draws.
2. **Reachable-query guard `Q` (`compileRedB_eval_eqR_stateful_q`)**: `sessBaseIface` includes all
   31 `SessOp` tags (including `.spqr .spqrChainNextKey`, whose `SpqrChainV` list input has variable
   length); restricting answer-fit obligations to `Q` along `Reach` (`compQFit Ans Q`) drops
   unreachable SPQR ops on pure Figure 8 reductions and bounds `SpqrChainV` length on `Reach` for
   `simFig8` / `simDeliverForge`.
3. **Target-answer guard `WFit` (`ImplWFit WFit`)**: on `CkaG` and `PrngG`, answers contain only
   fixed-width `Pt` / `BitVec` / `Option` / `Unit` values, so `WFit := fun _ _ => True` (`AdvEq`) is
   satisfiable directly; on `FsG`, `Fig8G`, and `Fig8DFG`, answers carry `.nat` epoch/message
   counters (and `.cr` skipped-key lists), so `WFit` bounds those `.nat` leaves by `< 2 ^ w` and
   list lengths within `< 2 ^ w` (`SessLay` + `SessAnsBridge`). -/
structure SessAdvSimHoles (WFit : ∀ t : W.Domain, W.Range t → Prop)
    (hI : WireBij W I) (g : GameWireCodec G) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool) : Prop where
  hw0 : 0 < w
  hB28 : 28 ≤ p.B
  hw : 23 * w + 30 ≤ 128 * p.B
  hcost : (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalCost qF ≤ c
  holes :
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (Ans : AnsPred J)
      (Q_in : G.Domain → Prop)
      (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop)
      (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
      (Reach : ℕ → R.σ.denote → Prop),
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
        p.B w RAMMacros.none enc Ans Q_in p.E (reSampEC f p.EC) R_re p.rc
        ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT (reSampI J f)))
        InvN Reach () qF ∧
      compQFit (I := reSampI J f) Ans Q R_re.init (.cons () .nil) ∧
      (∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
        compQFit (I := reSampI J f) Ans Q R_re.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ n s b, n ≤ qF → Reach n s →
        compQFit (I := reSampI J f) Ans Q R_re.finish (.cons s (.cons b .nil))) ∧
      (∀ g' x', Q g' x' → Ans g' x' (J.dec g' x' (advDflt ℓ Pt W (J.enc g' x')))) ∧
      (∀ g₁ x', Q (.inl g₁) x' →
        ∀ u ∈ support (P.simAdv W (J.enc (.inl g₁) x')),
          Ans (.inl g₁) x' (J.dec (.inl g₁) x' u)) ∧
      (∀ g₂ x', Q (.inr (.inl g₂)) x' →
        ∀ u ∈ support (P.simAdv W (J.enc (.inr (.inl g₂)) x')),
          Ans (.inr (.inl g₂)) x' (J.dec (.inr (.inl g₂)) x' u)) ∧
      (∀ g₀ x', Q (.inr (.inr g₀)) x' →
        ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
          Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y)) ∧
      (∀ X, AdvOK X →
        IsQueryBoundP X (fun q => q.isRight = true) qF ∧
        AllGameQueries Q_in X ∧
        IsQueryBoundP (R.eval (fun _ => X) ()) (fun q => q.isRight = true) qOut)


end SingleRed

/-! ## 5. Figure 8 (`Fig8RAMReds`), outer `SessG` simulators, and `DeliverForge` assembly -/

section Bundles

/-- Compiler code parameters for all 10 fields of `Fig8RAMReds`. -/
structure Fig8RedParams (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  challSim : SessRedParams ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
  privRedB : ℕ → SessRedParams ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
  redCKAAuth : Option ℕ → SessRedParams ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt)
  redPRNGAuth : Option ℕ → ℕ → SessRedParams ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt)
  redFSAuth : Bool → Bool → ℕ → Option ℕ → ℕ →
    SessRedParams ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
  redCKAPriv : Option ℕ → ℕ → SessRedParams ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt)
  redCKAPrivU : Option ℕ → ℕ → SessRedParams ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt)
  redPRNGPriv : Option ℕ → ℕ → SessRedParams ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt)
  redFSPriv : ℕ → SessRedParams ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt)
  redFSPrivCoin : ℕ → SessRedParams ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt)

/-- **Compile a `Fig8CostedReds` bundle into `Fig8RAMReds`.** -/
@[expose] def compileFig8Reds {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
    (w : ℕ) (R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam)
    (P : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam) : Fig8RAMReds where
  challSim := compileFig8Adv w P.challSim R.challSim
  privRedB i := compileFig8Adv w (P.privRedB i) (R.privRedB i)
  redCKAAuth tL := compileFig8Adv w (P.redCKAAuth tL) (R.redCKAAuth tL)
  redPRNGAuth tL t := compileFig8Adv w (P.redPRNGAuth tL t) (R.redPRNGAuth tL t)
  redFSAuth stage la j tL t :=
    compileFig8Adv w (P.redFSAuth stage la j tL t) (R.redFSAuth stage la j tL t)
  redCKAPriv tL i := compileFig8Adv w (P.redCKAPriv tL i) (R.redCKAPriv tL i)
  redCKAPrivU tL i := compileFig8Adv w (P.redCKAPrivU tL i) (R.redCKAPrivU tL i)
  redPRNGPriv tL i := compileFig8Adv w (P.redPRNGPriv tL i) (R.redPRNGPriv tL i)
  redFSPriv i := compileFig8Adv w (P.redFSPriv i) (R.redFSPriv i)
  redFSPrivCoin i := compileFig8Adv w (P.redFSPrivCoin i) (R.redFSPrivCoin i)

/-- Per-field resource-bound compiler holes for `Fig8RAMRedsOK Pt ℓ w n q qep`. -/
structure Fig8BoundHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
    (w n q qep : ℕ) (R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam)
    (P : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  challSim : SessAdvBoundHoles (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
    (ratchetCostBudgetN q qep) P.challSim (fig8ToSessOps K decT R.challSim)
  privRedB : ∀ i < qep + 1,
    SessAdvBoundHoles (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.privRedB i) (fig8ToSessOps K decT (R.privRedB i))
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    SessAdvBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redCKAAuth tL) (fig8ToSessOps K decT (R.redCKAAuth tL))
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2),
      SessAdvBoundHoles (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
        (ratchetCostBudgetN q qep) (P.redPRNGAuth tL t)
        (fig8ToSessOps K decT (R.redPRNGAuth tL t))
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2), ∀ j < q + 1, ∀ stage la : Bool,
      SessAdvBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
        (ratchetCostBudgetN q qep) (P.redFSAuth stage la j tL t)
        (fig8ToSessOps K decT (R.redFSAuth stage la j tL t))
  redCKAPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redCKAPriv tL i) (fig8ToSessOps K decT (R.redCKAPriv tL i))
  redCKAPrivU : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redCKAPrivU tL i) (fig8ToSessOps K decT (R.redCKAPrivU tL i))
  redPRNGPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvBoundHoles (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redPRNGPriv tL i) (fig8ToSessOps K decT (R.redPRNGPriv tL i))
  redFSPriv : ∀ i < qep + 1,
    SessAdvBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redFSPriv i) (fig8ToSessOps K decT (R.redFSPriv i))
  redFSPrivCoin : ∀ i < qep + 1,
    SessAdvBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redFSPrivCoin i) (fig8ToSessOps K decT (R.redFSPrivCoin i))


/-- Per-field simulation holes for `compileFig8Reds` at the exact indices and `qOut` caps of
`Fig8RAMReds.toMaps` / `MapsCongr.Fig8AgreeW`. `CkaG` and `PrngG` fields take `WFit := True`,
while `Fig8G` (`challSim`, `privRedB`) and `FsG` (`redFS*`) fields take `WF.f8` and `WF.fs`
so all `.nat` counter leaves fit in `w` bits at `w = 64`. -/
structure Fig8SimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
    (WF : WFits Pt ℓ) (w q qep : ℕ) (AdvF8 : Fig8Adv Pt ℓ → Prop)
    (R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam)
    (P : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  challSim : SessAdvSimHoles WF.f8 (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q q
    (ratchetCostBudgetN q qep) AdvF8 P.challSim (fig8ToSessOps K decT R.challSim)
  privRedB : ∀ i < qep + 1,
    SessAdvSimHoles WF.f8 (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q q
      (ratchetCostBudgetN q qep) AdvF8 (P.privRedB i) (fig8ToSessOps K decT (R.privRedB i))
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    SessAdvSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (min (2 * q) (q + 2)) (ratchetCostBudgetN q qep) AdvF8 (P.redCKAAuth tL)
      (fig8ToSessOps K decT (R.redCKAAuth tL))
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2),
      SessAdvSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
        (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q qep) AdvF8 (P.redPRNGAuth tL t)
        (fig8ToSessOps K decT (R.redPRNGAuth tL t))
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2), ∀ j < q + 1, ∀ stage la : Bool,
      SessAdvSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
        (min (2 * q) (q + 2)) (ratchetCostBudgetN q qep) AdvF8 (P.redFSAuth stage la j tL t)
        (fig8ToSessOps K decT (R.redFSAuth stage la j tL t))
  redCKAPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (min (2 * q) (q + 2)) (ratchetCostBudgetN q qep) AdvF8 (P.redCKAPriv tL i)
      (fig8ToSessOps K decT (R.redCKAPriv tL i))
  redCKAPrivU : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (min (2 * q) (q + 2)) (ratchetCostBudgetN q qep) AdvF8 (P.redCKAPrivU tL i)
      (fig8ToSessOps K decT (R.redCKAPrivU tL i))
  redPRNGPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (min (2 + 2 * q) (min (q + 3) (2 * qep + 2)))
      (ratchetCostBudgetN q qep) AdvF8 (P.redPRNGPriv tL i)
      (fig8ToSessOps K decT (R.redPRNGPriv tL i))
  redFSPriv : ∀ i < qep + 1,
    SessAdvSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (min (2 * q) (q + 2)) (ratchetCostBudgetN q qep) AdvF8 (P.redFSPriv i)
      (fig8ToSessOps K decT (R.redFSPriv i))
  redFSPrivCoin : ∀ i < qep + 1,
    SessAdvSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (min (2 * q) (q + 2)) (ratchetCostBudgetN q qep) AdvF8 (P.redFSPrivCoin i)
      (fig8ToSessOps K decT (R.redFSPrivCoin i))

/-- Field-by-field `AdvEqW` / `AdvEq` map agreement between `M : Fig8Maps Pt ℓ` and a
`Fig8CostedReds` bundle on `AdvF8` (matching `MapsCongr.Fig8AgreeW` field for field: plain `AdvEq`
on `CkaG` and `PrngG`, and `AdvEqW WF.f8` / `AdvEqW WF.fs` on `Fig8G` / `FsG`). -/
structure Fig8CompileAgree {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    (WF : WFits Pt ℓ) (AdvF8 : Fig8Adv Pt ℓ → Prop) (qep q : ℕ) (M : Fig8Maps Pt ℓ)
    (R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam) : Prop where
  challSim : ∀ X, AdvF8 X →
    AdvEqW WF.f8 (M.challSim X) (R.challSim.eval (fun _ => X) ())
  privRedB : ∀ i < qep + 1, ∀ X, AdvF8 X →
    AdvEqW WF.f8 (M.privRedB i X) ((R.privRedB i).eval (fun _ => X) ())
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1), ∀ X, AdvF8 X →
    AdvEq (M.redCKAAuth tL X) ((R.redCKAAuth tL).eval (fun _ => X) ())
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2), ∀ X, AdvF8 X →
      AdvEq (M.redPRNGAuth tL t X) ((R.redPRNGAuth tL t).eval (fun _ => X) ())
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2), ∀ j < q + 1, ∀ stage la, ∀ X, AdvF8 X →
      AdvEqW WF.fs (M.redFSAuth stage la j tL t X)
        ((R.redFSAuth stage la j tL t).eval (fun _ => X) ())
  redCKAPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ X, AdvF8 X →
    AdvEq (M.redCKAPriv tL i X) ((R.redCKAPriv tL i).eval (fun _ => X) ())
  redCKAPrivU : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ X, AdvF8 X →
    AdvEq (M.redCKAPrivU tL i X) ((R.redCKAPrivU tL i).eval (fun _ => X) ())
  redPRNGPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ X, AdvF8 X →
    AdvEq (M.redPRNGPriv tL i X) ((R.redPRNGPriv tL i).eval (fun _ => X) ())
  redFSPriv : ∀ i < qep + 1, ∀ X, AdvF8 X →
    AdvEqW WF.fs (M.redFSPriv i X) ((R.redFSPriv i).eval (fun _ => X) ())
  redFSPrivCoin : ∀ i < qep + 1, ∀ X, AdvF8 X →
    AdvEqW WF.fs (M.redFSPrivCoin i X) ((R.redFSPrivCoin i).eval (fun _ => X) ())


/-- Compiler code parameters for the 2 outer `SessG` simulators (`simFig8`, `simDeliverForge`) and
the 7 top-level `DeliverForge` reductions (`challSimDF`, `B_cka`, `B_prng`, `B_fs`, `B_cka_u`,
`B_prng_u`, `B_fs_u`). -/
structure OuterDFRedParams (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  simFig8 : SessRedParams ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
  simDeliverForge : SessRedParams ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt)
  challSimDF : SessRedParams ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
  B_cka : Option ℕ → ℕ → SessRedParams ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt)
  B_prng : Option ℕ → ℕ → SessRedParams ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt)
  B_fs : Bool → Bool → ℕ → Option ℕ → ℕ →
    SessRedParams ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
  B_cka_u : Option ℕ → Bool → SessRedParams ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt)
  B_prng_u : Option ℕ → Bool → ℕ → SessRedParams ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt)
  B_fs_u : Bool → Bool → ℕ → Option ℕ → Bool → ℕ →
    SessRedParams ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)

/-- Compiled transducers for the 2 outer `SessG` simulators and 7 `DeliverForge` reductions. -/
structure OuterDFCompiled where
  simFig8 : OracleRAMTransducer
  simDeliverForge : OracleRAMTransducer
  challSimDF : OracleRAMTransducer
  B_cka : Option ℕ → ℕ → OracleRAMTransducer
  B_prng : Option ℕ → ℕ → OracleRAMTransducer
  B_fs : Bool → Bool → ℕ → Option ℕ → ℕ → OracleRAMTransducer
  B_cka_u : Option ℕ → Bool → OracleRAMTransducer
  B_prng_u : Option ℕ → Bool → ℕ → OracleRAMTransducer
  B_fs_u : Bool → Bool → ℕ → Option ℕ → Bool → ℕ → OracleRAMTransducer

/-- **Compile the 9 outer-simulator / `DeliverForge` fields of `SessionCostedReductions`.** -/
@[expose] def compileOuterDF {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam) : OuterDFCompiled where
  simFig8 := compileSessAdv w P.simFig8 R.simFig8
  simDeliverForge := compileSessAdv w P.simDeliverForge R.simDeliverForge
  challSimDF := compileFig8Adv w P.challSimDF R.challSimDF
  B_cka tL t := compileFig8Adv w (P.B_cka tL t) (R.B_cka tL t)
  B_prng tL t := compileFig8Adv w (P.B_prng tL t) (R.B_prng tL t)
  B_fs stage la j tL t := compileFig8Adv w (P.B_fs stage la j tL t) (R.B_fs stage la j tL t)
  B_cka_u tL par := compileFig8Adv w (P.B_cka_u tL par) (R.B_cka_u tL par)
  B_prng_u tL par t := compileFig8Adv w (P.B_prng_u tL par t) (R.B_prng_u tL par t)
  B_fs_u stage la j tL par t :=
    compileFig8Adv w (P.B_fs_u stage la j tL par t) (R.B_fs_u stage la j tL par t)

/-- Resource-bound compiler holes for the 9 outer-simulator / `DeliverForge` fields at the exact
indices of `SessionRAMRedsOK Pt ℓ w n qep q`. -/
structure OuterDFBoundHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w n qep q : ℕ) (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  simFig8 : SessAdvBoundHoles (fig8SmWireBij ℓ Pt) (gameOf (SessG ℓ)) () () w n q
    (ratchetCostBudgetN q (qep + 1)) P.simFig8 R.simFig8
  simDeliverForge : SessAdvBoundHoles (fig8SmDFWireBij ℓ Pt) (gameOf (SessG ℓ)) () () w n q
    (ratchetCostBudgetN q (qep + 1)) P.simDeliverForge R.simDeliverForge
  challSimDF : SessAdvBoundHoles (fig8SmDFWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
    (ratchetCostBudgetN q (qep + 1)) P.challSimDF (fig8ToSessOps K decT R.challSimDF)
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    SessAdvBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_cka (some (t - 2)) t)
      (fig8ToSessOps K decT (R.B_cka (some (t - 2)) t))
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    SessAdvBoundHoles (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_prng (some (t - 2)) t)
      (fig8ToSessOps K decT (R.B_prng (some (t - 2)) t))
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
    SessAdvBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_fs stage la j (some (t - 2)) t)
      (fig8ToSessOps K decT (R.B_fs stage la j (some (t - 2)) t))
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    SessAdvBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_cka (some (t - 3)) t)
      (fig8ToSessOps K decT (R.B_cka (some (t - 3)) t))
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    SessAdvBoundHoles (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_prng (some (t - 3)) t)
      (fig8ToSessOps K decT (R.B_prng (some (t - 3)) t))
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
    SessAdvBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_fs stage la j (some (t - 3)) t)
      (fig8ToSessOps K decT (R.B_fs stage la j (some (t - 3)) t))
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    SessAdvBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_cka_u tL par)
      (fig8ToSessOps K decT (R.B_cka_u tL par))
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      SessAdvBoundHoles (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
        (ratchetCostBudgetN q (qep + 1)) (P.B_prng_u tL par t)
        (fig8ToSessOps K decT (R.B_prng_u tL par t))
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
      SessAdvBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
        (ratchetCostBudgetN q (qep + 1)) (P.B_fs_u stage la j tL par t)
        (fig8ToSessOps K decT (R.B_fs_u stage la j tL par t))


/-- Simulation holes for `compileOuterDF` at the exact indices and `qOut` caps of
`SessionRAMReds.toMaps` / `MapsCongr.SessAgreeW`. `CkaG` and `PrngG` fields take `WFit := True`,
while `Fig8G` (`simFig8`), `Fig8DFG` (`simDeliverForge`, `challSimDF`), and `FsG` (`B_fs*`) fields
take `WF.f8`, `WF.df`, and `WF.fs` so all `.nat` counter leaves fit in `w` bits at `w = 64`. -/
structure OuterDFSimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (WF : WFits Pt ℓ) (w qep q : ℕ) (AdvSess : SessAdv ℓ → Prop) (AdvDF : Fig8AdvDF Pt ℓ → Prop)
    (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  simFig8 : SessAdvSimHoles WF.f8 (fig8SmWireBij ℓ Pt) (gameOf (SessG ℓ)) w q q
    (ratchetCostBudgetN q (qep + 1)) AdvSess P.simFig8 R.simFig8
  simDeliverForge : SessAdvSimHoles WF.df (fig8SmDFWireBij ℓ Pt) (gameOf (SessG ℓ)) w q q
    (ratchetCostBudgetN q (qep + 1)) AdvSess P.simDeliverForge R.simDeliverForge
  challSimDF : SessAdvSimHoles WF.df (fig8SmDFWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q q
    (ratchetCostBudgetN q (qep + 1)) AdvDF P.challSimDF (fig8ToSessOps K decT R.challSimDF)
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    SessAdvSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q (2 + 2 * q)
      (ratchetCostBudgetN q (qep + 1)) AdvDF (P.B_cka (some (t - 2)) t)
      (fig8ToSessOps K decT (R.B_cka (some (t - 2)) t))
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    SessAdvSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q
      (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1)) AdvDF
      (P.B_prng (some (t - 2)) t) (fig8ToSessOps K decT (R.B_prng (some (t - 2)) t))
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
    SessAdvSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q
      (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1)) AdvDF
      (P.B_fs stage la j (some (t - 2)) t)
      (fig8ToSessOps K decT (R.B_fs stage la j (some (t - 2)) t))
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    SessAdvSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q (2 + 2 * q)
      (ratchetCostBudgetN q (qep + 1)) AdvDF (P.B_cka (some (t - 3)) t)
      (fig8ToSessOps K decT (R.B_cka (some (t - 3)) t))
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    SessAdvSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q
      (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1)) AdvDF
      (P.B_prng (some (t - 3)) t) (fig8ToSessOps K decT (R.B_prng (some (t - 3)) t))
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
    SessAdvSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q
      (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1)) AdvDF
      (P.B_fs stage la j (some (t - 3)) t)
      (fig8ToSessOps K decT (R.B_fs stage la j (some (t - 3)) t))
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    SessAdvSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q (2 + 2 * q)
      (ratchetCostBudgetN q (qep + 1)) AdvDF (P.B_cka_u tL par)
      (fig8ToSessOps K decT (R.B_cka_u tL par))
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      SessAdvSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q
        (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1)) AdvDF (P.B_prng_u tL par t)
        (fig8ToSessOps K decT (R.B_prng_u tL par t))
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
      SessAdvSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q
        (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1)) AdvDF
        (P.B_fs_u stage la j tL par t) (fig8ToSessOps K decT (R.B_fs_u stage la j tL par t))

/-- Field-by-field `AdvEqW` / `AdvEq` agreement for the 9 outer-simulator / `DeliverForge` fields
at the exact parameters of `SessionRAMReds.toMaps` / `MapsCongr.SessAgreeW`. -/
structure OuterDFCompileAgree {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (WF : WFits Pt ℓ) (w qep q : ℕ) (AdvSess : SessAdv ℓ → Prop) (AdvDF : Fig8AdvDF Pt ℓ → Prop)
    (D : OuterDFCompiled)
    (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam) : Prop where
  simFig8 : ∀ X, AdvSess X →
    AdvEqW WF.f8
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (Fig8G Pt ℓ)
        (gameOf (SessG ℓ)) () () w q q (ratchetCostBudgetN q (qep + 1)) D.simFig8 (fun _ => X) ())
      (R.simFig8.eval (fun _ => X) ())
  simDeliverForge : ∀ X, AdvSess X →
    AdvEqW WF.df
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (Fig8DFG Pt ℓ)
        (gameOf (SessG ℓ)) () () w q q (ratchetCostBudgetN q (qep + 1)) D.simDeliverForge
        (fun _ => X) ())
      (R.simDeliverForge.eval (fun _ => X) ())
  challSimDF : ∀ X, AdvDF X →
    AdvEqW WF.df
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (Fig8DFG Pt ℓ)
        (gameOf (Fig8DFG Pt ℓ)) () () w q q (ratchetCostBudgetN q (qep + 1)) D.challSimDF
        (fun _ => X) ())
      (R.challSimDF.eval (fun _ => X) ())
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ X, AdvDF X →
    AdvEq
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (CkaG Pt)
        (gameOf (Fig8DFG Pt ℓ)) () () w q (2 + 2 * q) (ratchetCostBudgetN q (qep + 1))
        (D.B_cka (some (t - 2)) t) (fun _ => X) ())
      ((R.B_cka (some (t - 2)) t).eval (fun _ => X) ())
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ X, AdvDF X →
    AdvEq
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (PrngG Pt)
        (gameOf (Fig8DFG Pt ℓ)) () () w q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
        (D.B_prng (some (t - 2)) t) (fun _ => X) ())
      ((R.B_prng (some (t - 2)) t).eval (fun _ => X) ())
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, AdvDF X →
    AdvEqW WF.fs
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (FsG Pt ℓ)
        (gameOf (Fig8DFG Pt ℓ)) () () w q (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1))
        (D.B_fs stage la j (some (t - 2)) t) (fun _ => X) ())
      ((R.B_fs stage la j (some (t - 2)) t).eval (fun _ => X) ())
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ X, AdvDF X →
    AdvEq
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (CkaG Pt)
        (gameOf (Fig8DFG Pt ℓ)) () () w q (2 + 2 * q) (ratchetCostBudgetN q (qep + 1))
        (D.B_cka (some (t - 3)) t) (fun _ => X) ())
      ((R.B_cka (some (t - 3)) t).eval (fun _ => X) ())
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ X, AdvDF X →
    AdvEq
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (PrngG Pt)
        (gameOf (Fig8DFG Pt ℓ)) () () w q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
        (D.B_prng (some (t - 3)) t) (fun _ => X) ())
      ((R.B_prng (some (t - 3)) t).eval (fun _ => X) ())
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, AdvDF X →
    AdvEqW WF.fs
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (FsG Pt ℓ)
        (gameOf (Fig8DFG Pt ℓ)) () () w q (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1))
        (D.B_fs stage la j (some (t - 3)) t) (fun _ => X) ())
      ((R.B_fs stage la j (some (t - 3)) t).eval (fun _ => X) ())
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, ∀ X, AdvDF X →
    AdvEq
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (CkaG Pt)
        (gameOf (Fig8DFG Pt ℓ)) () () w q (2 + 2 * q) (ratchetCostBudgetN q (qep + 1))
        (D.B_cka_u tL par) (fun _ => X) ())
      ((R.B_cka_u tL par).eval (fun _ => X) ())
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ X, AdvDF X →
      AdvEq
        (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (PrngG Pt)
          (gameOf (Fig8DFG Pt ℓ)) () () w q (min (2 + 2 * q) (q + 3))
          (ratchetCostBudgetN q (qep + 1)) (D.B_prng_u tL par t) (fun _ => X) ())
        ((R.B_prng_u tL par t).eval (fun _ => X) ())
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, AdvDF X →
      AdvEqW WF.fs
        (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) (FsG Pt ℓ)
          (gameOf (Fig8DFG Pt ℓ)) () () w q (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1))
          (D.B_fs_u stage la j tL par t) (fun _ => X) ())
        ((R.B_fs_u stage la j tL par t).eval (fun _ => X) ())


end Bundles

end Computational.Proofs.WordRAM.Session.Fig8Compile
