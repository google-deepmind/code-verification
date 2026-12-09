/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`AutoAbsIntV2` engine & `HaltedKind` shared signatures)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (`auto_expr_v2` / `auto_comp_v2` tactics)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
-- proof-setup: allow-public-import (`drvTy`, `sessHTy`, `mirrorClampedBodyE`, `liftLet1E`)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`mkKindSubprogramsHaltedClamped`)
public import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
-- proof-setup: allow-public-import (`onlineClampedBudget`)
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
-- proof-setup: allow-public-import (`e2ePureOp`)
public import Computational.Proofs.E2E.Dsl.TablesHonest
-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF`, `CSuppNF`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`codecShp`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
-- proof-setup: allow-public-import (`KindReachSem`, `kindReachShp`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
-- proof-setup: allow-public-import (`KEOK`, `KCOK`, `KindReach`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`KEOK.conseq`, `KEOK.renExpr`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
-- proof-setup: allow-public-import (`sessDomSer`, `flatSer`)
public import Computational.Proofs.WordRAM.Native.SessQuerySer
-- proof-setup: allow-public-import (`sessPureHooks`, `ofCapAndNat`)
public import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# Unified `AutoAbsIntV2` Base Engine & Shared Utilities for `HaltedKind*` (`HaltedKindV2Base`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Consolidates:

1. **§1. `AutoAbsIntV2` Engine for `HaltedKind`**: `kindBaseAbs`, `shpOfAbsVal`,
   `noOpHooks` / `noOpHooks_sound`, `kindPureOpHooks` / `kindPureOpHooks_sound` (bridging
   `sessPureHooks` + sharp `blobEqExtra` bounds directly onto `AutoExprOKRel`), and 1-line bridges
   from `AutoExprOKRel` to `KEOK` and `PureBnd`.
2. **§2. Core Arithmetic, `layEnc`, `XQ17`, `renameM`, `liftEnv`, & `tightShp`** utilities.
3. **§3. `KSuppNF` Extensions**: answer-predicate antitonicity (`anti_A`), `sample_pure`,
   `ite_gen`, `caseOpt_gen`, `renameM_pull`, `wkTop1`, `liftLet1E`, `tabledOp_ans`, `query_keyInd`.
4. **§4. Mirror Certificates via `AutoAbsIntV2`**: `mirBody_noOps`, `mirBody_eval_rest`,
   `mirBody_sat`, and `mirror_kindOK` (zero `maxRecDepth` raises).
5. **§5. `ReachSem` & `kindHandleSemNF`**: `KindAnsSemH`, `fsCtx`, `stCtx`, `kindReach_bOn_iff`,
   `prepNone_noop_nf`, `mirrorClampedE_pure`, `mirrorClampedE_rest`, `kindHandleSemNF`.
6. **§6. `isZeroWork` & `KEOK` Combinators** (`KEOK.cons`, `KEOK.appendL`, `KEOK.snocAtomic`, `KEOK.tabledSimple`, `KEOK.tabledOpLay`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Primitives QueryBudget Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicGroupOp AtomicPureOp AtomicSort AtomicSpqrKemOp AtomicSymOp B BV128
  BV256 BV512 Comp Env Expr Iface Ops PB PK PU32 PlainT PtT Sig Ty U8 U32 U64 Var atomicE2EOps
  atomicPureOps atomicSig bits e2eKeyIndTargetIface keyIndQdec keyIndRdec liftRen signalHdrT
  spqrChainT spqrDirT spqrEpochLinkT spqrParamsT spqrPrevEntryT spqrVnT)
open SessionPrim (SessOp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (emptyTargetE2EIface liftE2ECoinComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT atomicSmRT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (castExprTy drvBitE drvTy
  finishStartSpkHaltedClampedE liftE2EExpr liftLet1E liftPureOp mirrorClampedBodyE mirrorClampedE
  sessHTy snocAtomicE)
open Computational.Proofs.E2E.Dsl.KindRedHalted (kindHandleHalted)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (HaltedLocalSmKindStepInst
  mkKindSubprogramsHaltedClamped)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftEnv liftTy
  liftTy_denote_eq liftVal liftVal_heq)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork exprWork_le_add exprWork_le_cost_on)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR RestQ guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs OptTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel PostTrue
  RelTrue absEnvOfAEnv absValOfShp autoExprRel_letE natRange_of_sat_absValOfShp
  sat_absEnvOfAEnv_of_envSat sat_absValOfShp_of_natRange shpBaseAbs)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_le_min)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred compKindQueryCode
  e2eOpCod_adm e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits e2eOpSer_stk_le flatTimeConst_le_B
  isNonHmacSessOp isPow8E2EOp noTblConstB shortAnsAt_kindWire_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.conseq
  lowerKindC_renameM lowerKindE_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (CSuppNF CSuppNF.sample
  KESuppNF KESuppNF.tabledOp KSuppNF KSuppNF.and KSuppNF.bind KSuppNF.caseOpt_nq
  KSuppNF.caseOpt_pure KSuppNF.caseSum_pure KSuppNF.conseq KSuppNF.ite_nq KSuppNF.ite_pure
  KSuppNF.query_pure KSuppNF.ret_pure kSuppNF_iff_cSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (lowerKindE_some_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (baseCap codecShp
  sat_keyIndQ_of_encode_le sat_keyIndR_of_encode_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindAnsSemSm
  KindReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK KindOK.query
  KindOK.ret compKindAnsPred_sat_op compKindAnsPred_valFitsW compOps_isPure_liftE_kind
  lowerKindC_sample_pure lowerKindE_pure lowerKindE_tabledOp pureifyComp pureifyExpr
  pureifyExpr_eval rkPureOpW rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.letE KEOK.pure
  KEOK.tabledOp KindReach compKindQueryCode17 ghostSnapWFW_mono isPureE2EOp_of_qFree kindDrvShp
  kindSessHShp_le kindUniformShp xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos tblPostOps_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp compUnInl
  exprOps_exprUnInl exprUnInl)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserOpt nserPrefixed nserProd
  nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatTimeConst prefixedFlatSer
  sessDomSer sessDomTy sessDom_tyFlat sessOpFlat tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  ofCapAndNat sessPureHooks sessPureHooks_sound)

/-! ## §1. `AutoAbsIntV2` Engine for `HaltedKind` -/

section V2Engine

/-- Base-sort abstract domain for `atomicSig ℓ Pt` mirroring `NatRange.Shp`. -/
abbrev kindBaseAbs (ℓ : ℕ) (Pt : Type) [BitCodec Pt] : BaseAbs (atomicSig ℓ Pt) (aEnc ℓ Pt) :=
  shpBaseAbs (atomicSig ℓ Pt) (aEnc ℓ Pt)

/-- Project an `AbsVal (shpBaseAbs S enc) t` back to `NatRange.Shp t`. -/
@[expose] def shpOfAbsVal {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} :
    (t : Ty S) → AbsVal (shpBaseAbs S enc) t → Shp t
  | .base _, s => s
  | .unit, _ => ()
  | .bool, _ => ()
  | .nat, a => a.cap
  | .opt t, a => shpOfAbsVal t a.2
  | .prod t u, a => (shpOfAbsVal t a.1, shpOfAbsVal u a.2)
  | .sum t u, a => (shpOfAbsVal t a.2.1, shpOfAbsVal u a.2.2)
  | .list t, a => (a.1, shpOfAbsVal t a.2)
  | .tbl t, a => shpOfAbsVal t a

theorem natRange_of_absVal_sat {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} (w : ℕ) :
    ∀ (t : Ty S) (a : AbsVal (shpBaseAbs S enc) t) (v : t.denote),
      t.NoTbl → AbsVal.Sat (shpBaseAbs S enc) w t a v → Sat enc t (shpOfAbsVal t a) v
  | .base _, _, _, _, h => h
  | .unit, _, _, _, _ => trivial
  | .bool, _, _, _, _ => trivial
  | .nat, _, _, _, h => h
  | .opt _, _, none, _, _ => trivial
  | .opt t, (tag, a), some x, ht, h => by
      cases tag with
      | bot | none => exact h.elim
      | some | any => exact natRange_of_absVal_sat w t a x ht h
  | .prod t u, a, v, ht, h =>
      ⟨natRange_of_absVal_sat w t a.1 v.1 ht.1 h.1, natRange_of_absVal_sat w u a.2 v.2 ht.2 h.2⟩
  | .sum t _, (tag, a, _), .inl x, ht, h => by
      cases tag with
      | bot | inr => exact h.elim
      | inl | any => exact natRange_of_absVal_sat w t a x ht.1 h
  | .sum _ u, (tag, _, b), .inr y, ht, h => by
      cases tag with
      | bot | inl => exact h.elim
      | inr | any => exact natRange_of_absVal_sat w u b y ht.2 h
  | .list t, a, _, ht, h =>
      ⟨h.1, fun x hx => natRange_of_absVal_sat w t a.2 x ht (h.2 x hx)⟩
  | .tbl _, _, _, ht, _ => nomatch ht

/-- Unconditionally sound hooks for op-free expressions (`opCond := False`). -/
@[expose] def noOpHooks {S : Sig} {O : Ops S} {enc : (b : S.Base) → S.den b → List Bool}
    (B : BaseAbs S enc) : OpAbsHooks O B where
  opVal o _ := AbsVal.bot B (O.cod o)
  opIo _ _ := 0
  opWork _ _ := 0
  opCond _ _ := False

theorem noOpHooks_sound {S : Sig} {O : Ops S} {enc : (b : S.Base) → S.den b → List Bool}
    (B : BaseAbs S enc) (w : ℕ) (opW : (o : O.Op) → (O.dom o).denote → ℕ) :
    (noOpHooks (O := O) B).Sound w opW :=
  fun _ _ _ _ _ hc => hc.elim

private theorem atomicPureOp_dom_noTbl (ℓ : ℕ) (Pt : Type) (o : AtomicPureOp) :
    ((atomicPureOps ℓ Pt).dom o).NoTbl := by
  cases o <;> trivial

private theorem bytes_io_le_div288 {len e : ℕ} (h : 9 * len + 1 ≤ e) :
    (len + 31) / 32 + 1 ≤ e / 288 + 2 := by
  omega

/-- Sharp per-op I/O word bound overriding `sessPureHooks.opIo` on `.finEq`, `.finVal`, `.pu32*`,
and `.pbytesEq`/`.bytesEq` (avoiding the coarse `500`-block cap on `.fin` and `w`-scaled `ioCap`
on `.pbytes`). -/
@[expose] def kindPureOpIo (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → ℕ
  | .finEq n, _ => 2 * (bits n / 256) + 4
  | .finVal n, _ => 2 * (bits n / 256) + 2
  | .pu32Eq, _ => 4
  | .pu32OfNat, a => bits a.cap / 256 + 2
  | .pu32ToNat, _ => 2
  | .pbytesEq _ _, a => a.1.2 / 288 + a.2.2 / 288 + 6
  | .bytesEq _ _, a => a.1.2 / 288 + a.2.2 / 288 + 6
  | o, a => (sessPureHooks ℓ Pt).opIo o (shpOfAbsVal _ a)

private theorem kindPureOpIo_sound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (o : AtomicPureOp) (a : AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o))
    (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (hsat : AbsVal.Sat (kindBaseAbs ℓ Pt) w ((atomicPureOps ℓ Pt).dom o) a x) :
    (atomicPureOps ℓ Pt).ioW o x ≤ kindPureOpIo ℓ Pt o a := by
  cases o with
  | finEq n =>
    rcases x with ⟨x₁, x₂⟩
    have h1 := _root_.ReductionDsl.bits_mono (Nat.le_of_lt x₁.isLt)
    have h2 := _root_.ReductionDsl.bits_mono (Nat.le_of_lt x₂.isLt)
    change (1 + (bits x₁.val / 256 + 1) + (bits x₂.val / 256 + 1)) + 1 ≤ 2 * (bits n / 256) + 4
    omega
  | finVal n =>
    have h1 := _root_.ReductionDsl.bits_mono (Nat.le_of_lt x.isLt)
    change (bits x.val / 256 + 1) + (bits x.val / 256 + 1) ≤ 2 * (bits n / 256) + 2
    omega
  | pu32Eq =>
    exact le_rfl
  | pu32OfNat =>
    have h1 := _root_.ReductionDsl.bits_mono hsat
    change (bits x / 256 + 1) + 1 ≤ bits a.cap / 256 + 2
    omega
  | pu32ToNat =>
    have hlt : x.toNat ≤ 2 ^ 32 := Nat.le_of_lt x.toNat_lt
    have hb : bits x.toNat ≤ 33 := by
      have h1 := _root_.ReductionDsl.bits_mono hlt
      have h32 : bits (2 ^ 32) = 33 := by decide
      omega
    change 1 + (bits x.toNat / 256 + 1) ≤ 2
    omega
  | pbytesEq w₁ w₂ =>
    rcases x with ⟨x₁, x₂⟩
    have h1 : 9 * x₁.length + 1 ≤ a.1.2 := by
      have hm := hsat.1.2; rw [aEnc_pbytes_length] at hm; exact hm
    have h2 : 9 * x₂.length + 1 ≤ a.2.2 := by
      have hm := hsat.2.2; rw [aEnc_pbytes_length] at hm; exact hm
    have b1 := bytes_io_le_div288 h1
    have b2 := bytes_io_le_div288 h2
    change (1 + ((x₁.length + 31) / 32 + 1) + ((x₂.length + 31) / 32 + 1)) + 1 ≤
      a.1.2 / 288 + a.2.2 / 288 + 6
    omega
  | bytesEq w₁ w₂ =>
    rcases x with ⟨x₁, x₂⟩
    have h1 : 9 * x₁.length + 1 ≤ a.1.2 := by
      have hm := hsat.1.2; rw [aEnc_bytes_length] at hm; exact hm
    have h2 : 9 * x₂.length + 1 ≤ a.2.2 := by
      have hm := hsat.2.2; rw [aEnc_bytes_length] at hm; exact hm
    have b1 := bytes_io_le_div288 h1
    have b2 := bytes_io_le_div288 h2
    change (1 + ((x₁.length + 31) / 32 + 1) + ((x₂.length + 31) / 32 + 1)) + 1 ≤
      a.1.2 / 288 + a.2.2 / 288 + 6
    omega
  | _ =>
    have hsx := natRange_of_absVal_sat w _ a x (atomicPureOp_dom_noTbl ℓ Pt _) hsat
    exact (sessPureHooks_sound ℓ Pt hPt _ (shpOfAbsVal _ a) x hsx).2

/-- Sharp per-op work bound for `rkPureOpW`: exact `blobEqExtra` (`35 + 13 * (min/64)`) on
`.bytesEq` / `.pbytesEq`, and `1600 * (cost + kindPureOpIo)` on all other `AtomicPureOp`s. -/
@[expose] def kindPureOpWork (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → ℕ
  | .bytesEq _ _, a => 35 + 13 * (min a.1.2 a.2.2 / 64)
  | .pbytesEq _ _, a => 35 + 13 * (min a.1.2 a.2.2 / 64)
  | o, a =>
      1600 * (atomicPureOps ℓ Pt).cost o + 1600 * kindPureOpIo ℓ Pt o a

/-- Unified `AutoAbsIntV2` operator hooks for `atomicPureOps ℓ Pt` over `kindBaseAbs ℓ Pt`. -/
@[expose] def kindPureOpHooks (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    OpAbsHooks (atomicPureOps ℓ Pt) (kindBaseAbs ℓ Pt) where
  opVal o a := absValOfShp _ ((sessPureHooks ℓ Pt).opShp o (shpOfAbsVal _ a))
  opIo o a := kindPureOpIo ℓ Pt o a
  opWork o a := kindPureOpWork ℓ Pt o a
  opCond _ _ := True

theorem kindPureOpHooks_sound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    (kindPureOpHooks ℓ Pt).Sound w (rkPureOpW ℓ Pt w) := by
  intro o a x _ hsat _
  have hsx := natRange_of_absVal_sat w _ a x (atomicPureOp_dom_noTbl ℓ Pt o) hsat
  have hsatOut := (sessPureHooks_sound ℓ Pt hPt o (shpOfAbsVal _ a) x hsx).1
  have hio := kindPureOpIo_sound ℓ w Pt hPt o a x hsat
  refine ⟨sat_absValOfShp_of_natRange w _ _ _ hsatOut, hio, ?_⟩
  cases o with
  | bytesEq _ _ | pbytesEq _ _ =>
    rcases x with ⟨x₁, x₂⟩
    have hdiv : min (BitCodec.encode x₁).length (BitCodec.encode x₂).length / w ≤
        min a.1.2 a.2.2 / 64 :=
      (Nat.div_le_div_right (min_le_min hsat.1.2 hsat.2.2)).trans
        (Nat.div_le_div_left hWin.1 (by decide))
    have hb := blobEqExtra_le_min w (BitCodec.encode x₁).length (BitCodec.encode x₂).length
    dsimp only [rkPureOpW, kindPureOpHooks, kindPureOpWork]
    omega
  | _ =>
    dsimp only [rkPureOpW, compSz, kindPureOpHooks, kindPureOpWork]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _

/-- Fits-and-shape-only `AutoAbsIntV2` operator hooks (`opWork := 0`, so `auto_expr_v2` proves
`exprFitsW` + `AbsVal.Sat` with zero work arithmetic, pairing with `exprWork_le_opCharge` for
symbolic `C * e.cost` bounds). -/
@[expose] def kindPureFitsHooks (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    OpAbsHooks (atomicPureOps ℓ Pt) (kindBaseAbs ℓ Pt) where
  opVal o a := absValOfShp _ ((sessPureHooks ℓ Pt).opShp o (shpOfAbsVal _ a))
  opIo o a := kindPureOpIo ℓ Pt o a
  opWork _ _ := 0
  opCond _ _ := True

theorem kindPureFitsHooks_sound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    (kindPureFitsHooks ℓ Pt).Sound w (fun _ _ => 0) := by
  intro o a x _ hsat _
  have hsx := natRange_of_absVal_sat w _ a x (atomicPureOp_dom_noTbl ℓ Pt o) hsat
  have hsatOut := (sessPureHooks_sound ℓ Pt hPt o (shpOfAbsVal _ a) x hsx).1
  exact ⟨sat_absValOfShp_of_natRange w _ _ _ hsatOut, kindPureOpIo_sound ℓ w Pt hPt o a x hsat, le_rfl⟩

/-- Zero-excess cost-gated operator weight: `rkPureOpW o x - C * cost o`. Whenever `auto_expr_v2`
proves `exprWork (costGateOpW ℓ w C Pt) e ρ ≤ 0`, `exprWork_le_mul_cost_of_sub_zero` yields
`exprWork (rkPureOpW ℓ Pt w) e ρ ≤ C * e.cost` automatically with zero manual `aExpr` proofs! -/
@[expose] def costGateOpW (ℓ w C : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ :=
  fun o x => rkPureOpW ℓ Pt w o x - C * (atomicPureOps ℓ Pt).cost o

/-- `AutoAbsIntV2` hooks certifying `rkPureOpW o x ≤ C * cost o` via `costGateOpW ≤ 0`. -/
@[expose] def kindPureCostHooks (ℓ C : ℕ) (Pt : Type) [BitCodec Pt] :
    OpAbsHooks (atomicPureOps ℓ Pt) (kindBaseAbs ℓ Pt) where
  opVal o a := absValOfShp _ ((sessPureHooks ℓ Pt).opShp o (shpOfAbsVal _ a))
  opIo o a := kindPureOpIo ℓ Pt o a
  opWork _ _ := 0
  opCond o a := kindPureOpWork ℓ Pt o a ≤ C * (atomicPureOps ℓ Pt).cost o

theorem kindPureCostHooks_sound (ℓ w C : ℕ) (Pt : Type) [BitCodec Pt] (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    (kindPureCostHooks ℓ C Pt).Sound w (costGateOpW ℓ w C Pt) := by
  intro o a x hfx hsat hcond
  obtain ⟨h1, h2, h3⟩ := kindPureOpHooks_sound ℓ w Pt hWin hPt o a x hfx hsat trivial
  exact ⟨h1, h2, Nat.sub_eq_zero_of_le (h3.trans hcond) |>.le⟩

private theorem exprOps_true {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps (fun _ => True) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => trivial
  | _, _, .op _ a => ⟨trivial, exprOps_true a⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOps_true a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => ⟨exprOps_true a, exprOps_true b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => ⟨exprOps_true a, exprOps_true b, exprOps_true c⟩

/-- If `exprWork (fun o x => opX o x - C * O.cost o) e ρ ≤ 0`, then `exprWork opX e ρ ≤ C * e.cost`. -/
theorem exprWork_le_mul_cost_of_sub_zero {S₀ : Sig} {O : Ops S₀}
    {opX : (o : O.Op) → (O.dom o).denote → ℕ} {C : ℕ}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    (h0 : exprWork (fun o x => opX o x - C * O.cost o) e ρ ≤ 0) :
    exprWork opX e ρ ≤ C * e.cost := by
  have h1 := exprWork_le_add (P := fun _ => True)
    (f := opX) (f₁ := fun o x => opX o x - C * O.cost o) (f₂ := fun o _ => C * O.cost o)
    (fun _ _ _ => by omega) e (exprOps_true e) ρ
  have h2 := exprWork_le_cost_on (P := fun _ => True) (opX := fun o _ => C * O.cost o) (cOp := C)
    (fun _ _ _ => le_rfl) e (exprOps_true e) ρ
  omega

/-- Lift a `costGateOpW`-certified `AutoExprOKRel` directly to `KEOK` at symbolic budget `C * e.cost`. -/
theorem keok_of_costGate {S : Setup} {ℓ w cap C : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AbsEnv (kindBaseAbs ℓ Pt) Γ} {R : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hp : ExprOps IsPureE2EOp e) {U : AbsVal (kindBaseAbs ℓ Pt) t}
    {Post : Env Γ → t.denote → Prop}
    (h : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w C Pt) ε R
      (pureifyExpr e hp) U Post 0)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → AbsEnv.Sat (kindBaseAbs ℓ Pt) w ε ρ ∧ R ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      AbsVal.Sat (kindBaseAbs ℓ Pt) w t U (e.eval ρ) → Post ρ (e.eval ρ) → Q ρ (e.eval ρ))
    (hB : C * e.cost ≤ B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  refine KEOK.pure e hp
    (fun ρ hp0 hρ =>
      let ⟨hs, hr⟩ := hP ρ hp0 hρ
      (h ρ hρ hs hr).1)
    (fun ρ hp0 hρ => by
      obtain ⟨hs, hr⟩ := hP ρ hp0 hρ
      have ⟨_, hout, hpost, _⟩ := h ρ hρ hs hr
      rw [HaltedKindSimBase.pureifyExpr_eval] at hout hpost
      exact hQ ρ hp0 hρ hout hpost)
    (fun ρ hp0 hρ => by
      obtain ⟨hs, hr⟩ := hP ρ hp0 hρ
      have h0 := (h ρ hρ hs hr).2.2.2
      have hle := exprWork_le_mul_cost_of_sub_zero (pureifyExpr e hp) ρ h0
      have hcost : (pureifyExpr e hp).cost = e.cost := by
        simp only [pureifyExpr, PureifyOps.exprUnInl_cost]
      rw [hcost] at hle
      exact hle.trans hB)

/-- Lift any `AutoExprOKRel` certificate on `pureifyExpr e hp` directly into `KEOK`. -/
theorem keok_of_autoExprOKRel {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AbsEnv (kindBaseAbs ℓ Pt) Γ} {R : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hp : ExprOps IsPureE2EOp e) {U : AbsVal (kindBaseAbs ℓ Pt) t}
    {Post : Env Γ → t.denote → Prop} {B : ℕ}
    (h : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w) ε R
      (pureifyExpr e hp) U Post B)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (hP : ∀ ρ, P ρ → AbsEnv.Sat (kindBaseAbs ℓ Pt) w ε ρ ∧ R ρ)
    (hQ : ∀ ρ y, P ρ → AbsVal.Sat (kindBaseAbs ℓ Pt) w t U y → Post ρ y → Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  KEOK.pure e hp
    (fun ρ hp0 hF => (h ρ hF (hP ρ hp0).1 (hP ρ hp0).2).1)
    (fun ρ hp0 hF => by
      have hres := h ρ hF (hP ρ hp0).1 (hP ρ hp0).2
      rw [pureifyExpr_eval e hp ρ] at hres
      exact hQ ρ _ hp0 hres.2.1 hres.2.2.1)
    (fun ρ hp0 hF => (h ρ hF (hP ρ hp0).1 (hP ρ hp0).2).2.2.2)

end V2Engine

/-! ## §2. Core Arithmetic, `layEnc`, `XQ17`, `renameM`, `liftEnv`, & `tightShp` -/

section CoreUtils

theorem fits_of_lt64 {w n : ℕ} (hWin : RAMWordWindow w) (hn : n < 2 ^ 64) : Fits w n :=
  Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hWin.1)

theorem fits_of_le40 {w n : ℕ} (hWin : RAMWordWindow w) (hn : n ≤ 2 ^ 40) : Fits w n :=
  fits_of_lt64 hWin (lt_of_le_of_lt hn (by norm_num))

theorem fits_opFitsK_of_le40 {w X : ℕ} (hWin : RAMWordWindow w) (hX : X ≤ 2 ^ 40) :
    Fits w (opFitsK * w * (X + 1)) := by
  refine fits_of_lt64 hWin (Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ hWin.2) (Nat.succ_le_succ hX)) ?_)
  norm_num [opFitsK]

theorem bits_le_of_le_pow {n k : ℕ} (h : n ≤ 2 ^ k) : bits n ≤ k + 1 := by
  unfold bits
  have := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by norm_num)] at this
  omega

section LayEnc

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem layEnc_bool (b : Bool) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) b).length = 1 := by
  simp only [sLay, layEnc, List.length_singleton]

theorem layEnc_base (b : (atomicSig ℓ Pt).Base) (hb : (Ty.base (S := atomicSig ℓ Pt) b).NoTbl)
    (v : (atomicSig ℓ Pt).den b) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.base b) hb) v).length = (aEnc ℓ Pt b v).length := by
  simp only [sLay, layEnc]

theorem layEnc_opt_none {t : Ty (atomicSig ℓ Pt)} (ht : (Ty.opt t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) ht) none).length = 1 := by
  simp only [sLay, layEnc, List.length_singleton]

theorem layEnc_opt_some {t : Ty (atomicSig ℓ Pt)} (htO : (Ty.opt t).NoTbl) (ht : t.NoTbl)
    (a : t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) htO) (some a)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length := by
  have hprf : htO = ht := Subsingleton.elim _ _
  subst hprf; simp only [sLay, layEnc, List.length_cons]; omega

theorem layEnc_prod {t u : Ty (atomicSig ℓ Pt)} (hp : (Ty.prod t u).NoTbl)
    (ht : t.NoTbl) (hu : u.NoTbl) (a : t.denote) (b : u.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) hp) (a, b)).length =
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length +
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt u hu) b).length := by
  simp only [sLay, layEnc, List.length_append]

end LayEnc

/-- Flat type without `.nat` leaves (so `flatSer` time is linear with slope `24`). -/
@[expose] def tyFlatNoNat {S₀ : Sig} : Ty S₀ → Bool
  | .unit | .bool | .base _ => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => tyFlatNoNat t
  | .prod t u | .sum t u => tyFlatNoNat t && tyFlatNoNat u

theorem flatSer_noNat_time_le {S₀ : Sig} [_root_.ReductionDsl.SigCodec S₀]
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (h : tyFlat t = true) (_ : tyFlatNoNat t = true) (π : List Bool)
      (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        24 * ((flatSer (w := w) h13 t h π).bits v).length + flatTimeConst t π
  | .base _, _, _, π, _ => by simp only [flatSer, nserBase, flatTimeConst]; omega
  | .unit, _, _, _, _ => by simp only [flatSer, nserUnit, flatTimeConst, List.length_nil]; omega
  | .bool, _, _, π, _ => by simp only [flatSer, nserBool, flatTimeConst, List.length_singleton]; omega
  | .nat, _, hnn, _, _ | .list _, _, hnn, _, _ | .tbl _, _, hnn, _, _ => Bool.noConfusion hnn
  | .opt _, _, _, π, none => by
      simp only [flatSer, nserOpt, flatTimeConst, List.length_singleton]; omega
  | .opt t, h, hnn, π, some a => by
      have ih := flatSer_noNat_time_le (w := w) h13 t h hnn (π ++ [false]) a
      simp only [flatSer, nserOpt, flatTimeConst, List.length_cons]; omega
  | .prod t u, h, hnn, π, v => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih1 := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [false]) v.1
      have ih2 := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) v.2
      simp only [flatSer, nserProd, flatTimeConst, List.length_append]; omega
  | .sum t u, h, hnn, π, .inl a => by
      obtain ⟨ht, _⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, _⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [true]) a
      have hm := Nat.le_max_left (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega
  | .sum t u, h, hnn, π, .inr b => by
      obtain ⟨_, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨_, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) b
      have hm := Nat.le_max_right (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega

theorem sessDomSer_noNat_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp)
    (ho : sessOpFlat o = true) (hnh : isNonHmacSessOp o = true)
    (hnn : tyFlatNoNat (sessDomTy ℓ Pt o) = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).time x ≤
      24 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x).length + 900 := by
  have ht := flatSer_noNat_time_le (w := w) h13 (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) hnn [] x
  have hc1 := flatTimeConst_le_B (sessDomTy ℓ Pt o) []
  have hc2 : noTblConstB (sessDomTy ℓ Pt o) 0 ≤ 900 := by
    rcases o with os | og | osp | _ | _ | oc | _
    · cases os <;> first | exact Bool.noConfusion hnh |
        (dsimp only [sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, signalHdrT, noTblConstB]; omega)
    · cases og <;>
        (dsimp only [sessDomTy, AtomicGroupOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, noTblConstB]; omega)
    · cases osp <;> first | exact Bool.noConfusion ho |
        (dsimp only [sessDomTy, AtomicSpqrKemOp.dom, PB, B, PK, PtT, PU32, U8, U32, U64, BV128,
          BV256, BV512, PlainT, spqrParamsT, spqrVnT, spqrDirT, spqrPrevEntryT, spqrEpochLinkT,
          spqrChainT, noTblConstB]; omega)
    · dsimp only [sessDomTy, PtT, noTblConstB]; omega
    · dsimp only [sessDomTy, PK, noTblConstB]; omega
    · cases oc <;> dsimp only [sessDomTy, PK, B, noTblConstB] <;> omega
    · dsimp only [sessDomTy, noTblConstB]; omega
  simp only [sessDomSer, prefixedFlatSer, nserPrefixed, List.length_append, List.length_nil] at hc1 ⊢
  omega

theorem xq17_static_t24_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true) (hpowF : isPow8E2EOp o = false)
    (hRawStat : ∀ n, e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (ht24 : (e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.time x ≤
      24 * ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.bits
        x).length + 900)
    (Kl : ℕ)
    (hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
            (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨o, ho⟩)))
            (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) ≤ Kl) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩))
          x)).length +
        2 * e2eOpRawExt ℓ o 0 + (Kl + 1) * (e2eOpGuardCap ℓ o + 1) + 10 * w + 5500 := by
  let Bij := compKindBij S ℓ Pt MP w (hwPos hWin)
  let g0 : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag := .inl (.inl ⟨o, ho⟩)
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w o ho hnh x)
  rw [hb] at ht24
  have hst := e2eOpSer_stk_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh
  have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ o + 1) (Nat.add_le_add_right hk 1)
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
    54 * (BitCodec.encode (Bij.toQ g0 x)).length + _ + _ + 10 * w + 5500
  simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte,
    hRawStat]
  unfold ndesTD
  dsimp only [Bij, compKindBij, g0] at ht24 hst hmul ⊢
  omega

theorem inlR_renameM {S₀ : Sig} {O : Ops S₀} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    (I' : Iface S₀ T₁) (Rt : RestQ S₀ T₁) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t),
      Comp.inlR I' Rt (c.renameM ξ) = (Comp.inlR I' Rt c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [Comp.renameM, Comp.inlR, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [Comp.renameM, Comp.inlR, ih]

theorem exprUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) (h' : ExprOps IsInlOp (e.renameM ξ)),
      exprUnInl (e.renameM ξ) h' = (exprUnInl e h).renameM ξ := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o _ ih =>
      intro h h'
      rcases o with o₁ | o₂
      · exact congrArg (Expr.op o₁) (ih ξ h.2 h'.2)
      · exact Bool.noConfusion h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      intro h h'; simp only [Expr.renameM, exprUnInl, ih ξ h h']
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 =>
      intro h h'; simp only [Expr.renameM, exprUnInl, ih1 ξ h.1 h'.1, ih2 ξ h.2 h'.2]
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      intro h h'; simp only [Expr.renameM, exprUnInl, ih1 ξ h.1 h'.1, ih2 (liftRen ξ) h.2 h'.2]
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      intro h h'
      simp only [Expr.renameM, exprUnInl, ih1 ξ h.1 h'.1, ih2 ξ h.2.1 h'.2.1, ih3 ξ h.2.2 h'.2.2]
  | caseOpt _ _ _ ih1 ih2 ih3 =>
      intro h h'
      simp only [Expr.renameM, exprUnInl, ih1 ξ h.1 h'.1, ih2 ξ h.2.1 h'.2.1,
        ih3 (liftRen ξ) h.2.2 h'.2.2]
  | caseSum _ _ _ ih1 ih2 ih3 =>
      intro h h'
      simp only [Expr.renameM, exprUnInl, ih1 ξ h.1 h'.1, ih2 (liftRen ξ) h.2.1 h'.2.1,
        ih3 (liftRen ξ) h.2.2 h'.2.2]
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
      intro h h'
      simp only [Expr.renameM, exprUnInl, ih1 ξ h.1 h'.1, ih2 ξ h.2.1 h'.2.1,
        ih3 (liftRen (liftRen ξ)) h.2.2 h'.2.2]

theorem compUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c) (h' : CompOps IsInlOp (c.renameM ξ)),
      compUnInl (c.renameM ξ) h' = (compUnInl c h).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ =>
      intro h h'; simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ _ h h']
  | bind _ _ ih1 ih2 =>
      intro h h'; simp only [Comp.renameM, compUnInl, ih1 ξ h.1 h'.1, ih2 (liftRen ξ) h.2 h'.2]
  | ite _ _ _ ih1 ih2 =>
      intro h h'
      simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ _ h.1 h'.1,
        ih1 ξ h.2.1 h'.2.1, ih2 ξ h.2.2 h'.2.2]
  | caseOpt _ _ _ ih1 ih2 =>
      intro h h'
      simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ _ h.1 h'.1,
        ih1 ξ h.2.1 h'.2.1, ih2 (liftRen ξ) h.2.2 h'.2.2]
  | caseSum _ _ _ ih1 ih2 =>
      intro h h'
      simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ _ h.1 h'.1,
        ih1 (liftRen ξ) h.2.1 h'.2.1, ih2 (liftRen ξ) h.2.2 h'.2.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      intro h h'
      simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ _ h.1 h'.1, ih (liftRen ξ) h.2 h'.2]
  | consumeFirstM _ _ _ _ ih =>
      intro h h'
      simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ _ h.1 h'.1,
        ih (liftRen ξ) h.2.1 h'.2.1, exprUnInl_renameM (liftRen ξ) _ h.2.2 h'.2.2]
  | foldM _ _ _ _ ih =>
      intro h h'
      simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ _ h.1 h'.1,
        exprUnInl_renameM ξ _ h.2.1 h'.2.1, ih (liftRen (liftRen ξ)) h.2.2 h'.2.2]

theorem kindOK_ret_unpack {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P (.ret e) Q B) (ρ : Env Γ)
    (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc e ρ ∧ Q ρ (e.eval ρ) ∧ exprWork W.f e ρ ≤ B := by
  have hmem : e.eval ρ ∈ gsupp I A (wireEval (Comp.ret e : Comp O I Γ t) ρ) := by
    simp [wireEval, gsupp]
  exact ⟨h.sok.fits ρ hp hρ, h.sok.post ρ hp hρ (e.eval ρ) hmem, h.sok.dyn ρ hp hρ⟩

theorem exprOps_mono {S₀ : Sig} {O : Ops S₀} {P₁ P₂ : O.Op → Prop} (hP : ∀ o, P₁ o → P₂ o)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : ExprOps P₁ e) : ExprOps P₂ e :=
  ExprOps.mono hP e h

private theorem exprOps_castExprTy {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    ExprOps P (castExprTy h e) ↔ ExprOps P e := by
  cases h; exact Iff.rfl

theorem exprOps_liftE2EExpr_pure {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (Q : AtomicPureOp → Prop)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ P C K decT encT) Γ t)
    (h : ExprOps (fun o => Sum.elim (fun p => Q (liftPureOp p)) (fun _ => False) o) e) :
    ExprOps (Sum.elim (Sum.elim Q (fun _ => False)) (fun _ => False))
      (liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih =>
    rcases o with p | _
    · exact (exprOps_castExprTy _ _).2 ⟨h.1, (exprOps_castExprTy _ _).2 (ih h.2)⟩
    · exact h.1.elim
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩

theorem exprOps_pureifyExpr_of {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (Q : AtomicPureOp → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (hp : ExprOps IsPureE2EOp e)
    (h : ExprOps (Sum.elim (Sum.elim Q (fun _ => False)) (fun _ => False)) e) :
    ExprOps Q (pureifyExpr e hp) :=
  exprOps_exprUnInl _ _ (exprOps_exprUnInl (P := Sum.elim Q (fun _ => False)) e _ h)

/-- Type-cast inverse of `liftVal`. -/
@[expose] def unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

theorem exists_liftEnv {ℓ : ℕ} {Pt : Type} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} (ρ : Env (liftCtx (Pt := Pt) Γ)),
      ∃ ρ0 : Env Γ, liftEnv ρ0 = ρ
  | [], .nil => ⟨.nil, rfl⟩
  | _ :: _, .cons x ρ => by
      obtain ⟨ρ0, h⟩ := exists_liftEnv ρ
      refine ⟨.cons (unliftVal x) ρ0, ?_⟩
      show Env.cons (liftVal (unliftVal x)) (liftEnv ρ0) = .cons x ρ
      rw [h, liftVal_unliftVal]

/-- Tighten `.pbytes w` block count from encoding cap `s.2`. -/
@[expose] def tightB : AtomicSort → ℕ × ℕ → ℕ × ℕ
  | .pbytes w, s => (s.2 / (9 * (w : ℕ)) + 1, s.2)
  | _, s => s

@[expose] def tightShp {ℓ : ℕ} {Pt : Type} : (t : Ty (atomicSig ℓ Pt)) → Shp t → Shp t
  | .base b, s => tightB b s
  | .unit, s | .bool, s | .nat, s => s
  | .opt t, s => tightShp t s
  | .prod t u, s => (tightShp t s.1, tightShp u s.2)
  | .sum t u, s => (tightShp t s.1, tightShp u s.2)
  | .list t, s => (s.1, tightShp t s.2)
  | .tbl t, s => tightShp t s

theorem sat_tightB {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (b : AtomicSort) (s : ℕ × ℕ)
    (v : (atomicSig ℓ Pt).den b) (h : Sat (aEnc ℓ Pt) (.base b) s v) :
    Sat (aEnc ℓ Pt) (.base b) (tightB b s) v := by
  cases b with
  | pbytes w =>
    obtain ⟨_, h2⟩ := h
    refine ⟨?_, h2⟩
    have hl := aEnc_pbytes_length ℓ Pt w v
    have hw : 0 < (w : ℕ) := w.pos
    change (List.length (α := UInt8) v + (w : ℕ) - 1) / (w : ℕ) ≤ s.2 / (9 * (w : ℕ)) + 1
    change (aEnc ℓ Pt (.pbytes w) v).length ≤ s.2 at h2
    rw [hl] at h2
    have e1 : (List.length (α := UInt8) v + (w : ℕ) - 1) / (w : ℕ) ≤
        (List.length (α := UInt8) v + (w : ℕ)) / (w : ℕ) := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ hw] at e1
    have e2 : List.length (α := UInt8) v / (w : ℕ) ≤ (s.2 / 9) / (w : ℕ) :=
      Nat.div_le_div_right (by omega)
    rw [Nat.div_div_eq_div_mul] at e2
    omega
  | _ => exact h

theorem sat_tightShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t) (v : t.denote),
      Sat (aEnc ℓ Pt) t s v → Sat (aEnc ℓ Pt) t (tightShp t s) v
  | .base b, s, v, h => sat_tightB b s v h
  | .unit, _, _, h | .bool, _, _, h | .nat, _, _, h => h
  | .opt _, _, none, _ => trivial
  | .opt t, s, some a, h => sat_tightShp t s a h
  | .prod t u, s, v, h => ⟨sat_tightShp t s.1 v.1 h.1, sat_tightShp u s.2 v.2 h.2⟩
  | .sum t _, s, .inl a, h => sat_tightShp t s.1 a h
  | .sum _ u, s, .inr a, h => sat_tightShp u s.2 a h
  | .list t, s, _, h => ⟨h.1, fun x hx => sat_tightShp t s.2 x (h.2 x hx)⟩
  | .tbl t, s, m, h => fun i => by simp only [tightShp]; exact sat_tightShp t s (m i) (h i)

end CoreUtils

/-! ## §3. `KSuppNF` Extensions -/

section KSuppExt

open Classical in
theorem gsupp_anti_A {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A A' : AnsPred I} (hA : ∀ g x y, A g x y → A' g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) : gsupp I A oa ⊆ gsupp I A' oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ hz; exact hz
  | query_bind q _ ih =>
    intro z hz
    rcases q with u | ⟨g, x⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, support_bind,
        Set.mem_iUnion] at hz ⊢
      obtain ⟨v, hv, hmx⟩ := hz; exact ⟨v, hv, ih v hmx⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr, support_bind,
        Set.mem_iUnion] at hz ⊢
      obtain ⟨y, hy, hmx⟩ := hz; refine ⟨y, hy, ?_⟩
      by_cases h1 : A g x y
      · rw [ite_eq_left h1] at hmx; rw [ite_eq_left (hA g x y h1)]; exact ih y hmx
      · rw [ite_eq_right h1] at hmx; simp at hmx

theorem CSuppNF.anti_A {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A A' : AnsPred I} (hA : ∀ g x y, A g x y → A' g x y) {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : Env Γ → Prop} {c : Comp O I Γ t} {R : Env Γ → t.denote → Prop}
    (h : CSuppNF A' P c R) : CSuppNF A P c R :=
  fun ρ hp y hy => h ρ hp y (gsupp_anti_A hA _ hy)

section KSuppKind

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

theorem KSuppNF.anti_A {A A' : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hA : ∀ g x y, A g x y → A' g x y) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {c : Comp KO KI Γ t}
    {R : Env Γ → t.denote → Prop} (h : KSuppNF S ℓ MP w hw A' P c R) :
    KSuppNF S ℓ MP w hw A P c R :=
  CSuppNF.anti_A hA h

theorem KESuppNF.anti_A {A A' : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hA : ∀ g x y, A g x y → A' g x y) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} (h : KESuppNF S ℓ MP w hw A' P e R) :
    KESuppNF S ℓ MP w hw A P e R :=
  CSuppNF.anti_A hA h

theorem KSuppNF.sample_pure {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (s : (KI).smp.Samp)
    (e : Expr KO Γ ((KI).smp.sDom s)) (he : ExprOps IsPureE2EOp e)
    {R : Env Γ → ((KI).smp.sTy s).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y ∈ support ((compKindIface S ℓ Pt MP w hw).smp.samp s (e.eval ρ)), R ρ y) :
    KSuppNF S ℓ MP w hw A P (.sample s e) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_sample_pure S ℓ MP w hw s e he]
  exact CSuppNF.sample _ _ fun ρ hp y hy =>
    h ρ hp y (Eq.mp (congrArg (fun z => y ∈ support ((compKindIface S ℓ Pt MP w hw).smp.samp s z))
      (pureifyExpr_eval e he ρ)) hy)

theorem KSuppNF.ite_gen {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (b : Expr KO Γ .bool) {c d : Comp KO KI Γ t} {R : Env Γ → t.denote → Prop}
    (hc : KSuppNF S ℓ MP w hw A P c R) (hd : KSuppNF S ℓ MP w hw A P d R) :
    KSuppNF S ℓ MP w hw A P (.ite b c d) R := by
  cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) b
  · exact KSuppNF.ite_nq b hq (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
      (hc.conseq (fun _ h => h.1) fun _ _ _ h => h) (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)
  · exact KSuppNF.ite_pure b (isPureE2EOp_of_qFree (keyIndSpec S) MP b hq)
      (hc.conseq (fun _ h => h.1) fun _ _ _ h => h) (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem KSuppNF.caseOpt_gen {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ (.opt a)) {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hn : KSuppNF S ℓ MP w hw A P n R)
    (hs : KSuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ')) s (fun ρ' y => R (envTl ρ') y)) :
    KSuppNF S ℓ MP w hw A P (.caseOpt e n s) R := by
  cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e
  · exact KSuppNF.caseOpt_nq e hq (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
      (hn.conseq (fun _ h => h.1) fun _ _ _ h => h) (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)
  · exact KSuppNF.caseOpt_pure e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)
      (hn.conseq (fun _ h => h.1) fun _ _ _ h => h) (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem KESuppNF.renameM_pull {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {P' : Env Δ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} {R' : Env Δ → t.denote → Prop}
    (h : KESuppNF S ℓ MP w hw A P e R) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (hpull : ∀ ρ', P' ρ' → ∃ ρ, P ρ ∧ (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
      ∀ y, R ρ y → R' ρ' y) :
    KESuppNF S ℓ MP w hw A P' (e.renameM ξ) R' := by
  have hc : KSuppNF S ℓ MP w hw A P' ((Comp.ret (I := KI) e).renameM ξ) R' := by
    refine kSuppNF_iff_cSuppNF.2 ?_
    rw [lowerKindC_renameM]
    exact HaltedKindKSuppRen.CSuppNF.renameM_pull (kSuppNF_iff_cSuppNF.1 h) ξ hpull
  exact hc

theorem KESuppNF.wkTop1 {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {u t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {Q : Env [u] → Prop} {e : Expr KO [u] t} {R : Env [u] → t.denote → Prop}
    (h : KESuppNF S ℓ MP w hw A Q e R) :
    KESuppNF S ℓ MP w hw A (Γ := u :: Γ) (fun ρ => Q (.cons (envHd ρ) .nil)) (Expr.wkTop1 e)
      (fun ρ y => R (.cons (envHd ρ) .nil) y) := by
  refine KESuppNF.renameM_pull h _ fun ρ' hp => ?_
  cases ρ' with
  | cons x _ =>
      refine ⟨.cons x .nil, hp, fun _ v => ?_, fun _ hy => hy⟩
      cases v with | zero => rfl | succ v' => exact nomatch v'

theorem KESuppNF.liftLet1E {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {argTy retTy : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {argE : Expr KO Γ (liftTy (Pt := Pt) argTy)}
    {bodyE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [argTy] retTy}
    {Ra : Env Γ → (liftTy (Pt := Pt) argTy).denote → Prop}
    {Q : Env [liftTy (Pt := Pt) argTy] → Prop}
    {Rb : Env [liftTy (Pt := Pt) argTy] → (liftTy (Pt := Pt) retTy).denote → Prop}
    {R : Env Γ → (liftTy (Pt := Pt) retTy).denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P argE Ra)
    (hb : KESuppNF S ℓ MP w hw A Q (liftE2EExpr (Pt := Pt) bodyE) Rb)
    (hQ : ∀ ρ x, P ρ → Ra ρ x → Q (.cons x .nil))
    (hR : ∀ ρ x y, P ρ → Ra ρ x → Rb (.cons x .nil) y → R ρ y) :
    KESuppNF S ℓ MP w hw A P (liftLet1E argE bodyE) R := by
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E]
  refine HaltedKindKSuppExpr.KESuppNF.letE ha ?_
  refine HaltedKindKSupp.KESuppNF.conseq (KESuppNF.wkTop1 (Γ := Γ) hb) ?_ ?_
  · intro ρ' hp; cases ρ' with | cons x ρ => exact hQ ρ x hp.1 hp.2
  · intro ρ' y hp hy; cases ρ' with | cons x ρ => exact hR ρ x y hp.1 hp.2 hy

theorem KESuppNF.tabledOp_ans [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (o : (KO).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (a : Expr KO Γ ((KO).dom o))
    (hpost : ExprOps IsPureE2EOp (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ))
    {Ra : Env Γ → ((KO).dom o).denote → Prop} {R : Env Γ → ((KO).cod o).denote → Prop}
    (ha : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P a Ra)
    (h : ∀ ρ x, P ρ → Ra ρ x → ∀ y,
      (isNonHmacE2EOp o = true →
        (layEnc (aEnc ℓ Pt)
            (sLay ℓ Pt ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))
              (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y).length ≤ e2eOpGuardCap ℓ o ∧
        Sat (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))
          (ofCapAndNat (e2eOpGuardCap ℓ o) 0
            ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))) y) →
      R ρ ((((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ).eval (.cons y (.cons x ρ)))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P (.op o a) R :=
  KESuppNF.tabledOp (hw := hwPos hWin) o ho a hpost ha fun ρ x hP hRa y hA =>
    h ρ x hP hRa y fun hnh => compKindAnsPred_sat_op MP hWin o ho hnh x y hA

theorem KESuppNF.tabledOp_len [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (o : (KO).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (a : Expr KO Γ ((KO).dom o))
    (hpost : ExprOps IsPureE2EOp (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ))
    {Ra : Env Γ → ((KO).dom o).denote → Prop} {R : Env Γ → ((KO).cod o).denote → Prop}
    (ha : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P a Ra)
    (h : ∀ ρ x, P ρ → Ra ρ x → ∀ y,
      (isNonHmacE2EOp o = true →
        (layEnc (aEnc ℓ Pt)
            (sLay ℓ Pt ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))
              (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y).length ≤ e2eOpGuardCap ℓ o) →
      R ρ ((((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ).eval (.cons y (.cons x ρ)))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P (.op o a) R :=
  KESuppNF.tabledOp_ans hWin o ho a hpost ha fun ρ x hP hRa y hy =>
    h ρ x hP hRa y fun hnh => (hy hnh).1

theorem KSuppNF.query_keyInd {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (e : Expr KO Γ ((KI).dom .keyInd)) (he : ExprOps IsPureE2EOp e)
    {R : Env Γ → ((KI).cod .keyInd).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y, (BitCodec.encode (keyIndRdec y)).length ≤ cap → R ρ y) :
    KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) P (Comp.query (I := KI) .keyInd e) R :=
  KSuppNF.query_pure .keyInd e he fun ρ hp y hA => by
    dsimp only [compKindAnsPred] at hA
    exact h ρ hp y ((shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA)

end KSuppKind

end KSuppExt

/-! ## §4. Mirror Certificates via `AutoAbsIntV2` -/

section MirrorV2

local macro "mir_unfold" : tactic => `(tactic| simp only [mirrorClampedBodyE,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseMirrorE,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqInitSend?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitPrin?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsGenSPK?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsGenOPK?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateOPK?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptOPK?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsCorruptIK?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsRevealSpkSk?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR4,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR6,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR7, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR8,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR9, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR10,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR11, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR12,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsInitPrinResp?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsPkResp?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsBundleResp?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsHdrResp?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsAcceptFreshResp?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsDrKeyResp?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsCorrResp?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsSpkSkResp?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR2,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR4,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR6,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krR7, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR8,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.krR9,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.sumLeft?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.drvRevSpks,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks,
  Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndSpkB,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndPqB,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, _root_.ReductionDsl.Expr.v0,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
  liftE2EExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar])

private theorem fits_of_le_w {n w : ℕ} (h : n ≤ w) : Fits w n :=
  lt_of_le_of_lt h Nat.lt_two_pow_self

private theorem exists_caps_of_shp {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), ∃ w0 : ℕ, ∀ w ≥ w0, Caps w t s
  | .base _, s => ⟨s.2, fun _ hw => fits_of_le_w hw⟩
  | .unit, _ | .bool, _ => ⟨0, fun _ _ => trivial⟩
  | .nat, s => ⟨s, fun _ hw => fits_of_le_w hw⟩
  | .opt t, s => exists_caps_of_shp t s
  | .prod t u, s =>
      let ⟨w1, h1⟩ := exists_caps_of_shp t s.1
      let ⟨w2, h2⟩ := exists_caps_of_shp u s.2
      ⟨max w1 w2, fun w hw => ⟨h1 w (le_of_max_le_left hw), h2 w (le_of_max_le_right hw)⟩⟩
  | .sum t u, s =>
      let ⟨w1, h1⟩ := exists_caps_of_shp t s.1
      let ⟨w2, h2⟩ := exists_caps_of_shp u s.2
      ⟨max w1 w2, fun w hw => ⟨h1 w (le_of_max_le_left hw), h2 w (le_of_max_le_right hw)⟩⟩
  | .list t, s =>
      let ⟨w1, h1⟩ := exists_caps_of_shp t s.2
      ⟨max s.1 w1, fun w hw => ⟨fits_of_le_w (le_of_max_le_left hw), h1 w (le_of_max_le_right hw)⟩⟩
  | .tbl t, s => exists_caps_of_shp t s

private theorem valFitsW_of_sat_caps {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool} (w : ℕ) :
    ∀ (t : Ty S₀) (s : Shp t) (v : t.denote), Sat enc t s v → Caps w t s → ValFitsW w enc t v
  | .base _, _, _, hv, hc => lt_of_le_of_lt hv.2 hc
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, hv, hc => lt_of_le_of_lt hv hc
  | .opt _, _, none, _, _ => trivial
  | .opt t, s, some x, hv, hc => valFitsW_of_sat_caps w t s x hv hc
  | .prod t u, s, (a, b), hv, hc =>
      ⟨valFitsW_of_sat_caps w t s.1 a hv.1 hc.1, valFitsW_of_sat_caps w u s.2 b hv.2 hc.2⟩
  | .sum t _, s, .inl a, hv, hc => valFitsW_of_sat_caps w t s.1 a hv hc.1
  | .sum _ u, s, .inr b, hv, hc => valFitsW_of_sat_caps w u s.2 b hv hc.2
  | .list t, s, _, hv, hc =>
      ⟨lt_of_le_of_lt hv.1 hc.1, fun x hx => valFitsW_of_sat_caps w t s.2 x (hv.2 x hx) hc.2⟩
  | .tbl t, s, m, hv, hc => fun i _ => valFitsW_of_sat_caps w t s (m i) (hv i) hc

variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

theorem mirBody_noOps (S : Setup) (b : QueryBudget) :
    ExprOps (fun _ => False)
      (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE (ℓ := ℓ) S b)) := by
  mir_unfold; simp only [ExprOps, and_self]

theorem mirBody_eval_rest (S : Setup) (b : QueryBudget) :
    ∀ ρ1, ((liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE (ℓ := ℓ) S b)).eval ρ1).2.2.2 = (ρ1.get .zero).1.2.2.2 := by
  intro ρ1
  simp only [mirrorClampedBodyE, Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet, liftE2EExpr, _root_.ReductionDsl.Expr.eval]
  rfl

private theorem kindUniformShp_le_k {ℓ : ℕ} {Pt : Type} (s e k₁ k₂ n₁ n₂ : ℕ)
    (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) :
    ∀ (t : Ty (atomicSig ℓ Pt)),
      Shp.Le t (kindUniformShp s e k₁ n₁ t) (kindUniformShp s e k₂ n₂ t)
  | .base _ => ⟨le_rfl, le_rfl⟩
  | .unit | .bool => trivial
  | .nat => hn
  | .opt t => kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn t
  | .prod t u =>
      ⟨kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn t, kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn u⟩
  | .sum t u =>
      ⟨kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn t, kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn u⟩
  | .list t => ⟨hk, kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn t⟩
  | .tbl t => kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn t

private theorem sat_sumLeft? [BitCodec Pt] {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {sa : Shp (liftTy (Pt := Pt) a)} {sb : Shp (liftTy (Pt := Pt) b)}
    {e : Expr (e2eOps ℓ P C K decT encT) Γ (.sum a b)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (h : Sat (aEnc ℓ Pt) (.sum (liftTy (Pt := Pt) a) (liftTy (Pt := Pt) b)) (sa, sb)
      ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    Sat (aEnc ℓ Pt) (.opt (liftTy (Pt := Pt) a)) sa
      ((liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.sumLeft? e)).eval ρ) := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.sumLeft?, Expr.v0, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
  cases h1 : (liftE2EExpr (Pt := Pt) e).eval ρ with
  | inl v => rw [h1] at h; exact h
  | inr _ => exact trivial

private theorem sat_sumRight? [BitCodec Pt] {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {sa : Shp (liftTy (Pt := Pt) a)} {sb : Shp (liftTy (Pt := Pt) b)}
    {e : Expr (e2eOps ℓ P C K decT encT) Γ (.sum a b)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (h : Sat (aEnc ℓ Pt) (.sum (liftTy (Pt := Pt) a) (liftTy (Pt := Pt) b)) (sa, sb)
      ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    Sat (aEnc ℓ Pt) (.opt (liftTy (Pt := Pt) b)) sb
      ((liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight? e)).eval ρ) := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?, Expr.v0, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
  cases h1 : (liftE2EExpr (Pt := Pt) e).eval ρ with
  | inl _ => exact trivial
  | inr v => rw [h1] at h; exact h

private theorem sat_optSumLeft? [BitCodec Pt] {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {sa : Shp (liftTy (Pt := Pt) a)} {sb : Shp (liftTy (Pt := Pt) b)}
    {e : Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.sum a b))} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (h : Sat (aEnc ℓ Pt) (.opt (.sum (liftTy (Pt := Pt) a) (liftTy (Pt := Pt) b))) (sa, sb)
      ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    Sat (aEnc ℓ Pt) (.opt (liftTy (Pt := Pt) a)) sa
      ((liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft? e)).eval ρ) := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?, Expr.v0, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
  cases h1 : (liftE2EExpr (Pt := Pt) e).eval ρ with
  | none => exact trivial
  | some s =>
      rw [h1] at h
      cases s with
      | inl v => exact h
      | inr _ => exact trivial

private theorem sat_optSumRight? [BitCodec Pt] {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {sa : Shp (liftTy (Pt := Pt) a)} {sb : Shp (liftTy (Pt := Pt) b)}
    {e : Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.sum a b))} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (h : Sat (aEnc ℓ Pt) (.opt (.sum (liftTy (Pt := Pt) a) (liftTy (Pt := Pt) b))) (sa, sb)
      ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    Sat (aEnc ℓ Pt) (.opt (liftTy (Pt := Pt) b)) sb
      ((liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight? e)).eval ρ) := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?, Expr.v0, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
  cases h1 : (liftE2EExpr (Pt := Pt) e).eval ρ with
  | none => exact trivial
  | some s =>
      rw [h1] at h
      cases s with
      | inl _ => exact trivial
      | inr v => exact h

private theorem sat_optZipE [BitCodec Pt] {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {sa : Shp (liftTy (Pt := Pt) a)} {sb : Shp (liftTy (Pt := Pt) b)}
    {ea : Expr (e2eOps ℓ P C K decT encT) Γ (.opt a)}
    {eb : Expr (e2eOps ℓ P C K decT encT) Γ (.opt b)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (ha : Sat (aEnc ℓ Pt) (.opt (liftTy (Pt := Pt) a)) sa ((liftE2EExpr (Pt := Pt) ea).eval ρ))
    (hb : Sat (aEnc ℓ Pt) (.opt (liftTy (Pt := Pt) b)) sb ((liftE2EExpr (Pt := Pt) eb).eval ρ)) :
    Sat (aEnc ℓ Pt) (.opt (.prod (liftTy (Pt := Pt) a) (liftTy (Pt := Pt) b))) (sa, sb)
      ((liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE ea eb)).eval ρ) := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    liftE2EExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Expr.eval, Env.get]
  cases h1 : (liftE2EExpr (Pt := Pt) ea).eval ρ with
  | none => exact trivial
  | some x =>
      cases h2 : (liftE2EExpr (Pt := Pt) eb).eval ρ with
      | none => exact trivial
      | some y => rw [h1] at ha; rw [h2] at hb; exact ⟨ha, hb⟩

private def NoLNT {S₀ : Sig} : Ty S₀ → Prop
  | .base _ | .unit | .bool => True
  | .nat | .list _ | .tbl _ => False
  | .opt t => NoLNT t
  | .prod t u | .sum t u => NoLNT t ∧ NoLNT u

private theorem codecShp_le_unif {M s e k n : ℕ} (hs : M / 288 + 1 ≤ s) (h500 : 500 ≤ s)
    (he : M ≤ e) (he17 : 2 ^ 17 ≤ e) :
    ∀ (t : Ty (atomicSig ℓ Pt)), NoLNT t →
      Shp.Le t (codecShp M t) (kindUniformShp s e k n t)
  | .base b, _ => by
      cases b <;> dsimp only [codecShp, baseCap, kindUniformShp, Shp.Le] <;> exact ⟨by omega, by omega⟩
  | .unit, _ | .bool, _ => trivial
  | .nat, h | .list _, h | .tbl _, h => h.elim
  | .opt t, h => codecShp_le_unif hs h500 he he17 t h
  | .prod t u, ⟨ht, hu⟩ =>
      ⟨codecShp_le_unif hs h500 he he17 t ht, codecShp_le_unif hs h500 he he17 u hu⟩
  | .sum t u, ⟨ht, hu⟩ =>
      ⟨codecShp_le_unif hs h500 he he17 t ht, codecShp_le_unif hs h500 he he17 u hu⟩

private theorem sat_cons_list [BitCodec Pt] {t : Ty (atomicSig ℓ Pt)} {k : ℕ} {st : Shp t}
    {x : t.denote} {xs : List t.denote} (hx : Sat (aEnc ℓ Pt) t st x)
    (hxs : Sat (aEnc ℓ Pt) (.list t) (k, st) xs) :
    Sat (aEnc ℓ Pt) (.list t) (k + 1, st) (x :: xs) := by
  refine ⟨Nat.succ_le_succ hxs.1, fun y hy => ?_⟩
  rcases List.mem_cons.1 hy with rfl | hmem
  · exact hx
  · exact hxs.2 y hmem

private theorem fits_sumLeft? [BitCodec Pt] {w : ℕ} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ P C K decT encT) Γ (.sum a b)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (h : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) e) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.sumLeft? e)) ρ := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.sumLeft?, Expr.v0, liftE2EExpr,
    exprFitsW]
  exact ⟨h, by cases (liftE2EExpr (Pt := Pt) e).eval ρ <;> trivial⟩

private theorem fits_sumRight? [BitCodec Pt] {w : ℕ} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ P C K decT encT) Γ (.sum a b)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (h : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) e) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight? e)) ρ := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?, Expr.v0, liftE2EExpr,
    exprFitsW]
  exact ⟨h, by cases (liftE2EExpr (Pt := Pt) e).eval ρ <;> trivial⟩

private theorem fits_optSumLeft? [BitCodec Pt] {w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {a b : Ty (e2eSig ℓ)} {e : Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.sum a b))}
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (h : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) e) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft? e)) ρ := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?, Expr.v0, liftE2EExpr,
    exprFitsW]
  refine ⟨h, ?_⟩
  cases (liftE2EExpr (Pt := Pt) e).eval ρ with
  | none => trivial
  | some s => exact ⟨trivial, by cases s <;> trivial⟩

private theorem fits_optSumRight? [BitCodec Pt] {w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {a b : Ty (e2eSig ℓ)} {e : Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.sum a b))}
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (h : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) e) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight? e)) ρ := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?, Expr.v0, liftE2EExpr,
    exprFitsW]
  refine ⟨h, ?_⟩
  cases (liftE2EExpr (Pt := Pt) e).eval ρ with
  | none => trivial
  | some s => exact ⟨trivial, by cases s <;> trivial⟩

private theorem fits_optZipE [BitCodec Pt] {w : ℕ} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ea : Expr (e2eOps ℓ P C K decT encT) Γ (.opt a)}
    {eb : Expr (e2eOps ℓ P C K decT encT) Γ (.opt b)} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (ha : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) ea) ρ)
    (hb : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) eb) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE ea eb)) ρ := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    liftE2EExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    exprFitsW, Expr.eval, Env.get]
  refine ⟨⟨ha, hb⟩, trivial, ?_⟩
  cases (liftE2EExpr (Pt := Pt) ea).eval ρ with
  | none => trivial
  | some _ => exact ⟨trivial, by cases (liftE2EExpr (Pt := Pt) eb).eval ρ <;> trivial⟩

private theorem sat_kqInitSend? [BitCodec Pt] {S : Setup} {nIO k : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)}
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (hkq : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S))
      (codecShp (nIO + 2 ^ 12) _) ((liftE2EExpr (Pt := Pt) kqE).eval ρ)) :
    Sat (aEnc ℓ Pt) (.opt (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.sidT S)
        CryptoVerification.E2E.Costed.bundleT)))
      (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _,
        kindUniformShp (nIO + 500) (nIO + 2 ^ 17) k (2 ^ 32) _)
      ((liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.kqInitSend? kqE)).eval ρ) := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.kqInitSend?,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    liftE2EExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Expr.eval, Env.get]
  let ρ1 : Env (liftCtx (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S :: Γ)) :=
    .cons ((liftE2EExpr (Pt := Pt) kqE).eval ρ) ρ
  have hkq1 : Sat (aEnc ℓ Pt) (.sum _ _) (codecShp (nIO + 2 ^ 12) _)
      ((liftE2EExpr (Pt := Pt) (.var (Γ := CryptoVerification.E2E.Costed.keyIndQT S :: Γ) .zero :
        Expr (e2eOps ℓ P C K decT encT) _ (.sum _ _))).eval ρ1) := hkq
  have h1 := sat_sumRight? hkq1
  have h2 := sat_optSumRight? h1
  have h3 := sat_optSumRight? h2
  have h4 := sat_optSumRight? h3
  have h5 := sat_optSumRight? h4
  have hopk := sat_optSumLeft? h4
  have hnoopk := sat_optSumLeft? h5
  have hleB := codecShp_le_unif (ℓ := ℓ) (Pt := Pt) (M := nIO + 2 ^ 12) (s := nIO + 500)
    (e := nIO + 2 ^ 17) (k := k) (n := 2 ^ 32) (by omega) (by omega) (by omega) (by omega)
    (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT) (by repeat constructor)
  cases ho : (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateOPK?
      (Γ := CryptoVerification.E2E.Costed.keyIndQT S :: Γ) (.var .zero))).eval ρ1 with
  | some v =>
      change Sat (aEnc ℓ Pt) _ _
        ((liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateOPK?
          (Γ := CryptoVerification.E2E.Costed.keyIndQT S :: Γ) (.var .zero))).eval ρ1) at hopk
      rw [ho] at hopk
      exact ⟨⟨hopk.1, hopk.2.1⟩, sat_mono (aEnc ℓ Pt) _ _ _ _ hleB hopk.2.2⟩
  | none =>
      cases hno : (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK?
          (Γ := CryptoVerification.E2E.Costed.keyIndQT S :: Γ) (.var .zero))).eval ρ1 with
      | none => exact trivial
      | some v =>
          change Sat (aEnc ℓ Pt) _ _
            ((liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK?
              (Γ := CryptoVerification.E2E.Costed.keyIndQT S :: Γ) (.var .zero))).eval ρ1) at hnoopk
          rw [hno] at hnoopk
          exact ⟨⟨hnoopk.1, hnoopk.2.1⟩, sat_mono (aEnc ℓ Pt) _ _ _ _ hleB hnoopk.2.2⟩

private theorem fits_kqInitSend? [BitCodec Pt] {S : Setup} {w : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)}
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (hkq : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) kqE) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.kqInitSend? kqE)) ρ := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.kqInitSend?,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    liftE2EExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    exprFitsW]
  let ρ1 : Env (liftCtx (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S :: Γ)) :=
    .cons ((liftE2EExpr (Pt := Pt) kqE).eval ρ) ρ
  have f0 : exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (.var (Γ := CryptoVerification.E2E.Costed.keyIndQT S :: Γ) .zero :
        Expr (e2eOps ℓ P C K decT encT) _ (.sum _ _))) ρ1 := trivial
  have f1 := fits_sumRight? f0
  have f2 := fits_optSumRight? f1
  have f3 := fits_optSumRight? f2
  have f4 := fits_optSumRight? f3
  have f5 := fits_optSumRight? f4
  refine ⟨hkq, fits_optSumLeft? f4, ?_⟩
  cases (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateOPK?
      (Γ := CryptoVerification.E2E.Costed.keyIndQT S :: Γ) (.var .zero))).eval ρ1 with
  | some _ => trivial
  | none =>
      refine ⟨fits_optSumLeft? f5, ?_⟩
      cases (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK?
          (Γ := CryptoVerification.E2E.Costed.keyIndQT S :: Γ) (.var .zero))).eval ρ1 <;> trivial

private theorem sat_list_mono [BitCodec Pt] {t : Ty (atomicSig ℓ Pt)} {k₁ k₂ : ℕ}
    {s₁ s₂ : Shp t} {xs : List t.denote} (hk : k₁ ≤ k₂) (h : Shp.Le t s₁ s₂)
    (hxs : Sat (aEnc ℓ Pt) (.list t) (k₁, s₁) xs) :
    Sat (aEnc ℓ Pt) (.list t) (k₂, s₂) xs :=
  sat_mono (aEnc ℓ Pt) (.list t) (k₁, s₁) (k₂, s₂) xs ⟨hk, h⟩ hxs

private theorem sat_ite [BitCodec Pt] {A : Ty (atomicSig ℓ Pt)} {s : Shp A} {c : Bool}
    {a b : A.denote} (ht : Sat (aEnc ℓ Pt) A s a) (hf : Sat (aEnc ℓ Pt) A s b) :
    Sat (aEnc ℓ Pt) A s (if c = true then a else b) := by
  cases c <;> assumption

private theorem bhBaseMirrorE_sat [BitCodec Pt] {S : Setup} {nIO nInst k : ℕ}
    {Γ : List (Ty (e2eSig ℓ))}
    {dsE : Expr (e2eOps ℓ P C K decT encT) Γ (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy S ℓ)}
    {kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)}
    {krE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT}
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (h1 : Sat (aEnc ℓ Pt) _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)).1
      ((liftE2EExpr (Pt := Pt) dsE).eval ρ))
    (hqS : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S))
      (codecShp (nIO + 2 ^ 12) _) ((liftE2EExpr (Pt := Pt) kqE).eval ρ))
    (hrS : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.keyIndRT)
      (codecShp (2 ^ 17) _) ((liftE2EExpr (Pt := Pt) krE).eval ρ)) :
    Sat (aEnc ℓ Pt) _ (kindDrvShp S ℓ nIO nInst (k + 1) (Pt := Pt)).1
      ((liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseMirrorE dsE kqE krE)).eval ρ) := by
  let Γb : List (Ty (e2eSig ℓ)) :=
    .prod (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy S ℓ)
      (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ
  let ρb : Env (liftCtx (Pt := Pt) Γb) :=
    .cons ((liftE2EExpr (Pt := Pt) dsE).eval ρ, (liftE2EExpr (Pt := Pt) kqE).eval ρ,
      (liftE2EExpr (Pt := Pt) krE).eval ρ) ρ
  have hqB : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S))
      (codecShp (nIO + 2 ^ 12) _)
      ((liftE2EExpr (Pt := Pt) (.fst (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γb (CryptoVerification.E2E.Costed.keyIndQT S))).eval ρb) := hqS
  have hqS' : Sat (aEnc ℓ Pt) (.sum _ _) (codecShp (nIO + 2 ^ 12) _)
      ((liftE2EExpr (Pt := Pt) (.fst (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γb (.sum _ _))).eval ρb) := hqS
  have hrS' : Sat (aEnc ℓ Pt) (.sum _ _) (codecShp (2 ^ 17) _)
      ((liftE2EExpr (Pt := Pt) (.snd (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γb (.sum _ _))).eval ρb) := hrS
  have hqR1 := sat_sumRight? hqS'
  have hqR2 := sat_optSumRight? hqR1
  have hqR3 := sat_optSumRight? hqR2
  have hrR1 := sat_sumRight? hrS'
  have hrR2 := sat_optSumRight? hrR1
  have hrR3 := sat_optSumRight? hrR2
  have hrR4 := sat_optSumRight? hrR3
  have hrR5 := sat_optSumRight? hrR4
  have hle17 := fun (t : Ty (atomicSig ℓ Pt)) (ht : NoLNT t) =>
    codecShp_le_unif (ℓ := ℓ) (Pt := Pt) (M := 2 ^ 17) (s := 500) (e := 2 ^ 17)
      (k := k + 1) (n := 2 ^ 32) (by norm_num) le_rfl le_rfl le_rfl t ht
  have hk1 : k ≤ k + 1 := Nat.le_succ k
  have hsm := fun t => kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) 500 (2 ^ 17) k (k + 1)
    (2 ^ 32) (2 ^ 32) hk1 le_rfl t
  have hmbPrinsZ := sat_optZipE (sat_sumLeft? hqS') (sat_optSumLeft? hrR1)
  have hmbBndZ := sat_optZipE (sat_optSumLeft? hqR2) (sat_optSumLeft? hrR4)
  have hmbOpkZ := sat_optZipE (sat_optSumLeft? hqR3) (sat_optSumLeft? hrR2)
  have hmbSendZ := sat_optZipE
    (sat_kqInitSend? (nIO := nIO) (k := k + 1) (Γ := Γb) (kqE := .fst (.snd (.var .zero)))
      (ρ := ρb) hqB)
    (sat_optSumLeft? hrR5)
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseMirrorE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndSpkB,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndPqB,
    liftE2EExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Expr.eval, Env.get]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [Env.get, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitPrin?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsInitPrinResp?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR1]
    cases hz : (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval ρb with
    | none => exact sat_list_mono hk1 (hsm _) h1.1
    | some x =>
        dsimp only [Env.get]; rw [hz] at hmbPrinsZ
        exact sat_cons_list ⟨hmbPrinsZ.1, sat_mono (aEnc ℓ Pt) _ _ _ _ (hle17 _ trivial) hmbPrinsZ.2.1⟩
          (sat_list_mono le_rfl (hsm _) h1.1)
  · dsimp only [Env.get, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsGenSPK?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsBundleResp?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR2,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR4]
    cases hz : (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval ρb with
    | none => exact sat_list_mono hk1 (hsm _) h1.2.1
    | some x =>
        dsimp only [Env.get]; rw [hz] at hmbBndZ
        exact sat_cons_list
          ⟨hmbBndZ.1, sat_mono (aEnc ℓ Pt) _ _ _ _ (hle17 _ trivial) hmbBndZ.2.2.2.1,
            sat_mono (aEnc ℓ Pt) _ _ _ _ (hle17 _ trivial) hmbBndZ.2.2.2.2.2.2.2.1⟩
          (sat_list_mono le_rfl (hsm _) h1.2.1)
  · dsimp only [Env.get, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsGenOPK?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsPkResp?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR3,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR2]
    cases hz : (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval ρb with
    | none => exact sat_list_mono hk1 (hsm _) h1.2.2.1
    | some x =>
        dsimp only [Env.get]; rw [hz] at hmbOpkZ
        exact sat_cons_list ⟨hmbOpkZ.1, sat_mono (aEnc ℓ Pt) _ _ _ _ (hle17 _ trivial) hmbOpkZ.2⟩
          (sat_list_mono le_rfl (hsm _) h1.2.2.1)
  · dsimp only [Env.get, Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsHdrResp?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR2,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR4,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR5]
    have hsendOld : Sat (aEnc ℓ Pt) (.list (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ)))
        (k, (kindUniformShp 500 (2 ^ 17) (k + 1) (2 ^ 32) _,
          (kindUniformShp (nIO + 500) (nIO + 2 ^ 17) (k + 1) (2 ^ 32) _,
            kindUniformShp 500 (2 ^ 17) (k + 1) (2 ^ 32) _)))
        ((liftE2EExpr (Pt := Pt) dsE).eval ρ).2.2.2 :=
      sat_mono (aEnc ℓ Pt) _ _ _ _
        ⟨le_rfl, hsm _,
          kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) (nIO + 500) (nIO + 2 ^ 17) k (k + 1)
            (2 ^ 32) (2 ^ 32) hk1 le_rfl _, hsm _⟩ h1.2.2.2
    cases hz : (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval ρb with
    | none => exact ⟨Nat.le_trans hsendOld.1 hk1, hsendOld.2⟩
    | some x =>
        dsimp only [Env.get]; rw [hz] at hmbSendZ
        exact sat_cons_list
          ⟨hmbSendZ.1.1, hmbSendZ.1.2,
            sat_mono (aEnc ℓ Pt) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)
              (codecShp (2 ^ 17) _) (kindUniformShp 500 (2 ^ 17) (k + 1) (2 ^ 32) _) x.2
              (hle17 (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT) (by repeat constructor))
              hmbSendZ.2⟩
          hsendOld

private theorem bhE2EMirrorE_sat [BitCodec Pt] {S : Setup} {nIO nInst k : ℕ}
    {Γ : List (Ty (e2eSig ℓ))}
    {σE : Expr (e2eOps ℓ P C K decT encT) Γ (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)}
    {kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)}
    {krE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT}
    {ρ : Env (liftCtx (Pt := Pt) Γ)}
    (h1 : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k)
      ((liftE2EExpr (Pt := Pt) σE).eval ρ))
    (hqS : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S))
      (codecShp (nIO + 2 ^ 12) _) ((liftE2EExpr (Pt := Pt) kqE).eval ρ))
    (hrS : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.keyIndRT)
      (codecShp (2 ^ 17) _) ((liftE2EExpr (Pt := Pt) krE).eval ρ)) :
    Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst (k + 1))
      ((liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE σE kqE krE)).eval ρ) := by
  let Γe : List (Ty (e2eSig ℓ)) :=
    .prod (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)
      (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ
  let ρe : Env (liftCtx (Pt := Pt) Γe) :=
    .cons ((liftE2EExpr (Pt := Pt) σE).eval ρ, (liftE2EExpr (Pt := Pt) kqE).eval ρ,
      (liftE2EExpr (Pt := Pt) krE).eval ρ) ρ
  have hqS' : Sat (aEnc ℓ Pt) (.sum _ _) (codecShp (nIO + 2 ^ 12) _)
      ((liftE2EExpr (Pt := Pt) (.fst (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γe (.sum _ _))).eval ρe) := hqS
  have hrS' : Sat (aEnc ℓ Pt) (.sum _ _) (codecShp (2 ^ 17) _)
      ((liftE2EExpr (Pt := Pt) (.snd (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γe (.sum _ _))).eval ρe) := hrS
  have hqR1 := sat_sumRight? hqS'
  have hqR2 := sat_optSumRight? hqR1; have hqR3 := sat_optSumRight? hqR2
  have hqR4 := sat_optSumRight? hqR3; have hqR5 := sat_optSumRight? hqR4
  have hqR6 := sat_optSumRight? hqR5; have hqR7 := sat_optSumRight? hqR6
  have hqR8 := sat_optSumRight? hqR7; have hqR9 := sat_optSumRight? hqR8
  have hqR10 := sat_optSumRight? hqR9; have hqR11 := sat_optSumRight? hqR10
  have hqR12 := sat_optSumRight? hqR11
  have hrR1 := sat_sumRight? hrS'
  have hrR2 := sat_optSumRight? hrR1; have hrR3 := sat_optSumRight? hrR2
  have hrR4 := sat_optSumRight? hrR3; have hrR5 := sat_optSumRight? hrR4
  have hrR6 := sat_optSumRight? hrR5; have hrR7 := sat_optSumRight? hrR6
  have hrR8 := sat_optSumRight? hrR7; have hrR9 := sat_optSumRight? hrR8
  have hk1 : k ≤ k + 1 := Nat.le_succ k
  have hsm := fun t => kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) 500 (2 ^ 17) k (k + 1)
    (2 ^ 32) (2 ^ 32) hk1 le_rfl t
  have hcorrZ := sat_optZipE (sat_optSumLeft? hqR1) (sat_optSumLeft? hrR3)
  have hrevZ := sat_optZipE (sat_optSumRight? hqR12) (sat_optSumRight? hrR9)
  have htail : Sat (aEnc ℓ Pt) _ (kindDrvShp S ℓ nIO nInst (k + 1)).2.2.2
      ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2 := by
    refine sat_mono (aEnc ℓ Pt) _ _ _ _ ?_ h1.2.2.2
    have hm1 : min nInst k ≤ min nInst (k + 1) := min_le_min_left nInst hk1
    dsimp only [kindDrvShp]
    exact ⟨⟨hm1, hsm _, hsm _, hsm _, hsm _, hsm _,
        kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) k (k + 1)
          (k + 2 ^ 32) (k + 1 + 2 ^ 32) hk1 (by omega) _⟩,
      ⟨hm1, hsm _⟩,
      kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) 500 (2 ^ 17) 0 0 0 0 le_rfl le_rfl _,
      trivial, trivial⟩
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvRevSpks,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    liftE2EExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Expr.eval, Env.get]
  refine ⟨bhBaseMirrorE_sat (S := S) (nIO := nIO) (nInst := nInst) (k := k) (Γ := Γe) (ρ := ρe)
      (dsE := .fst (.fst (.var .zero))) (kqE := .fst (.snd (.var .zero)))
      (krE := .snd (.snd (.var .zero))) h1.1 hqS hrS,
    ?_, ⟨?_, ?_⟩, htail⟩
  · dsimp only [Env.get, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsCorruptIK?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsCorrResp?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR2,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR3]
    cases hz : (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval ρe with
    | none => exact sat_list_mono hk1 (hsm _) h1.2.1
    | some x =>
        dsimp only [Env.get]; rw [hz] at hcorrZ
        exact sat_cons_list hcorrZ.1 (sat_list_mono le_rfl (hsm _) h1.2.1)
  · dsimp only [Env.get, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsRevealSpkSk?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsSpkSkResp?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR4,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR6,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR7, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR8,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR9, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR10,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR11, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR12,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR2,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR4,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR6,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR7, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR8,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR9]
    cases hz : (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval ρe with
    | none => exact sat_list_mono hk1 (hsm _) h1.2.2.1.1
    | some x =>
        dsimp only [Env.get]; rw [hz] at hrevZ
        exact sat_cons_list hrevZ.1 (sat_list_mono le_rfl (hsm _) h1.2.2.1.1)
  · dsimp only [Env.get, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptOPK?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR4,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR6]
    cases hacc : (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?
          (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?
            (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?
              (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?
                (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?
                  (Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?
                    (Γ := Γe) (.fst (.snd (.var .zero))))))))))).eval ρe with
    | none => exact sat_list_mono hk1 (hsm _) h1.2.2.1.2
    | some u =>
        dsimp only [Env.get]
        have hu : Sat (aEnc ℓ Pt) _ (codecShp (nIO + 2 ^ 12) _) u := by
          have h := sat_optSumLeft? hqR6
          rw [hacc] at h
          exact h
        exact sat_ite
          (sat_cons_list ⟨hu.1, hu.2.1, hu.2.2.1⟩ (sat_list_mono le_rfl (hsm _) h1.2.2.1.2))
          (sat_list_mono hk1 (hsm _) h1.2.2.1.2)

/-- `Fits`-free mirror output-shape theorem. -/
theorem mirBody_sat [BitCodec Pt] (S : Setup) (hS : SignalPqxdh.SetupFits32 S)
    (b : QueryBudget) (nIO nInst k : ℕ) :
    ∀ ρ1, Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k) (ρ1.get .zero).1 →
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (ρ1.get .zero).2.1)).length ≤ nIO →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ1.get .zero).2.2)).length ≤ 2 ^ 17 →
      Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst (k + 1))
        ((liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (mirrorClampedBodyE (ℓ := ℓ) S b)).eval ρ1) := by
  intro ρ1 h1 hq hr
  rcases ρ1 with _ | ⟨⟨drv, kq, kr⟩, ρ0⟩; cases ρ0
  let Γm : List (Ty (e2eSig ℓ)) :=
    [.prod (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)
      (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT)]
  let ρm : Env (liftCtx (Pt := Pt) Γm) := .cons (drv, kq, kr) .nil
  have hqS : Sat (aEnc ℓ Pt) _ (codecShp (nIO + 2 ^ 12) _) kq :=
    sat_keyIndQ_of_encode_le hS (Nat.le_add_left _ _) _ (hq.trans (Nat.le_add_right _ _))
  have hrS : Sat (aEnc ℓ Pt) _ (codecShp (2 ^ 17) _) kr :=
    sat_keyIndR_of_encode_le (Nat.pow_le_pow_right (by decide) (by decide)) _ hr
  have hM := bhE2EMirrorE_sat (S := S) (nIO := nIO) (nInst := nInst) (k := k) (Γ := Γm) (ρ := ρm)
    (σE := .fst (.var .zero)) (kqE := .fst (.snd (.var .zero))) (krE := .snd (.snd (.var .zero)))
    (show Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k)
      ((liftE2EExpr (Pt := Pt) (.fst (.var .zero) :
        Expr (e2eOps ℓ P C K decT encT) Γm _)).eval ρm) from h1)
    (show Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S))
      (codecShp (nIO + 2 ^ 12) _) ((liftE2EExpr (Pt := Pt) (.fst (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γm _)).eval ρm) from hqS)
    (show Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.keyIndRT)
      (codecShp (2 ^ 17) _) ((liftE2EExpr (Pt := Pt) (.snd (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γm _)).eval ρm) from hrS)
  have hk1 : k ≤ k + 1 := Nat.le_succ k
  have hsm := fun t => kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) 500 (2 ^ 17) k (k + 1)
    (2 ^ 32) (2 ^ 32) hk1 le_rfl t
  dsimp only [mirrorClampedBodyE, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends, liftE2EExpr, Expr.eval, Env.get]
  refine ⟨⟨hM.1.1, sat_ite hM.1.2.1 (sat_list_mono hk1 (hsm _) h1.1.2.1),
    sat_ite hM.1.2.2.1 (sat_list_mono hk1 (hsm _) h1.1.2.2.1), hM.1.2.2.2⟩, hM.2⟩

private theorem bhBaseMirrorE_fits [BitCodec Pt] {S : Setup} {w nIO nInst k : ℕ}
    {Γ : List (Ty (e2eSig ℓ))}
    {dsE : Expr (e2eOps ℓ P C K decT encT) Γ (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy S ℓ)}
    {kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)}
    {krE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT}
    {ρ : Env (liftCtx (Pt := Pt) Γ)} (hk : Fits w (k + 1))
    (hds : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) dsE) ρ)
    (hkq : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) kqE) ρ)
    (hkr : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) krE) ρ)
    (h1 : Sat (aEnc ℓ Pt) _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)).1
      ((liftE2EExpr (Pt := Pt) dsE).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseMirrorE dsE kqE krE)) ρ := by
  let Γb : List (Ty (e2eSig ℓ)) :=
    .prod (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy S ℓ)
      (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ
  let ρb : Env (liftCtx (Pt := Pt) Γb) :=
    .cons ((liftE2EExpr (Pt := Pt) dsE).eval ρ, (liftE2EExpr (Pt := Pt) kqE).eval ρ,
      (liftE2EExpr (Pt := Pt) krE).eval ρ) ρ
  have fB0 : exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (.fst (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γb (.sum _ _))) ρb := trivial
  have fR0 : exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (.snd (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γb (.sum _ _))) ρb := trivial
  have fB1 := fits_sumRight? fB0
  have fB2 := fits_optSumRight? fB1; have fB3 := fits_optSumRight? fB2
  have fR1 := fits_sumRight? fR0
  have fR2 := fits_optSumRight? fR1; have fR3 := fits_optSumRight? fR2
  have fR4 := fits_optSumRight? fR3; have fR5 := fits_optSumRight? fR4
  have fcons : ∀ {α : Type} (xs : List α), xs.length ≤ k → Fits w (xs.length + 1) :=
    fun _ hx => Nat.lt_of_le_of_lt (Nat.succ_le_succ hx) hk
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseMirrorE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndSpkB,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndPqB,
    liftE2EExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    exprFitsW, Expr.eval, Env.get]
  refine ⟨⟨hds, hkq, hkr⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨fits_optZipE (fits_sumLeft? fB0) (fits_optSumLeft? fR1), ?_⟩
    cases (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval _ with
    | none => trivial | some _ => exact ⟨⟨trivial, trivial⟩, trivial, fcons _ h1.1.1⟩
  · refine ⟨fits_optZipE (fits_optSumLeft? fB2) (fits_optSumLeft? fR4), ?_⟩
    cases (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval _ with
    | none => trivial | some _ => exact ⟨⟨trivial, trivial, trivial⟩, trivial, fcons _ h1.2.1.1⟩
  · refine ⟨fits_optZipE (fits_optSumLeft? fB3) (fits_optSumLeft? fR2), ?_⟩
    cases (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval _ with
    | none => trivial | some _ => exact ⟨⟨trivial, trivial⟩, trivial, fcons _ h1.2.2.1.1⟩
  · refine ⟨fits_optZipE (fits_kqInitSend? (Γ := Γb) (kqE := .fst (.snd (.var .zero))) (ρ := ρb) trivial)
      (fits_optSumLeft? fR5), ?_⟩
    cases (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval _ with
    | none => trivial | some _ => exact ⟨⟨trivial, trivial, trivial⟩, trivial, fcons _ h1.2.2.2.1⟩

private theorem ite_prop {c : Prop} [Decidable c] {P Q : Prop} (ht : P) (hf : Q) :
    if c then P else Q := by
  by_cases h : c <;> simp only [h, ↓reduceIte]
  · exact ht
  · exact hf

private theorem bhE2EMirrorE_fits [BitCodec Pt] {S : Setup} {w nIO nInst k : ℕ}
    {Γ : List (Ty (e2eSig ℓ))}
    {σE : Expr (e2eOps ℓ P C K decT encT) Γ (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)}
    {kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)}
    {krE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT}
    {ρ : Env (liftCtx (Pt := Pt) Γ)} (hk : Fits w (k + 1))
    (hσ : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) σE) ρ)
    (hkq : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) kqE) ρ)
    (hkr : exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) krE) ρ)
    (h1 : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k)
      ((liftE2EExpr (Pt := Pt) σE).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE σE kqE krE)) ρ := by
  let Γe : List (Ty (e2eSig ℓ)) :=
    .prod (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)
      (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT) :: Γ
  let ρe : Env (liftCtx (Pt := Pt) Γe) :=
    .cons ((liftE2EExpr (Pt := Pt) σE).eval ρ, (liftE2EExpr (Pt := Pt) kqE).eval ρ,
      (liftE2EExpr (Pt := Pt) krE).eval ρ) ρ
  have fq0 : exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (.fst (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γe (.sum _ _))) ρe := trivial
  have fr0 : exprFitsW w (aEnc ℓ Pt)
      (liftE2EExpr (Pt := Pt) (.snd (.snd (.var .zero)) :
        Expr (e2eOps ℓ P C K decT encT) Γe (.sum _ _))) ρe := trivial
  have fq1 := fits_sumRight? fq0
  have fq2 := fits_optSumRight? fq1; have fq3 := fits_optSumRight? fq2
  have fq4 := fits_optSumRight? fq3; have fq5 := fits_optSumRight? fq4
  have fq6 := fits_optSumRight? fq5; have fq7 := fits_optSumRight? fq6
  have fq8 := fits_optSumRight? fq7; have fq9 := fits_optSumRight? fq8
  have fq10 := fits_optSumRight? fq9; have fq11 := fits_optSumRight? fq10
  have fq12 := fits_optSumRight? fq11
  have fr1 := fits_sumRight? fr0
  have fr2 := fits_optSumRight? fr1; have fr3 := fits_optSumRight? fr2
  have fr4 := fits_optSumRight? fr3; have fr5 := fits_optSumRight? fr4
  have fr6 := fits_optSumRight? fr5; have fr7 := fits_optSumRight? fr6
  have fr8 := fits_optSumRight? fr7; have fr9 := fits_optSumRight? fr8
  have fcons : ∀ {α : Type} (xs : List α), xs.length ≤ k → Fits w (xs.length + 1) :=
    fun _ hx => Nat.lt_of_le_of_lt (Nat.succ_le_succ hx) hk
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvRevSpks,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    liftE2EExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    exprFitsW, Expr.eval, Env.get]
  refine ⟨⟨hσ, hkq, hkr⟩,
    bhBaseMirrorE_fits (S := S) (nIO := nIO) (nInst := nInst) (k := k) (Γ := Γe) (ρ := ρe)
      hk trivial trivial trivial h1.1,
    ?_, ⟨?_, ?_⟩, trivial⟩
  · refine ⟨fits_optZipE (fits_optSumLeft? fq1) (fits_optSumLeft? fr3), ?_⟩
    cases (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval _ with
    | none => trivial | some _ => exact ⟨trivial, trivial, fcons _ h1.2.1.1⟩
  · refine ⟨fits_optZipE (fits_optSumRight? fq12) (fits_optSumRight? fr9), ?_⟩
    cases (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE _ _)).eval _ with
    | none => trivial | some _ => exact ⟨trivial, trivial, fcons _ h1.2.2.1.1.1⟩
  · refine ⟨fits_optSumLeft? fq6, ?_⟩
    cases (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptOPK? _)).eval _ with
    | none => trivial
    | some u =>
        have fr0' : exprFitsW w (aEnc ℓ Pt)
            (liftE2EExpr (Pt := Pt) (.snd (.snd (.var (.succ .zero))) :
              Expr (e2eOps ℓ P C K decT encT) (_ :: Γe) (.sum _ _))) (.cons u ρe) := trivial
        have fr7' := fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_optSumRight?
          (fits_optSumRight? (fits_optSumRight? (fits_sumRight? fr0'))))))
        refine ⟨⟨⟨fits_optSumLeft? fr7', by cases (liftE2EExpr (Pt := Pt) _).eval _ <;> trivial⟩,
          ⟨fits_optSumLeft? (fits_optSumRight? fr7'), by cases (liftE2EExpr (Pt := Pt) _).eval _ <;> trivial⟩⟩, ?_⟩
        exact ite_prop ⟨⟨trivial, trivial, trivial⟩, trivial, fcons _ h1.2.2.1.2.1⟩ trivial

private theorem mirBody_fits [BitCodec Pt] (S : Setup) (b : QueryBudget) (w nIO nInst k : ℕ)
    (hk : Fits w (k + 1)) (hs : Fits w (min b.q_total S.N_spk_tot))
    (ho : Fits w (min b.q_total S.N_opk_tot))
    (ρ1 : Env [Ty.prod (drvTy S ℓ Pt) (.prod (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S)
      (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt)))])
    (h1 : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k) (ρ1.get .zero).1) :
    exprFitsW w (aEnc ℓ Pt) (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (mirrorClampedBodyE (ℓ := ℓ) S b)) ρ1 := by
  rcases ρ1 with _ | ⟨⟨drv, kq, kr⟩, ρ0⟩; cases ρ0
  let Γm : List (Ty (e2eSig ℓ)) :=
    [.prod (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)
      (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT)]
  let ρm : Env (liftCtx (Pt := Pt) Γm) := .cons (drv, kq, kr) .nil
  dsimp only [mirrorClampedBodyE, liftE2EExpr, exprFitsW]
  refine ⟨bhE2EMirrorE_fits (S := S) (nIO := nIO) (nInst := nInst) (k := k) (Γ := Γm) (ρ := ρm)
      hk trivial trivial trivial h1, ?_⟩
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends,
    liftE2EExpr, exprFitsW, Expr.eval, Env.get]
  exact ⟨⟨trivial,
    ⟨⟨trivial, hs⟩, by simp⟩,
    ⟨⟨trivial, ho⟩, by simp⟩,
    trivial⟩, trivial⟩

/-- `mirror` `KEOK` certificate via `AutoAbsIntV2`. -/
theorem mirror_kindOK {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (hS : SignalPqxdh.SetupFits32 S) (b : QueryBudget) (nIO qStart qTot m : ℕ)
    {t2 : Ty (atomicSig ℓ Pt)} {Γ0 : List (Ty (atomicSig ℓ Pt))} (B : ℕ)
    (hFq : Fits w qTot) (hFs : Fits w (min b.q_total S.N_spk_tot))
    (hFo : Fits w (min b.q_total S.N_opk_tot)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (Γ := _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
        _root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
        .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0)
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ .zero)))) ∧
        (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ nIO ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get .zero))).length ≤ 2 ^ 17)
      (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b (.fst .v3) .v1 .v0)
      (fun ρ drv' => KindReach S ℓ nIO b qStart qTot m
        (drv', (ρ.get (.succ (.succ (.succ .zero)))).2)) B := by
  have h0 := mirBody_noOps (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S b
  have h0' : ExprOps (fun _ => False)
      (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b
        (Γ := _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
          _root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
          .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0) (.fst .v3) .v1 .v0) := by
    simp only [mirrorClampedE, liftLet1E, Expr.wkTop1, ExprOps, exprOps_renameM]
    exact ⟨⟨trivial, trivial, trivial⟩, h0⟩
  have hpure := exprOps_mono (P₂ := IsPureE2EOp) (fun _ hf => hf.elim) _ h0'
  refine KEOK.pure _ hpure (fun ρ hP _ => ?_) (fun ρ hP _ => ?_) (fun ρ _ _ => ?_)
  · obtain ⟨hm, hR, _, _⟩ := hP
    rw [exprFitsW_pureifyExpr]
    simp only [mirrorClampedE, liftLet1E, Expr.wkTop1, exprFitsW]
    refine ⟨by simp [Expr.v0, Expr.v1, Expr.v3, exprFitsW], ?_⟩
    let x1 : (Ty.prod (drvTy S ℓ Pt) (.prod (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S)
        (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt)))).denote :=
      ((ρ.get (.succ (.succ (.succ .zero)))).1, (ρ.get (.succ .zero), ρ.get .zero))
    refine (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.exprFitsW_renameM w _ _ _
      (Env.cons x1 Env.nil) _ (fun _ v => by cases v with | zero => rfl | succ v => nomatch v)).2 ?_
    exact mirBody_fits (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) S b w nIO _ (qTot - (m + 1))
      (lt_of_le_of_lt (by omega) hFq) hFs hFo (Env.cons x1 Env.nil) hR.2.1
  · obtain ⟨hm, hR, hq, hr⟩ := hP
    let x1 : (Ty.prod (drvTy S ℓ Pt) (.prod (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S)
        (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt)))).denote :=
      ((ρ.get (.succ (.succ (.succ .zero)))).1, (ρ.get (.succ .zero), ρ.get .zero))
    have hev : (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b (.fst .v3) .v1 .v0).eval ρ =
        (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
          (encT := MP.sp.encT) (mirrorClampedBodyE (ℓ := ℓ) S b)).eval (Env.cons x1 Env.nil) := by
      simp only [mirrorClampedE, liftLet1E, Expr.eval]; exact Expr.wkTop1_eval _ _ _
    rw [hev]
    have hrest := mirBody_eval_rest (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) S b (Env.cons x1 Env.nil)
    obtain ⟨hm1, hdrv, hgs, hsh, htr⟩ := hR
    have hsat := mirBody_sat (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) S hS b nIO
      (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (qTot - (m + 1))
      (Env.cons x1 Env.nil) hdrv hq hr
    have hk_eq : qTot - (m + 1) + 1 = qTot - m := by omega
    rw [hk_eq] at hsat
    have hk : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
    refine ⟨by omega, hsat, ?_, ?_, htr⟩
    · intro d hd gs hgs0
      have hd' : d ∈ (ρ.get (.succ (.succ (.succ .zero)))).1.2.2.2.1 := by rw [hrest] at hd; exact hd
      exact ⟨ghostSnapWFW_mono hk (hgs d hd' gs hgs0).1, ghostSnapWFW_mono hk (hgs d hd' gs hgs0).2⟩
    · exact sat_mono (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) _ _ _
        ⟨min_le_min_left _ hk, kindSessHShp_le ℓ hk⟩ hsh
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0')]
    exact Nat.zero_le B

end MirrorV2

/-! ## §5. `ReachSem` & `kindHandleSemNF` -/

section ReachSemV2

theorem kindReach_bOn_iff {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart qTot : ℕ}
    {Pt : Type} [BitCodec Pt] (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) :
    KindReach S ℓ nIO (onlineClampedBudget b) qStart qTot m s ↔
      KindReach S ℓ nIO b qStart qTot m s := by
  have h : min (onlineClampedBudget b).q_on (onlineClampedBudget b).q_total =
      min b.q_on b.q_total := by
    show min b.q_on (min b.q_on b.q_total) = min b.q_on b.q_total
    rw [← Nat.min_assoc, Nat.min_self]
  unfold KindReach; rw [h]

abbrev prepCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
    (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ'

/-- Handle answer semantics: `KindAnsSemSm` on the `sm` arm, `True` on the `ki` / `fs` arms. -/
@[expose] def KindAnsSemH (S : Setup) (ℓ : ℕ) {Pt : Type} (qTot m : ℕ) :
    ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R).denote → Prop
  | .inl _ => True
  | .inr a => KindAnsSemSm ℓ qTot m a

abbrev fsCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  BV256 (ℓ := ℓ) (Pt := Pt) ::
    _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
    _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
    .prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id)
      (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) ::
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
      (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ'

abbrev stCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  .prod .nat (atomicSmQT ℓ Pt) :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ'

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

theorem prepNone_noop_nf {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ' : List (Ty (atomicSig ℓ Pt))}
    (Inv : ℕ → (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)
    (hmono : ∀ m s, Inv (m + 1) s → Inv m s) (m : ℕ)
    {P : Env (prepCtx S ℓ Pt Γ') → Prop} (hP : ∀ ρ, P ρ → Inv (m + 1) (ρ.get .zero).1) :
    KSuppNF S ℓ MP w hw A P
      (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt)
        (.pair .none (.fst .v0) : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (prepCtx S ℓ Pt Γ') (.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))))
      (fun _ y => Inv m y.2) :=
  KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => hmono m _ (hP ρ hp)

omit [BitCodec Pt] in
theorem mirrorClampedE_pure (b : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (krE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt)))
    (hσ : ExprOps IsPureE2EOp σE) (hkq : ExprOps IsPureE2EOp kqE)
    (hkr : ExprOps IsPureE2EOp krE) :
    ExprOps IsPureE2EOp (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b σE kqE krE) := by
  have h0 := mirBody_noOps (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S b
  simp only [mirrorClampedE, liftLet1E, Expr.wkTop1, ExprOps, exprOps_renameM]
  exact ⟨⟨hσ, hkq, hkr⟩, exprOps_mono (fun _ hf => hf.elim) _ h0⟩

omit [BitCodec Pt] in
theorem mirrorClampedE_rest (b : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (krE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ) :
    ((mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b σE kqE krE).eval ρ).2.2.2 =
      (σE.eval ρ).2.2.2 := by
  have hev : (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b σE kqE krE).eval ρ =
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (mirrorClampedBodyE (ℓ := ℓ) S b)).eval
        (Env.cons (σE.eval ρ, (kqE.eval ρ, krE.eval ρ)) Env.nil) := by
    simp only [mirrorClampedE, liftLet1E, Expr.eval]; exact Expr.wkTop1_eval _ _ _
  rw [hev]
  exact mirBody_eval_rest (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S b _

omit [BitCodec Pt] in
private theorem kindReachSem_succ {b : QueryBudget} {qStart qTot m : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReachSem S ℓ b qStart qTot (m + 1) s) : KindReachSem S ℓ b qStart qTot m s := by
  obtain ⟨hm1, hgs, hlen, htr⟩ := h
  have hk := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  exact ⟨(Nat.le_succ m).trans hm1,
    fun d hd gs hgs0 => ⟨ghostSnapWFW_mono hk (hgs d hd gs hgs0).1,
      ghostSnapWFW_mono hk (hgs d hd gs hgs0).2⟩, hlen, htr⟩

/-- NF semantic triple of the whole halted handle. -/
theorem kindHandleSemNF
    {TrackInv : ℕ → Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack MP.sp.C.F
      _root_.CryptoVerification.E2E.Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT TrackInv)
    (b bOn bH : QueryBudget) (qStart qDR qep qTot m : ℕ)
    (Qh : ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q).denote → Prop)
    (hbOn : bOn.q_total ≤ min b.q_on b.q_total)
    (hFin : bOn.q_total ≤ min b.q_on b.q_total → ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KESuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := fsCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧
          KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ (.succ .zero))))).length ≤ cap)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => KindReachSem S ℓ b qStart qTot m y.2))
    (hStep : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
          Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => KindReachSem S ℓ b qStart qTot m y.2))
    (hStepAns : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
          Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => KindAnsSemSm ℓ qTot m y.1)) :
    KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap)
      (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get .zero) ∧
        Qh (ρ.get (.succ .zero)))
      (kindHandleHalted (mkKindSubprogramsHaltedClamped smStep bOn) bH qStart qDR qep)
      (fun _ y => KindAnsSemH S ℓ qTot m y.1 ∧ KindReachSem S ℓ b qStart qTot m y.2) := by
  dsimp only [kindHandleHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindStartStepHaltedC,
    mkKindSubprogramsHaltedClamped]
  refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v1]) ?_ ?_
  · refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v0]) ?_ ?_
    · refine KSuppNF.ite_gen _ ?_ ?_
      · refine KSuppNF.bind (KSuppNF.query_keyInd (R := fun _ _ => True) _
          (by simp [ExprOps, Expr.v0]) fun _ _ _ _ => trivial) ?_
        refine KSuppNF.ret_pure _ ?_ ?_
        · simp only [ExprOps, Expr.v0, Expr.v1, Expr.v3, true_and, and_true]
          exact mirrorClampedE_pure _ _ _ _ (by simp [ExprOps]) (by simp [ExprOps]) (by simp [ExprOps])
        · intro ρ hp
          rcases ρ with _ | ⟨kr, _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩⟩
          simp only [envTl_cons, envHd_cons] at hp
          refine ⟨trivial, ?_⟩
          have h' := kindReachSem_succ hp.1.1.1.2.1
          unfold KindReachSem at h' ⊢
          dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v3, Env.get]
          rw [mirrorClampedE_rest _ _ _ _ _]; exact h'
      · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) ?_
        intro ρ hp
        rcases ρ with _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩
        simp only [envTl_cons, envHd_cons] at hp
        exact ⟨trivial, kindReachSem_succ hp.1.1.2.1⟩
    · refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (.opt .nat)
          (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) =>
          KindReachSem S ℓ b qStart qTot m y.2) ?_
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
          rcases ρ with _ | ⟨y, _⟩; exact ⟨trivial, hp.2⟩)
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)).denote) =>
          m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) y.1)
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0, Expr.v2]) fun ρ hp => by
          rcases ρ with _ | ⟨sid, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩
          simp only [envTl_cons, envHd_cons] at hp; exact ⟨hp.1.1.1, hp.1.1.2.1⟩) ?_
      refine KSuppNF.caseOpt_gen _ ?_ ?_
      · exact prepNone_noop_nf (KindReachSem S ℓ b qStart qTot) (fun _ _ h => kindReachSem_succ h)
          m fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.2
      · refine KSuppNF.bind (KSuppNF.query_keyInd
          (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
          (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE, ExprOps,
            Expr.v1]) fun _ _ _ hy => hy) ?_
        refine KSuppNF.ite_gen _ ?_ ?_
        · refine KSuppNF.bind (KSuppNF.query_keyInd
            (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
            (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE, ExprOps,
              Expr.v1]) fun _ _ _ hy => hy) ?_
          refine KSuppNF.bind (KSuppNF.sample_pure (R := fun _ _ => True) _ _
            (by simp [ExprOps]) fun _ _ _ _ => trivial) ?_
          refine (hFin hbOn _).conseq ?_ fun _ _ _ h => h
          intro ρ hp
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
          exact ⟨hp.1.1.1.2.1, hp.1.1.1.2.2, hp.1.2, hp.1.1.2⟩
        · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) fun ρ hp => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact kindReachSem_succ hp.1.2.2
  · refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt)
        (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) =>
        KindReachSem S ℓ b qStart qTot m y.2 ∧ KindAnsSemSm ℓ qTot m y.1)
      (((hStep _).and (hStepAns _)).conseq ?_ fun _ _ _ h => h)
      (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
        rcases ρ with _ | ⟨_, _⟩; exact ⟨hp.2.2, hp.2.1⟩)
    intro ρ hp
    rcases ρ with _ | ⟨qR, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩
    simp only [envTl_cons, envHd_cons] at hp
    obtain ⟨⟨hm, hR, hQ⟩, hq⟩ := hp
    exact ⟨hm, hR, hq ▸ hQ⟩

end ReachSemV2

/-! ## §6. `isZeroWork`, `KEOK` Combinators, & Exact-Namespace `HaltedKindSpqrRecvKCOK` -/

section ZeroWorkAndKEOK

@[expose] def isZeroWork {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil | _, _, .nat 0 => true
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => isZeroWork a
  | _, _, .and a b | _, _, .eqN a b | _, _, .pair a b | _, _, .letE a b =>
      isZeroWork a && isZeroWork b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c =>
      isZeroWork a && isZeroWork b && isZeroWork c
  | _, _, _ => false

theorem isZeroWork_noOps {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      isZeroWork e = true → ExprOps (fun _ => False) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intro _; trivial
  | nat n => cases n with | zero => intro _; trivial | succ _ => intro h; exact Bool.noConfusion h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      exact ih
  | and _ _ ih1 ih2 | eqN _ _ ih1 ih2 | pair _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      intro h; simp only [isZeroWork, Bool.and_eq_true] at h; exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
      intro h; simp only [isZeroWork, Bool.and_eq_true] at h; exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 h.2⟩
  | _ => intro h; simp [isZeroWork] at h

theorem isZeroWork_fits {S₀ : Sig} {O : Ops S₀} (w : ℕ) (h0 : Fits w 0)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      isZeroWork e = true → exprFitsW w enc e ρ := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intro _ _; trivial
  | nat n => cases n with | zero => intro _ _; exact h0 | succ _ => intro _ h; exact Bool.noConfusion h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      exact ih
  | and _ _ ih1 ih2 | eqN _ _ ih1 ih2 | pair _ _ ih1 ih2 =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h; exact ⟨ih1 ρ h.1, ih2 ρ h.2⟩
  | letE _ _ ih1 ih2 =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h; exact ⟨ih1 ρ h.1, ih2 _ h.2⟩
  | ite _ _ _ ih1 ih2 ih3 =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h
      refine ⟨ih1 ρ h.1.1, ?_⟩; split; exact ih2 ρ h.1.2; exact ih3 ρ h.2
  | caseOpt _ _ _ ih1 ih2 ih3 =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h
      refine ⟨ih1 ρ h.1.1, ?_⟩; split; exact ih2 ρ h.1.2; exact ih3 _ h.2
  | caseSum _ _ _ ih1 ih2 ih3 =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h
      refine ⟨ih1 ρ h.1.1, ?_⟩; split; exact ih2 _ h.1.2; exact ih3 _ h.2
  | _ => intro _ h; simp [isZeroWork] at h

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

theorem KEOK.zeroWork {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AE Γ t) (h : isZeroWork e = true)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have h0 := isZeroWork_noOps e h
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  refine KEOK.pure e hpure (fun ρ _ _ => ?_) (fun ρ hp _ => hq ρ hp) (fun ρ _ _ => ?_)
  · rw [exprFitsW_pureifyExpr]; exact isZeroWork_fits w (fits_of_lt64 hWin (by norm_num)) _ e ρ h
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]; exact Nat.zero_le B

theorem KEOK.zeroWork_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AE Γ t) (h : isZeroWork e = true) {B : ℕ} :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun ρ y => y = e.eval ρ) B :=
  KEOK.zeroWork e h (fun _ _ => rfl)

theorem KEOK.some {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : AE Γ a} {Qa : Env Γ → a.denote → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.some ea) (fun ρ y => ∃ x, y = some x ∧ Qa ρ x) Ba := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.some ea) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.some ea) hq
    unfold KEOK at ha ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hp] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.some ea) hp]
    refine KindOK.ret _ _ _
      (fun ρ hP hρ => (kindOK_ret_unpack ha ρ hP hρ).1)
      (fun ρ hP hρ => by
        have hqa := (kindOK_ret_unpack ha ρ hP hρ).2.1
        rw [HaltedKindSimBase.pureifyExpr_eval ea hp ρ] at hqa
        rw [HaltedKindSimBase.pureifyExpr_eval (.some ea) hp ρ]
        exact ⟨_, rfl, hqa⟩)
      (fun ρ hP hρ => (kindOK_ret_unpack ha ρ hP hρ).2.2)
  · unfold KEOK
    rw [lowerKindE_some_nq S ℓ MP w (hwPos hWin) ea (Bool.eq_false_iff.2 hq)]
    refine (ha.bind (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by dsimp only [exprFitsW])
      (fun ρ' ⟨_, hqa⟩ _ => by rcases ρ' with _ | ⟨x, _⟩; exact ⟨x, rfl, hqa⟩)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KEOK.tabledSimple [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (hpost0 : isZeroWork (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ) = true)
    (a : AE Γ ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o))
    {P : Env Γ → Prop}
    {Qa : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o).denote → Prop}
    {Q : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o).denote → Prop}
    {Ba Bq : ℕ} (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqry : ∀ ρ x, P ρ → Qa ρ x →
      qc.XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq ∧ Q_dom (.inl (.inl ⟨o, ho⟩)) x)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y →
      Q ρ ((((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ).eval (.cons y (.cons x ρ)))) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op o a) Q (Ba + Bq) := by
  refine KEOK.conseq (KEOK.tabledOp hWin hℓ hcap o ho hnh a (Ba := Ba) (Bq := Bq) (Bpost := 0)
    ha hqry fun ρ x y hP _ hqa _ _ hsy => by
      have hno := isZeroWork_noOps _ hpost0
      let pe := ((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ
      have hp : ExprOps IsPureE2EOp pe :=
        (exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho)
      refine ⟨(exprFitsW_pureifyExpr pe hp _).2
        (isZeroWork_fits w (fits_of_lt64 hWin (by norm_num)) _ pe _ hpost0), ?_, ?_⟩
      · rw [pureifyExpr_eval pe hp _]; exact hQ ρ x y hP hqa hsy
      · rw [exprWork_eq_zero_of_noOps _ _ _ (exprOps_noOps_pureifyExpr _ hp hno)])
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)

theorem KEOK.liftLet1 {argTy retTy : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {argE : AE Γ (liftTy (Pt := Pt) argTy)}
    {bodyE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [argTy] retTy}
    {Qa : Env Γ → (liftTy (Pt := Pt) argTy).denote → Prop}
    {Qb : Env [liftTy (Pt := Pt) argTy] → (liftTy (Pt := Pt) retTy).denote → Prop}
    {Q : Env Γ → (liftTy (Pt := Pt) retTy).denote → Prop} {Ba Bb : ℕ}
    (harg : KEOK S ℓ w cap MP hWin qc Q_dom P argE Qa Ba)
    (hbody : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ1 => ∃ ρ, P ρ ∧ Qa ρ (envHd ρ1)) (liftE2EExpr (Pt := Pt) bodyE) Qb Bb)
    (hq : ∀ ρ x y, P ρ → Qa ρ x → Qb (.cons x .nil) y → Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftLet1E argE bodyE) Q (Ba + Bb) := by
  unfold liftLet1E; refine KEOK.letE harg ?_
  unfold KEOK at hbody ⊢; rw [Expr.wkTop1, lowerKindE_renameM]
  refine hbody.renameM _ fun ρ' h hρ' => ?_
  rcases h with ⟨hP, hQa⟩
  match ρ' with
  | .cons x ρ =>
      refine ⟨.cons x .nil, ⟨ρ, hP, hQa⟩, ⟨hρ'.1, trivial⟩, fun _ v => ?_,
        fun y hQb => hq ρ x y hP hQa hQb⟩
      cases v with | zero => rfl | succ v => cases v

theorem KEOK.tabledOpLay [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30) {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (a : AE Γ ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o))
    {P : Env Γ → Prop}
    {Qa : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o).denote → Prop}
    {Q : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o).denote → Prop}
    {Ba Bq Bpost : ℕ} (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqry : ∀ ρ x, P ρ → Qa ρ x →
      qc.XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq ∧ Q_dom (.inl (.inl ⟨o, ho⟩)) x)
    (hpost : ∀ ρ x y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x → ValFitsW w (aEnc ℓ Pt) _ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))
      ValFitsW w (aEnc ℓ Pt) codT y →
      (∀ hn : codT.NoTbl, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT hn) y).length ≤ e2eOpGuardCap ℓ o) →
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y →
      let pe := pureifyExpr (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ)
        ((exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho))
      exprFitsW w (aEnc ℓ Pt) pe (.cons y (.cons x ρ)) ∧ Q ρ (pe.eval (.cons y (.cons x ρ))) ∧
        exprWork (rkPureOpW ℓ Pt w) pe (.cons y (.cons x ρ)) ≤ Bpost) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op o a) Q (Ba + Bq + Bpost) := by
  have hpPost : ExprOps IsPureE2EOp (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ) :=
    (exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho)
  unfold KEOK; rw [lowerKindE_tabledOp S ℓ MP w (hwPos hWin) o ho a hpPost]
  refine (ha.bind ((KindOK.query (Be := 0) (Bq := Bq) _ Q_dom (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
    (.inl (.inl ⟨o, ho⟩)) (.var .zero)
    (Q := fun _ y =>
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))
      ValFitsW w (aEnc ℓ Pt) codT y ∧
        (∀ hn : codT.NoTbl, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT hn) y).length ≤ e2eOpGuardCap ℓ o) ∧
        Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y)
    (fun ρ' ⟨hP, hqa⟩ _ => by rcases ρ' with _ | ⟨x, ρ⟩; exact ⟨trivial, le_rfl, hqry ρ x hP hqa⟩)
    (fun _ _ _ y hA =>
      ⟨compKindAnsPred_valFitsW MP hWin hℓ hcap (.inl (.inl ⟨o, ho⟩)) hnh _ y hA,
       compKindAnsPred_valFitsW MP hWin hℓ hcap (.inl (.inl ⟨o, ho⟩)) hnh _ y hA,
       fun _ => (compKindAnsPred_sat_op MP hWin o ho hnh _ y hA).1,
       (compKindAnsPred_sat_op MP hWin o ho hnh _ y hA).2⟩)).bind
    (KindOK.ret _ _ _ (B := Bpost)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hly, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hly hsy).1)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hly, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hly hsy).2.1)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hly, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hly hsy).2.2)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

omit [BitCodec Pt] in
private theorem pureifyComp_eq_of_eq' {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : Iface (atomicSig ℓ Pt) T₀} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I₀ Γ t}
    (h : c₁ = c₂) (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = pureifyComp c₂ h₂ := by
  cases h; rfl

private theorem compUnInl_eq_of_eq' {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t : Ty S₀} {c₁ c₂ : Comp (Ops.sum O₁ O₂) I₀ Γ t}
    (h : c₁ = c₂) (h₁ : CompOps IsInlOp c₁) (h₂ : CompOps IsInlOp c₂) :
    compUnInl c₁ h₁ = compUnInl c₂ h₂ := by
  cases h; rfl

omit [BitCodec Pt] in
private theorem pureifyComp_wk1' {ι₀ : Type} {T₀ : OracleSpec ι₀} {I₀ : Iface (atomicSig ℓ Pt) T₀}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I₀ Γ t)
    (hc : CompOps IsPureE2EOp c)
    (hc' : CompOps IsPureE2EOp (c.renameM (fun ⦃_⦄ v => .succ v : ∀ ⦃v'⦄, Var Γ v' → Var (u :: Γ) v'))) :
    pureifyComp (c.renameM (fun ⦃_⦄ v => .succ v)) hc' = (pureifyComp c hc).wk1 := by
  dsimp only [pureifyComp, Comp.wk1]
  have hc1 := (PureifyOps.compOps_isInl_of_pure c hc).1
  have hc2 := PureifyOps.compOps_compUnInl c hc1 (PureifyOps.compOps_isInl_of_pure c hc).2
  have hm := (compOps_renameM (compUnInl c hc1) (fun ⦃_⦄ v => Var.succ (u := u) v)).2 hc2
  exact (compUnInl_eq_of_eq' (compUnInl_renameM (fun ⦃_⦄ v => Var.succ (u := u) v) c hc1 _) _ hm).trans
    (compUnInl_renameM (fun ⦃_⦄ v => Var.succ (u := u) v) (compUnInl c hc1) hc2 hm)

theorem lowerKindE_cons_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (ex : AE Γ a) (el : AE Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons ex el) = false) :
    HaltedKindSimBase.lowerKindE S ℓ MP w (hwPos hWin) (.cons ex el) =
      .bind (HaltedKindSimBase.lowerKindE S ℓ MP w (hwPos hWin) ex)
        (.bind (HaltedKindSimBase.lowerKindE S ℓ MP w (hwPos hWin) el).wk1
          (.ret (.cons (.var (.succ .zero)) (.var .zero)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)))
        (.cons ex el)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ex))
      (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ el)))
        (.ret (.cons (.var (.succ .zero)) (.var .zero)))) := by
    dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]; rw [inlR_renameM]
  dsimp only [HaltedKindSimBase.lowerKindE]
  refine (pureifyComp_eq_of_eq' heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) ex,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) el),
     ⟨trivial, trivial⟩⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _)
    (congrArg (Comp.bind · (.ret (.cons (.var (.succ .zero)) (.var .zero)))) ?_)
  exact pureifyComp_wk1' _ (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) el)
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) el))

theorem lowerKindE_appendL_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (ea eb : AE Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL K ea eb) = false) :
    HaltedKindSimBase.lowerKindE S ℓ MP w (hwPos hWin) (.appendL K ea eb) =
      .bind (HaltedKindSimBase.lowerKindE S ℓ MP w (hwPos hWin) ea)
        (.bind (HaltedKindSimBase.lowerKindE S ℓ MP w (hwPos hWin) eb).wk1
          (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)))
        (.appendL K ea eb)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
      (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb)))
        (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) := by
    dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]; rw [inlR_renameM]
  dsimp only [HaltedKindSimBase.lowerKindE]
  refine (pureifyComp_eq_of_eq' heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) ea,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb),
     ⟨trivial, trivial⟩⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _)
    (congrArg (Comp.bind · (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) ?_)
  exact pureifyComp_wk1' _ (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb)
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb))

theorem KEOK.cons {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ex : AE Γ a} {el : AE Γ (.list a)}
    {Qx : Env Γ → a.denote → Prop} {Ql : Env Γ → List a.denote → Prop} {Bx Bl : ℕ}
    (hx : KEOK S ℓ w cap MP hWin qc Q_dom P ex Qx Bx)
    (hl : KEOK S ℓ w cap MP hWin qc Q_dom P el Ql Bl)
    (hfit : ∀ ρ l, P ρ → Ql ρ l → Fits w (l.length + 1)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.cons ex el)
      (fun ρ r => ∃ v l, Qx ρ v ∧ Ql ρ l ∧ r = v :: l) (Bx + Bl) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons ex el) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.cons ex el) hq
    unfold KEOK at hx hl ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ex hp.1] at hx
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) el hp.2] at hl
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.cons ex el) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ =>
        ⟨(kindOK_ret_unpack hx ρ hPρ hρ).1, (kindOK_ret_unpack hl ρ hPρ hρ).1,
         hfit ρ _ hPρ (kindOK_ret_unpack hl ρ hPρ hρ).2.1⟩)
      (fun ρ hPρ hρ =>
        ⟨_, _, (kindOK_ret_unpack hx ρ hPρ hρ).2.1, (kindOK_ret_unpack hl ρ hPρ hρ).2.1, rfl⟩)
      (fun ρ hPρ hρ =>
        Nat.add_le_add (kindOK_ret_unpack hx ρ hPρ hρ).2.2 (kindOK_ret_unpack hl ρ hPρ hρ).2.2)
  · unfold KEOK
    rw [lowerKindE_cons_nq (hWin := hWin) ex el (Bool.eq_false_iff.2 hq)]
    refine (hx.bind ((hl.renameM (Q' := fun ρ' y => Ql (envTl ρ') y) (fun ⦃_⦄ v => .succ v)
      (fun ρ' ⟨hP, _⟩ hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩; exact ⟨ρ, hP, hρ'.2, fun _ _ => rfl, fun _ h => h⟩)).bind
      (KindOK.ret _ _ _ (B := 0)
        (fun ρ'' ⟨⟨hP, _⟩, hql⟩ _ => by rcases ρ'' with _ | ⟨l, _ | ⟨x, ρ⟩⟩; exact ⟨trivial, trivial, hfit ρ l hP hql⟩)
        (fun ρ'' ⟨⟨_, hqx⟩, hql⟩ _ => by rcases ρ'' with _ | ⟨l, _ | ⟨x, ρ⟩⟩; exact ⟨x, l, hqx, hql, rfl⟩)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KEOK.appendL {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (hK : Fits w K) {P : Env Γ → Prop} {ea eb : AE Γ (.list a)}
    {Qa Qb : Env Γ → List a.denote → Prop} {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb Qb Bb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.appendL K ea eb)
      (fun ρ r => ∃ la lb, Qa ρ la ∧ Qb ρ lb ∧ r = (la ++ lb).take K) (Ba + Bb) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL K ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.appendL K ea eb) hq
    unfold KEOK at ha hb ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hp.1] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hp.2] at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.appendL K ea eb) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => ⟨hK, (kindOK_ret_unpack ha ρ hPρ hρ).1, (kindOK_ret_unpack hb ρ hPρ hρ).1⟩)
      (fun ρ hPρ hρ =>
        ⟨_, _, (kindOK_ret_unpack ha ρ hPρ hρ).2.1, (kindOK_ret_unpack hb ρ hPρ hρ).2.1, rfl⟩)
      (fun ρ hPρ hρ =>
        Nat.add_le_add (kindOK_ret_unpack ha ρ hPρ hρ).2.2 (kindOK_ret_unpack hb ρ hPρ hρ).2.2)
  · unfold KEOK
    rw [lowerKindE_appendL_nq (hWin := hWin) K ea eb (Bool.eq_false_iff.2 hq)]
    refine (ha.bind ((hb.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) (fun ⦃_⦄ v => .succ v)
      (fun ρ' ⟨hP, _⟩ hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩; exact ⟨ρ, hP, hρ'.2, fun _ _ => rfl, fun _ h => h⟩)).bind
      (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨hK, trivial, trivial⟩)
        (fun ρ'' ⟨⟨_, hqa⟩, hqb⟩ _ => by rcases ρ'' with _ | ⟨lb, _ | ⟨la, ρ⟩⟩; exact ⟨la, lb, hqa, hqb, rfl⟩)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KEOK.snocAtomic {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (hK : Fits w (K + 1)) {P : Env Γ → Prop}
    {xsE : AE Γ (.list τ)} {xE : AE Γ τ}
    {Qxs : Env Γ → List τ.denote → Prop} {Qx : Env Γ → τ.denote → Prop} {Bxs Bx : ℕ}
    (hxs : KEOK S ℓ w cap MP hWin qc Q_dom P xsE Qxs Bxs)
    (hx : KEOK S ℓ w cap MP hWin qc Q_dom P xE Qx Bx) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (snocAtomicE K xsE xE) (fun _ _ => True) (Bxs + Bx) := by
  refine KEOK.conseq
    (KEOK.appendL (K + 1) hK hxs
      (KEOK.cons hx (KEOK.zeroWork_eq (B := 0) .nil rfl)
        (fun _ l _ hl => by subst hl; exact fits_of_lt64 hWin (by simp [Expr.eval]))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)

end ZeroWorkAndKEOK

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
