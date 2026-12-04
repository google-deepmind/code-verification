/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import exprNodes and compNodes appear in reusable tightEN and tightCN signatures
public import Computational.Proofs.WordRAM.Session.FsSimBase  -- proof-setup: allow-public-import fsSlotPadA appears in reusable slotPadA_hdflt and slotPadA_hChal signatures
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstAdv1SimRW appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsCompileCodeInst, fsWF_slot, sessionClassesAbs appear in public theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
public import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted  -- proof-setup: allow-public-import slotSaltInitC and slotRedHandleC appear in public slotSalt_hInitEq and slotSalt_hHandleEq
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import swOpMacro and slotSwMacroBundle appear in reusable tightCN helpers
import Computational.Proofs.ReductionDsl.FsAtomicMacros
public import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase  -- proof-setup: allow-public-import PureMacroBundle appears in reusable tightCN helpers
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import clampedProtoSignalCodec appears in public slotSalt_hInitEq and slotSalt_hHandleEq
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import OpQTbl appears in reusable tightG/tightEN/tightCN signatures
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
public import Computational.Proofs.WordRAM.Session.FsSim1Inst  -- proof-setup: allow-public-import fsDelta appears in slotSalt_step_runtime
import Computational.Proofs.WordRAM.Session.FsSimLWireInst
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
public import Computational.Proofs.WordRAM.Session.FsSimSlotBase  -- proof-setup: allow-public-import SlotRespOK appears in slotSalt_step_runtime
import Computational.Proofs.WordRAM.Session.FsSimSlotOps
public import Computational.Proofs.WordRAM.Session.FsSimSlotStep  -- proof-setup: allow-public-import SlotSaltReach, ostAT, saltSlotStAT, slotCompileC, and slotLiftCOpq appear in public slotSaltReach and slotSalt_hHandleEq
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LiftCompilePad
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Run-Local Word-RAM Simulation for `slotSaltRed` (`Session/FsSimSlotSaltInst`, SESS-FS-2, C6B)

**Not trusted.** Proves leaf `#31` (`SESS-FS-2`: `slotSaltRed_instSimRW`), discharging the
`FsInstSimRW.slotSaltRed` field of `FsSliceInst.FsSimResidual` for every hop `j < fsSlotCount (fsQ q)`
under `RAMMacros.none` and `std3` axioms, plus concrete Regime A (`w = 64`, `n = 2 ^ 20`) and
Regime B (`w = 192`, `n = 2 ^ 130`) premise-satisfiability witnesses.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst.Costed (emptySaltSlotStE isSomeE orE otImplDecC otImplEncC
  sampleSlotIdealC sampleSlotSeedC slotRedHandleC slotSaltDecC slotSaltEncC slotSaltInitC
  slotSaltRedProg)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (SessPrimArgs SlotG advDflt advWire fsQ gameOf sessionRAMTimeMax
  sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (fsSlotCount)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp Env Expr Iface OTCCATag Ops Sig Ty Var atomicFsOps atomicSig liftRen
  slotOtccaCodec slotOtccaTargetIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length lawfulBitCodec_unit)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (bits_le_qR_add_15 compCostBoundUB
  compCostBound_le_UB exprCostBoundUB slotRedHandleC_cost_le slotSaltDecC_cost_le
  slotSaltEncC_cost_le slotSwQC slotSwQueryMacro_cost_le slotSwSC slotSwSampMacro_cost_le swOpCU
  swOpMacro_cost_le)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsSlotSaltRedAtomic
  slotSwMacroBundle swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compCostBound compWkTop1
  compilePureComp compilePureComp_cost_le compilePureExpr compilePureRed exprCostBound)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr
  eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 fitPlainExpr idKeyLitExpr lHeaderExpr
  lIdsExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr
  sampleIdealComp sampleMsgKeyComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl SampQTbl TEmbed guardQ inlRed
  liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (redQueriesIn_inlRed)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsDst fsFB fsHB fsOtherTD
  fsOtherTS fsOtherXMax fsSlotAnsCap fsSlotCC fsWF_slot)
open Computational.Proofs.WordRAM.Session.FsCongrInst (fsWF_slot_default)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn liftC_reSampC_cost
  slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compNodes_inlR compNodes_reSampC'
  compQFit_of_queriesIn desFin_oneStage desInit_oneStage fsCovPrimAns_dflt fsCovPrimAns_simAdv
  fsDelta hmax_fs_fits serFin_oneStage serInit_oneStage slotClass_unpack)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsEMF_extOKOn_false fsSlotPadA padDomCodec
  padPairCodec slotOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (advDflt_congr_heq)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotRespOK compNodes_liftE_le_of_post
  desStep_slot exactX_le_dynX_slot fsEMF_extR7 fsTbl_postE_nodes layoutOK_of_compReq_le
  serStep_slot_of_respOK slotE slotEC slotEC_extRC7 slotLiftC slotPadA_gsuppFinite
  slotSiteD slotToHybridHopIndex_le valFitsW_slotQenc)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (qFree_renameM)
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (SlotSaltReach ostAT saltSlotStAT
  sessOK_of_eq slotCompileC slotLiftCOpq slotLiftC_slotSaltInitC_ok
  slotSaltRed_dynX_le_fsOtherXMax slotSaltRed_handle_sessOK)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstAdv1SimRW)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotOtccaWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_liftC_le)

namespace Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst

/-! ## §1. Structural `compNodes` bound for `liftC` (`tightEN` / `tightCN`) -/

section TightNodes

/-- Single-pass `O(|e|)` tuple `(qFree tbl e, exprNodes e, tightEN tbl e)` avoiding quadratic
recomputation of `qFree` and `exprNodes` during kernel `whnf` evaluation. -/
@[expose] def tightENP {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec.{0, 0} ι'}
    (tbl : OpQTbl O T') : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool × ℕ × ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
    (true, 1, 2)
  | _, _, .op o a =>
    let p := tightENP tbl a; let n := 1 + p.2.1
    if (tbl o).isSome then (false, n, p.2.2 + 9)
    else (p.1, n, if p.1 then 2 + n else p.2.2 + 4)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a =>
    let p := tightENP tbl a; let n := 1 + p.2.1
    (p.1, n, if p.1 then 2 + n else p.2.2 + 4)
  | _, _, .letE a b =>
    let pa := tightENP tbl a; let pb := tightENP tbl b
    let q := pa.1 && pb.1; let n := 1 + pa.2.1 + pb.2.1
    (q, n, if q then 2 + n else pa.2.2 + pb.2.2 + 2)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b =>
    let pa := tightENP tbl a; let pb := tightENP tbl b
    let q := pa.1 && pb.1; let n := 1 + pa.2.1 + pb.2.1
    (q, n, if q then 2 + n else pa.2.2 + pb.2.2 + 6)
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    let pc := tightENP tbl c; let pa := tightENP tbl a; let pb := tightENP tbl b
    let q := (pc.1 && pa.1) && pb.1; let n := 1 + pc.2.1 + pa.2.1 + pb.2.1
    (q, n, if q then 2 + n else pc.2.2 + pa.2.2 + pb.2.2 + 8)
  | _, _, .findB K l p =>
    (qFree tbl (.findB K l p), exprNodes (.findB K l p), 25 * exprNodes (.findB K l p))
  | _, _, .anyB K l p =>
    (qFree tbl (.anyB K l p), exprNodes (.anyB K l p), 25 * exprNodes (.anyB K l p))
  | _, _, .mapB K l p =>
    (qFree tbl (.mapB K l p), exprNodes (.mapB K l p), 25 * exprNodes (.mapB K l p))
  | _, _, .foldrB K l z f =>
    (qFree tbl (.foldrB K l z f), exprNodes (.foldrB K l z f), 25 * exprNodes (.foldrB K l z f))

/-- Pure `O(|e|)` `qFree`-aware upper bound on `compNodes (liftE I Emb tbl stbl e)`. -/
@[expose] def tightEN {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec.{0, 0} ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : ℕ :=
  (tightENP tbl e).2.2

/-- Pure `qFree`-aware structural upper bound on `compNodes (liftC I Emb tbl (noStbl I) c)`. -/
@[expose] def tightCN {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec.{0, 0} ι}
    {T' : OracleSpec.{0, 0} ι'} {I : Iface S T} (tbl : OpQTbl O T') :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => tightEN tbl e
  | _, _, .bind c k => 1 + tightCN tbl c + tightCN tbl k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    tightEN tbl b + tightCN tbl c + tightCN tbl d + 4
  | _, _, .sample _ e | _, _, .query _ e => tightEN tbl e + 5
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
    tightEN tbl e + tightCN tbl body + 6
  | _, _, .consumeFirstM _ l p mk => tightEN tbl l + tightCN tbl p + tightEN tbl mk + 30
  | _, _, .foldM _ l z f => tightEN tbl l + tightEN tbl z + tightCN tbl f + 20

private theorem exprNodes_pos' {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ exprNodes e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op _ _ | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _ | _, _, .not _
  | _, _, .fst _ | _, _, .snd _ | _, _, .inl _ | _, _, .inr _ | _, _, .some _ | _, _, .len _
  | _, _, .tconst _ | _, _, .letE _ _ | _, _, .add _ _ | _, _, .sub _ _ | _, _, .lt _ _
  | _, _, .eqN _ _ | _, _, .and _ _ | _, _, .pair _ _ | _, _, .cons _ _ | _, _, .take _ _
  | _, _, .appendL _ _ _ | _, _, .tget _ _ | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _
  | _, _, .caseSum _ _ _ | _, _, .tset _ _ _ | _, _, .findB _ _ _ | _, _, .anyB _ _ _
  | _, _, .mapB _ _ _ | _, _, .foldrB _ _ _ _ => by simp only [exprNodes]; omega

theorem exprNodes_renameM' {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprNodes (e.renameM ξ) = exprNodes e := by
  intro Γ Δ t ξ e
  induction e generalizing Δ <;> simp only [Expr.renameM, exprNodes, *]

private theorem compNodes_renameM' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compNodes (c.renameM ξ) = compNodes c := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, compNodes, exprNodes_renameM', *]

private theorem tightENP_spec {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) (Γ : List (Ty S)),
      exprNodes (((tbl o).get h).postE Γ) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      (tightENP tbl e).1 = qFree tbl e ∧
      (tightENP tbl e).2.1 = exprNodes e ∧
      1 + exprNodes e ≤ (tightENP tbl e).2.2 ∧
      compNodes (liftE I Emb tbl stbl e) ≤ (tightENP tbl e).2.2 := by
  have hguard : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (c : Comp O (withOpQ I Emb tbl stbl) Γ t) (q : Bool) (en n : ℕ),
      q = qFree tbl e → en = exprNodes e → compNodes c ≤ n →
      compNodes (guardQ tbl e c) ≤ (if q then 2 + en else n) := by
    intro Γ t e c q en n hq hen hc
    subst hq hen
    dsimp only [guardQ]
    by_cases h : qFree tbl e = true
    · simp only [h, ↓reduceIte, compNodes]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hc
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [liftE, qFree, compNodes, exprNodes, tightENP]; decide
  | @op Γ0 o a iha =>
    rcases iha with ⟨hqa, hea, hga, hca⟩
    dsimp only [liftE]
    split_ifs with h
    · have hp : exprNodes (((tbl o).get h).postE Γ0) ≤ 4 := hpost o h Γ0
      simp only [qFree, exprNodes, tightENP, h, ↓reduceIte,
        Bool.not_true, Bool.false_and, compNodes]
      exact ⟨trivial, by omega, by omega,
        Nat.le_trans
          (Nat.add_le_add (Nat.add_le_add_left hca 1)
            (Nat.add_le_add_left (Nat.add_le_add_left hp 1) 3))
          (by omega)⟩
    · simp only [tightENP, h, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by simp only [exprNodes]; omega, by simp only [exprNodes]; split_ifs <;> omega,
        hguard _ _ _ _ _ ?_ (by simp only [exprNodes]; omega) ?_⟩
      · simp only [qFree, h, Bool.not_false, Bool.true_and, hqa]
      · simp only [qFree, h, Bool.not_false, Bool.true_and, hqa]
      · simp only [compNodes, exprNodes]; omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    rcases iha with ⟨hqa, hea, hga, hca⟩
    simp only [liftE, tightENP]
    refine ⟨by simp only [qFree, hqa], by simp only [exprNodes]; omega,
      by simp only [exprNodes]; split_ifs <;> omega,
      hguard _ _ _ _ _ (by simp only [qFree, hqa]) (by simp only [exprNodes]; omega) ?_⟩
    simp only [compNodes, exprNodes]; omega
  | letE a b iha ihb =>
    rcases iha with ⟨hqa, hea, hga, hca⟩; rcases ihb with ⟨hqb, heb, hgb, hcb⟩
    simp only [liftE, tightENP]
    refine ⟨by simp only [qFree, hqa, hqb], by simp only [exprNodes]; omega,
      by simp only [exprNodes]; split_ifs <;> omega,
      hguard _ _ _ _ _ (by simp only [qFree, hqa, hqb]) (by simp only [exprNodes]; omega) ?_⟩
    simp only [compNodes]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    rcases iha with ⟨hqa, hea, hga, hca⟩; rcases ihb with ⟨hqb, heb, hgb, hcb⟩
    simp only [liftE, tightENP]
    refine ⟨by simp only [qFree, hqa, hqb], by simp only [exprNodes]; omega,
      by simp only [exprNodes]; split_ifs <;> omega,
      hguard _ _ _ _ _ (by simp only [qFree, hqa, hqb]) (by simp only [exprNodes]; omega) ?_⟩
    simp only [compNodes, exprNodes, Comp.wk1, compNodes_renameM']; omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb =>
    rcases ihc with ⟨hqc, hec, hgc, hcc⟩
    rcases iha with ⟨hqa, hea, hga, hca⟩; rcases ihb with ⟨hqb, heb, hgb, hcb⟩
    simp only [liftE, tightENP]
    refine ⟨by simp only [qFree, hqc, hqa, hqb, Bool.and_assoc], by simp only [exprNodes]; omega,
      by simp only [exprNodes]; split_ifs <;> omega,
      hguard _ _ _ _ _ (by simp only [qFree, hqc, hqa, hqb, Bool.and_assoc])
        (by simp only [exprNodes]; omega) ?_⟩
    simp only [compNodes, exprNodes, Comp.wk1, compNodes_renameM']; omega
  | caseSum c a b ihc iha ihb =>
    rcases ihc with ⟨hqc, hec, hgc, hcc⟩
    rcases iha with ⟨hqa, hea, hga, hca⟩; rcases ihb with ⟨hqb, heb, hgb, hcb⟩
    simp only [liftE, tightENP]
    refine ⟨by simp only [qFree, hqc, hqa, hqb, Bool.and_assoc], by simp only [exprNodes]; omega,
      by simp only [exprNodes]; split_ifs <;> omega,
      hguard _ _ _ _ _ (by simp only [qFree, hqc, hqa, hqb, Bool.and_assoc])
        (by simp only [exprNodes]; omega) ?_⟩
    simp only [compNodes, exprNodes, compNodes_renameM']; omega
  | tset c a b ihc iha ihb =>
    rcases ihc with ⟨hqc, hec, hgc, hcc⟩
    rcases iha with ⟨hqa, hea, hga, hca⟩; rcases ihb with ⟨hqb, heb, hgb, hcb⟩
    simp only [liftE, tightENP]
    refine ⟨by simp only [qFree, hqc, hqa, hqb, Bool.and_assoc], by simp only [exprNodes]; omega,
      by simp only [exprNodes]; split_ifs <;> omega,
      hguard _ _ _ _ _ (by simp only [qFree, hqc, hqa, hqb, Bool.and_assoc])
        (by simp only [exprNodes]; omega) ?_⟩
    simp only [compNodes, exprNodes, Comp.wk1, Comp.wk2, compNodes_renameM']; omega
  | findB K l p _ _ =>
    have hp := exprNodes_pos' (.findB K l p)
    exact ⟨rfl, rfl, by dsimp only [tightENP]; omega, compNodes_liftE_le_of_post I Emb tbl stbl hpost _⟩
  | anyB K l p _ _ =>
    have hp := exprNodes_pos' (.anyB K l p)
    exact ⟨rfl, rfl, by dsimp only [tightENP]; omega, compNodes_liftE_le_of_post I Emb tbl stbl hpost _⟩
  | mapB K l p _ _ =>
    have hp := exprNodes_pos' (.mapB K l p)
    exact ⟨rfl, rfl, by dsimp only [tightENP]; omega, compNodes_liftE_le_of_post I Emb tbl stbl hpost _⟩
  | foldrB K l z f _ _ _ =>
    have hp := exprNodes_pos' (.foldrB K l z f)
    exact ⟨rfl, rfl, by dsimp only [tightENP]; omega, compNodes_liftE_le_of_post I Emb tbl stbl hpost _⟩

theorem compNodes_liftE_le_tightEN {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) (Γ : List (Ty S)),
      exprNodes (((tbl o).get h).postE Γ) ≤ 4)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    compNodes (liftE I Emb tbl stbl e) ≤ tightEN tbl e :=
  (tightENP_spec I Emb tbl stbl hpost e).2.2.2

private theorem tightEN_ge_succ_of_post {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) (Γ : List (Ty S)),
      exprNodes (((tbl o).get h).postE Γ) ≤ 4)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    1 + exprNodes e ≤ tightEN tbl e :=
  (tightENP_spec I Emb tbl (noStbl (T' := T') I) hpost e).2.2.1

theorem compNodes_liftC_le_tightCN {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) (Γ : List (Ty S)),
      exprNodes (((tbl o).get h).postE Γ) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compNodes (liftC I Emb tbl (noStbl (T' := T') I) c) ≤ tightCN tbl c
  | _, _, .ret e => compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost e
  | _, _, .bind c k => by
    have hc := compNodes_liftC_le_tightCN I Emb tbl hpost c
    have hk := compNodes_liftC_le_tightCN I Emb tbl hpost k
    simp only [liftC, compNodes, tightCN]; omega
  | _, _, .ite b c d => by
    have hb := compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost b
    have hb0 := tightEN_ge_succ_of_post I Emb tbl hpost b
    have hc := compNodes_liftC_le_tightCN I Emb tbl hpost c
    have hd := compNodes_liftC_le_tightCN I Emb tbl hpost d
    simp only [liftC, tightCN]
    split_ifs <;> simp only [Comp.wk1, compNodes_renameM', compNodes, exprNodes] <;> omega
  | _, _, .caseOpt b c d => by
    have hb := compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost b
    have hb0 := tightEN_ge_succ_of_post I Emb tbl hpost b
    have hc := compNodes_liftC_le_tightCN I Emb tbl hpost c
    have hd := compNodes_liftC_le_tightCN I Emb tbl hpost d
    simp only [liftC, tightCN]
    split_ifs <;> simp only [Comp.wk1, compNodes_renameM', compNodes, exprNodes] <;> omega
  | _, _, .caseSum b c d => by
    have hb := compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost b
    have hb0 := tightEN_ge_succ_of_post I Emb tbl hpost b
    have hc := compNodes_liftC_le_tightCN I Emb tbl hpost c
    have hd := compNodes_liftC_le_tightCN I Emb tbl hpost d
    simp only [liftC, tightCN]
    split_ifs <;> simp only [compNodes_renameM', compNodes, exprNodes] <;> omega
  | _, _, .sample s e => by
    have he := compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost e
    have he0 := tightEN_ge_succ_of_post I Emb tbl hpost e
    have hs : ¬((noStbl I (T' := T') s).isSome = true) := Bool.noConfusion
    change compNodes (liftC I Emb tbl (noStbl I) (.sample s e)) ≤ tightEN tbl e + 5
    simp only [liftC]
    rw [dite_eq_right_of_eq_false (eq_false hs)]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, compNodes]; dsimp only [withOpQ, Sum.elim]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | _, _, .query g e => by
    have he := compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost e
    have he0 := tightEN_ge_succ_of_post I Emb tbl hpost e
    change compNodes (liftC I Emb tbl (noStbl I) (.query g e)) ≤ tightEN tbl e + 5
    simp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, compNodes]; dsimp only [withOpQ, Sum.elim]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by
    have he := compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost e
    have he0 := tightEN_ge_succ_of_post I Emb tbl hpost e
    have hb := compNodes_liftC_le_tightCN I Emb tbl hpost body
    simp only [liftC, tightCN]
    split_ifs <;> simp only [compNodes_renameM', compNodes, exprNodes] <;> omega
  | _, _, .consumeFirstM _ l p mk => by
    have hl := compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost l
    have hl0 := tightEN_ge_succ_of_post I Emb tbl hpost l
    have hp := compNodes_liftC_le_tightCN I Emb tbl hpost p
    have hmk := compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost mk
    have hmk0 := tightEN_ge_succ_of_post I Emb tbl hpost mk
    simp only [liftC, tightCN]
    split_ifs <;> simp only [compNodes_renameM', compNodes, exprNodes] <;> omega
  | _, _, .foldM _ l z f => by
    have hl := compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost l
    have hl0 := tightEN_ge_succ_of_post I Emb tbl hpost l
    have hz := compNodes_liftE_le_tightEN I Emb tbl (noStbl I) hpost z
    have hz0 := tightEN_ge_succ_of_post I Emb tbl hpost z
    have hf := compNodes_liftC_le_tightCN I Emb tbl hpost f
    simp only [liftC, tightCN]
    split_ifs <;> simp only [Comp.wk1, compNodes_renameM', compNodes, exprNodes] <;> omega

theorem tightCN_reSampC {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec.{0, 0} ι}
    {T' : OracleSpec.{0, 0} ι'} {I : Iface S T} (tbl : OpQTbl O T')
    (f : ∀ s : I.smp.Samp, (I.smp.sDom s).denote → ProbComp (I.smp.sTy s).denote) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCN tbl (reSampC f c) = tightCN tbl c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by simp only [reSampC, tightCN, tightCN_reSampC tbl f c, tightCN_reSampC tbl f k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
    simp only [reSampC, tightCN, tightCN_reSampC tbl f c, tightCN_reSampC tbl f d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ => by
    simp only [reSampC, tightCN, tightCN_reSampC tbl f b]
  | _, _, .foldM _ _ _ b => by
    simp only [reSampC, tightCN, tightCN_reSampC tbl f b]

theorem tightENP_fst_le {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec.{0, 0} ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      (tightENP tbl e).2.1 ≤ (tightENP tbl e).2.2 := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp only [tightENP]; omega
  | op o a iha =>
    simp only [tightENP]; split_ifs <;> simp only <;> omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    simp only [tightENP]; split_ifs <;> omega
  | letE a b iha ihb | add a b iha ihb | sub a b iha ihb | lt a b iha ihb
  | eqN a b iha ihb | and a b iha ihb | pair a b iha ihb | cons a b iha ihb
  | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
    simp only [tightENP]; split_ifs <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    simp only [tightENP]; split_ifs <;> omega
  | findB _ _ _ _ _ | anyB _ _ _ _ _ | mapB _ _ _ _ _ | foldrB _ _ _ _ _ _ _ =>
    simp only [tightENP]; omega

theorem tightENP_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec.{0, 0} ι'}
    (tbl : OpQTbl O T') {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    tightENP tbl (e.renameM ξ) = tightENP tbl e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | findB K l p _ _ =>
    change (qFree tbl ((Expr.findB K l p).renameM ξ), exprNodes ((Expr.findB K l p).renameM ξ),
      25 * exprNodes ((Expr.findB K l p).renameM ξ)) = _
    rw [qFree_renameM tbl ξ (.findB K l p), exprNodes_renameM' ξ (.findB K l p)]; rfl
  | anyB K l p _ _ =>
    change (qFree tbl ((Expr.anyB K l p).renameM ξ), exprNodes ((Expr.anyB K l p).renameM ξ),
      25 * exprNodes ((Expr.anyB K l p).renameM ξ)) = _
    rw [qFree_renameM tbl ξ (.anyB K l p), exprNodes_renameM' ξ (.anyB K l p)]; rfl
  | mapB K l p _ _ =>
    change (qFree tbl ((Expr.mapB K l p).renameM ξ), exprNodes ((Expr.mapB K l p).renameM ξ),
      25 * exprNodes ((Expr.mapB K l p).renameM ξ)) = _
    rw [qFree_renameM tbl ξ (.mapB K l p), exprNodes_renameM' ξ (.mapB K l p)]; rfl
  | foldrB K l z f _ _ _ =>
    change (qFree tbl ((Expr.foldrB K l z f).renameM ξ), exprNodes ((Expr.foldrB K l z f).renameM ξ),
      25 * exprNodes ((Expr.foldrB K l z f).renameM ξ)) = _
    rw [qFree_renameM tbl ξ (.foldrB K l z f), exprNodes_renameM' ξ (.foldrB K l z f)]; rfl
  | _ => simp only [Expr.renameM, tightENP, *]

theorem tightEN_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec.{0, 0} ι'}
    (tbl : OpQTbl O T') {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    tightEN tbl (e.renameM ξ) = tightEN tbl e :=
  congrArg (fun p => p.2.2) (tightENP_renameM tbl ξ e)

theorem tightCN_renameM {S : Sig} {O : Ops S} {ι' : Type}
    {T' : OracleSpec.{0, 0} ι'} (tbl : OpQTbl O T')
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    tightCN tbl (c.renameM ξ) = tightCN tbl c := by
  induction c generalizing Δ <;> simp only [Comp.renameM, tightCN, tightEN_renameM tbl, *]

/-- Source-level upper bound on `exprNodes (compilePureExpr M e)`. -/
@[expose] def srcExprN {S : Sig} {O : Ops S} (opN : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => 1 + srcExprN opN a
  | _, _, .letE a b | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .tget a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => 1 + srcExprN opN a + srcExprN opN b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => 1 + srcExprN opN c + srcExprN opN a + srcExprN opN b
  | _, _, .op o a => 1 + srcExprN opN a + opN o

/-- Syntactic check that `e` contains no `.op` or bounded list combinators, guaranteeing
`qFree tbl (compilePureExpr M e) = true` and `exprNodes = srcExprN`. -/
@[expose] def exprNoOp {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprNoOp a
  | _, _, .letE a b | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .tget a b => exprNoOp a && exprNoOp b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    (exprNoOp c && exprNoOp a) && exprNoOp b
  | _, _, .op _ _ | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _
  | _, _, .foldrB _ _ _ _ => false

/-- Source-level upper bound on `tightEN tbl (compilePureExpr M e)`. -/
@[expose] def srcTightEN {S : Sig} {O : Ops S} (opB opN : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 2
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a =>
    if exprNoOp a then 3 + srcExprN opN a else srcTightEN opB opN a + 4
  | _, _, .letE a b =>
    if exprNoOp a && exprNoOp b then 3 + srcExprN opN a + srcExprN opN b
    else srcTightEN opB opN a + srcTightEN opB opN b + 3
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b =>
    if exprNoOp a && exprNoOp b then 3 + srcExprN opN a + srcExprN opN b
    else srcTightEN opB opN a + srcTightEN opB opN b + 6
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    if (exprNoOp c && exprNoOp a) && exprNoOp b then
      3 + srcExprN opN c + srcExprN opN a + srcExprN opN b
    else srcTightEN opB opN c + srcTightEN opB opN a + srcTightEN opB opN b + 8
  | _, _, .op o a => srcTightEN opB opN a + opB o + 3
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
    25 * (1 + srcExprN opN l + srcExprN opN p)
  | _, _, .foldrB _ l z f =>
    25 * (1 + srcExprN opN l + srcExprN opN z + srcExprN opN f)

/-- Source-level upper bound on `tightCN tbl (compilePureComp M c)`. -/
@[expose] def srcTightCN {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface S T}
    (opB opN : O.Op → ℕ) (sB : I.smp.Samp → ℕ) (qB : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => srcTightEN opB opN e
  | _, _, .bind c k => 1 + srcTightCN opB opN sB qB c + srcTightCN opB opN sB qB k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    srcTightEN opB opN b + srcTightCN opB opN sB qB c + srcTightCN opB opN sB qB d + 4
  | _, _, .sample s e => 1 + srcTightEN opB opN e + sB s
  | _, _, .query g e => 1 + srcTightEN opB opN e + qB g
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
    srcTightEN opB opN e + srcTightCN opB opN sB qB body + 6
  | _, _, .consumeFirstM _ l p mk =>
    srcTightEN opB opN l + srcTightCN opB opN sB qB p + srcTightEN opB opN mk + 30
  | _, _, .foldM _ l z f =>
    srcTightEN opB opN l + srcTightEN opB opN z + srcTightCN opB opN sB qB f + 20

theorem exprNodes_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opN : O₁.Op → ℕ)
    (hopN : ∀ o, exprNodes (M.opMacro o) ≤ opN o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprNodes (compilePureExpr M e) ≤ srcExprN opN e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [compilePureExpr, exprNodes, srcExprN]; omega
  | op o a iha =>
    dsimp only [compilePureExpr, ReductionDsl.Expr.wkTop1, exprNodes, srcExprN]
    rw [exprNodes_renameM']
    have ho := hopN o
    omega
  | _ => dsimp only [compilePureExpr, exprNodes, srcExprN]; omega

private theorem tightENP_of_exprNoOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T') (opN : O₁.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprNoOp e = true →
      (tightENP tbl (compilePureExpr M e)).1 = true ∧
      (tightENP tbl (compilePureExpr M e)).2.1 = srcExprN opN e := by
  intro Γ t e h
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [compilePureExpr, tightENP, srcExprN]; trivial
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    obtain ⟨hq, hn⟩ := iha h
    simp only [compilePureExpr, tightENP, srcExprN, hq, hn]; trivial
  | letE a b iha ihb | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
    simp only [exprNoOp, Bool.and_eq_true] at h
    obtain ⟨hqa, hna⟩ := iha h.1
    obtain ⟨hqb, hnb⟩ := ihb h.2
    simp only [compilePureExpr, tightENP, srcExprN, hqa, hqb, hna, hnb, Bool.and_self]; trivial
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    simp only [exprNoOp, Bool.and_eq_true] at h
    obtain ⟨hqc, hnc⟩ := ihc h.1.1
    obtain ⟨hqa, hna⟩ := iha h.1.2
    obtain ⟨hqb, hnb⟩ := ihb h.2
    simp only [compilePureExpr, tightENP, srcExprN, hqc, hqa, hqb, hnc, hna, hnb, Bool.and_self]
    trivial
  | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
    exact Bool.noConfusion h

theorem tightEN_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T') (opB opN : O₁.Op → ℕ)
    (hopB : ∀ o, tightEN tbl (M.opMacro o) ≤ opB o)
    (hopN : ∀ o, exprNodes (M.opMacro o) ≤ opN o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      tightEN tbl (compilePureExpr M e) ≤ srcTightEN opB opN e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [compilePureExpr, tightEN, tightENP, srcTightEN]; omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    by_cases h : exprNoOp a = true
    · obtain ⟨hq, hn⟩ := tightENP_of_exprNoOp M tbl opN a h
      simp only [compilePureExpr, tightEN, tightENP, srcTightEN, h, hq, hn, ↓reduceIte]; omega
    · have hla := tightENP_fst_le tbl (compilePureExpr M a)
      dsimp only [compilePureExpr, tightEN, tightENP, srcTightEN] at iha ⊢
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  | letE a b iha ihb =>
    by_cases h : (exprNoOp a && exprNoOp b) = true
    · have h' := h; simp only [Bool.and_eq_true] at h'
      obtain ⟨hqa, hna⟩ := tightENP_of_exprNoOp M tbl opN a h'.1
      obtain ⟨hqb, hnb⟩ := tightENP_of_exprNoOp M tbl opN b h'.2
      simp only [compilePureExpr, tightEN, tightENP, srcTightEN, h, hqa, hqb, hna, hnb,
        Bool.and_self, ↓reduceIte]; omega
    · have hla := tightENP_fst_le tbl (compilePureExpr M a)
      have hlb := tightENP_fst_le tbl (compilePureExpr M b)
      dsimp only [compilePureExpr, tightEN, tightENP, srcTightEN] at iha ihb ⊢
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    by_cases h : (exprNoOp a && exprNoOp b) = true
    · have h' := h; simp only [Bool.and_eq_true] at h'
      obtain ⟨hqa, hna⟩ := tightENP_of_exprNoOp M tbl opN a h'.1
      obtain ⟨hqb, hnb⟩ := tightENP_of_exprNoOp M tbl opN b h'.2
      simp only [compilePureExpr, tightEN, tightENP, srcTightEN, h, hqa, hqb, hna, hnb,
        Bool.and_self, ↓reduceIte]; omega
    · have hla := tightENP_fst_le tbl (compilePureExpr M a)
      have hlb := tightENP_fst_le tbl (compilePureExpr M b)
      dsimp only [compilePureExpr, tightEN, tightENP, srcTightEN] at iha ihb ⊢
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    by_cases h : ((exprNoOp c && exprNoOp a) && exprNoOp b) = true
    · have h' := h; simp only [Bool.and_eq_true] at h'
      obtain ⟨hqc, hnc⟩ := tightENP_of_exprNoOp M tbl opN c h'.1.1
      obtain ⟨hqa, hna⟩ := tightENP_of_exprNoOp M tbl opN a h'.1.2
      obtain ⟨hqb, hnb⟩ := tightENP_of_exprNoOp M tbl opN b h'.2
      simp only [compilePureExpr, tightEN, tightENP, srcTightEN, h, hqc, hqa, hqb, hnc, hna, hnb,
        Bool.and_self, ↓reduceIte]; omega
    · have hlc := tightENP_fst_le tbl (compilePureExpr M c)
      have hla := tightENP_fst_le tbl (compilePureExpr M a)
      have hlb := tightENP_fst_le tbl (compilePureExpr M b)
      dsimp only [compilePureExpr, tightEN, tightENP, srcTightEN] at ihc iha ihb ⊢
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  | op o a iha =>
    have hla := tightENP_fst_le tbl (compilePureExpr M a)
    have hlo := tightENP_fst_le tbl (M.opMacro o)
    have ho : (tightENP tbl (M.opMacro o)).2.2 ≤ opB o := hopB o
    dsimp only [compilePureExpr, ReductionDsl.Expr.wkTop1, tightEN, tightENP, srcTightEN] at iha ⊢
    rw [tightENP_renameM tbl _ (M.opMacro o)]
    split_ifs <;> omega
  | findB K l p _ _ | anyB K l p _ _ | mapB K l p _ _ =>
    have hl := exprNodes_compilePureExpr_le M opN hopN l
    have hp := exprNodes_compilePureExpr_le M opN hopN p
    dsimp only [compilePureExpr, tightEN, tightENP, exprNodes, srcTightEN]; omega
  | foldrB K l z f _ _ _ =>
    have hl := exprNodes_compilePureExpr_le M opN hopN l
    have hz := exprNodes_compilePureExpr_le M opN hopN z
    have hf := exprNodes_compilePureExpr_le M opN hopN f
    dsimp only [compilePureExpr, tightEN, tightENP, exprNodes, srcTightEN]; omega

theorem tightCN_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    (opB opN : O₁.Op → ℕ) (sB : I₁.smp.Samp → ℕ) (qB : I₁.Tag → ℕ)
    (hopB : ∀ o, tightEN tbl (M.opMacro o) ≤ opB o)
    (hopN : ∀ o, exprNodes (M.opMacro o) ≤ opN o)
    (hsB : ∀ s, tightCN tbl (M.sampMacro s) ≤ sB s)
    (hqB : ∀ g, tightCN tbl (M.queryMacro g) ≤ qB g) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      tightCN tbl (compilePureComp M c) ≤ srcTightCN opB opN sB qB c := by
  intro Γ t c
  induction c with
  | ret e => exact tightEN_compilePureExpr_le M tbl opB opN hopB hopN e
  | bind c k ihc ihk => dsimp only [compilePureComp, tightCN, srcTightCN]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := tightEN_compilePureExpr_le M tbl opB opN hopB hopN b
    dsimp only [compilePureComp, tightCN, srcTightCN]; omega
  | sample s e =>
    have he := tightEN_compilePureExpr_le M tbl opB opN hopB hopN e
    have hs := hsB s
    dsimp only [compilePureComp, compWkTop1, tightCN, srcTightCN]
    rw [tightCN_renameM tbl _ (M.sampMacro s)]; omega
  | query g e =>
    have he := tightEN_compilePureExpr_le M tbl opB opN hopB hopN e
    have hq := hqB g
    dsimp only [compilePureComp, compWkTop1, tightCN, srcTightCN]
    rw [tightCN_renameM tbl _ (M.queryMacro g)]; omega
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
    have he := tightEN_compilePureExpr_le M tbl opB opN hopB hopN e
    dsimp only [compilePureComp, tightCN, srcTightCN]; omega
  | consumeFirstM _ l p mk ih =>
    have hl := tightEN_compilePureExpr_le M tbl opB opN hopB hopN l
    have hmk := tightEN_compilePureExpr_le M tbl opB opN hopB hopN mk
    dsimp only [compilePureComp, tightCN, srcTightCN]; omega
  | foldM _ l z f ih =>
    have hl := tightEN_compilePureExpr_le M tbl opB opN hopB hopN l
    have hz := tightEN_compilePureExpr_le M tbl opB opN hopB hopN z
    dsimp only [compilePureComp, tightCN, srcTightCN]; omega

end TightNodes

/-! ## §2. `compNodes` and `.cost` bounds for `fsSlotSaltRedAtomic` -/

section NodesAndCost

@[expose] def swOpB :
    (CryptoGames.OTCCA.Costed.OtccaOp ⊕
      (CryptoGames.OTCCA.Costed.OtccaOp ⊕ CryptoGames.AEAD.Costed.WireOp)) → ℕ
  | .inl .enc => 230
  | .inr (.inl .enc) => 280
  | .inl .dec => 350
  | .inr (.inl .dec) => 430
  | .inl .saltOf | .inr (.inl .saltOf) => 15
  | .inl .eqAD | .inr (.inl .eqAD) => 250
  | .inl .eqM | .inr (.inl .eqM) | .inr (.inr .fitPlainOp) => 20
  | .inl .eqC | .inr (.inl .eqC) => 100
  | .inl .eqSalt | .inr (.inl .eqSalt) => 15
  | .inr (.inr .idsOf) => 60
  | .inr (.inr .hdrOf) => 150
  | .inr (.inr .eqHdr) => 100

@[expose] def swOpN :
    (CryptoGames.OTCCA.Costed.OtccaOp ⊕
      (CryptoGames.OTCCA.Costed.OtccaOp ⊕ CryptoGames.AEAD.Costed.WireOp)) → ℕ
  | .inl .eqSalt | .inr (.inl .eqSalt) => 6
  | _ => 300

@[expose] def slotSwSB : (Unit ⊕ ReductionDsl.UniformSamplerTag Bool) → ℕ
  | .inl () => 260
  | .inr .bool | .inr (.index _) | .inr (.base true) => 10
  | .inr (.base false) => 35

@[expose] def slotSwQB : CryptoGames.OTCCA.Costed.OtccaTag → ℕ := fun _ => 10

theorem swOpMacro_tightEN_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ιW : Type} (W : OracleSpec ιW) :
    ∀ o, tightEN (fsTblAdv ℓ Pt C encT W) (swOpMacro (Pt := Pt) C ℓ encT idOf o) ≤ swOpB o := by
  let tbl := fsTblAdv ℓ Pt C encT W
  have hno : ∀ o, (tbl (.inl o)).isSome = false := fun _ => rfl
  have hpt : ∀ o, (tbl (.inr (.inl o))).isSome = true := fun _ => rfl
  have hsym : ∀ s, (tbl (.inr (.inr s))).isSome = true := fun _ => rfl
  have haK_e : tightEN tbl (aeadKEncExpr ℓ Pt C encT idOf) ≤ 230 := by
    simp only [aeadKEncExpr, pkLitExpr, idKeyLitExpr, saltOfSlotAdExpr,
      opSym, opPure, opPtEncPk, tightEN, tightENP, hno, hpt, hsym,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
  have haK_d : tightEN tbl (aeadKDecExpr ℓ Pt C encT idOf) ≤ 350 := by
    simp only [aeadKDecExpr, eqWireSignalHdrExpr, lHeaderExpr, pkLitExpr, idKeyLitExpr,
      optBytesEqExpr, opSym, opPure, opPtEncPk, tightENP_renameM,
      tightEN, tightENP, hno, hpt, hsym,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
  have haR_e : tightEN tbl (aeadREncExpr ℓ Pt C encT idOf) ≤ 280 := by
    have hpK_e : (tightENP tbl (aeadKEncExpr ℓ Pt C encT idOf)).2.2 ≤ 230 := haK_e
    have hlK_e := tightENP_fst_le tbl (aeadKEncExpr ℓ Pt C encT idOf)
    simp only [aeadREncExpr, saltOfSlotAdExpr, exprWkTop1, opSym, opPure,
      tightENP_renameM, tightEN, tightENP, hno, hsym,
      Bool.and_self, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  have haR_d : tightEN tbl (aeadRDecExpr ℓ Pt C encT idOf) ≤ 430 := by
    have hpK_d : (tightENP tbl (aeadKDecExpr ℓ Pt C encT idOf)).2.2 ≤ 350 := haK_d
    have hlK_d := tightENP_fst_le tbl (aeadKDecExpr ℓ Pt C encT idOf)
    simp only [aeadRDecExpr, saltOfSlotAdExpr, exprWkTop1, opSym, opPure,
      tightENP_renameM, tightEN, tightENP, hno, hsym,
      Bool.and_self, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  intro o
  change tightEN tbl _ ≤ _
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    exact haK_e
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    exact haK_d
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [saltOfSlotAdExpr, tightEN, tightENP, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr,
      opPure, opPtEncPk, tightENP_renameM, tightEN, tightENP, hno, hpt,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [eqPlainExpr, opPure, tightEN, tightENP, hno,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.lctTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [eqWireSaltCtExpr, opPure, tightEN, tightENP, hno,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [eqSaltExpr, opPure, tightEN, tightENP, hno,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    exact haR_e
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    exact haR_d
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [saltOfSlotAdExpr, tightEN, tightENP, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr,
      opPure, opPtEncPk, tightENP_renameM, tightEN, tightENP, hno, hpt,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [eqPlainExpr, opPure, tightEN, tightENP, hno,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.lctTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [eqWireSaltCtExpr, opPure, tightEN, tightENP, hno,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [eqSaltExpr, opPure, tightEN, tightENP, hno,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.AEAD.Costed.wireOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [lIdsExpr, opPure, tightEN, tightENP, hno,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.AEAD.Costed.wireOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [lHeaderExpr, pkLitExpr, opPtEncPk, opPure, tightEN, tightENP, hno, hpt,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.AEAD.Costed.wireOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [eqWireSignalHdrExpr, optBytesEqExpr, opPure, tightENP_renameM, tightEN, tightENP,
      hno, Bool.and_self, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.AEAD.Costed.wireOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpB]
    simp only [fitPlainExpr, opPure, tightEN, tightENP, hno,
      Bool.false_eq_true, ↓reduceIte]; omega

theorem swOpMacro_exprNodes_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ o, exprNodes (swOpMacro (Pt := Pt) C ℓ encT idOf o) ≤ swOpN o := by
  have haK_e : exprNodes (aeadKEncExpr ℓ Pt C encT idOf) ≤ 200 := by
    simp only [aeadKEncExpr, pkLitExpr, idKeyLitExpr, saltOfSlotAdExpr,
      opSym, opPure, opPtEncPk, exprNodes]; omega
  have haK_d : exprNodes (aeadKDecExpr ℓ Pt C encT idOf) ≤ 250 := by
    simp only [aeadKDecExpr, eqWireSignalHdrExpr, lHeaderExpr, pkLitExpr, idKeyLitExpr,
      optBytesEqExpr, opSym, opPure, opPtEncPk, exprNodes_renameM', exprNodes]; omega
  intro o
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    exact haK_e.trans (by decide)
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    exact haK_d.trans (by decide)
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [saltOfSlotAdExpr, exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr,
      opPure, opPtEncPk, exprNodes_renameM', exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [eqPlainExpr, opPure, exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.lctTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [eqWireSaltCtExpr, opPure, exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [eqSaltExpr, opPure, exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [aeadREncExpr, saltOfSlotAdExpr, exprWkTop1, opSym, opPure,
      exprNodes_renameM', exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [aeadRDecExpr, saltOfSlotAdExpr, exprWkTop1, opSym, opPure,
      exprNodes_renameM', exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [saltOfSlotAdExpr, exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr,
      opPure, opPtEncPk, exprNodes_renameM', exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [eqPlainExpr, opPure, exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.lctTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [eqWireSaltCtExpr, opPure, exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.OTCCA.Costed.otccaOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [eqSaltExpr, opPure, exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.AEAD.Costed.wireOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [lIdsExpr, opPure, exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.AEAD.Costed.wireOps, CryptoGames.AEAD.Costed.slotAdTy,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [lHeaderExpr, pkLitExpr, opPtEncPk, opPure, exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.AEAD.Costed.wireOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [eqWireSignalHdrExpr, optBytesEqExpr, opPure, exprNodes_renameM', exprNodes]; omega
  · dsimp only [swOpMacro, CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, Sum.elim,
      CryptoGames.AEAD.Costed.wireOps, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, swOpN]
    simp only [fitPlainExpr, opPure, exprNodes]; omega

theorem slotSwSampMacro_tightCN_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ s, tightCN (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ slotSwSB s := by
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  have hno : ∀ o, (tbl (.inl o)).isSome = false := fun _ => rfl
  have hpt : ∀ o, (tbl (.inr (.inl o))).isSome = true := fun _ => rfl
  have hsym : ∀ s, (tbl (.inr (.inr s))).isSome = true := fun _ => rfl
  intro s
  change tightCN tbl _ ≤ _
  rcases s with u | (_ | _ | (_ | _))
  · cases u
    dsimp only [slotSwMacroBundle, CryptoGames.AEAD.Costed.slotOtccaIface,
      ReductionDsl.Iface.withSamp, Sum.elim,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, slotSwSB]
    simp only [sampleIdealComp, sampleU64Comp, lHeaderExpr,
      signalEncodeSerOnlyExpr, pkLitExpr, idKeyLitExpr, saltOfSlotAdExpr, exprWkTop1,
      Expr.renameM, ReductionDsl.liftRen, opSym, opPure, opPtEncPk, tightCN, tightEN, tightENP,
      hno, hpt, hsym, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    omega
  · dsimp only [slotSwMacroBundle, CryptoGames.AEAD.Costed.slotOtccaIface,
      ReductionDsl.Iface.withSamp, Sum.elim,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, slotSwSB]
    simp only [tightCN, tightEN, tightENP]; omega
  · dsimp only [slotSwMacroBundle, CryptoGames.AEAD.Costed.slotOtccaIface,
      ReductionDsl.Iface.withSamp, Sum.elim,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, slotSwSB]
    simp only [tightCN, tightEN, tightENP]; omega
  · dsimp only [slotSwMacroBundle, CryptoGames.AEAD.Costed.slotOtccaIface,
      ReductionDsl.Iface.withSamp, Sum.elim,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, slotSwSB]
    simp only [sampleMsgKeyComp, tightCN, tightEN, tightENP, Bool.and_self, ↓reduceIte]; omega
  · dsimp only [slotSwMacroBundle, CryptoGames.AEAD.Costed.slotOtccaIface,
      ReductionDsl.Iface.withSamp, Sum.elim,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, slotSwSB]
    simp only [tightCN, tightEN, tightENP]; omega

theorem slotSwQueryMacro_tightCN_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ g, tightCN (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) ≤ slotSwQB g := by
  rintro (_ | _) <;>
    (dsimp only [slotSwMacroBundle, CryptoGames.AEAD.Costed.slotOtccaIface,
       ReductionDsl.Iface.withSamp, Computational.Proofs.ReductionDsl.MacroLift.mapTy,
       Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy, slotSwQB]
     simp only [tightCN, tightEN, tightENP]; omega)

theorem slotSalt_init_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) :
    compNodes (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).init ≤
      2000 := by
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]
  rw [compNodes_inlR]
  refine (compNodes_liftC_le_tightCN _ _ tbl
    (fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
  rw [tightCN_reSampC]
  dsimp only [fsSlotSaltRedAtomic, compilePureRed, slotSaltRedProg, slotSaltInitC,
    sampleSlotSeedC, emptySaltSlotStE, slotSwMacroBundle, compilePureComp, compilePureExpr,
    compWkTop1, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [Comp.renameM, Expr.renameM,
    tightCN, tightEN, tightENP, Bool.and_self, ↓reduceIte]
  omega

theorem slotSalt_finish_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) :
    compNodes (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).finish ≤
      20 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
    fsSlotSaltRedAtomic, compilePureRed, slotSaltRedProg, compilePureComp, compilePureExpr,
    Expr.v1]
  rw [compNodes_inlR]
  simp only [liftC, liftE, reSampC, compNodes, exprNodes]
  omega


theorem atomicFsOps_cost_pos {Pt : Type} {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey) :
    ∀ o : (atomicFsOps ℓ Pt C encT).Op, 1 ≤ (atomicFsOps ℓ Pt C encT).cost o := by
  rintro (o | o | o)
  · show 1 ≤ o.cost ℓ
    cases o <;> simp only [ReductionDsl.AtomicPureOp.cost] <;>
      first | omega | (exact Nat.le_trans (PNat.pos _) (Nat.le_add_right _ _))
            | (exact PNat.pos _)
  · cases o; show 1 ≤ 4; omega
  · cases o <;> simp only [atomicFsOps, ReductionDsl.Ops.sum, Sum.elim,
      ReductionDsl.AtomicSymOp.cost] <;> omega

theorem fsTblAdv_postLe {Pt : Type} {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey)
    {ιW : Type} (W : OracleSpec ιW) :
    Computational.Proofs.ReductionDsl.OpQuery.PostLe (fsTblAdv ℓ Pt C encT W) := by
  intro o h
  rcases o with o | o | o
  · simp [fsTblAdv, fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none'] at h
  · cases o; show 1 + 4 ≤ 9 * 4; omega
  · have ho := atomicFsOps_cost_pos (Pt := Pt) (ℓ := ℓ) C encT (.inr (.inr o))
    cases o <;>
      (have hcost : ((fsTblAdv ℓ Pt C encT W (.inr (.inr _))).get h).post.cost = 1 := rfl;
       omega)

theorem slotSalt_init_cost {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).init.cost ≤
      20 * (8000000 + 400 * qR) + 20 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]
  rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_cost, liftC_reSampC_cost]
  have h20 := (Computational.Proofs.ReductionDsl.OpQuery.liftC_cost_le'
    (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    (atomicFsOps_cost_pos C encT) (fsTblAdv_postLe C encT (SlotG Pt ℓ))
    (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m).init).2
  have hc : (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m).init.cost ≤
      8000000 + 400 * qR := by
    refine (compilePureComp_cost_le (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
      swOpCU slotSwSC slotSwQC
      (swOpMacro_cost_le C ℓ encT idOf hℓ) (slotSwSampMacro_cost_le C ℓ encT idOf hℓ)
      (slotSwQueryMacro_cost_le C ℓ encT idOf hℓ) _).trans ?_
    have hc1 : ReductionDsl.bits 1 = 1 := rfl
    have hmfj : maxForwardJumps = 25000 := rfl
    dsimp only [slotSaltRedProg, slotSaltInitC, sampleSlotSeedC, emptySaltSlotStE,
      CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
      CryptoGames.AEAD.Costed.slotOtccaIface, Iface.withSamp, Expr.v0, Expr.v1,
      compCostBound, exprCostBound, slotSwSC]
    simp only [hc1, hmfj]; split_ifs <;> omega
  omega

theorem slotSalt_finish_cost {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).finish.cost ≤
      20 := by
  exact Nat.le_of_ble_eq_true (by rfl : Nat.ble _ _ = true)

theorem slotSalt_handle_cost {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) (hm : m ≤ 2 * (qR + maxForwardJumps + 1)) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).handle.cost ≤
      20 * (5000000 + 200 * qR) + 20 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]
  rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_cost, liftC_reSampC_cost]
  have h20 := (Computational.Proofs.ReductionDsl.OpQuery.liftC_cost_le'
    (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    (atomicFsOps_cost_pos C encT) (fsTblAdv_postLe C encT (SlotG Pt ℓ))
    (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m).handle).2
  have hmfj : maxForwardJumps = 25000 := rfl
  have hj1 : m / 2 ≤ qR + 25002 := by omega
  have hj2 : m / 2 + 1 ≤ qR + 25002 := by omega
  have hb1 := bits_le_qR_add_15 hj1
  have hb2 := bits_le_qR_add_15 hj2
  have hl1 : ∀ {Γ}, compCostBound swOpCU slotSwSC slotSwQC
      (otImplEncC (Pt := Pt) C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ)) ≤
        3000000 + 50 * qR := by
    intro Γ; refine (compCostBound_le_UB _ _ _ _).trans ?_
    have hdiv : ℓ / 32 ≤ 31250 := by omega
    dsimp only [otImplEncC, sampleSlotIdealC, isSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.encRE,
      CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
      CryptoGames.AEAD.Costed.slotOtccaIface, Iface.withSamp,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, compCostBoundUB, exprCostBoundUB, swOpCU, slotSwSC]
    omega
  have hl2 : ∀ {Γ}, compCostBound swOpCU slotSwSC slotSwQC
      (otImplDecC (Pt := Pt) C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ)) ≤
        1000000 + 50 * qR := by
    intro Γ; refine (compCostBound_le_UB _ _ _ _).trans ?_
    dsimp only [otImplDecC, orE, CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqCE,
      CryptoGames.Ratchet.LibsignalInst.Costed.decRE,
      CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, compCostBoundUB, exprCostBoundUB, swOpCU]
    omega
  have hh := slotRedHandleC_cost_le (Pt := Pt) C ℓ encT idOf (m / 2) qR hb1 hb2
    (otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1)
    (otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1)
    (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR)
    (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR)
    hl1 hl2
    (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false qR)
    (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false false qR)
  have hc : (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m).handle.cost ≤
      5000000 + 200 * qR :=
    (compilePureComp_cost_le (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
      swOpCU slotSwSC slotSwQC
      (swOpMacro_cost_le C ℓ encT idOf hℓ) (slotSwSampMacro_cost_le C ℓ encT idOf hℓ)
      (slotSwQueryMacro_cost_le C ℓ encT idOf hℓ) _).trans hh
  omega


theorem slotSalt_handle_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) :
    compNodes (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m))).handle ≤
      4680 := by
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]
  rw [compNodes_inlR]
  refine (compNodes_liftC_le_tightCN _ _ tbl
    (fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
  rw [tightCN_reSampC]
  dsimp only [fsSlotSaltRedAtomic, compilePureRed,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
  refine (tightCN_compilePureComp_le (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
    tbl swOpB swOpN slotSwSB slotSwQB
    (swOpMacro_tightEN_le C encT idOf (SlotG Pt ℓ))
    (swOpMacro_exprNodes_le C encT idOf)
    (slotSwSampMacro_tightCN_le C encT idOf)
    (slotSwQueryMacro_tightCN_le C encT idOf) _).trans ?_
  dsimp only [slotSaltRedProg, slotRedHandleC,
    CryptoGames.Ratchet.LibsignalInst.Costed.slotRedEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.slotRedDecC,
    CryptoGames.Ratchet.LibsignalInst.Costed.querySlotEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.querySlotDecC,
    CryptoGames.Ratchet.LibsignalInst.Costed.leE,
    CryptoGames.Ratchet.LibsignalInst.Costed.isSlotChalSaltE,
    otImplEncC, otImplDecC, slotSaltEncC, slotSaltDecC,
    CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC,
    CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
    sampleSlotIdealC, isSomeE, orE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqCE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.encKE,
    CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
    CryptoGames.Ratchet.LibsignalInst.Costed.encRE,
    CryptoGames.Ratchet.LibsignalInst.Costed.decRE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  simp only [Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, ↓reduceIte,
    srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpB, swOpN, slotSwSB, slotSwQB]
  omega


end NodesAndCost

/-! ## §3. `NatCodecHolesRB` & `FsInstAdv1SimRW` Assembly for `slotSaltRed` -/

/-- Reachability invariant bundling `rem ≤ qR`, `ValFitsW`, and `SlotSaltReach qR rem`. -/
@[expose] def slotSaltReach {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w qR rem : ℕ)
    (st : (Ty.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote) : Prop :=
  rem ≤ qR ∧
  ValFitsW w (aEnc ℓ Pt) (.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))) st ∧
  SlotSaltReach qR rem st

/-- Reusable `hdflt` discharge on `fsSlotPadA` for any `SlotG Pt ℓ` 1-stage reduction. -/
theorem slotPadA_hdflt {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ∀ g' : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
      ∀ x', g'.isLeft = true →
        fsSlotPadA ℓ Pt C encT w hw0 n g' x'
          ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dec g' x'
            (advDflt ℓ Pt (SlotG Pt ℓ)
              ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).enc g' x'))) := by
  rintro ((o | ⟨_, hs⟩ | g₀) | _) x' hg
  · exact fsCovPrimAns_dflt o x'
  · exact nomatch hs
  · have hEq : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dec
          (Sum.inl (Sum.inr (Sum.inr g₀))) x'
          (advDflt ℓ Pt (SlotG Pt ℓ) ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
            (slotOtccaTargetIfaceR ℓ Pt w hw0)).enc (Sum.inl (Sum.inr (Sum.inr g₀))) x')) =
        (slotOtccaWireBij ℓ Pt).ansBack g₀ x' default :=
      advDflt_congr_heq ℓ Pt (SlotG Pt ℓ)
        ((fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) _ (slotOtccaWireSurjR ℓ Pt w hw0)).enc_eq _ x')
        _ _ ((fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) _ (slotOtccaWireSurjR ℓ Pt w hw0)).dec_heq _ x')
    rw [hEq]
    have hd := fsWF_slot_default (Pt := Pt) ℓ w ((slotOtccaWireBij ℓ Pt).toQ g₀ x')
    have hcap := hd.2
    have hofQ : ((slotOtccaWireBij ℓ Pt).ofQ ((slotOtccaWireBij ℓ Pt).toQ g₀ x')).1 = g₀ :=
      congrArg Sigma.fst ((slotOtccaWireBij ℓ Pt).ofQ_toQ g₀ x')
    rw [hofQ] at hcap
    have hlay := slotOtcca_ans_layEnc g₀ x' ((slotOtccaWireBij ℓ Pt).ansBack g₀ x' default)
    rw [(slotOtccaWireBij ℓ Pt).fwd_back g₀ x' default] at hlay
    dsimp only [fsSlotPadA]
    exact hlay.symm ▸ hcap
  · exact Bool.noConfusion hg

/-- Reusable `hChal` discharge on `fsSlotPadA` for `fsWF_slot`. -/
theorem slotPadA_hChal {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ∀ (g₀ : OTCCATag) (x' : ((slotOtccaTargetIfaceR ℓ Pt w hw0).dom g₀).denote),
      True → ∀ y : (SlotG Pt ℓ).Range ((slotOtccaWireSurjR ℓ Pt w hw0).toQ g₀ x'),
        fsWF_slot Pt ℓ w ((slotOtccaWireSurjR ℓ Pt w hw0).toQ g₀ x') y →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x'
          ((slotOtccaWireSurjR ℓ Pt w hw0).ansBack g₀ x' y) := by
  intro g₀ x' _ y hWF
  have hcap := hWF.2
  have hofQ : ((slotOtccaWireBij ℓ Pt).ofQ ((slotOtccaWireSurjR ℓ Pt w hw0).toQ g₀ x')).1 = g₀ :=
    congrArg Sigma.fst ((slotOtccaWireBij ℓ Pt).ofQ_toQ g₀ x')
  rw [hofQ] at hcap
  have hlay := slotOtcca_ans_layEnc g₀ x' ((slotOtccaWireBij ℓ Pt).ansBack g₀ x' y)
  rw [(slotOtccaWireBij ℓ Pt).fwd_back g₀ x' y] at hlay
  dsimp only [fsSlotPadA]
  exact hlay.symm ▸ hcap

theorem slotSalt_arith_side {ℓ n q m : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let N_init := if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q
    fsQ q < 2 ^ 32 ∧
    m / 2 + 1 < 2 ^ 32 ∧
    N_init + 2 < 2 ^ 64 ∧
    6 + N_init * 6 ≤ fsOtherXMax ℓ n q ∧
    fsOtherTS ℓ q ≤ 220 * n + 2 ^ 18 * ℓ + 2 ^ 35 * (fsQ q + 1) ∧
    2 ^ 16 ≤ fsOtherTD ℓ n ∧
    2 ^ 10 ≤ fsOtherTS ℓ q ∧
    (∀ c, c ≤ 20 * (8000000 + 400 * fsQ q) + 20 →
      fsOtherTD ℓ n + (35 * c + fsOtherXMax ℓ n q) ≤ fsDelta ℓ n q) ∧
    (∀ c, c ≤ 20 * (5000000 + 200 * fsQ q) + 20 →
      fsOtherTD ℓ n + (35 * c + fsOtherXMax ℓ n q) ≤ fsDelta ℓ n q) ∧
    (∀ c, c ≤ 20 →
      fsOtherTD ℓ n + (35 * c + fsOtherXMax ℓ n q) ≤ fsDelta ℓ n q) := by
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  intro N_init
  have hN_le : N_init ≤ fsQ q + 25001 := by dsimp only [N_init]; split_ifs <;> omega
  unfold fsOtherXMax fsOtherTS fsOtherTD fsDelta
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun c hc => by omega, fun c hc => by omega, fun c hc => by omega⟩

@[expose] def slotSaltNInit (qR m : ℕ) : ℕ :=
  if isLookaheadHop m then qR + (maxForwardJumps + 1) else qR

@[expose] def slotSaltRL0 {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (ℓ w : ℕ) (hw0 : 0 < w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (q m : ℕ) :
    ReductionDsl.CostedReduction (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool :=
  fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (reSampR (fsSampFn ℓ Pt w hw0)
      (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m))

theorem slotSalt_hInitEq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (q m : ℕ) :
    (slotSaltRL0 ℓ w hw0 C idA idB encT q m).init =
      slotLiftC hw0 C encT (slotCompileC C ℓ encT (idsOf idA idB)
        (slotSaltInitC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1
          (slotSaltNInit (fsQ q) m) (Γ := [.unit]))) := by
  dsimp only [slotSaltRL0, slotSaltNInit, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed,
    slotLiftC]
  exact congrArg (fun c => Comp.inlR _ _ (liftC _ _ _ _ (reSampC _ c))) rfl

theorem slotSalt_hHandleEq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (q m : ℕ) :
    (slotSaltRL0 ℓ w hw0 C idA idB encT q m).handle =
      slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT (idsOf idA idB)
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
          (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
          (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false (fsQ q) (Γ := Γ)))) := by
  have hRaw : slotRedHandleC (Pt := Pt) C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
        (otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1)
        (otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1)
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q))
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false (fsQ q)) =
      slotRedHandleC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
        (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
        (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false (fsQ q) (Γ := Γ)) := rfl
  dsimp only [slotSaltRL0, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed, slotLiftCOpq,
    slotLiftC, fsSlotSaltRedAtomic, compilePureRed,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle, slotSaltRedProg]
  exact congrArg (fun c => Comp.inlR _ _ (liftC _ _ _ _ (reSampC _
    (compilePureComp (slotSwMacroBundle C ℓ encT (idsOf idA idB)) c)))) hRaw

theorem slotSalt_hFinEq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (q m : ℕ) :
    (slotSaltRL0 ℓ w hw0 C idA idB encT q m).finish = .ret (.var (.succ .zero)) := rfl

private def slotQIn {Pt : Type} [BitCodec Pt] (ℓ w n : ℕ) :
    (SlotG Pt ℓ).Domain → Prop :=
  fun t => slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t

@[reducible] private noncomputable def slotPadDomInst {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    BitCodec (Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
      (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
      ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote) :=
  padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (slotOtccaWireSurjR ℓ Pt w hw0)

@[reducible] private noncomputable def slotPadPairInst {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    BitCodec (Σ q : (Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
      (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
      ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote),
      (Compile.Interface.wireSpec (fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw0))).Range q) :=
  padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (slotOtccaWireSurjR ℓ Pt w hw0)

attribute [local instance] slotPadDomInst slotPadPairInst
attribute [local irreducible] gsupp wireEval


/-! ## §4. Premise-Satisfiability Witnesses at Regime A (`w = 64`, `n = 2 ^ 20`) and Regime B (`w = 192`, `n = 2 ^ 130`) -/

private theorem slotSalt_delta2_init {ℓ n q c : ℕ}
    (hc : c ≤ 20 * (8000000 + 400 * fsQ q) + 20) :
    35 * (2 * c + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q := by
  unfold fsOtherTD fsOtherXMax fsDelta; omega

private theorem slotSalt_delta2_step {ℓ n q c : ℕ}
    (hc : c ≤ 20 * (5000000 + 200 * fsQ q) + 20) :
    35 * (2 * c + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q := by
  unfold fsOtherTD fsOtherXMax fsDelta; omega

private theorem slotSalt_delta2_fin {ℓ n q c : ℕ} (hc : c ≤ 20) :
    35 * (2 * c + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q := by
  unfold fsOtherTD fsOtherXMax fsDelta; omega

/-- **Pure runtime projection for `slotSaltRed` (`#31`)** for `SessionTouchedLWire`. -/
public theorem slotSalt_step_runtime {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (m : ℕ) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
    let A := fsSlotPadA ℓ Pt C encT w hw0 n
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    let RL := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0)
        ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
          (fsQ q)).slotSaltRed m))
    (compReq (cd.slotSaltRed m).E (cd.slotSaltRed m).EC RL.init ≤ 32760 ∧
      compReq (cd.slotSaltRed m).E (cd.slotSaltRed m).EC RL.handle ≤ 32760 ∧
      compReq (cd.slotSaltRed m).E (cd.slotSaltRed m).EC RL.finish ≤ 32760) ∧
    (35 * (2 * RL.init.cost + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q ∧
      35 * (2 * RL.handle.cost + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q ∧
      35 * (2 * RL.finish.cost + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q) ∧
    ∃ (Reach : ℕ → RL.σ.denote → Prop)
      (XI : Env [.unit] → ℕ) (XS : Env [RL.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ)
      (XF : Env [RL.σ, .bool] → ℕ),
      CompXB A (cd.slotSaltRed m).E (cd.slotSaltRed m).EC RL.init XI ∧
      CompXB A (cd.slotSaltRed m).E (cd.slotSaltRed m).EC RL.handle XS ∧
      CompXB A (cd.slotSaltRed m).E (cd.slotSaltRed m).EC RL.finish XF ∧
      XI (.cons () .nil) ≤ fsOtherXMax ℓ n q ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st →
        XS (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
      (∀ rem st b, Reach rem st → XF (.cons st (.cons b .nil)) ≤ fsOtherXMax ℓ n q) ∧
      compFitsW w (aEnc ℓ Pt) A RL.init (.cons () .nil) ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st →
        compFitsW w (aEnc ℓ Pt) A RL.handle
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ rem st b, Reach rem st →
        compFitsW w (aEnc ℓ Pt) A RL.finish (.cons st (.cons b .nil))) ∧
      (∀ v ∈ gsupp I_pad A (wireEval RL.init (.cons () .nil)), Reach (fsQ q) v.2) ∧
      (∀ rem t st, rem < fsQ q → Q_in t → Reach (rem + 1) st →
        ∀ v ∈ gsupp I_pad A (wireEval RL.handle
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          FsSimSlotBase.SlotRespOK ℓ t v.1 ∧
          2 * (5 + (Computational.Proofs.WordRAM.Session.FsPhaseCodec.slotRTSer
            (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          Reach rem v.2) := by
  intro hw0 cd hI I_R I_pad _ _ A Q_in RL
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hqR32, hk32, hN64, hxInitCap, _, _, _, _, _, _⟩ :=
    slotSalt_arith_side (ℓ := ℓ) (n := n) (q := q) (m := m) hq32 hm_le
  have hR0_eq :
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).slotSaltRed m =
      fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by
    simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  let RL0 := slotSaltRL0 ℓ w hw0 C idA idB encT q m
  have hRL : RL = RL0 := by dsimp only [RL, RL0, slotSaltRL0, I_R]; rw [hR0_eq]
  rw [hRL]
  have hE_eq : (cd.slotSaltRed m).E = slotE ℓ Pt C encT w := rfl
  have hEC_eq : (cd.slotSaltRed m).EC = slotEC ℓ Pt C encT w hw0 n := rfl
  rw [hE_eq, hEC_eq]
  let E0 := slotE ℓ Pt C encT w
  let EC0 := slotEC ℓ Pt C encT w hw0 n
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT
  have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hw0 C encT
  have hcInit := slotSalt_init_cost hw0 hℓ C encT (idsOf idA idB) (fsQ q) m
  have hcStep := slotSalt_handle_cost hw0 hℓ C encT (idsOf idA idB) (fsQ q) m hm_le
  have hcFin := slotSalt_finish_cost (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m
  have hFin : GsuppFiniteAll _ _ :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT
  have hInitOK : SessOK w (aEnc ℓ Pt)
      (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.unit] => ρ = .cons () .nil)
      RL0.init
      (fun _ y => SlotSaltReach (fsQ q) (fsQ q) y.2)
      (6 + slotSaltNInit (fsQ q) m * 6) :=
    sessOK_of_eq hw0 C encT (slotSalt_hInitEq hw0 C idA idB encT q m)
      (slotLiftC_slotSaltInitC_ok (Pt := Pt) (ℓ := ℓ) (n := n) hWin hw0
        C encT (idsOf idA idB) (slotSaltNInit (fsQ q) m) (fsQ q) hN64 (Γ := [.unit]))
  have hStepOK : ∀ (rem : ℕ) (t : (SlotG Pt ℓ).Domain) (s : RL0.σ.denote),
      slotQIn ℓ w n t → slotSaltReach w (fsQ q) (rem + 1) s →
      SessOK w (aEnc ℓ Pt)
        (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ : Env [RL0.σ, (slotOtccaCodec ℓ Pt).Q] =>
          ρ = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
        RL0.handle
        (fun _ y => SlotSaltReach (fsQ q) rem y.2 ∧ SlotRespOK ℓ t y.1)
        (340 * LinkSlices.sessQueryMaxSlot ℓ n + 40000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 30) :=
    fun rem t s hQt hR =>
      sessOK_of_eq hw0 C encT (slotSalt_hHandleEq hw0 C idA idB encT q m)
        (slotSaltRed_handle_sessOK hWin hw0 hPtLe hPtEq hℓ hW
          C encT (idsOf idA idB) (m / 2) (fsQ q) rem hk32 hqR32 hR.1 t hQt.1 s hR.2.2)
  have hFinEq := slotSalt_hFinEq (Pt := Pt) (ℓ := ℓ) hw0 C idA idB encT q m
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, slotSaltReach w (fsQ q), _, _, _,
    compXB_exactX A E0 EC0 hFin RL0.init,
    compXB_exactX A E0 EC0 hFin RL0.handle,
    compXB_exactX A E0 EC0 hFin RL0.finish,
    (exactX_le_dynX_slot (n := n) hw0 C encT RL0.init (.cons () .nil)).trans
      ((hInitOK.dyn (.cons () .nil) rfl ⟨trivial, trivial⟩).trans hxInitCap),
    fun rem t st hQt hR => by
      have hEnv : EnvFitsW w (aEnc ℓ Pt)
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
        ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
      exact (exactX_le_dynX_slot (n := n) hw0 C encT RL0.handle _).trans
        (((hStepOK rem t st hQt hR).dyn _ rfl hEnv).trans (slotSaltRed_dynX_le_fsOtherXMax ℓ n q hℓ)),
    fun _ _ _ _ => by
      dsimp only [RL0]; rw [hFinEq]; simp only [exactX, exprExtra]; exact Nat.zero_le _,
    hInitOK.fits (.cons () .nil) rfl ⟨trivial, trivial⟩,
    fun rem t st hQt hR =>
      (hStepOK rem t st hQt hR).fits _ rfl
        ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩,
    fun _ _ _ _ => by dsimp only [RL0]; rw [hFinEq]; trivial,
    fun v hv =>
      ⟨le_rfl, (hInitOK.valFitsW rfl ⟨trivial, trivial⟩ hv).2,
       hInitOK.post (.cons () .nil) rfl ⟨trivial, trivial⟩ v hv⟩,
    fun rem t st _ hQt hR v hv => by
      have hEnv : EnvFitsW w (aEnc ℓ Pt)
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
        ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
      have hp := (hStepOK rem t st hQt hR).post _ rfl hEnv v hv
      exact ⟨hp.2, FsSimSlotBase.slotRTSer_time_le t v.1 hp.2,
        Nat.le_of_succ_le hR.1,
        ((hStepOK rem t st hQt hR).valFitsW rfl hEnv hv).2,
        hp.1⟩⟩
  · exact (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC RL0.init).trans
      ((Nat.mul_le_mul_left 7 (slotSalt_init_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m)).trans
        (by decide))
  · exact (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC RL0.handle).trans
      ((Nat.mul_le_mul_left 7 (slotSalt_handle_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m)).trans
        (by decide))
  · exact (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC RL0.finish).trans
      ((Nat.mul_le_mul_left 7 (slotSalt_finish_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m)).trans
        (by decide))
  · exact slotSalt_delta2_init hcInit
  · exact slotSalt_delta2_step hcStep
  · exact slotSalt_delta2_fin hcFin



section SatisfiabilityWitnesses

theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)


end SatisfiabilityWitnesses


end Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
