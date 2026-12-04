/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported RedOps and RedGenOK1 theorems
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKit  -- proof-setup: allow-public-import RedGenOK1, f8SessQueryCodeAll, dfSessQueryCodeAll, dfSessQueryCode, fsSessQueryCode, and AnsPreds appear in exported theorems
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub
import Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# `OuterDF` Complete `RedGenOK1` Closers and `simFig8` / `simDeliverForge` `RedOps` (`OuterDFSimRedOps`)

**Not trusted.** Completes operator coverage (`RedOps`) and code-generation (`RedGenOK1 35` at
`RAMMacros.none`, `64 ≤ w ≤ 192`) for the `OuterDF` slice of `v1SessionRedsHaltedClamped`:

* **§1 Closed `RedGenOK1 35` for `challSimDF`, `B_fs`, and `B_fs_u`**: combines
  `OuterDFReachWFOps.{v1SessionRedsHaltedClamped_challSimDF_redOps, v1SessionRedsHaltedClamped_B_fs_redOps, v1SessionRedsHaltedClamped_B_fs_u_redOps}`
  with `OuterDFNativeKit.fig8RedGenOK1_fig8DF` and `Fig8ChallCodecs.fig8RedGenOK1_fs`.
* **§2 Boolean `exprAllOps` / `compAllOps` bridge & `AtomicSessionBridge` SPQR/DR `CompOps`**:
  proves `sessOkOpB` (`sessUnliftedOpB` extended solely by `AtomicPureOp.spqrStateSplit`) on
  `spqrSendAtomicC`, `spqrRecvAtomicC`, `drSendAtomicC`, and `drReceiveAtomicC` via `liftExpr` /
  `liftCompEmpty`.
* **§3 Unconditional `RedOps sessOkOpB` and `InlineTbl`-parameterized `RedGenOK1 35` for
  `simFig8` and `simDeliverForge`**: discharges `simFig8HaltedRawStepC` and `dfStepHaltedC`
  modularly across all send, corrupt, and receive branches, and compiles both reductions at
  `sessSpqrExtCode` (`(compMFTbl ℓ Pt w).orElse extraTbl`) for any `extraTbl` satisfying
  `extraTbl.OK` and `extraTbl.Covers .spqrStateSplit` (instantiated by L1's
  `InlineSpqrStateSplit.atomicSpqrStateSplitTbl` or `InlineTbl.empty` once `compMFTbl` includes
  `.spqrStateSplit`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros)
open ReductionDsl (Sig Ty Var Ops Expr Comp Iface GameCodec CostedReduction
  AtomicPureOp AtomicSymOp AtomicGroupOp AtomicSpqrKemOp AtomicCurveCheckOp
  atomicSig atomicPureOps atomicFig8Ops atomicSessionOps
  fsaeadHeaderIface fig8SmIface fig8SmIfaceDF)
open SessionPrim (sessPrimSpec)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (orE boolEq leN maxN minN isSomeE otherE pGet pSet sendsInE senderOfE
  posSender posEpoch posIdx posEq maxAccGet maxAccSet healedByE maxOptE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (Bytes paramsV1 serializedPartyAddresses toU8 vecU8
  v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimRedOps

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_OK compMFOpB
  compMFOpB_covers compLitK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode GenOK compileExpr exprExtra
  exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE inlineE_extOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR compOps_reSampC)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij fig8SmWireBij
  fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps withAtomicSmp ptStbl
  sessBaseIface noSamp isSamplePt dropSamplePtC liftSessBaseRed reSampEC sessReSampFn
  sessReSampWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB sessUnliftedOpB
  sessPureExtCode sessBaseExtCodeC reSampEC_sessBaseExtCodeC_eq gen_of_asmOn_exprOn)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsChalAnsA fig8ChalAnsA
  fig8DFChalAnsA fsSessQueryCode dfSessQueryCode fig8RedGenOK1_fs)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKit (f8SessQueryCodeAll f8SessQueryCodeAll_ok
  dfSessQueryCodeAll dfSessQueryCodeAll_ok fig8RedGenOK1_fig8DF)
open Computational.Proofs.WordRAM.Session.SpkExtCode (sessLiftExtCode sessLiftOpPred
  sessInlineExtCode_extOKOn_false compileExpr_sessLiftExtCode_genOK)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (
  exprOps_smOpMacro exprOps_ckaOpMacro
  v1SessionRedsHaltedClamped_challSimDF_redOps
  v1SessionRedsHaltedClamped_B_fs_redOps
  v1SessionRedsHaltedClamped_B_fs_u_redOps
  v1SessionRedsHaltedClamped_simFig8_eq
  v1SessionRedsHaltedClamped_simDeliverForge_eq)
open Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs (exprAllOps compAllOps
  exprAllOps_renExpr exprAllOps_wk1Expr compAllOps_renComp compAllOps_wk1Comp)

/-! ## 1. Closed `RedGenOK1 35` for `challSimDF`, `B_fs`, and `B_fs_u` -/

section DeliverForgeRedGenOK1

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

/-- **Closed `RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `challSimDF` on
`v1SessionRedsHaltedClamped`.** -/
theorem v1SessionRedsHaltedClamped_challSimDF_redGenOK1 {w cap capNat : ℕ} [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).challSimDF
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fig8DFChalAnsA w cap capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (dfSessQueryCode w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f J_re BR R₀
  exact fig8RedGenOK1_fig8DF hw64 hw192 hcap hcapNat hLawfulPt hPt R₀
    (v1SessionRedsHaltedClamped_challSimDF_redOps C K idA idB Dh encPt encT decT lam qep q)

/-- **Closed `RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `B_fs stage la j tL t` on
`v1SessionRedsHaltedClamped`.** -/
theorem v1SessionRedsHaltedClamped_B_fs_redGenOK1 {w cap capNat : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j tL t
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fsChalAnsA w cap capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f J_re BR R₀
  exact fig8RedGenOK1_fs hw64 hw192 hcap hcapNat hLawfulPt hPt R₀
    (v1SessionRedsHaltedClamped_B_fs_redOps C K idA idB Dh encPt encT decT lam qep q
      stage la j tL t)

/-- **Closed `RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `B_fs_u stage la j tL par t` on
`v1SessionRedsHaltedClamped`.** -/
theorem v1SessionRedsHaltedClamped_B_fs_u_redGenOK1 {w cap capNat : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).B_fs_u stage la j tL par t
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fsChalAnsA w cap capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f J_re BR R₀
  exact fig8RedGenOK1_fs hw64 hw192 hcap hcapNat hLawfulPt hPt R₀
    (v1SessionRedsHaltedClamped_B_fs_u_redOps C K idA idB Dh encPt encT decT lam qep q
      stage la j tL par t)

end DeliverForgeRedGenOK1

/-! ## 2. Boolean `exprAllOps` / `compAllOps` Reflection & `AtomicSessionBridge` SPQR/DR Lemmas -/

section BoolOpReflection

/-- `exprAllOps p e = true` iff `ExprOps (fun o => p o = true) e`. -/
theorem exprAllOps_eq_true_iff {S0 : Sig} {O0 : Ops S0} (p : O0.Op → Bool) :
    ∀ {Γ : List (Ty S0)} {t : Ty S0} (e : Expr O0 Γ t),
      exprAllOps p e = true ↔ ExprOps (fun o => p o = true) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
    ⟨fun _ => trivial, fun _ => rfl⟩
  | _, _, .op o a => by
    dsimp only [exprAllOps, ExprOps]
    rw [Bool.and_eq_true, exprAllOps_eq_true_iff p a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    exprAllOps_eq_true_iff p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
    dsimp only [exprAllOps, ExprOps]
    rw [Bool.and_eq_true, exprAllOps_eq_true_iff p a, exprAllOps_eq_true_iff p b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b => by
    dsimp only [exprAllOps, ExprOps]
    rw [Bool.and_eq_true, Bool.and_eq_true, exprAllOps_eq_true_iff p c,
      exprAllOps_eq_true_iff p a, exprAllOps_eq_true_iff p b, and_assoc]

/-- `compAllOps p c = true` iff `CompOps (fun o => p o = true) c`. -/
theorem compAllOps_eq_true_iff {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec ι}
    {I0 : Iface S0 T} (p : O0.Op → Bool) :
    ∀ {Γ : List (Ty S0)} {t : Ty S0} (c : Comp O0 I0 Γ t),
      compAllOps p c = true ↔ CompOps (fun o => p o = true) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprAllOps_eq_true_iff p e
  | _, _, .bind c k => by
    dsimp only [compAllOps, CompOps]
    rw [Bool.and_eq_true, compAllOps_eq_true_iff p c, compAllOps_eq_true_iff p k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
    dsimp only [compAllOps, CompOps]
    rw [Bool.and_eq_true, Bool.and_eq_true, exprAllOps_eq_true_iff p b,
      compAllOps_eq_true_iff p c, compAllOps_eq_true_iff p d, and_assoc]
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by
    dsimp only [compAllOps, CompOps]
    rw [Bool.and_eq_true, exprAllOps_eq_true_iff p e, compAllOps_eq_true_iff p body]
  | _, _, .consumeFirstM _ l body mk => by
    dsimp only [compAllOps, CompOps]
    rw [Bool.and_eq_true, Bool.and_eq_true, exprAllOps_eq_true_iff p l,
      compAllOps_eq_true_iff p body, exprAllOps_eq_true_iff p mk, and_assoc]
  | _, _, .foldM _ l z body => by
    dsimp only [compAllOps, CompOps]
    rw [Bool.and_eq_true, Bool.and_eq_true, exprAllOps_eq_true_iff p l,
      exprAllOps_eq_true_iff p z, compAllOps_eq_true_iff p body, and_assoc]

@[simp] private theorem exprAllOps_renameM {S0 : Sig} {O0 : Ops S0} (p : O0.Op → Bool) :
    ∀ {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (e : Expr O0 Γ₁ t),
      exprAllOps p (Expr.renameM f e) = exprAllOps p e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, f, .op _ a | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a
  | _, _, _, f, .not a | _, _, _, f, .fst a | _, _, _, f, .snd a | _, _, _, f, .inl a
  | _, _, _, f, .inr a | _, _, _, f, .some a | _, _, _, f, .len a | _, _, _, f, .tconst a => by
    dsimp only [Expr.renameM, exprAllOps]; rw [exprAllOps_renameM p f a]
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .appendL _ a b | _, _, _, f, .tget a b => by
    dsimp only [Expr.renameM, exprAllOps]; rw [exprAllOps_renameM p f a, exprAllOps_renameM p f b]
  | _, _, _, f, .letE a b | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b
  | _, _, _, f, .mapB _ a b => by
    dsimp only [Expr.renameM, exprAllOps]; rw [exprAllOps_renameM p f a, exprAllOps_renameM p _ b]
  | _, _, _, f, .ite c a b | _, _, _, f, .tset c a b => by
    dsimp only [Expr.renameM, exprAllOps]
    rw [exprAllOps_renameM p f c, exprAllOps_renameM p f a, exprAllOps_renameM p f b]
  | _, _, _, f, .caseOpt c a b => by
    dsimp only [Expr.renameM, exprAllOps]
    rw [exprAllOps_renameM p f c, exprAllOps_renameM p f a, exprAllOps_renameM p _ b]
  | _, _, _, f, .caseSum c a b => by
    dsimp only [Expr.renameM, exprAllOps]
    rw [exprAllOps_renameM p f c, exprAllOps_renameM p _ a, exprAllOps_renameM p _ b]
  | _, _, _, f, .foldrB _ c a b => by
    dsimp only [Expr.renameM, exprAllOps]
    rw [exprAllOps_renameM p f c, exprAllOps_renameM p f a, exprAllOps_renameM p _ b]

@[simp] private theorem compAllOps_renameM {S0 : Sig} {O0 : Ops S0}
    {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T} (p : O0.Op → Bool) :
    ∀ {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O0 I0 Γ₁ t),
      compAllOps p (Comp.renameM f c) = compAllOps p c
  | _, _, _, f, .ret e | _, _, _, f, .sample _ e | _, _, _, f, .query _ e =>
    exprAllOps_renameM p f e
  | _, _, _, f, .bind c k => by
    dsimp only [Comp.renameM, compAllOps]; rw [compAllOps_renameM p f c, compAllOps_renameM p _ k]
  | _, _, _, f, .ite b c d => by
    dsimp only [Comp.renameM, compAllOps]
    rw [exprAllOps_renameM p f b, compAllOps_renameM p f c, compAllOps_renameM p f d]
  | _, _, _, f, .caseOpt b c d => by
    dsimp only [Comp.renameM, compAllOps]
    rw [exprAllOps_renameM p f b, compAllOps_renameM p f c, compAllOps_renameM p _ d]
  | _, _, _, f, .caseSum b c d => by
    dsimp only [Comp.renameM, compAllOps]
    rw [exprAllOps_renameM p f b, compAllOps_renameM p _ c, compAllOps_renameM p _ d]
  | _, _, _, f, .iter _ e body | _, _, _, f, .findM _ e body | _, _, _, f, .anyM _ e body
  | _, _, _, f, .mapM _ e body => by
    dsimp only [Comp.renameM, compAllOps]; rw [exprAllOps_renameM p f e, compAllOps_renameM p _ body]
  | _, _, _, f, .consumeFirstM _ l body mk => by
    dsimp only [Comp.renameM, compAllOps]
    rw [exprAllOps_renameM p f l, compAllOps_renameM p _ body, exprAllOps_renameM p _ mk]
  | _, _, _, f, .foldM _ l z body => by
    dsimp only [Comp.renameM, compAllOps]
    rw [exprAllOps_renameM p f l, exprAllOps_renameM p f z, compAllOps_renameM p _ body]

/-! ### Constructor `@[local simp]` rules for `exprAllOps` and `compAllOps` -/

section GenericSimp
variable {S0 : Sig} {O0 : Ops S0} (p : O0.Op → Bool)

@[simp] private theorem ea_var {Γ : List (Ty S0)} {t : Ty S0} (v : Var Γ t) :
    exprAllOps p (.var v : Expr O0 Γ t) = true := rfl
@[simp] private theorem ea_v0 {Γ : List (Ty S0)} {t : Ty S0} :
    exprAllOps p (Expr.v0 : Expr O0 (t :: Γ) t) = true := rfl
@[simp] private theorem ea_v1 {Γ : List (Ty S0)} {t a : Ty S0} :
    exprAllOps p (Expr.v1 : Expr O0 (a :: t :: Γ) t) = true := rfl
@[simp] private theorem ea_v2 {Γ : List (Ty S0)} {t a b : Ty S0} :
    exprAllOps p (Expr.v2 : Expr O0 (a :: b :: t :: Γ) t) = true := rfl
@[simp] private theorem ea_v3 {Γ : List (Ty S0)} {t a b c : Ty S0} :
    exprAllOps p (Expr.v3 : Expr O0 (a :: b :: c :: t :: Γ) t) = true := rfl
@[simp] private theorem ea_v4 {Γ : List (Ty S0)} {t a b c d : Ty S0} :
    exprAllOps p (Expr.v4 : Expr O0 (a :: b :: c :: d :: t :: Γ) t) = true := rfl
@[simp] private theorem ea_v5 {Γ : List (Ty S0)} {t a b c d e : Ty S0} :
    exprAllOps p (Expr.v5 : Expr O0 (a :: b :: c :: d :: e :: t :: Γ) t) = true := rfl
@[simp] private theorem ea_v6 {Γ : List (Ty S0)} {t a b c d e f : Ty S0} :
    exprAllOps p (Expr.v6 : Expr O0 (a :: b :: c :: d :: e :: f :: t :: Γ) t) = true := rfl
@[simp] private theorem ea_unit {Γ : List (Ty S0)} :
    exprAllOps p (.unit : Expr O0 Γ .unit) = true := rfl
@[simp] private theorem ea_bool {Γ : List (Ty S0)} (b : Bool) :
    exprAllOps p (.bool b : Expr O0 Γ .bool) = true := rfl
@[simp] private theorem ea_nat {Γ : List (Ty S0)} (n : ℕ) :
    exprAllOps p (.nat n : Expr O0 Γ .nat) = true := rfl
@[simp] private theorem ea_none {Γ : List (Ty S0)} {t : Ty S0} :
    exprAllOps p (.none : Expr O0 Γ (.opt t)) = true := rfl
@[simp] private theorem ea_nil {Γ : List (Ty S0)} {t : Ty S0} :
    exprAllOps p (.nil : Expr O0 Γ (.list t)) = true := rfl
@[simp] private theorem ea_add {Γ : List (Ty S0)} (a b : Expr O0 Γ .nat) :
    exprAllOps p (.add a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_sub {Γ : List (Ty S0)} (a b : Expr O0 Γ .nat) :
    exprAllOps p (.sub a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_mulK {Γ : List (Ty S0)} (k : ℕ) (a : Expr O0 Γ .nat) :
    exprAllOps p (.mulK k a) = exprAllOps p a := rfl
@[simp] private theorem ea_divK {Γ : List (Ty S0)} (k : ℕ) (a : Expr O0 Γ .nat) :
    exprAllOps p (.divK k a) = exprAllOps p a := rfl
@[simp] private theorem ea_modK {Γ : List (Ty S0)} (k : ℕ) (a : Expr O0 Γ .nat) :
    exprAllOps p (.modK k a) = exprAllOps p a := rfl
@[simp] private theorem ea_lt {Γ : List (Ty S0)} (a b : Expr O0 Γ .nat) :
    exprAllOps p (.lt a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_eqN {Γ : List (Ty S0)} (a b : Expr O0 Γ .nat) :
    exprAllOps p (.eqN a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_not {Γ : List (Ty S0)} (a : Expr O0 Γ .bool) :
    exprAllOps p (.not a) = exprAllOps p a := rfl
@[simp] private theorem ea_and {Γ : List (Ty S0)} (a b : Expr O0 Γ .bool) :
    exprAllOps p (.and a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_ite {Γ : List (Ty S0)} {t : Ty S0}
    (c : Expr O0 Γ .bool) (a b : Expr O0 Γ t) :
    exprAllOps p (.ite c a b) = (exprAllOps p c && exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_pair {Γ : List (Ty S0)} {t u : Ty S0}
    (a : Expr O0 Γ t) (b : Expr O0 Γ u) :
    exprAllOps p (.pair a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_fst {Γ : List (Ty S0)} {t u : Ty S0}
    (a : Expr O0 Γ (.prod t u)) :
    exprAllOps p (.fst a) = exprAllOps p a := rfl
@[simp] private theorem ea_snd {Γ : List (Ty S0)} {t u : Ty S0}
    (a : Expr O0 Γ (.prod t u)) :
    exprAllOps p (.snd a) = exprAllOps p a := rfl
@[simp] private theorem ea_inl {Γ : List (Ty S0)} {t u : Ty S0} (a : Expr O0 Γ t) :
    exprAllOps p (.inl a : Expr O0 Γ (.sum t u)) = exprAllOps p a := rfl
@[simp] private theorem ea_inr {Γ : List (Ty S0)} {t u : Ty S0} (a : Expr O0 Γ u) :
    exprAllOps p (.inr a : Expr O0 Γ (.sum t u)) = exprAllOps p a := rfl
@[simp] private theorem ea_some {Γ : List (Ty S0)} {t : Ty S0} (a : Expr O0 Γ t) :
    exprAllOps p (.some a) = exprAllOps p a := rfl
@[simp] private theorem ea_caseOpt {Γ : List (Ty S0)} {t u : Ty S0}
    (c : Expr O0 Γ (.opt t)) (a : Expr O0 Γ u) (b : Expr O0 (t :: Γ) u) :
    exprAllOps p (.caseOpt c a b) = (exprAllOps p c && exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_caseSum {Γ : List (Ty S0)} {t u w : Ty S0}
    (c : Expr O0 Γ (.sum t u)) (a : Expr O0 (t :: Γ) w) (b : Expr O0 (u :: Γ) w) :
    exprAllOps p (.caseSum c a b) = (exprAllOps p c && exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_letE {Γ : List (Ty S0)} {t u : Ty S0}
    (a : Expr O0 Γ t) (b : Expr O0 (t :: Γ) u) :
    exprAllOps p (.letE a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_cons {Γ : List (Ty S0)} {t : Ty S0}
    (a : Expr O0 Γ t) (b : Expr O0 Γ (.list t)) :
    exprAllOps p (.cons a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_len {Γ : List (Ty S0)} {t : Ty S0} (a : Expr O0 Γ (.list t)) :
    exprAllOps p (.len a) = exprAllOps p a := rfl
@[simp] private theorem ea_take {Γ : List (Ty S0)} {t : Ty S0}
    (a : Expr O0 Γ .nat) (b : Expr O0 Γ (.list t)) :
    exprAllOps p (.take a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_appendL {Γ : List (Ty S0)} {t : Ty S0} (Kb : ℕ)
    (a b : Expr O0 Γ (.list t)) :
    exprAllOps p (.appendL Kb a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_findB {Γ : List (Ty S0)} {t : Ty S0} (Kb : ℕ)
    (a : Expr O0 Γ (.list t)) (b : Expr O0 (t :: Γ) .bool) :
    exprAllOps p (.findB Kb a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_anyB {Γ : List (Ty S0)} {t : Ty S0} (Kb : ℕ)
    (a : Expr O0 Γ (.list t)) (b : Expr O0 (t :: Γ) .bool) :
    exprAllOps p (.anyB Kb a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_mapB {Γ : List (Ty S0)} {t u : Ty S0} (Kb : ℕ)
    (a : Expr O0 Γ (.list t)) (b : Expr O0 (t :: Γ) u) :
    exprAllOps p (.mapB Kb a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_foldrB {Γ : List (Ty S0)} {t u : Ty S0} (Kb : ℕ)
    (c : Expr O0 Γ (.list t)) (a : Expr O0 Γ u) (b : Expr O0 (t :: u :: Γ) u) :
    exprAllOps p (.foldrB Kb c a b) = (exprAllOps p c && exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_tconst {Γ : List (Ty S0)} {t : Ty S0} (a : Expr O0 Γ t) :
    exprAllOps p (.tconst a) = exprAllOps p a := rfl
@[simp] private theorem ea_tget {Γ : List (Ty S0)} {t : Ty S0}
    (a : Expr O0 Γ (.tbl t)) (b : Expr O0 Γ .nat) :
    exprAllOps p (.tget a b) = (exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_tset {Γ : List (Ty S0)} {t : Ty S0}
    (c : Expr O0 Γ (.tbl t)) (a : Expr O0 Γ .nat) (b : Expr O0 Γ t) :
    exprAllOps p (.tset c a b) = (exprAllOps p c && exprAllOps p a && exprAllOps p b) := rfl
@[simp] private theorem ea_op {Γ : List (Ty S0)} (o : O0.Op) (a : Expr O0 Γ (O0.dom o)) :
    exprAllOps p (.op o a) = (p o && exprAllOps p a) := rfl

@[simp] private theorem ca_ret {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t : Ty S0} (e : Expr O0 Γ t) :
    compAllOps p (.ret e : Comp O0 I0 Γ t) = exprAllOps p e := rfl
@[simp] private theorem ca_bind {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t u : Ty S0} (c1 : Comp O0 I0 Γ t) (c2 : Comp O0 I0 (t :: Γ) u) :
    compAllOps p (.bind c1 c2) = (compAllOps p c1 && compAllOps p c2) := rfl
@[simp] private theorem ca_ite {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t : Ty S0} (b : Expr O0 Γ .bool) (c1 c2 : Comp O0 I0 Γ t) :
    compAllOps p (.ite b c1 c2) = (exprAllOps p b && compAllOps p c1 && compAllOps p c2) := rfl
@[simp] private theorem ca_caseOpt {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t u : Ty S0} (b : Expr O0 Γ (.opt t))
    (c1 : Comp O0 I0 Γ u) (c2 : Comp O0 I0 (t :: Γ) u) :
    compAllOps p (.caseOpt b c1 c2) = (exprAllOps p b && compAllOps p c1 && compAllOps p c2) := rfl
@[simp] private theorem ca_caseSum {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t u w : Ty S0} (b : Expr O0 Γ (.sum t u))
    (c1 : Comp O0 I0 (t :: Γ) w) (c2 : Comp O0 I0 (u :: Γ) w) :
    compAllOps p (.caseSum b c1 c2) = (exprAllOps p b && compAllOps p c1 && compAllOps p c2) := rfl
@[simp] private theorem ca_sample {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} (s : I0.smp.Samp) (a : Expr O0 Γ (I0.smp.sDom s)) :
    compAllOps p (.sample s a : Comp O0 I0 Γ (I0.smp.sTy s)) = exprAllOps p a := rfl
@[simp] private theorem ca_query {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} (g : I0.Tag) (a : Expr O0 Γ (I0.dom g)) :
    compAllOps p (.query g a : Comp O0 I0 Γ (I0.cod g)) = exprAllOps p a := rfl
@[simp] private theorem ca_iter {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t : Ty S0} (n : ℕ) (e : Expr O0 Γ t) (body : Comp O0 I0 (t :: Γ) t) :
    compAllOps p (.iter n e body) = (exprAllOps p e && compAllOps p body) := rfl
@[simp] private theorem ca_findM {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t : Ty S0} (n : ℕ) (e : Expr O0 Γ (.list t))
    (body : Comp O0 I0 (t :: Γ) .bool) :
    compAllOps p (.findM n e body) = (exprAllOps p e && compAllOps p body) := rfl
@[simp] private theorem ca_anyM {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t : Ty S0} (n : ℕ) (e : Expr O0 Γ (.list t))
    (body : Comp O0 I0 (t :: Γ) .bool) :
    compAllOps p (.anyM n e body) = (exprAllOps p e && compAllOps p body) := rfl
@[simp] private theorem ca_mapM {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t u : Ty S0} (n : ℕ) (e : Expr O0 Γ (.list t))
    (body : Comp O0 I0 (t :: Γ) u) :
    compAllOps p (.mapM n e body) = (exprAllOps p e && compAllOps p body) := rfl
@[simp] private theorem ca_consumeFirstM {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t : Ty S0} (Kb : ℕ) (l : Expr O0 Γ (.list t))
    (body : Comp O0 I0 (t :: Γ) .bool) (mk : Expr O0 (t :: Γ) t) :
    compAllOps p (.consumeFirstM Kb l body mk) =
      (exprAllOps p l && compAllOps p body && exprAllOps p mk) := rfl
@[simp] private theorem ca_foldM {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ : List (Ty S0)} {t u : Ty S0} (Kb : ℕ) (l : Expr O0 Γ (.list t))
    (z : Expr O0 Γ u) (body : Comp O0 I0 (t :: u :: Γ) u) :
    compAllOps p (.foldM Kb l z body) =
      (exprAllOps p l && exprAllOps p z && compAllOps p body) := rfl

@[simp] private theorem ea_orE {Γ : List (Ty S0)} (a b : Expr O0 Γ .bool) :
    exprAllOps p (orE a b) = (exprAllOps p a && exprAllOps p b) := by
  dsimp only [orE, exprAllOps]; cases exprAllOps p a <;> rfl
@[simp] private theorem ea_boolEq {Γ : List (Ty S0)} (a b : Expr O0 Γ .bool) :
    exprAllOps p (boolEq a b) = (exprAllOps p a && exprAllOps p b) := by
  dsimp only [boolEq, exprAllOps]; cases exprAllOps p a <;> cases exprAllOps p b <;> rfl
@[simp] private theorem ea_isSomeE {Γ : List (Ty S0)} {t : Ty S0} (e : Expr O0 Γ (.opt t)) :
    exprAllOps p (isSomeE e) = exprAllOps p e := by
  dsimp only [isSomeE, exprAllOps]; cases exprAllOps p e <;> rfl
@[simp] private theorem ea_otherE {Γ : List (Ty S0)} (e : Expr O0 Γ .bool) :
    exprAllOps p (otherE e) = exprAllOps p e := rfl
@[simp] private theorem ea_pGet {Γ : List (Ty S0)} {t : Ty S0}
    (m : Expr O0 Γ (.prod t t)) (q : Expr O0 Γ .bool) :
    exprAllOps p (pGet m q) = (exprAllOps p m && exprAllOps p q) := by
  dsimp only [pGet, exprAllOps, Expr.v0]; cases exprAllOps p m <;> cases exprAllOps p q <;> rfl
@[simp] private theorem ea_pSet {Γ : List (Ty S0)} {t : Ty S0}
    (m : Expr O0 Γ (.prod t t)) (q : Expr O0 Γ .bool) (v : Expr O0 Γ t) :
    exprAllOps p (pSet m q v) = (exprAllOps p m && exprAllOps p q && exprAllOps p v) := by
  dsimp only [pSet, exprAllOps, Expr.v0]
  cases exprAllOps p m <;> cases exprAllOps p q <;> cases exprAllOps p v <;> rfl
@[simp] private theorem ea_sendsInE {Γ : List (Ty S0)}
    (q : Expr O0 Γ .bool) (ep : Expr O0 Γ .nat) :
    exprAllOps p (sendsInE q ep) = (exprAllOps p q && exprAllOps p ep) := by
  dsimp only [sendsInE, exprAllOps, Expr.v0]
  cases exprAllOps p q <;> cases exprAllOps p ep <;> rfl
@[simp] private theorem ea_leN {Γ : List (Ty S0)} (a b : Expr O0 Γ .nat) :
    exprAllOps p (leN a b) = (exprAllOps p b && exprAllOps p a) := rfl
@[simp] private theorem ea_maxN {Γ : List (Ty S0)} (a b : Expr O0 Γ .nat) :
    exprAllOps p (maxN a b) = (exprAllOps p a && exprAllOps p b) := by
  dsimp only [maxN, leN, exprAllOps, Expr.v0]; simp
@[simp] private theorem ea_minN {Γ : List (Ty S0)} (a b : Expr O0 Γ .nat) :
    exprAllOps p (minN a b) = (exprAllOps p a && exprAllOps p b) := by
  dsimp only [minN, leN, exprAllOps, Expr.v0]; simp
@[simp] private theorem ea_senderOfE {Γ : List (Ty S0)} (t : Expr O0 Γ .nat) :
    exprAllOps p (senderOfE t) = exprAllOps p t := by
  dsimp only [senderOfE, exprAllOps]; simp
@[simp] private theorem ea_posSender {Γ : List (Ty S0)} (x : Expr O0 Γ CryptoGames.SM.posTy) :
    exprAllOps p (posSender x) = exprAllOps p x := rfl
@[simp] private theorem ea_posEpoch {Γ : List (Ty S0)} (x : Expr O0 Γ CryptoGames.SM.posTy) :
    exprAllOps p (posEpoch x) = exprAllOps p x := rfl
@[simp] private theorem ea_posIdx {Γ : List (Ty S0)} (x : Expr O0 Γ CryptoGames.SM.posTy) :
    exprAllOps p (posIdx x) = exprAllOps p x := rfl
@[simp] private theorem ea_posEq {Γ : List (Ty S0)} (a b : Expr O0 Γ CryptoGames.SM.posTy) :
    exprAllOps p (posEq a b) = (exprAllOps p a && exprAllOps p b) := by
  dsimp only [posEq, posSender, posEpoch, posIdx, boolEq, exprAllOps, Expr.v0]; simp
@[simp] private theorem ea_maxAccGet {Γ : List (Ty S0)}
    (ma : Expr O0 Γ (.prod (.tbl .nat) (.tbl .nat)))
    (q : Expr O0 Γ .bool) (ep : Expr O0 Γ .nat) :
    exprAllOps p (maxAccGet ma q ep) = (exprAllOps p ma && exprAllOps p q && exprAllOps p ep) := by
  dsimp only [maxAccGet]; simp
@[simp] private theorem ea_maxAccSet {Γ : List (Ty S0)}
    (ma : Expr O0 Γ (.prod (.tbl .nat) (.tbl .nat)))
    (q : Expr O0 Γ .bool) (ep val : Expr O0 Γ .nat) :
    exprAllOps p (maxAccSet ma q ep val) =
      (exprAllOps p ma && exprAllOps p q && exprAllOps p ep && exprAllOps p val) := by
  dsimp only [maxAccSet]; simp
  cases exprAllOps p ma <;> cases exprAllOps p q <;> cases exprAllOps p ep <;>
    cases exprAllOps p val <;> rfl
@[simp] private theorem ea_healedByE {Γ : List (Ty S0)}
    (tL : Expr O0 Γ (.opt .nat)) (Δ : ℕ) (t : Expr O0 Γ .nat) :
    exprAllOps p (healedByE tL Δ t) = (exprAllOps p tL && exprAllOps p t) := by
  dsimp only [healedByE, leN]; simp
@[simp] private theorem ea_maxOptE {Γ : List (Ty S0)}
    (tL : Expr O0 Γ (.opt .nat)) (t : Expr O0 Γ .nat) :
    exprAllOps p (maxOptE tL t) = (exprAllOps p tL && exprAllOps p t) := by
  dsimp only [maxOptE]; simp
@[simp] private theorem ca_renComp_gen {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    {Γ Δ : List (Ty S0)} {t : Ty S0} (f : ∀ {u}, Var Γ u → Var Δ u)
    (c : Comp O0 I0 Γ t) :
    compAllOps p (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c) =
      compAllOps p c :=
  compAllOps_renComp p f c

end GenericSimp

/-! ### `pureOkOpB`, `sessOkOpB`, `e2eOkOp`, and `AtomicSessionBridge` lifting -/

/-- Pure op coverage predicate extending `CompMFTable.compMFOpB` solely by `.spqrStateSplit`. -/
@[expose] def pureOkOpB : AtomicPureOp → Bool
  | .spqrStateSplit => true
  | o => compMFOpB o

/-- Pre-lift operator coverage on `atomicSessionOps` allowing `.spqrStateSplit` alongside
`sessUnliftedOpB`. -/
@[expose] def sessOkOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | .inl (.inl (.inl (.inl p))) => pureOkOpB p
  | .inl (.inl (.inl (.inr _))) => true
  | .inl (.inl (.inr _)) => true
  | .inl (.inr _) => true
  | .inr _ => true

theorem sessOkOpB_imp_or_spqrSplit {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (h : sessOkOpB o = true) :
    sessUnliftedOpB o = true ∨ o = .inl (.inl (.inl (.inl .spqrStateSplit))) := by
  rcases o with ((((p | _) | _) | _) | _)
  · by_cases hp : p = .spqrStateSplit
    · exact Or.inr (hp ▸ rfl)
    · cases p <;> first | exact absurd rfl hp | exact Or.inl h
  all_goals exact Or.inl rfl

section E2EBridge

open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
  (E2EPureOp E2ECurveCheckOp E2ECryptoOp e2eSig e2eOps e2eCurveCheckOps)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp e2eCurveOp e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks spqrSendComp spqrRecvComp)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drSendC drReceiveC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  sessPureOp sessSymOp sessCurveOp sessSpqrKemOp
  liftPureOpExpr liftCurveOpExpr liftCryptoOpExpr liftOpExpr
  liftExpr emptyE2EIface liftCompEmpty renExpr renComp wk1Comp
  spqrSendAtomicC spqrRecvAtomicC drSendAtomicC drReceiveAtomicC)

private def e2ePureOkB : E2EPureOp → Bool
  | .pbytesLit _ v => decide (v.length ≤ compLitK)
  | .bytesLit _ v => decide (v.length ≤ compLitK)
  | .encodeSessionRecord => false
  | _ => true

private def e2eOkOp {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → Bool
  | .inl o => e2ePureOkB o
  | .inr _ => true

@[simp] private theorem ea_e2ePureOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (o : E2EPureOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (o.dom ℓ)) :
    exprAllOps e2eOkOp (e2ePureOp o a) = (e2ePureOkB o && exprAllOps e2eOkOp a) := rfl

@[simp] private theorem ea_e2eCurveOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (cc : E2ECurveCheckOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ ((e2eCurveCheckOps ℓ decT encT).dom cc)) :
    exprAllOps e2eOkOp (e2eCurveOp cc a) = exprAllOps e2eOkOp a := rfl

@[simp] private theorem ea_e2eCryptoOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (c : E2ECryptoOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (c.dom ℓ)) :
    exprAllOps e2eOkOp (e2eCryptoOp c a) = exprAllOps e2eOkOp a := rfl

@[simp] private theorem ea_renExpr_e2e {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ Δ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (f : ∀ {u}, Var Γ u → Var Δ u)
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    exprAllOps e2eOkOp (renExpr f e) = exprAllOps e2eOkOp e :=
  exprAllOps_renExpr e2eOkOp f e

@[simp] private theorem ca_renComp_e2e {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I0 : Iface (e2eSig ℓ) T}
    {Γ Δ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (f : ∀ {u}, Var Γ u → Var Δ u)
    (c : Comp (e2eOps ℓ P C K decT encT) I0 Γ t) :
    compAllOps e2eOkOp (renComp f c) = compAllOps e2eOkOp c :=
  compAllOps_renComp e2eOkOp f c

@[simp] private theorem ca_wk1Comp_e2e {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I0 : Iface (e2eSig ℓ) T}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    (c : Comp (e2eOps ℓ P C K decT encT) I0 [a] b) :
    compAllOps e2eOkOp (wk1Comp (Γ := Γ) c) = compAllOps e2eOkOp c :=
  compAllOps_wk1Comp e2eOkOp c

@[simp high] private theorem ea_sessPureOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    exprAllOps sessOkOpB (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a) = (pureOkOpB o && exprAllOps sessOkOpB a) := rfl

@[simp high] private theorem ea_sessPtEncOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ _) :
    exprAllOps sessOkOpB
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessPtEncOp
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o a) = exprAllOps sessOkOpB a := rfl

@[simp high] private theorem ea_sessSymOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicSymOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    exprAllOps sessOkOpB (sessSymOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a) = exprAllOps sessOkOpB a := rfl

@[simp high] private theorem ea_sessGroupOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicGroupOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    exprAllOps sessOkOpB
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessGroupOp
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o a) = exprAllOps sessOkOpB a := rfl

@[simp high] private theorem ea_sessPtDecOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ _) :
    exprAllOps sessOkOpB
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessPtDecOp
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o a) = exprAllOps sessOkOpB a := rfl

@[simp high] private theorem ea_sessCurveOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicCurveCheckOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ _) :
    exprAllOps sessOkOpB (sessCurveOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a) = exprAllOps sessOkOpB a := rfl

@[simp high] private theorem ea_sessSpqrKemOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicSpqrKemOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    exprAllOps sessOkOpB (sessSpqrKemOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a) = exprAllOps sessOkOpB a := rfl

private theorem liftPureOpExpr_sessOkOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (p : E2EPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        (p.dom ℓ)))
    (ho : e2ePureOkB p = true) (ha : exprAllOps sessOkOpB a = true) :
    exprAllOps sessOkOpB
      (liftPureOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) p a) = true := by
  cases p <;>
    dsimp only [e2ePureOkB, liftPureOpExpr] at ho ⊢ <;>
    simp [pureOkOpB, compMFOpB, ho, ha]

private theorem liftCurveOpExpr_sessOkOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (cc : E2ECurveCheckOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        ((e2eCurveCheckOps ℓ decT encT).dom cc)))
    (ha : exprAllOps sessOkOpB a = true) :
    exprAllOps sessOkOpB
      (liftCurveOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) cc a) = true := by
  cases cc <;> dsimp only [liftCurveOpExpr] <;> simp [ha]

private theorem liftCryptoOpExpr_sessOkOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : E2ECryptoOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        (c.dom ℓ)))
    (ha : exprAllOps sessOkOpB a = true) :
    exprAllOps sessOkOpB
      (liftCryptoOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) c a) = true := by
  cases c <;>
    dsimp only [liftCryptoOpExpr] <;>
    simp [pureOkOpB, compMFOpB, compLitK, ha]

private theorem liftOpExpr_sessOkOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    (o : (e2eOps ℓ zeroPqxdhPrims C K decT encT).Op) →
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        ((e2eOps ℓ zeroPqxdhPrims C K decT encT).dom o))) →
    e2eOkOp o = true → exprAllOps sessOkOpB a = true →
    exprAllOps sessOkOpB
      (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o a) = true
  | .inl p, a, ho, ha => liftPureOpExpr_sessOkOpB p a ho ha
  | .inr (.inl cc), a, _, ha => liftCurveOpExpr_sessOkOpB cc a ha
  | .inr (.inr c), a, _, ha => liftCryptoOpExpr_sessOkOpB c a ha

private theorem liftExpr_sessOkOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      exprAllOps e2eOkOp e = true →
        exprAllOps sessOkOpB
          (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) e) = true
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
    fun _ => rfl
  | _, _, .op o a => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true] at h
    exact liftOpExpr_sessOkOpB o _ h.1 (liftExpr_sessOkOpB a h.2)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    fun h => liftExpr_sessOkOpB a h
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true] at h
    dsimp only [liftExpr, exprAllOps]
    rw [liftExpr_sessOkOpB a h.1, liftExpr_sessOkOpB b h.2]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [liftExpr, exprAllOps]
    rw [liftExpr_sessOkOpB c h.1.1, liftExpr_sessOkOpB a h.1.2, liftExpr_sessOkOpB b h.2]; rfl

private theorem liftCompEmpty_sessOkOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') Γ t),
      compAllOps e2eOkOp c = true →
        compAllOps sessOkOpB
          (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (I' := I') c) = true
  | _, _, .ret e => fun h => liftExpr_sessOkOpB e h
  | _, _, .sample s _ | _, _, .query s _ => s.elim
  | _, _, .bind c k => fun h => by
    dsimp only [compAllOps] at h; rw [Bool.and_eq_true] at h
    dsimp only [liftCompEmpty, compAllOps]
    rw [liftCompEmpty_sessOkOpB c h.1, liftCompEmpty_sessOkOpB k h.2]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => fun h => by
    dsimp only [compAllOps] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [liftCompEmpty, compAllOps]
    rw [liftExpr_sessOkOpB b h.1.1, liftCompEmpty_sessOkOpB c h.1.2,
      liftCompEmpty_sessOkOpB d h.2]; rfl
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
    fun h => by
      dsimp only [compAllOps] at h; rw [Bool.and_eq_true] at h
      dsimp only [liftCompEmpty, compAllOps]
      rw [liftExpr_sessOkOpB e h.1, liftCompEmpty_sessOkOpB body h.2]; rfl
  | _, _, .consumeFirstM _ l body mk => fun h => by
    dsimp only [compAllOps] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [liftCompEmpty, compAllOps]
    rw [liftExpr_sessOkOpB l h.1.1, liftCompEmpty_sessOkOpB body h.1.2,
      liftExpr_sessOkOpB mk h.2]; rfl
  | _, _, .foldM _ l z body => fun h => by
    dsimp only [compAllOps] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [liftCompEmpty, compAllOps]
    rw [liftExpr_sessOkOpB l h.1.1, liftExpr_sessOkOpB z h.1.2,
      liftCompEmpty_sessOkOpB body h.2]; rfl

@[simp] private theorem e2eOk_spqrSendComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B 32)
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV512)) :
    compAllOps e2eOkOp (spqrSendComp (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) I0 e) = exprAllOps e2eOkOp e := by
  dsimp only [spqrSendComp, compAllOps]
  change (exprAllOps e2eOkOp e && true) = exprAllOps e2eOkOp e
  exact Bool.and_true _

@[simp] private theorem e2eOk_spqrRecvComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B 32)
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B 32))) :
    compAllOps e2eOkOp (spqrRecvComp (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) I0 e) = exprAllOps e2eOkOp e := by
  dsimp only [spqrRecvComp, compAllOps]
  change (exprAllOps e2eOkOp e && true) = exprAllOps e2eOkOp e
  exact Bool.and_true _

private theorem e2eOk_optBytes32LitE_le {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (opt : Option Bytes) (h : ∀ bs ∈ opt, bs.length ≤ 128) :
    exprAllOps e2eOkOp (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.optBytes32LitE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ) opt) = true := by
  cases opt with
  | none => rfl
  | some bs =>
    have hbs := h bs rfl
    simp [Computational.Proofs.E2E.Dsl.DrSessionSimHooks.optBytes32LitE, e2ePureOkB, compLitK, hbs]

@[simp] private theorem e2eOk_sendAddrsE {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    exprAllOps e2eOkOp (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) isB) =
      exprAllOps e2eOkOp isB := by
  dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE]
  rw [ea_ite,
    e2eOk_optBytes32LitE_le _ (Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 uuidTryParse .B .A),
    e2eOk_optBytes32LitE_le _ (Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 uuidTryParse .A .B)]
  simp

@[simp] private theorem e2eOk_expectedAddrsE {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    exprAllOps e2eOkOp (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.expectedAddrsE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) isB) =
      exprAllOps e2eOkOp isB := by
  dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimHooks.expectedAddrsE]
  rw [ea_ite,
    e2eOk_optBytes32LitE_le _ (Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 uuidTryParse .A .B),
    e2eOk_optBytes32LitE_le _ (Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 uuidTryParse .B .A)]
  simp

@[simp] private theorem e2eOk_drSendPostE {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (gE mE partsE scE remIdE pqOutE) :
    exprAllOps e2eOkOp (Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPostE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ)
      gE mE partsE scE remIdE pqOutE) =
      (exprAllOps e2eOkOp gE && exprAllOps e2eOkOp mE &&
        (exprAllOps e2eOkOp partsE &&
          (exprAllOps e2eOkOp scE && (exprAllOps e2eOkOp remIdE && exprAllOps e2eOkOp pqOutE)))) := by
  dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPostE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpIsB,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpLocId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRk,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPrevCtr,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPend,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpEp,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpCEps,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRcs,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sessionVersionEffE]
  simp [e2ePureOkB]

@[simp] private theorem e2eOk_drSendC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))} (e) :
    compAllOps e2eOkOp (drSendC (spqrDslHooks ℓ P C K decT encT) I0 (Γ := Γ) e) =
      exprAllOps e2eOkOp e := by
  dsimp only [drSendC, spqrDslHooks,
    Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPreE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sessionVersionEffE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpSc,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPqSt]
  simp [e2ePureOkB]

@[simp] private theorem e2eOk_drRecvFinishE {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE) :
    exprAllOps e2eOkOp (Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvFinishE
      (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ)
      cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE) =
      ((exprAllOps e2eOkOp cE && exprAllOps e2eOkOp partsE) &&
        ((exprAllOps e2eOkOp remIdE && (exprAllOps e2eOkOp msgCtrE && exprAllOps e2eOkOp msgCtE)) &&
          (exprAllOps e2eOkOp midE && (exprAllOps e2eOkOp consOutE && exprAllOps e2eOkOp pqOutE)))) := by
  dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvFinishE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpIsB,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpLocId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk]
  simp [e2ePureOkB]

@[simp] private theorem e2eOk_drReceiveC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))} (e) :
    compAllOps e2eOkOp (drReceiveC (spqrDslHooks ℓ P C K decT encT) I0 (Γ := Γ) e) =
      exprAllOps e2eOkOp e := by
  dsimp only [drReceiveC, spqrDslHooks,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvPreE,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvChainSetupE,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvDhStepE,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvConsumeC,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvTakeSkippedE,
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvAfterAdvE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sessionVersionEffE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.pushEvict5E,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.drop1BE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.getDZero5E,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.findChainWithIdx5E,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.replaceFirstChain5E,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.takeSkippedFromListE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.advanceSingleChainC,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRk,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPrevCtr,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpEp,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpCEps,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpSc,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRcs,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPqSt]
  simp [e2ePureOkB]

/-- Closed `compAllOps sessOkOpB` for `spqrSendAtomicC` (reusable by SC4 / Session). -/
@[simp] theorem compAllOps_spqrSendAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE) :
    compAllOps sessOkOpB (spqrSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) =
      exprAllOps sessOkOpB inpE := by
  dsimp only [spqrSendAtomicC]
  rw [ca_bind, ca_ret, compAllOps_wk1Comp,
    liftCompEmpty_sessOkOpB _ (by simp), Bool.and_true]

/-- Closed `compAllOps sessOkOpB` for `spqrRecvAtomicC` (reusable by SC4 / Session). -/
@[simp] theorem compAllOps_spqrRecvAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE) :
    compAllOps sessOkOpB (spqrRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) =
      exprAllOps sessOkOpB inpE := by
  dsimp only [spqrRecvAtomicC]
  rw [ca_bind, ca_ret, compAllOps_wk1Comp,
    liftCompEmpty_sessOkOpB _ (by simp), Bool.and_true]

/-- Closed `compAllOps sessOkOpB` for `drSendAtomicC` (reusable by SC4 / Session). -/
@[simp] theorem compAllOps_drSendAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE) :
    compAllOps sessOkOpB (drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) =
      exprAllOps sessOkOpB inpE := by
  dsimp only [drSendAtomicC]
  rw [ca_bind, ca_ret, compAllOps_wk1Comp,
    liftCompEmpty_sessOkOpB _ (by simp), Bool.and_true]

/-- Closed `compAllOps sessOkOpB` for `drReceiveAtomicC` (reusable by SC4 / Session). -/
@[simp] theorem compAllOps_drReceiveAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE) :
    compAllOps sessOkOpB (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' (Γ := Γ) inpE) =
      exprAllOps sessOkOpB inpE := by
  dsimp only [drReceiveAtomicC]
  rw [ca_bind, ca_ret, compAllOps_wk1Comp,
    liftCompEmpty_sessOkOpB _ (by simp), Bool.and_true]

end E2EBridge
end BoolOpReflection


/-! ## 3. `simFig8` and `simDeliverForge` Step `CompOps` and `RedGenOK1` Closers -/

section SimStepOps

open Computational.Proofs.WordRAM.Compile.Auto.AstMetric
  (AstCostSpec astExprM astCompM badOpSpec exprOps_of_badOp_zero compOps_of_badOp_zero)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedRawStepC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfStepHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (serializedPartyAddresses_len_le_36)

omit [SampleableType Pt] in
private theorem ast_cryptoOptBytesLitE_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (a? : Option Bytes) (ha : ∀ v, a? = some v → v.length ≤ 36) :
    astExprM (badOpSpec (O := AOps) I sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.optBytesLitE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (Γ := Γ) a?) ≤ 0 := by
  rcases a? with _ | v
  · exact Nat.le_refl 0
  · have hv := ha v rfl
    have h128 : decide (v.length ≤ 128) = true := decide_eq_true (by omega)
    dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.optBytesLitE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpPure, astExprM, badOpSpec,
      sessOkOpB, pureOkOpB, compMFOpB, compLitK]
    simp [h128]

omit [SampleableType Pt] in
private theorem ast_snapOptBytesLitE_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (a? : Option Bytes) (ha : ∀ v, a? = some v → v.length ≤ 36) :
    astExprM (badOpSpec (O := AOps) I sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (Γ := Γ) a?) ≤ 0 := by
  rcases a? with _ | v
  · exact Nat.le_refl 0
  · have hv := ha v rfl
    have h128 : decide (v.length ≤ 128) = true := decide_eq_true (by omega)
    dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpPure, astExprM, badOpSpec,
      sessOkOpB, pureOkOpB, compMFOpB, compLitK]
    simp [h128]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem astExprM_renExpr_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t),
      astExprM sp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr f e) =
        astExprM sp e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, f, .op _ a | _, _, _, f, .not a | _, _, _, f, .fst a | _, _, _, f, .snd a
  | _, _, _, f, .inl a | _, _, _, f, .inr a | _, _, _, f, .some a | _, _, _, f, .len a
  | _, _, _, f, .tconst a | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, astExprM]
      rw [astExprM_renExpr_local sp f a]
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .tget a b | _, _, _, f, .appendL _ a b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, astExprM]
      rw [astExprM_renExpr_local sp f a, astExprM_renExpr_local sp f b]
  | _, _, _, f, .letE a b | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b | _, _, _, f, .mapB _ a b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, astExprM]
      rw [astExprM_renExpr_local sp f a, astExprM_renExpr_local sp _ b]
  | _, _, _, f, .ite a b c | _, _, _, f, .tset a b c => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, astExprM]
      rw [astExprM_renExpr_local sp f a, astExprM_renExpr_local sp f b, astExprM_renExpr_local sp f c]
  | _, _, _, f, .caseOpt a b c => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, astExprM]
      rw [astExprM_renExpr_local sp f a, astExprM_renExpr_local sp f b, astExprM_renExpr_local sp _ c]
  | _, _, _, f, .caseSum a b c => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, astExprM]
      rw [astExprM_renExpr_local sp f a, astExprM_renExpr_local sp _ b, astExprM_renExpr_local sp _ c]
  | _, _, _, f, .foldrB _ a b c => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, astExprM]
      rw [astExprM_renExpr_local sp f a, astExprM_renExpr_local sp f b, astExprM_renExpr_local sp _ c]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem astCompM_renComp_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      astCompM sp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c) =
        astCompM sp c
  | _, _, _, f, .ret e | _, _, _, f, .sample _ e | _, _, _, f, .query _ e => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, astCompM]
      rw [astExprM_renExpr_local sp f e]
  | _, _, _, f, .bind c k => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, astCompM]
      rw [astCompM_renComp_local sp f c, astCompM_renComp_local sp _ k]
  | _, _, _, f, .ite e c d => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, astCompM]
      rw [astExprM_renExpr_local sp f e, astCompM_renComp_local sp f c, astCompM_renComp_local sp f d]
  | _, _, _, f, .caseOpt e c d => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, astCompM]
      rw [astExprM_renExpr_local sp f e, astCompM_renComp_local sp f c, astCompM_renComp_local sp _ d]
  | _, _, _, f, .caseSum e c d => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, astCompM]
      rw [astExprM_renExpr_local sp f e, astCompM_renComp_local sp _ c, astCompM_renComp_local sp _ d]
  | _, _, _, f, .iter _ e b | _, _, _, f, .findM _ e b | _, _, _, f, .anyM _ e b
  | _, _, _, f, .mapM _ e b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, astCompM]
      rw [astExprM_renExpr_local sp f e, astCompM_renComp_local sp _ b]
  | _, _, _, f, .consumeFirstM _ l p mk => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, astCompM]
      rw [astExprM_renExpr_local sp f l, astCompM_renComp_local sp _ p, astExprM_renExpr_local sp _ mk]
  | _, _, _, f, .foldM _ l z b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, astCompM]
      rw [astExprM_renExpr_local sp f l, astExprM_renExpr_local sp f z, astCompM_renComp_local sp _ b]

omit [SampleableType Pt] in
private theorem astExprM_liftFig8Expr_badOp {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} :
    ∀ {Γ : List (Ty ASig)} {t : Ty ASig}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      astExprM (badOpSpec (O := AOps) I sessOkOpB)
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e) =
        astExprM (badOpSpec (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) I
          (fun o => sessOkOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Sum.inl (Sum.inl o)))) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      exact congrArg _ (astExprM_liftFig8Expr_badOp (I := I) a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_badOp (I := I) a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_badOp (I := I) a, astExprM_liftFig8Expr_badOp (I := I) b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_badOp (I := I) a, astExprM_liftFig8Expr_badOp (I := I) b,
        astExprM_liftFig8Expr_badOp (I := I) c]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem astExprM_badOp_congrI {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (p : O.Op → Bool) :
    ∀ {Γ t} (e : Expr O Γ t), astExprM (badOpSpec I₁ p) e = astExprM (badOpSpec I₂ p) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [astExprM]
      exact congrArg _ (astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [astExprM]; rw [astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM]
      rw [astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p a,
        astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => by
      dsimp only [astExprM]
      rw [astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p a,
        astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p b,
        astExprM_badOp_congrI (I₁ := I₁) (I₂ := I₂) p c]; rfl

private theorem astCompM_liftCoinToFig8C_badOp :
    ∀ {Γ : List (Ty ASig)} {t : Ty ASig} (c : Comp AOps (ReductionDsl.coinOnlyIface ℓ Pt) Γ t),
      astCompM (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB)
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C c) =
        astCompM (badOpSpec (O := AOps) (ReductionDsl.coinOnlyIface ℓ Pt) sessOkOpB) c
  | _, _, .ret e | _, _, .sample _ e => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)]; rfl
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astCompM_liftCoinToFig8C_badOp c, astCompM_liftCoinToFig8C_badOp k]; rfl
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt),
        astCompM_liftCoinToFig8C_badOp c, astCompM_liftCoinToFig8C_badOp d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt),
        astCompM_liftCoinToFig8C_badOp b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt) _ l,
        astCompM_liftCoinToFig8C_badOp p,
        astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt) _ mk]; rfl
  | _, _, .foldM _ l z b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt) _ l,
        astExprM_badOp_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt) _ z,
        astCompM_liftCoinToFig8C_badOp b]; rfl

omit [SampleableType Pt] in
private theorem badOp_pbytesLit_idKey {ι : Type} {T : OracleSpec ι} (I : Iface ASig T)
    (ik : IdentityKey) :
    (badOpSpec (O := AOps) I sessOkOpB).cOp
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (AtomicPureOp.pbytesLit 32 (CryptoVerification.E2E.toU8 ik.publicKey.bytes.toList)))))) ≤ 0 := by
  have hlen : (CryptoVerification.E2E.toU8 ik.publicKey.bytes.toList).length = 32 := by
    simp [CryptoVerification.E2E.toU8]
  dsimp only [badOpSpec, sessOkOpB, pureOkOpB, compMFOpB, compLitK]
  simp [hlen]

omit [SampleableType Pt] in
private theorem ast_idKeyAtomLitE_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (ik : IdentityKey) :
    astExprM (badOpSpec (O := AOps) I sessOkOpB)
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.idKeyAtomLitE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (Γ := Γ) ik) ≤ 0 := by
  have hlen : (CryptoVerification.E2E.toU8 ik.publicKey.bytes.toList).length = 32 := by
    simp [CryptoVerification.E2E.toU8]
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.idKeyAtomLitE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpPure, astExprM, badOpSpec,
    sessOkOpB, pureOkOpB, compMFOpB, compLitK]
  simp [hlen]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem compAllOps_simFig8HaltedRawStepC (idA idB : IdentityKey) (qep q : ℕ) :
    compAllOps sessOkOpB (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
      lam qep q) = true :=
  (compAllOps_eq_true_iff sessOkOpB _).2 <|
    compOps_of_badOp_zero sessOkOpB _ <| by
      dsimp only [simFig8HaltedRawStepC,
        Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec,
        Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec,
        Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd]
      have hRE1 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr AOps Γ t) =>
        astExprM_renExpr_local (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB) f e
      have hRC1 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp AOps (fig8SmIface ℓ Pt) Γ t) =>
        astCompM_renComp_local (badOpSpec (O := AOps) (fig8SmIface ℓ Pt) sessOkOpB) f c
      have hRE2 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr AOps Γ t) =>
        astExprM_renExpr_local (badOpSpec (O := AOps) (ReductionDsl.coinOnlyIface ℓ Pt) sessOkOpB) f e
      have hRC2 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp AOps (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) =>
        astCompM_renComp_local (badOpSpec (O := AOps) (ReductionDsl.coinOnlyIface ℓ Pt) sessOkOpB) f c
      have hLF := fun {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) =>
        astExprM_liftFig8Expr_badOp (I := fig8SmIface ℓ Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e
      have hLC := fun {Γ : List (Ty ASig)} {t : Ty ASig} (c : Comp AOps (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) =>
        astCompM_liftCoinToFig8C_badOp (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) c
      have hIdA := badOp_pbytesLit_idKey (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA
      have hIdB := badOp_pbytesLit_idKey (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idB
      have hIdAE := fun {Γ : List (Ty ASig)} (ik : IdentityKey) =>
        ast_idKeyAtomLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) (Γ := Γ) ik
      have hcAB := fun {Γ : List (Ty ASig)} =>
        ast_cryptoOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := fig8SmIface ℓ Pt)
          (Γ := Γ) (paramsV1 C K idA idB).addrAB (serializedPartyAddresses_len_le_36 .A .B)
      have hcBA := fun {Γ : List (Ty ASig)} =>
        ast_cryptoOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := fig8SmIface ℓ Pt)
          (Γ := Γ) (paramsV1 C K idA idB).addrBA (serializedPartyAddresses_len_le_36 .B .A)
      have hsAB := fun {Γ : List (Ty ASig)} =>
        ast_snapOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := fig8SmIface ℓ Pt)
          (Γ := Γ) (paramsV1 C K idA idB).addrAB (serializedPartyAddresses_len_le_36 .A .B)
      have hsBA := fun {Γ : List (Ty ASig)} =>
        ast_snapOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := fig8SmIface ℓ Pt)
          (Γ := Γ) (paramsV1 C K idA idB).addrBA (serializedPartyAddresses_len_le_36 .B .A)
      auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem compAllOps_dfStepHaltedC (idA idB : IdentityKey) (qep q : ℕ) :
    compAllOps sessOkOpB (dfStepHaltedC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
      lam qep q) = true :=
  (compAllOps_eq_true_iff sessOkOpB _).2 <|
    compOps_of_badOp_zero sessOkOpB _ <| by
      dsimp only [dfStepHaltedC,
        Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr.simDeliverForgeSendCorrSpec]
      have hRE1 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr AOps Γ t) =>
        astExprM_renExpr_local (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) f e
      have hRC1 := fun {Γ Δ : List (Ty ASig)} {t : Ty ASig} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp AOps (fig8SmIfaceDF ℓ Pt) Γ t) =>
        astCompM_renComp_local (badOpSpec (O := AOps) (fig8SmIfaceDF ℓ Pt) sessOkOpB) f c
      have hLF := fun {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) =>
        astExprM_liftFig8Expr_badOp (I := fig8SmIfaceDF ℓ Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e
      have hIdA := badOp_pbytesLit_idKey (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIfaceDF ℓ Pt) idA
      have hIdB := badOp_pbytesLit_idKey (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIfaceDF ℓ Pt) idB
      have hIdAE := fun {Γ : List (Ty ASig)} (ik : IdentityKey) =>
        ast_idKeyAtomLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (Γ := Γ) ik
      have hcAB := fun {Γ : List (Ty ASig)} =>
        ast_cryptoOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := fig8SmIfaceDF ℓ Pt)
          (Γ := Γ) (paramsV1 C K idA idB).addrAB (serializedPartyAddresses_len_le_36 .A .B)
      have hcBA := fun {Γ : List (Ty ASig)} =>
        ast_cryptoOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := fig8SmIfaceDF ℓ Pt)
          (Γ := Γ) (paramsV1 C K idA idB).addrBA (serializedPartyAddresses_len_le_36 .B .A)
      have hsAB := fun {Γ : List (Ty ASig)} =>
        ast_snapOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := fig8SmIfaceDF ℓ Pt)
          (Γ := Γ) (paramsV1 C K idA idB).addrAB (serializedPartyAddresses_len_le_36 .A .B)
      have hsBA := fun {Γ : List (Ty ASig)} =>
        ast_snapOptBytesLitE_le (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := fig8SmIfaceDF ℓ Pt)
          (Γ := Γ) (paramsV1 C K idA idB).addrBA (serializedPartyAddresses_len_le_36 .B .A)
      auto_ast

/-! ### Top-level `RedOps` & `RedGenOK1` closers on `v1SessionRedsHaltedClamped` -/

/-- **Unconditional `RedOps sessOkOpB` on `R.simFig8`** (`sessUnliftedOpB` + `.spqrStateSplit`). -/
theorem v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simFig8 := by
  rw [v1SessionRedsHaltedClamped_simFig8_eq]
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHalted,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHaltedReal]
  split_ifs with hℓ
  · exact ⟨compOps_of_badOp_zero sessOkOpB _ (by auto_ast),
      (compAllOps_eq_true_iff sessOkOpB _).1
        (compAllOps_simFig8HaltedRawStepC idA idB (min qep (q + 4)) q),
      trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩

omit [DecidableEq Pt] [Zero Pt] in
@[simp high] private theorem ca_atomicDraw256 {O' : Ops ASig} (p : O'.Op → Bool)
    {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (h : I.smp = ReductionDsl.atomicSamplers ℓ Pt) {Γ : List (Ty ASig)} :
    compAllOps p (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.atomicDraw256
      (O := O') (I := I) h (Γ := Γ)) = true := by
  rcases I with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
  dsimp only at h
  subst h
  rfl

/-- **Unconditional `RedOps sessOkOpB` on `R.simDeliverForge`**
(`sessUnliftedOpB` + `.spqrStateSplit`). -/
theorem v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge := by
  rw [v1SessionRedsHaltedClamped_simDeliverForge_eq]
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.simDeliverForgeRedProgHalted]
  split_ifs with hℓ
  · exact ⟨compOps_of_badOp_zero sessOkOpB _ (by auto_ast),
      (compAllOps_eq_true_iff sessOkOpB _).1
        (compAllOps_dfStepHaltedC idA idB (min qep (q + 4)) q),
      trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩

/-- Macro-free `ExtCode` on `atomicSessionOps` extending `compMFTbl ℓ Pt w` by `extraTbl`
(for `.spqrStateSplit`, e.g. L1's `InlineSpqrStateSplit.atomicSpqrStateSplitTbl` or
`InlineTbl.empty` once `compMFTbl` includes `.spqrStateSplit`). -/
@[expose] def sessSpqrExtCode [BitCodec Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) :
    ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam (inlineE ((compMFTbl ℓ Pt w).orElse extraTbl))

omit [SampleableType Pt] in
/-- `ExtOKOn (fun _ => False)` for `sessSpqrExtCode` (discharges `NatCodecHolesRB.extOK`). -/
theorem sessSpqrExtCode_extOKOn_false [BitCodec Pt] {w B : ℕ} {M : RAMMacros}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (hB : 28 ≤ B) :
    ExtOKOn (fun _ => False) w M enc B
      (sessSpqrExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w extraTbl) :=
  sessInlineExtCode_extOKOn_false ((compMFTbl ℓ Pt w).orElse extraTbl) hB

omit [DecidableEq Pt] [Zero Pt] in
private theorem compOps_dropSamplePtC_local {O' : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} (P : O'.Op → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O' (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨compOps_dropSamplePtC_local P c h.1 hc.1, compOps_dropSamplePtC_local P k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨hc.1, compOps_dropSamplePtC_local P c h.1 hc.2.1,
        compOps_dropSamplePtC_local P d h.2 hc.2.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc => ⟨hc.1, compOps_dropSamplePtC_local P body h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC_local P p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ f, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC_local P f h hc.2.2⟩

/-- `reSampR` + `liftSessBaseRed` maps `RedOps sessOkOpB` to `sessLiftOpPred pureOkOpB`. -/
theorem reSamp_liftSessBaseRed_redOps_spqrSplit {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessOkOpB o = true) R) :
    RedOps (sessLiftOpPred (fun o => pureOkOpB o = true))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  let P_pure : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    sessLiftOpPred (fun o => pureOkOpB o = true)
  have hPost : TblPostOps P_pure (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := by
    intro o ho
    rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
    · exact nomatch ho
    all_goals trivial
  have hOr : ∀ o, sessOkOpB o = true →
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true ∨ P_pure o := by
    intro o hQ
    rcases o with (((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _
    · exact Or.inr hQ
    all_goals exact Or.inl rfl
  have hlift := fun {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) hc =>
    compOps_liftC (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      hPost c (CompOps.mono hOr c hc)
  have hb : RedOps P_pure (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) :=
    ⟨compOps_dropSamplePtC_local P_pure _ _ (hlift R.init h.1),
      compOps_dropSamplePtC_local P_pure _ _ (hlift R.handle h.2.1),
      compOps_dropSamplePtC_local P_pure _ _ (hlift R.finish h.2.2)⟩
  exact ⟨(compOps_reSampC f P_pure _).mpr hb.1,
    (compOps_reSampC f P_pure _).mpr hb.2.1,
    (compOps_reSampC f P_pure _).mpr hb.2.2⟩

omit [SampleableType Pt] in
/-- Expression compilation correctness for `sessSpqrExtCode` on all `pureOkOpB` ops (`compMFOpB` +
`.spqrStateSplit`) from `extraTbl.OK` and `extraTbl.Covers .spqrStateSplit`. -/
theorem compileExpr_sessSpqrExtCode_ok [BitCodec Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : ℕ} {M : RAMMacros} (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) B)
    (hCov : extraTbl.Covers .spqrStateSplit)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e) :
    GenOK w M (aEnc ℓ Pt) B
      (compileExpr w (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e)
      (exprLen (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e)
      (exprReq (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e)
      (exprExtra (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) e) e := by
  have hCovers : ∀ o : AtomicPureOp, pureOkOpB o = true →
      ((compMFTbl ℓ Pt w).orElse extraTbl).Covers o := by
    intro o hp
    by_cases hs : o = .spqrStateSplit
    · subst hs
      exact InlineTbl.orElse_covers (Or.inr hCov)
    · have hMF : compMFOpB o = true := by
        cases o <;> first | exact absurd rfl hs | exact hp
      exact InlineTbl.orElse_covers (Or.inl (compMFOpB_covers ℓ Pt w hw64 o hMF))
  have hInline := inlineE_extOKOn ((compMFTbl ℓ Pt w).orElse extraTbl) hB
    (InlineTbl.orElse_OK (compMFTbl_OK ℓ Pt w B hw64) hOK) (M := M)
  have hExt : ExtOKOn (fun o => pureOkOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B
      (inlineE ((compMFTbl ℓ Pt w).orElse extraTbl)) :=
    { findB_ok := hInline.findB_ok
      anyB_ok := hInline.anyB_ok
      mapB_ok := hInline.mapB_ok
      foldrB_ok := hInline.foldrB_ok
      op_ok := fun o a ga la ra Xa hp ha =>
        hInline.op_ok o a ga la ra Xa (hCovers o hp) ha }
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compileExpr_sessLiftExtCode_genOK _
    (fun e₀ he₀ => compileExpr_okOn _ hExt hB hw e₀ he₀) e he

/-- Master `RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `sessSpqrExtCode`. -/
theorem sessRedGenOK1_spqrExtCode [BitCodec Pt] {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) 35)
    (hCov : extraTbl.Covers .spqrStateSplit)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hqc :
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w (by omega) hI
      @QueryCodeOKOn _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
        BR.domCodec BR.pairCodec w RAMMacros.none (aEnc ℓ Pt) A 35 (fun _ => True)
        ⟨qc.gQ, qc.lQ, qc.rQ, qc.XQ⟩) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) A
      (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
      (reSampEC f (sessBaseExtCodeC w hw0 qc))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  intro hw0 f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hAllU : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {Γ' : List (Ty S')} {t' : Ty S'} (cm : Comp O' I' Γ' t'),
      QueriesIn (fun _ : I'.Tag => True) cm := by
    intro _ _ _ _ _ _ _ cm
    induction cm with
    | ret _ | sample _ _ | query _ _ => trivial
    | bind _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | foldM _ _ _ _ ih => exact ih
    | consumeFirstM _ _ _ _ ih => exact ih
  rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
  exact gen_of_asmOn_exprOn
    (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
    (atomicSampCodeR (I := J_re) w hw0 rfl)
    ⟨qc.gQ, qc.lQ, qc.rQ, qc.XQ⟩
    concreteCompMapCfmCode
    (fun _ => True)
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R))
    (fun e he => compileExpr_sessSpqrExtCode_ok hw64 (by omega) (by omega) extraTbl hOK hCov e he)
    (atomicSampCodeR_ok35' (I := J_re) A hw64 rfl)
    hqc
    (concreteCompMapCfmCode_ok (by omega))
    (reSamp_liftSessBaseRed_redOps_spqrSplit f hOps)
    ⟨hAllU _, hAllU _, hAllU _⟩
    (by omega)

/-- **`RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `simFig8` on
`v1SessionRedsHaltedClamped`** (all 32 `SessOp` tags including `.spqr .spqrChainAddEpoch`),
parameterized over `extraTbl : InlineTbl (atomicPureOps ℓ Pt)` covering `.spqrStateSplit`. -/
theorem v1SessionRedsHaltedClamped_simFig8_redGenOK1_of_extraTbl {w cap capNat : ℕ}
    [BitCodec Pt] [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) 35)
    (hCov : extraTbl.Covers .spqrStateSplit)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    let R := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simFig8
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fig8ChalAnsA w cap capNat)
      (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
      (reSampEC f (sessBaseExtCodeC w hw0 (f8SessQueryCodeAll w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) R)) := by
  intro hw0 f J_re BR R
  exact sessRedGenOK1_spqrExtCode hw64 hw192 extraTbl hOK hCov (fig8SmWireBij ℓ Pt)
    (f8SessQueryCodeAll w hw0 cap capNat) R
    (v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit C K idA idB Dh encPt encT decT lam qep q)
    (f8SessQueryCodeAll_ok hw0 hcap hcapNat hLawfulPt hPt RAMMacros.none)

/-- **`RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for `simDeliverForge` on
`v1SessionRedsHaltedClamped`** (all 32 `SessOp` tags including `.spqr .spqrChainAddEpoch`),
parameterized over `extraTbl : InlineTbl (atomicPureOps ℓ Pt)` covering `.spqrStateSplit`. -/
theorem v1SessionRedsHaltedClamped_simDeliverForge_redGenOK1_of_extraTbl {w cap capNat : ℕ}
    [BitCodec Pt] [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) 35)
    (hCov : extraTbl.Covers .spqrStateSplit)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let R := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simDeliverForge
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fig8DFChalAnsA w cap capNat)
      (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
      (reSampEC f (sessBaseExtCodeC w hw0 (dfSessQueryCodeAll w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) R)) := by
  intro hw0 f J_re BR R
  exact sessRedGenOK1_spqrExtCode hw64 hw192 extraTbl hOK hCov (fig8SmDFWireBij ℓ Pt)
    (dfSessQueryCodeAll w hw0 cap capNat) R
    (v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit C K idA idB Dh encPt encT decT
      lam qep q)
    (dfSessQueryCodeAll_ok hw0 hcap hcapNat hLawfulPt hPt RAMMacros.none)

end SimStepOps

end Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
