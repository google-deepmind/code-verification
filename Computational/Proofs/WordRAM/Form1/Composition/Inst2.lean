/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.WireBij  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuelSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.LiftModelCapsAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LiftOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import VCVio.OracleComp.EvalDist.Measure

/-!
# Two-stage `prefixRed` word-RAM lifting, wire bijection, and re-sampling (`Composition/Inst2`)

Untrusted, proofs only. Provides `e2eSessionReSampFn`, `e2eSessionTargetIfaceR`, `prefixLiftIface`,
`prefixWireBij`, `prefixSampCode` (`SampCodeOK` at `B = 35`), pureified lifts `liftPureRed` /
`liftPureRed2` with op-size / active-tag / `122×` cost / `MP.sim` evaluation lemmas, `reSampR2`
query-bound and `stageOneAsProbComp` transfer, `ExtraPureMFTblOK`, and `stageOneModelImpl`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.Inst2

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Mid Iface GameCodec CostedReduction
  TwoStageCostedReduction iterM findML anyML mapML consumeFirstML foldML AtomicBaseUnif
  AtomicPureOp atomicSig atomicPureOps atomicE2EOps e2eSessionTargetIface)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhModelSmDefault stageOneAsProbComp)
open CryptoVerification.E2E.RAM (MPrimG SessG ModelPrimArgs prefixWire)
open Computational.Proofs.ReductionDsl.OpQuery (liftRed2 inlRed2 inlRed2_totalCost inlRed2_eval1
  inlRed2_eval2 simulateQ_liftRed2_eval1 simulateQ_liftRed2_eval2 WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl sim_ansOK_raw e2eRest e2eIface
  e2eWireBij)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampR_deq
  atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (eval1_reSampR2)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono redOps_inlRed red2Ops_inlRed2
  red2Ops_liftRed2_of_untabled redOps_liftRed red2Ops_liftRed2 redQueriesIn_inlRed
  redQueriesIn2_inlRed2 redQueriesIn_liftRed redQueriesIn2_liftRed2)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Form1.LiftCapTransfer2 (isQueryBoundP_bind_of_zero
  isQueryBoundP_of_bind_of_zero)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (ModelTblOK)
open Computational.Proofs.WordRAM.Form1.LiftModelCapsAtomic (fwdU_e2eSessionTargetIface_wQ)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionToQ e2eSessionOfQ
  e2eSessionAnsBack e2eSessionAnsFwd e2eSessionWireBij bridgeCompatJ_ofBij_unifBridge)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp pureifyRed pureifyRed2
  pureifyRed2_eval1 pureifyRed2_eval2 pureifyRed2_totalCost queriesIn_pureifyRed
  queriesIn_pureifyRed2 redOps_redUnInl red2Ops_red2UnInl redOps_opSize_le red2Ops_opSize_le
  compUncoveredOp)

/-! ## 1. Re-sampled `e2eSessionTargetIface`, wire bijection, and macro-free `SampCodeOK` -/

section ReSampSession

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]

@[expose] def e2eSessionReSampFn (w : ℕ) (hw0 : 0 < w) : SampFn (e2eSessionTargetIface ℓ Pt) :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) s

@[expose] def e2eSessionTargetIfaceR (w : ℕ) (hw0 : 0 < w) :
    Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ) :=
  reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)

omit [BitCodec Pt] in
theorem fwdU_e2eSessionTargetIfaceR_wQ {bPt : BitCodec Pt} (w : ℕ) (hw0 : 0 < w) (n : ℕ) :
    (@e2eSessionTargetIfaceR ℓ Pt bPt w hw0).fwdU n |>.IsQueryBoundP (wQ (SessG ℓ).Domain) 0 :=
  fwdU_e2eSessionTargetIface_wQ ℓ Pt n

@[expose] def e2eSessionWireBijR (w : ℕ) (hw0 : 0 < w) :
    WireBij (SessG ℓ) (e2eSessionTargetIfaceR ℓ Pt w hw0) where
  toQ := e2eSessionToQ ℓ Pt
  enc_eq := (e2eSessionWireBij ℓ Pt).enc_eq
  ofQ := e2eSessionOfQ ℓ Pt
  ofQ_toQ := (e2eSessionWireBij ℓ Pt).ofQ_toQ
  toQ_ofQ := (e2eSessionWireBij ℓ Pt).toQ_ofQ
  ansBack := e2eSessionAnsBack ℓ Pt
  dec_heq := (e2eSessionWireBij ℓ Pt).dec_heq
  ansFwd := e2eSessionAnsFwd ℓ Pt
  back_fwd := (e2eSessionWireBij ℓ Pt).back_fwd
  fwd_back := (e2eSessionWireBij ℓ Pt).fwd_back

abbrev prefixLiftIface (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) :=
  e2eIface ℓ Pt (SessG ℓ) MP (e2eSessionTargetIfaceR ℓ Pt w hw0)

@[expose] def prefixWireBij (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    WireBij (MPrimG ℓ Pt + SessG ℓ) (prefixLiftIface ℓ Pt MP w hw0) :=
  e2eWireBij ℓ Pt (SessG ℓ) MP (e2eSessionTargetIfaceR ℓ Pt w hw0) (e2eSessionWireBijR ℓ Pt w hw0)

instance instBitCodecPrefixLiftDom (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    BitCodec (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag, ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :=
  (prefixWireBij ℓ Pt MP w hw0).domCodec

instance instBitCodecPrefixLiftPair (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    BitCodec (Σ q : (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag, ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote),
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q) :=
  (prefixWireBij ℓ Pt MP w hw0).pairCodec

theorem bridgeCompatJ_prefixLift₁ [Inhabited Pt] (S : SignalPqxdh.Setup)
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    BridgeCompatJ (WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)) (prefixWire S ℓ Pt).bridge₁ :=
  bridgeCompatJ_ofBij_unifBridge (prefixWireBij ℓ Pt MP w hw0) (fun _ => rfl)

theorem bridgeCompatJ_prefixLift₂ [Inhabited Pt] (S : SignalPqxdh.Setup)
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    BridgeCompatJ (WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)) (prefixWire S ℓ Pt).bridge₂ :=
  bridgeCompatJ_ofBij_unifBridge (prefixWireBij ℓ Pt MP w hw0) (fun _ => rfl)

@[expose] def prefixSampCode (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    SampCode (prefixLiftIface ℓ Pt MP w hw0) :=
  atomicSampCodeR w hw0 rfl

theorem prefixSampCode_ok35 (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw : 64 ≤ w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (by omega))) :
    SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35
      (prefixSampCode ℓ Pt MP w (by omega)) :=
  atomicSampCodeR_ok35' A hw rfl

end ReSampSession

/-! ## 2. Pureified lifted reductions, bounded pure ops, and finite active-tag set -/

section PureifyLift

private theorem untabled_isPure_modelRawTbl {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (h : modelRawTbl ℓ Pt W MP o = none) : IsPureE2EOp o := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
  · trivial
  all_goals cases h

theorem redOps_isPure_liftRestRed {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : CostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut out) :
    RedOps IsPureE2EOp (liftRestRed I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) (e2eRest ℓ Pt W) R) :=
  Inst1.redOps_isPure_liftRestRed ℓ Pt W MP R

theorem red2Ops_isPure_liftRestRed2 {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    Red2Ops IsPureE2EOp (liftRestRed2 I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) (e2eRest ℓ Pt W) R) :=
  red2Ops_inlRed2 _ _ _ (red2Ops_liftRed2_of_untabled (Inst1.tblPostOps_isPureE2EOp ℓ Pt W MP) (untabled_isPure_modelRawTbl MP) R)

@[expose] def liftPureRed {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : CostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut out) :
    CostedReduction (atomicPureOps ℓ Pt) (e2eIface ℓ Pt W MP I) G Cd rIn aIn aOut out :=
  pureifyRed (liftRestRed I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) (e2eRest ℓ Pt W) R)
    (redOps_isPure_liftRestRed MP R)

@[expose] def liftPureRed2 {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction (atomicPureOps ℓ Pt) (e2eIface ℓ Pt W MP I) G Cd rIn aIn aOut ch rIn2 out :=
  pureifyRed2 (liftRestRed2 I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) (e2eRest ℓ Pt W) R)
    (red2Ops_isPure_liftRestRed2 MP R)

private theorem tabled_or_bounded_of_opSize_le {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (Z : ℕ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (hsz : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).opSize o ≤ Z) :
    (modelRawTbl ℓ Pt W MP o).isSome = true ∨
      Sum.elim (Sum.elim (fun p : AtomicPureOp => p.opSize ≤ Z) (fun _ => False)) (fun _ => False) o := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
  · exact Or.inr hsz
  all_goals exact Or.inl rfl

theorem redOps_liftPureRed_opSize_le {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : CostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut out) {Z : ℕ} (hsz : R.size ≤ Z) :
    RedOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ Z) (liftPureRed MP R) := by
  have h0 := redOps_opSize_le R hsz
  unfold liftPureRed pureifyRed
  exact redOps_redUnInl _ _ (redOps_redUnInl _ _ (redOps_inlRed _ _ _ (redOps_liftRed
    (Inst1.tblPostOps_pureOpSize_le ℓ Pt W MP Z) R
    ⟨CompOps.mono (tabled_or_bounded_of_opSize_le MP Z) _ h0.1,
     CompOps.mono (tabled_or_bounded_of_opSize_le MP Z) _ h0.2.1,
     CompOps.mono (tabled_or_bounded_of_opSize_le MP Z) _ h0.2.2⟩)))

theorem red2Ops_liftPureRed2_opSize_le {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) {Z : ℕ} (hsz : R.size ≤ Z) :
    Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ Z) (liftPureRed2 MP R) := by
  have h0 := red2Ops_opSize_le R hsz
  unfold liftPureRed2 pureifyRed2
  exact red2Ops_red2UnInl _ _ (red2Ops_red2UnInl _ _ (red2Ops_inlRed2 _ _ _ (red2Ops_liftRed2
    (Inst1.tblPostOps_pureOpSize_le ℓ Pt W MP Z) R
    ⟨CompOps.mono (tabled_or_bounded_of_opSize_le MP Z) _ h0.1,
     CompOps.mono (tabled_or_bounded_of_opSize_le MP Z) _ h0.2.1,
     CompOps.mono (tabled_or_bounded_of_opSize_le MP Z) _ h0.2.2.1,
     CompOps.mono (tabled_or_bounded_of_opSize_le MP Z) _ h0.2.2.2.1,
     CompOps.mono (tabled_or_bounded_of_opSize_le MP Z) _ h0.2.2.2.2.1,
     CompOps.mono (tabled_or_bounded_of_opSize_le MP Z) _ h0.2.2.2.2.2⟩)))

@[expose] def isNonHmacE2EOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool
  | .inr (.inr (.inl (.hmacSha256Op _))) => false
  | _ => true

@[expose] def e2eActiveTag {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    {MP : ModelPrimArgs ℓ Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (e2eIface ℓ Pt W MP I).Tag → Prop
  | .inl (.inl ⟨o, _⟩) => isNonHmacE2EOp o = true
  | .inl (.inr (.inl _)) => False
  | .inl (.inr (.inr _)) => True
  | .inr _ => False

private theorem queriesIn_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => ⟨queriesIn_true c, queriesIn_true k⟩
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body => queriesIn_true body

theorem redQueriesIn_liftPureRed {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : CostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut out)
    (hNH : RedOps (fun o => isNonHmacE2EOp o = true) R) :
    RedQueriesIn e2eActiveTag (liftPureRed MP R) := by
  have hInl : RedQueriesIn e2eActiveTag
      (liftRestRed I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) (e2eRest ℓ Pt W) R) :=
    redQueriesIn_inlRed _ _ _ (redQueriesIn_liftRed (fun _ hs => nomatch hs) R
      ⟨CompOps.mono (fun o ho (_ : (modelRawTbl ℓ Pt W MP o).isSome = true) => ho) _ hNH.1,
       CompOps.mono (fun o ho (_ : (modelRawTbl ℓ Pt W MP o).isSome = true) => ho) _ hNH.2.1,
       CompOps.mono (fun o ho (_ : (modelRawTbl ℓ Pt W MP o).isSome = true) => ho) _ hNH.2.2⟩
      ⟨queriesIn_true _, queriesIn_true _, queriesIn_true _⟩)
  have hp := queriesIn_pureifyRed _ (redOps_isPure_liftRestRed MP R) hInl.init hInl.handle hInl.finish
  exact ⟨hp.1, hp.2.1, hp.2.2⟩

theorem redQueriesIn2_liftPureRed2 {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out)
    (hNH : Red2Ops (fun o => isNonHmacE2EOp o = true) R) :
    RedQueriesIn2 e2eActiveTag (liftPureRed2 MP R) := by
  have hInl : RedQueriesIn2 e2eActiveTag
      (liftRestRed2 I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) (e2eRest ℓ Pt W) R) :=
    redQueriesIn2_inlRed2 _ _ _ (redQueriesIn2_liftRed2 (fun _ hs => nomatch hs) R
      ⟨CompOps.mono (fun o ho (_ : (modelRawTbl ℓ Pt W MP o).isSome = true) => ho) _ hNH.1,
       CompOps.mono (fun o ho (_ : (modelRawTbl ℓ Pt W MP o).isSome = true) => ho) _ hNH.2.1,
       CompOps.mono (fun o ho (_ : (modelRawTbl ℓ Pt W MP o).isSome = true) => ho) _ hNH.2.2.1,
       CompOps.mono (fun o ho (_ : (modelRawTbl ℓ Pt W MP o).isSome = true) => ho) _ hNH.2.2.2.1,
       CompOps.mono (fun o ho (_ : (modelRawTbl ℓ Pt W MP o).isSome = true) => ho) _ hNH.2.2.2.2.1,
       CompOps.mono (fun o ho (_ : (modelRawTbl ℓ Pt W MP o).isSome = true) => ho) _ hNH.2.2.2.2.2⟩
      ⟨queriesIn_true _, queriesIn_true _, queriesIn_true _, queriesIn_true _, queriesIn_true _, queriesIn_true _⟩)
  have hp := queriesIn_pureifyRed2 _ (red2Ops_isPure_liftRestRed2 MP R) hInl.init hInl.handlePre
    hInl.chDone hInl.resume hInl.handlePost hInl.finish
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

end PureifyLift

/-! ## 3. Lifted static cost (`≤ 122 * c`) and `ModelTblOK` -/

section CostAndModelCls

theorem atomicE2EOps_one_le_cost {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) :
    1 ≤ (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).cost o :=
  Inst1.atomicE2EOps_one_le_cost ℓ P C K decT encT o

/-- Post-expression cost bound `post.cost + 4 ≤ 60 * O.cost o` (covers `pqxdhRawPost .kemKeyGen`,
where `post.cost = 9477` and `60 * 160 = 9600`). -/
@[expose] def PostLe60 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T') : Prop :=
  ∀ o (h : (tbl o).isSome = true), ((tbl o).get h).post.cost + 4 ≤ 60 * O.cost o

/-- `liftC` multiplies static `Comp.cost` by at most `122` under `PostLe60 tbl`. -/
theorem liftC_cost_le122 {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S T}
    {Emb : Computational.Proofs.ReductionDsl.OpQuery.TEmbed T T'}
    {tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T'}
    {stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T'}
    (hc1 : ∀ o, 1 ≤ O.cost o) (hP : PostLe60 tbl)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (Computational.Proofs.ReductionDsl.OpQuery.liftC I Emb tbl stbl c).cost ≤ 122 * c.cost :=
  (Inst1.liftC_cost_le60 (I := I) (Emb := Emb) (tbl := tbl) (stbl := stbl) hc1 hP c).2

theorem liftPureRed2_totalCost_le122 {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftPureRed2 MP R).totalCost q ≤ 122 * R.totalCost q := by
  rw [liftPureRed2, pureifyRed2_totalCost, liftRestRed2, inlRed2_totalCost]
  have hP := Inst1.modelRawTbl_postLe60 ℓ Pt W MP
  have hi := liftC_cost_le122 (I := I) (Emb := modelE ℓ Pt W) (stbl := noStbl I) atomicE2EOps_one_le_cost hP R.init
  have hpre := liftC_cost_le122 (I := I) (Emb := modelE ℓ Pt W) (stbl := noStbl I) atomicE2EOps_one_le_cost hP R.handlePre
  have hcd := liftC_cost_le122 (I := I) (Emb := modelE ℓ Pt W) (stbl := noStbl I) atomicE2EOps_one_le_cost hP R.chDone
  have hres := liftC_cost_le122 (I := I) (Emb := modelE ℓ Pt W) (stbl := noStbl I) atomicE2EOps_one_le_cost hP R.resume
  have hpost := liftC_cost_le122 (I := I) (Emb := modelE ℓ Pt W) (stbl := noStbl I) atomicE2EOps_one_le_cost hP R.handlePost
  have hf := liftC_cost_le122 (I := I) (Emb := modelE ℓ Pt W) (stbl := noStbl I) atomicE2EOps_one_le_cost hP R.finish
  have hmax : max I.uCost (max (Computational.Proofs.ReductionDsl.OpQuery.liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.handlePre).cost
      (Computational.Proofs.ReductionDsl.OpQuery.liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R.handlePost).cost + Cd.codecCost) ≤
      122 * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) := by omega
  have hm := Nat.mul_le_mul_left q hmax
  rw [Nat.mul_left_comm q 122] at hm
  dsimp only [liftRed2]
  simp only [TwoStageCostedReduction.totalCost, Computational.Proofs.ReductionDsl.OpQuery.withOpQ_uCost]
  omega

theorem modelTblOK_modelRawTbl {ℓ : ℕ} {Pt : Type} {ιW : Type} (W : OracleSpec ιW) (MP : ModelPrimArgs ℓ Pt) :
    ModelTblOK (W := W) (modelRawTbl ℓ Pt W MP) :=
  Inst1.modelTblOK_modelRawTbl ℓ Pt W MP

end CostAndModelCls

/-! ## 4. `reSampR2` distribution, `support`, and non-coin `IsQueryBoundP` transfer -/

section ReSampTransfer

private theorem support_simulateQ_coin {ι : Type} {T : OracleSpec ι}
    (coin : QueryImpl unifSpec (OracleComp T)) (hc : ∀ n (u : unifSpec.Range n), u ∈ support (coin n))
    {α : Type} (p : ProbComp α) : support (simulateQ coin p) = support p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n _ ih =>
    ext x; simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
    exact ⟨fun ⟨u, _, hx⟩ => ⟨u, mem_support_query n u, ih u ▸ hx⟩, fun ⟨u, _, hx⟩ => ⟨u, hc n u, (ih u).symm ▸ hx⟩⟩

private theorem isQueryBoundP_simulateQ_coin_zero {ι : Type} {T : OracleSpec ι}
    (coin : QueryImpl unifSpec (OracleComp T)) {q : ι → Prop} [DecidablePred q]
    (hq0 : ∀ n, (coin n).IsQueryBoundP q 0) {α : Type} (p : ProbComp α) :
    (simulateQ coin p).IsQueryBoundP q 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n _ ih => simp only [simulateQ_bind, simulateQ_spec_query]; exact isQueryBoundP_bind_of_zero (hq0 n) fun u _ => ih u

private theorem isQueryBoundP_eval_reSampC_cps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hcSupp : ∀ n (u : unifSpec.Range n), u ∈ support (I.fwdU n))
    {q : ι → Prop} [DecidablePred q] (hq0 : ∀ n, (I.fwdU n).IsQueryBoundP q 0)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ (ρ : Env Γ) {β : Type} (k₁ k₂ : t.denote → OracleComp T β),
      (∀ x m, IsQueryBoundP (k₁ x) q m ↔ IsQueryBoundP (k₂ x) q m) →
      ∀ m, IsQueryBoundP ((reSampC f c).eval ρ >>= k₁) q m ↔ IsQueryBoundP (c.eval ρ >>= k₂) q m := by
  induction c with
  | ret e => intro ρ _ _ _ hk m; simp only [reSampC, Comp.eval, pure_bind]; exact hk (e.eval ρ) m
  | bind _ _ ih₁ ih₂ => intro ρ _ k₁ k₂ hk m; simp only [reSampC, Comp.eval, bind_assoc]; exact ih₁ ρ _ _ (fun x m' => ih₂ (.cons x ρ) k₁ k₂ hk m') m
  | ite b _ _ ih₁ ih₂ => intro ρ _ k₁ k₂ hk m; simp only [reSampC, Comp.eval]; cases b.eval ρ <;> [exact ih₂ ρ k₁ k₂ hk m; exact ih₁ ρ k₁ k₂ hk m]
  | caseOpt e _ _ ihn ihs => intro ρ _ k₁ k₂ hk m; simp only [reSampC, Comp.eval]; cases e.eval ρ with | none => exact ihn ρ k₁ k₂ hk m | some x => exact ihs (.cons x ρ) k₁ k₂ hk m
  | caseSum e _ _ ihl ihr => intro ρ _ k₁ k₂ hk m; simp only [reSampC, Comp.eval]; cases e.eval ρ with | inl x => exact ihl (.cons x ρ) k₁ k₂ hk m | inr y => exact ihr (.cons y ρ) k₁ k₂ hk m
  | sample s e =>
    intro ρ _ _ _ hk m; dsimp only [reSampC, Comp.eval, reSampI, Iface.liftP]
    have hZ1 := isQueryBoundP_simulateQ_coin_zero I.fwdU hq0 (f s (e.eval ρ))
    have hZ2 := isQueryBoundP_simulateQ_coin_zero I.fwdU hq0 (I.smp.samp s (e.eval ρ))
    have hS : support (simulateQ I.fwdU (f s (e.eval ρ))) = support (simulateQ I.fwdU (I.smp.samp s (e.eval ρ))) := by
      rw [support_simulateQ_coin I.fwdU hcSupp, support_simulateQ_coin I.fwdU hcSupp]; exact support_eq_of_evalDistEq (hf s (e.eval ρ))
    exact ⟨fun h1 => isQueryBoundP_bind_of_zero hZ2 fun o ho => (hk o m).1 (isQueryBoundP_of_bind_of_zero hZ1 h1 o (hS.symm ▸ ho)),
      fun h2 => isQueryBoundP_bind_of_zero hZ1 fun o ho => (hk o m).2 (isQueryBoundP_of_bind_of_zero hZ2 h2 o (hS ▸ ho))⟩
  | query _ _ =>
    intro ρ _ _ _ hk m; dsimp only [reSampC, Comp.eval, reSampI]
    rw [bind_map_left, bind_map_left, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
    exact and_congr Iff.rfl (forall_congr' fun _ => hk _ _)
  | iter cnt e body ih =>
    intro ρ β k₁ k₂ hk m; simp only [reSampC, Comp.eval]
    have go : ∀ n a (k₁' k₂' : _ → OracleComp T β), (∀ x m', IsQueryBoundP (k₁' x) q m' ↔ IsQueryBoundP (k₂' x) q m') →
        ∀ m', IsQueryBoundP (iterM (fun a => (reSampC f body).eval (.cons a ρ)) n a >>= k₁') q m' ↔ IsQueryBoundP (iterM (fun a => body.eval (.cons a ρ)) n a >>= k₂') q m' := by
      intro n; induction n with
      | zero => intro a _ _ hk' m'; simp only [iterM, pure_bind]; exact hk' a m'
      | succ _ ihn => intro a k₁' k₂' hk' m'; simp only [iterM, bind_assoc]; exact ih (.cons a ρ) _ _ (fun a' => ihn a' k₁' k₂' hk') m'
    exact go cnt (e.eval ρ) k₁ k₂ hk m
  | findM _ _ p ih =>
    intro ρ β k₁ k₂ hk m; simp only [reSampC, Comp.eval]
    have go : ∀ xs (k₁' k₂' : _ → OracleComp T β), (∀ x m', IsQueryBoundP (k₁' x) q m' ↔ IsQueryBoundP (k₂' x) q m') →
        ∀ m', IsQueryBoundP (findML (fun x => (reSampC f p).eval (.cons x ρ)) xs >>= k₁') q m' ↔ IsQueryBoundP (findML (fun x => p.eval (.cons x ρ)) xs >>= k₂') q m' := by
      intro xs; induction xs with
      | nil => intro _ _ hk' m'; simp only [findML, pure_bind]; exact hk' none m'
      | cons x _ ihx => intro k₁' k₂' hk' m'; simp only [findML, bind_assoc]; refine ih (.cons x ρ) _ _ (fun b m'' => ?_) m'
                        cases b; exact ihx k₁' k₂' hk' m''; simpa only [↓reduceIte, pure_bind] using hk' (some x) m''
    exact go _ k₁ k₂ hk m
  | anyM _ _ p ih =>
    intro ρ β k₁ k₂ hk m; simp only [reSampC, Comp.eval]
    have go : ∀ xs (k₁' k₂' : _ → OracleComp T β), (∀ x m', IsQueryBoundP (k₁' x) q m' ↔ IsQueryBoundP (k₂' x) q m') →
        ∀ m', IsQueryBoundP (anyML (fun x => (reSampC f p).eval (.cons x ρ)) xs >>= k₁') q m' ↔ IsQueryBoundP (anyML (fun x => p.eval (.cons x ρ)) xs >>= k₂') q m' := by
      intro xs; induction xs with
      | nil => intro _ _ hk' m'; simp only [anyML, pure_bind]; exact hk' false m'
      | cons x _ ihx => intro k₁' k₂' hk' m'; simp only [anyML, bind_assoc]; refine ih (.cons x ρ) _ _ (fun b m'' => ?_) m'
                        cases b; exact ihx k₁' k₂' hk' m''; simpa only [↓reduceIte, pure_bind] using hk' true m''
    exact go _ k₁ k₂ hk m
  | mapM _ _ g ih =>
    intro ρ β k₁ k₂ hk m; simp only [reSampC, Comp.eval]
    have go : ∀ xs (k₁' k₂' : _ → OracleComp T β), (∀ x m', IsQueryBoundP (k₁' x) q m' ↔ IsQueryBoundP (k₂' x) q m') →
        ∀ m', IsQueryBoundP (mapML (fun x => (reSampC f g).eval (.cons x ρ)) xs >>= k₁') q m' ↔ IsQueryBoundP (mapML (fun x => g.eval (.cons x ρ)) xs >>= k₂') q m' := by
      intro xs; induction xs with
      | nil => intro _ _ hk' m'; simp only [mapML, pure_bind]; exact hk' [] m'
      | cons x _ ihx => intro k₁' k₂' hk' m'; simp only [mapML, bind_assoc]
                        exact ih (.cons x ρ) _ _ (fun y m'' => ihx (fun ys => k₁' (y :: ys)) (fun ys => k₂' (y :: ys)) (fun ys m''' => by simpa only [pure_bind] using hk' (y :: ys) m''') m'') m'
    exact go _ k₁ k₂ hk m
  | consumeFirstM _ _ p mk ih =>
    intro ρ β k₁ k₂ hk m; simp only [reSampC, Comp.eval]
    have go : ∀ xs (k₁' k₂' : _ → OracleComp T β), (∀ x m', IsQueryBoundP (k₁' x) q m' ↔ IsQueryBoundP (k₂' x) q m') →
        ∀ m', IsQueryBoundP (consumeFirstML (fun x => (reSampC f p).eval (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs >>= k₁') q m' ↔
          IsQueryBoundP (consumeFirstML (fun x => p.eval (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs >>= k₂') q m' := by
      intro xs; induction xs with
      | nil => intro _ _ hk' m'; simp only [consumeFirstML, pure_bind]; exact hk' (false, []) m'
      | cons x _ ihx => intro k₁' k₂' hk' m'; simp only [consumeFirstML, bind_assoc]; refine ih (.cons x ρ) _ _ (fun b m'' => ?_) m'
                        cases b
                        · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                          exact ihx (fun r => k₁' (r.1, x :: r.2)) (fun r => k₂' (r.1, x :: r.2)) (fun r m''' => by simpa only [pure_bind] using hk' (r.1, x :: r.2) m''') m''
                        · simpa only [↓reduceIte, pure_bind] using hk' (true, mk.eval (.cons x ρ) :: _) m''
    exact go _ k₁ k₂ hk m
  | foldM _ _ z g ih =>
    intro ρ β k₁ k₂ hk m; simp only [reSampC, Comp.eval]
    have go : ∀ xs acc (k₁' k₂' : _ → OracleComp T β), (∀ x m', IsQueryBoundP (k₁' x) q m' ↔ IsQueryBoundP (k₂' x) q m') →
        ∀ m', IsQueryBoundP (foldML (fun x a => (reSampC f g).eval (.cons x (.cons a ρ))) acc xs >>= k₁') q m' ↔
          IsQueryBoundP (foldML (fun x a => g.eval (.cons x (.cons a ρ))) acc xs >>= k₂') q m' := by
      intro xs; induction xs with
      | nil => intro acc _ _ hk' m'; simp only [foldML, pure_bind]; exact hk' acc m'
      | cons x _ ihx => intro acc k₁' k₂' hk' m'; simp only [foldML, bind_assoc]; exact ih (.cons x (.cons acc ρ)) _ _ (fun acc' => ihx acc' k₁' k₂' hk') m'
    exact go _ (z.eval ρ) k₁ k₂ hk m

private theorem isQueryBoundP_eval_reSampC_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hcSupp : ∀ n (u : unifSpec.Range n), u ∈ support (I.fwdU n))
    {q : ι → Prop} [DecidablePred q] (hq0 : ∀ n, (I.fwdU n).IsQueryBoundP q 0)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) (m : ℕ) :
    IsQueryBoundP ((reSampC f c).eval ρ) q m ↔ IsQueryBoundP (c.eval ρ) q m := by
  simpa only [bind_pure] using isQueryBoundP_eval_reSampC_cps f hf hcSupp hq0 c ρ pure pure (fun _ _ => Iff.rfl) m

theorem isQueryBoundP_eval2_reSampR2_iff {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hcSupp : ∀ n (u : unifSpec.Range n), u ∈ support (I.fwdU n))
    {q : ι → Prop} [DecidablePred q] (hq0 : ∀ n, (I.fwdU n).IsQueryBoundP q 0)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (st : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) (m : ℕ) :
    IsQueryBoundP ((reSampR2 f R).eval2 st y fuel dflt) q m ↔ IsQueryBoundP (R.eval2 st y fuel dflt) q m := by
  have hFuel : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (fl : ℕ) (s : R.σ.denote)
      {β : Type} (k₁ k₂ : aOut.denote × R.σ.denote → OracleComp T β),
      (∀ p m', IsQueryBoundP (k₁ p) q m' ↔ IsQueryBoundP (k₂ p) q m') →
      ∀ m', IsQueryBoundP (_root_.ReductionDsl.runFuel (C := Cd) (reSampC f R.handlePost) dflt oa fl s >>= k₁) q m' ↔
        IsQueryBoundP (_root_.ReductionDsl.runFuel (C := Cd) R.handlePost dflt oa fl s >>= k₂) q m' := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure b => intro _ s _ _ _ hk m'; simp only [Computational.Proofs.ReductionDsl.OpQuery.runFuel_pure', pure_bind]; exact hk (b, s) m'
    | query_bind t _ ih =>
      intro fl s _ k₁ k₂ hk m'; rcases t with n | gt
      · rw [Computational.Proofs.ReductionDsl.OpQuery.runFuel_inl', Computational.Proofs.ReductionDsl.OpQuery.runFuel_inl', bind_assoc, bind_assoc]
        dsimp only [reSampI]
        exact ⟨fun h1 => isQueryBoundP_bind_of_zero (hq0 n) fun u _ => (ih u fl s k₁ k₂ hk m').1 (isQueryBoundP_of_bind_of_zero (hq0 n) h1 u (hcSupp n u)),
          fun h2 => isQueryBoundP_bind_of_zero (hq0 n) fun u _ => (ih u fl s k₁ k₂ hk m').2 (isQueryBoundP_of_bind_of_zero (hq0 n) h2 u (hcSupp n u))⟩
      · cases fl with
        | zero => rw [Computational.Proofs.ReductionDsl.OpQuery.runFuel_inr_zero', Computational.Proofs.ReductionDsl.OpQuery.runFuel_inr_zero', pure_bind, pure_bind]; exact hk (dflt, s) m'
        | succ fl =>
          rw [Computational.Proofs.ReductionDsl.OpQuery.runFuel_inr_succ', Computational.Proofs.ReductionDsl.OpQuery.runFuel_inr_succ', bind_assoc, bind_assoc]
          exact isQueryBoundP_eval_reSampC_cps f hf hcSupp hq0 R.handlePost (.cons s (.cons (Cd.qenc gt) .nil)) _ _
            (fun p m'' => ih (Cd.rdec gt p.1) fl p.2 k₁ k₂ hk m'') m'
  rcases st with ⟨b, s⟩ | ⟨gt, _, pv, s, k⟩
  · dsimp only [reSampR2, TwoStageCostedReduction.eval2]; simp only [pure_bind]
    exact isQueryBoundP_eval_reSampC_iff f hf hcSupp hq0 R.finish (.cons s (.cons b (.cons y .nil))) m
  · dsimp only [reSampR2, TwoStageCostedReduction.eval2]
    exact isQueryBoundP_eval_reSampC_cps f hf hcSupp hq0 R.resume (.cons s (.cons pv (.cons y .nil))) _ _
      (fun p m' => hFuel (k (Cd.rdec gt p.1)) fuel p.2 _ _
        (fun p' m'' => isQueryBoundP_eval_reSampC_iff f hf hcSupp hq0 R.finish (.cons p'.2 (.cons p'.1 (.cons y .nil))) m'') m') m

theorem stageOne_reSampR2_deq {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (w : ℕ) (hw0 : 0 < w)
    (R : TwoStageCostedReduction (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) (e2eSessionTargetIface ℓ Pt) G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) :
    stageOneAsProbComp ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R).eval1 Adv x fuel dflt) =ᵈ
      stageOneAsProbComp (R.eval1 Adv x fuel dflt) := by
  refine (eval1_reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (atomicSampR_deq w hw0) R Adv x fuel dflt).probComp _ fun _ => ?_
  dsimp only [e2eSessionTargetIface]; simp only [ProbComp.uniformFin_def]; exact EvalDistEq.refl _

theorem support_stageOne_reSampR2 {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (w : ℕ) (hw0 : 0 < w)
    (R : TwoStageCostedReduction (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) (e2eSessionTargetIface ℓ Pt) G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) :
    support (stageOneAsProbComp ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R).eval1 Adv x fuel dflt)) =
      support (stageOneAsProbComp (R.eval1 Adv x fuel dflt)) :=
  support_eq_of_evalDistEq (stageOne_reSampR2_deq w hw0 R Adv x fuel dflt)

end ReSampTransfer

/-! ## 5. `ExtraPureMFTblOK`, `stageOneModelImpl`, and `MP.sim` evaluation bridges -/

section CompiledPrefix

@[expose] def ExtraPureMFTblOK {Pt : Type} [BitCodec Pt] (ℓ w : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) : Prop :=
  extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) 35 ∧ ∀ o, compUncoveredOp o = true → extraTbl.Covers o

@[expose] def stageOneModelImpl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) : QueryImpl (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) ProbComp :=
  (QueryImpl.ofLift unifSpec ProbComp + (fun q => pure (bhModelSmDefault q) : QueryImpl (SessG ℓ) ProbComp)) ∘ₛ MP.sim (SessG ℓ)

theorem simulateQ_liftPureRed2_eval1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R₀ : TwoStageCostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) :
    simulateQ (MP.sim W) ((liftPureRed2 MP R₀).eval1 Adv x fuel dflt) = R₀.eval1 Adv x fuel dflt :=
  (congrArg (simulateQ (MP.sim W)) (pureifyRed2_eval1 _ (red2Ops_isPure_liftRestRed2 MP R₀) Adv x fuel dflt)).trans
    ((congrArg (simulateQ (MP.sim W)) (inlRed2_eval1 (Rt := e2eRest ℓ Pt W) _ Adv x fuel dflt)).trans
      (simulateQ_liftRed2_eval1 (sim_ansOK_raw W MP I) R₀ Adv x fuel dflt))

theorem simulateQ_liftPureRed2_eval2 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R₀ : TwoStageCostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R₀.π.denote R₀.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ) (dflt : aOut.denote) :
    simulateQ (MP.sim W) ((liftPureRed2 MP R₀).eval2 m y fuel dflt) = R₀.eval2 m y fuel dflt :=
  (congrArg (simulateQ (MP.sim W)) (pureifyRed2_eval2 _ (red2Ops_isPure_liftRestRed2 MP R₀) m y fuel dflt)).trans
    ((congrArg (simulateQ (MP.sim W)) (inlRed2_eval2 (Rt := e2eRest ℓ Pt W)
      (liftRed2 I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) R₀) m y fuel dflt)).trans
      (simulateQ_liftRed2_eval2 (sim_ansOK_raw W MP I) R₀ m y fuel dflt))

end CompiledPrefix

end Computational.Proofs.WordRAM.Form1.Composition.Inst2
