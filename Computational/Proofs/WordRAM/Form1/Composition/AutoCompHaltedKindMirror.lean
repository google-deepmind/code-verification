/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`ExprOps` in exported signature)
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
-- proof-setup: allow-public-import (`kindDrvShp`, `codecShp`, `aExpr`, `mirrorClampedBodyE` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# Consolidated Mirror Shape & SOKD Certificates (`AutoCompHaltedKindMirror`)

Untrusted, proofs only (`std3`). Consolidated internal support module.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindMirror

open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy liftE2EExpr liftLet1E
  mirrorClampedBodyE mirrorClampedE sessHTy)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp aExpr envSat_cons
  envSat_get sat_max_left sat_max_right sat_mono)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (exprOps_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (baseCap codecShp
  sat_keyIndQ_of_encode_le sat_keyIndR_of_encode_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (exprFitsW_pureifyExpr
  exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KindReach
  ghostSnapWFW_mono kindDrvShp kindDrvShp_le kindSessHShp_le kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.ReductionDsl (Env Expr Ops Sig Ty Var atomicE2EOps atomicPureOps atomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)

local macro "mir_unfold" : tactic => `(tactic| simp only [mirrorClampedBodyE, Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE, Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseMirrorE, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqInitSend?, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitPrin?, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsGenSPK?, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsGenOPK?, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateOPK?, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK?, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptOPK?, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsCorruptIK?, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsRevealSpkSk?, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR4, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR6, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR7, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR8, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR9, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR10, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR11, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR12, Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsInitPrinResp?, Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsPkResp?, Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsBundleResp?, Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsHdrResp?, Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsAcceptFreshResp?, Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsDrKeyResp?, Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsCorrResp?, Computational.Proofs.E2E.Dsl.E2EStateRepr.krAsSpkSkResp?, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR2, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR4, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR6, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR7, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR8, Computational.Proofs.E2E.Dsl.E2EStateRepr.krR9, Computational.Proofs.E2E.Dsl.E2EStateRepr.sumLeft?, Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?, Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?, Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?, Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvRevSpks, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndSpkB, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndPqB,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, _root_.ReductionDsl.Expr.v0, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    liftE2EExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar])

section S_MirrorShp

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
  {C : _root_.CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}

-- Deep unfolded body: walker `simp` needs 2x default recursion depth (no heartbeat raise).
set_option maxRecDepth 1024 in
/-- Field `prins` of `mirBody_le` (split per field to stay within default heartbeats). -/
theorem mirBody_le_prins (S : Setup) (b : QueryBudget) (w nIO nInst k : ℕ) (H : OpHooks _) :
    Shp.Le _ ((aExpr w H
      (.cons ((kindDrvShp S ℓ nIO nInst k (Pt := Pt)), (codecShp (nIO + 2 ^ 12) _, codecShp (2 ^ 17) _)) .nil)
      (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE S b))).1).1.1 (kindDrvShp S ℓ nIO nInst (k+1) (Pt := Pt)).1.1 := by
  mir_unfold
  simp only [aExpr, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ]
  simp only [kindDrvShp, Shp.Le, Shp.max, kindUniformShp, codecShp, baseCap, Shp.zero, max_le_iff]
  all_goals norm_num

-- Deep unfolded body: walker `simp` needs 2x default recursion depth (no heartbeat raise).
set_option maxRecDepth 1024 in
/-- Field `bundles` of `mirBody_le` (split per field to stay within default heartbeats). -/
theorem mirBody_le_bundles (S : Setup) (b : QueryBudget) (w nIO nInst k : ℕ) (H : OpHooks _) :
    Shp.Le _ ((aExpr w H
      (.cons ((kindDrvShp S ℓ nIO nInst k (Pt := Pt)), (codecShp (nIO + 2 ^ 12) _, codecShp (2 ^ 17) _)) .nil)
      (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE S b))).1).1.2.1 (kindDrvShp S ℓ nIO nInst (k+1) (Pt := Pt)).1.2.1 := by
  mir_unfold
  simp only [aExpr, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ]
  simp only [kindDrvShp, Shp.Le, Shp.max, kindUniformShp, codecShp, baseCap, Shp.zero, max_le_iff]
  all_goals norm_num

-- Deep unfolded body: walker `simp` needs 2x default recursion depth (no heartbeat raise).
set_option maxRecDepth 1024 in
/-- Field `opks` of `mirBody_le` (split per field to stay within default heartbeats). -/
theorem mirBody_le_opks (S : Setup) (b : QueryBudget) (w nIO nInst k : ℕ) (H : OpHooks _) :
    Shp.Le _ ((aExpr w H
      (.cons ((kindDrvShp S ℓ nIO nInst k (Pt := Pt)), (codecShp (nIO + 2 ^ 12) _, codecShp (2 ^ 17) _)) .nil)
      (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE S b))).1).1.2.2.1 (kindDrvShp S ℓ nIO nInst (k+1) (Pt := Pt)).1.2.2.1 := by
  mir_unfold
  simp only [aExpr, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ]
  simp only [kindDrvShp, Shp.Le, Shp.max, kindUniformShp, codecShp, baseCap, Shp.zero, max_le_iff]
  all_goals norm_num

-- Deep unfolded body: walker `simp` needs 2x default recursion depth (no heartbeat raise).
set_option maxRecDepth 1024 in
/-- Field `sends` of `mirBody_le` (split per field to stay within default heartbeats). -/
theorem mirBody_le_sends (S : Setup) (b : QueryBudget) (w nIO nInst k : ℕ) (H : OpHooks _) :
    Shp.Le _ ((aExpr w H
      (.cons ((kindDrvShp S ℓ nIO nInst k (Pt := Pt)), (codecShp (nIO + 2 ^ 12) _, codecShp (2 ^ 17) _)) .nil)
      (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE S b))).1).1.2.2.2 (kindDrvShp S ℓ nIO nInst (k+1) (Pt := Pt)).1.2.2.2 := by
  mir_unfold
  simp only [aExpr, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ]
  simp only [kindDrvShp, Shp.Le, Shp.max, kindUniformShp, codecShp, baseCap, Shp.zero, max_le_iff]
  all_goals norm_num
  all_goals omega

-- Deep unfolded body: walker `simp` needs 2x default recursion depth (no heartbeat raise).
set_option maxRecDepth 1024 in
/-- Field `rest` of `mirBody_le` (split per field to stay within default heartbeats). -/
theorem mirBody_le_rest (S : Setup) (b : QueryBudget) (w nIO nInst k : ℕ) (H : OpHooks _) :
    Shp.Le _ ((aExpr w H
      (.cons ((kindDrvShp S ℓ nIO nInst k (Pt := Pt)), (codecShp (nIO + 2 ^ 12) _, codecShp (2 ^ 17) _)) .nil)
      (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE S b))).1).2 (kindDrvShp S ℓ nIO nInst (k+1) (Pt := Pt)).2 := by
  mir_unfold
  simp only [aExpr, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ]
  simp only [kindDrvShp, Shp.Le, Shp.max, kindUniformShp, codecShp, baseCap, Shp.zero, max_le_iff]
  all_goals norm_num

/-- Walker output shape of the closed mirror body is within `kindDrvShp (k + 1)`. -/
theorem mirBody_le (S : Setup) (b : QueryBudget) (w nIO nInst k : ℕ) (H : OpHooks _) :
    Shp.Le (drvTy S ℓ Pt)
      (aExpr w H
      (.cons ((kindDrvShp S ℓ nIO nInst k (Pt := Pt)), (codecShp (nIO + 2 ^ 12) _, codecShp (2 ^ 17) _)) .nil)
      (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE S b))).1 (kindDrvShp S ℓ nIO nInst (k+1) (Pt := Pt)) :=
  ⟨⟨mirBody_le_prins S b w nIO nInst k H, mirBody_le_bundles S b w nIO nInst k H,
    mirBody_le_opks S b w nIO nInst k H, mirBody_le_sends S b w nIO nInst k H⟩,
   mirBody_le_rest S b w nIO nInst k H⟩

end S_MirrorShp

section S_MirrorOk

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
  {C : _root_.CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}

/-- The closed lifted mirror body is op-free. -/
theorem mirBody_noOps (S : Setup) (b : QueryBudget) :
    ExprOps (fun _ => False)
      (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE (ℓ := ℓ) S b)) := by
  mir_unfold
  simp only [ExprOps, and_self]

-- Deep unfolded body: walker `simp` needs 2x default recursion depth (no heartbeat raise).
set_option maxRecDepth 1024 in
/-- Walker ok-condition on the closed body (any hooks): only the list-length bound `k + 1` and the
two clamp constants must fit the word. -/
theorem mirBody_ok (S : Setup) (b : QueryBudget) (w nIO nInst k Nq Nr : ℕ) (H : OpHooks _)
    (hk : Fits w (k + 1)) (hs : Fits w (min b.q_total S.N_spk_tot))
    (ho : Fits w (min b.q_total S.N_opk_tot)) :
    (aExpr w H
      (.cons ((kindDrvShp S ℓ nIO nInst k (Pt := Pt)), (codecShp Nq _, codecShp Nr _)) .nil)
      (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE (ℓ := ℓ) S b))).2 := by
  mir_unfold
  simp only [aExpr,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ, kindDrvShp, kindUniformShp,
    codecShp, baseCap, Computational.Proofs.WordRAM.Compile.NatRange.Shp.zero, true_and, and_true,
    and_self]
  exact ⟨hk, hs, ho⟩

/-- The mirror leaves the tail of the driver state (`insts`, `instMeta`, `kiSt`, flags) untouched. -/
theorem mirBody_eval_rest (S : Setup) (b : QueryBudget) :
    ∀ ρ1, ((liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (mirrorClampedBodyE (ℓ := ℓ) S b)).eval ρ1).2.2.2 = (ρ1.get .zero).1.2.2.2 := by
  intro ρ1
  simp only [mirrorClampedBodyE, Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet, liftE2EExpr, _root_.ReductionDsl.Expr.eval]
  rfl

end S_MirrorOk

section S_MirrorSOKD

/-! ## §1. Abstract walker soundness for op-free expressions (any hooks) -/

section NoOpsWalk

variable {S₀ : Sig} {O : Ops S₀}

private theorem mem_take'' {α : Type} {K : Nat} {l : List α} {x : α} (h : x ∈ l.take K) : x ∈ l :=
  List.mem_of_mem_take h

/-- `aExpr_sound` for op-free expressions, with ARBITRARY (possibly unsound) hooks. -/
theorem aExpr_sound_noOps (w : Nat) (enc : (b : S₀.Base) → S₀.den b → List Bool) (H : OpHooks O) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t), ExprOps (fun _ => False) e →
      ∀ (ε : AEnv Γ) (ρ : Env Γ), EnvSat enc ε ρ →
      (aExpr w H ε e).2 → exprFitsW w enc e ρ ∧ Sat enc t (aExpr w H ε e).1 (e.eval ρ) := by
  intro Γ t e
  induction e with
  | var v => intro _ ε ρ hρ _; exact ⟨trivial, envSat_get enc ε ρ v hρ⟩
  | unit => intro _ _ _ _ _; exact ⟨trivial, trivial⟩
  | bool _ => intro _ _ _ _ _; exact ⟨trivial, trivial⟩
  | nat n => intro _ _ _ _ hok; exact ⟨hok, Nat.le_refl n⟩
  | add a b iha ihb =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0.1 ε ρ hρ hok.1
    obtain ⟨fb, sb⟩ := ihb h0.2 ε ρ hρ hok.2.1
    have hle : a.eval ρ + b.eval ρ ≤ (show Nat from (aExpr w H ε a).1) +
        (show Nat from (aExpr w H ε b).1) := Nat.add_le_add sa sb
    exact ⟨⟨fa, fb, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle⟩
  | sub a b iha ihb =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0.1 ε ρ hρ hok.1
    obtain ⟨fb, _⟩ := ihb h0.2 ε ρ hρ hok.2
    exact ⟨⟨fa, fb⟩, Nat.le_trans (Nat.sub_le _ _) sa⟩
  | mulK k a iha =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0 ε ρ hρ hok.2.1
    have hle : k * a.eval ρ ≤ k * (show Nat from (aExpr w H ε a).1) := Nat.mul_le_mul_left k sa
    exact ⟨⟨hok.1, fa, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle⟩
  | divK k a iha =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0 ε ρ hρ hok.2
    exact ⟨⟨hok.1, fa⟩, Nat.le_trans (Nat.div_le_self _ _) sa⟩
  | modK k a iha =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0 ε ρ hρ hok.2
    exact ⟨⟨hok.1, fa⟩, Nat.le_trans (Nat.mod_le _ _) sa⟩
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
    intro h0 ε ρ hρ hok
    exact ⟨⟨(iha h0.1 ε ρ hρ hok.1).1, (ihb h0.2 ε ρ hρ hok.2).1⟩, trivial⟩
  | not a iha =>
    intro h0 ε ρ hρ hok
    exact ⟨(iha h0 ε ρ hρ hok).1, trivial⟩
  | ite c a b ihc iha ihb =>
    intro h0 ε ρ hρ hok
    obtain ⟨fc, _⟩ := ihc h0.1 ε ρ hρ hok.1
    obtain ⟨fa, sa⟩ := iha h0.2.1 ε ρ hρ hok.2.1
    obtain ⟨fb, sb⟩ := ihb h0.2.2 ε ρ hρ hok.2.2
    refine ⟨⟨fc, ?_⟩, ?_⟩
    · split <;> assumption
    · simp only [Expr.eval]
      split
      · exact sat_max_left enc _ _ _ _ sa
      · exact sat_max_right enc _ _ _ _ sb
  | pair a b iha ihb =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0.1 ε ρ hρ hok.1
    obtain ⟨fb, sb⟩ := ihb h0.2 ε ρ hρ hok.2
    exact ⟨⟨fa, fb⟩, sa, sb⟩
  | fst a iha =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0 ε ρ hρ hok
    exact ⟨fa, sa.1⟩
  | snd a iha =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0 ε ρ hρ hok
    exact ⟨fa, sa.2⟩
  | inl a iha =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0 ε ρ hρ hok
    exact ⟨fa, sa⟩
  | inr a iha =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0 ε ρ hρ hok
    exact ⟨fa, sa⟩
  | none => intro _ _ _ _ _; exact ⟨trivial, trivial⟩
  | some a iha =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0 ε ρ hρ hok
    exact ⟨fa, sa⟩
  | caseOpt e n s ihe ihn ihs =>
    intro h0 ε ρ hρ hok
    obtain ⟨fe, se⟩ := ihe h0.1 ε ρ hρ hok.1
    refine ⟨⟨fe, ?_⟩, ?_⟩ <;> (try simp only [Expr.eval]) <;> rcases hx : e.eval ρ with _ | x
    · exact (ihn h0.2.1 ε ρ hρ hok.2.1).1
    · rw [hx] at se
      exact (ihs h0.2.2 (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ) hok.2.2).1
    · exact sat_max_left enc _ _ _ _ (ihn h0.2.1 ε ρ hρ hok.2.1).2
    · rw [hx] at se
      exact sat_max_right enc _ _ _ _
        (ihs h0.2.2 (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ) hok.2.2).2
  | caseSum e l r ihe ihl ihr =>
    intro h0 ε ρ hρ hok
    obtain ⟨fe, se⟩ := ihe h0.1 ε ρ hρ hok.1
    refine ⟨⟨fe, ?_⟩, ?_⟩ <;> (try simp only [Expr.eval]) <;> rcases hx : e.eval ρ with x | x
    · rw [hx] at se
      exact (ihl h0.2.1 (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ) hok.2.1).1
    · rw [hx] at se
      exact (ihr h0.2.2 (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ) hok.2.2).1
    · rw [hx] at se
      exact sat_max_left enc _ _ _ _
        (ihl h0.2.1 (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ) hok.2.1).2
    · rw [hx] at se
      exact sat_max_right enc _ _ _ _
        (ihr h0.2.2 (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ) hok.2.2).2
  | letE e b ihe ihb =>
    intro h0 ε ρ hρ hok
    obtain ⟨fe, se⟩ := ihe h0.1 ε ρ hρ hok.1
    obtain ⟨fb, sb⟩ := ihb h0.2 (.cons _ ε) (.cons _ ρ) (envSat_cons enc se hρ) hok.2
    exact ⟨⟨fe, fb⟩, sb⟩
  | op o a _ => intro h0; exact h0.1.elim
  | nil => intro _ _ _ _ _; exact ⟨trivial, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
  | cons x l ihx ihl =>
    intro h0 ε ρ hρ hok
    obtain ⟨fx, sx⟩ := ihx h0.1 ε ρ hρ hok.1
    obtain ⟨fl, sl⟩ := ihl h0.2 ε ρ hρ hok.2.1
    refine ⟨⟨fx, fl, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl.1 1) hok.2.2⟩,
      Nat.add_le_add_right sl.1 1, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact sat_max_left enc _ _ _ _ sx
    · exact sat_max_right enc _ _ _ _ (sl.2 y hy)
  | len l ihl =>
    intro h0 ε ρ hρ hok
    obtain ⟨fl, sl⟩ := ihl h0 ε ρ hρ hok
    exact ⟨fl, sl.1⟩
  | take n l ihn ihl =>
    intro h0 ε ρ hρ hok
    obtain ⟨fn, sn⟩ := ihn h0.1 ε ρ hρ hok.1
    obtain ⟨fl, sl⟩ := ihl h0.2 ε ρ hρ hok.2
    refine ⟨⟨fn, fl⟩, ?_, fun y hy => sl.2 y (mem_take'' hy)⟩
    simp only [Expr.eval, List.length_take]
    have h1 : n.eval ρ ≤ (show Nat from (aExpr w H ε n).1) := sn
    exact min_le_min h1 sl.1
  | appendL K a b iha ihb =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0.1 ε ρ hρ hok.2.1
    obtain ⟨fb, sb⟩ := ihb h0.2 ε ρ hρ hok.2.2
    refine ⟨⟨hok.1, fa, fb⟩, ?_, fun y hy => ?_⟩
    · simp only [Expr.eval, List.length_take, List.length_append]
      exact min_le_min (Nat.le_refl K) (Nat.add_le_add sa.1 sb.1)
    · rcases List.mem_append.1 (mem_take'' hy) with hy | hy
      · exact sat_max_left enc _ _ _ _ (sa.2 y hy)
      · exact sat_max_right enc _ _ _ _ (sb.2 y hy)
  | findB K l p ihl ihp =>
    intro h0 ε ρ hρ hok
    obtain ⟨fl, sl⟩ := ihl h0.1 ε ρ hρ hok.2.1
    refine ⟨⟨hok.1, fl, fun x hx => (ihp h0.2 (.cons _ ε) (.cons x ρ)
      (envSat_cons enc (sl.2 x (mem_take'' hx)) hρ) hok.2.2).1⟩, ?_⟩
    simp only [Expr.eval]
    rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
    · trivial
    · exact sl.2 v (mem_take'' (List.mem_of_find?_eq_some hf))
  | anyB K l p ihl ihp =>
    intro h0 ε ρ hρ hok
    obtain ⟨fl, sl⟩ := ihl h0.1 ε ρ hρ hok.2.1
    exact ⟨⟨hok.1, fl, fun x hx => (ihp h0.2 (.cons _ ε) (.cons x ρ)
      (envSat_cons enc (sl.2 x (mem_take'' hx)) hρ) hok.2.2).1⟩, trivial⟩
  | mapB K l f ihl ihf =>
    intro h0 ε ρ hρ hok
    obtain ⟨fl, sl⟩ := ihl h0.1 ε ρ hρ hok.2.1
    have hf : ∀ x ∈ (l.eval ρ).take K, exprFitsW w enc f (.cons x ρ) ∧
        Sat enc _ (aExpr w H (.cons (aExpr w H ε l).1.2 ε) f).1 (f.eval (.cons x ρ)) :=
      fun x hx => ihf h0.2 (.cons _ ε) (.cons x ρ)
        (envSat_cons enc (sl.2 x (mem_take'' hx)) hρ) hok.2.2
    refine ⟨⟨hok.1, fl, fun x hx => (hf x hx).1⟩, ?_, fun y hy => ?_⟩
    · simp only [Expr.eval, List.length_map, List.length_take]
      exact min_le_min (Nat.le_refl K) sl.1
    · simp only [Expr.eval, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (hf x hx).2
  | foldrB K l z f ihl ihz ihf =>
    intro h0 ε ρ hρ hok
    obtain ⟨fl, sl⟩ := ihl h0.1 ε ρ hρ hok.2.1
    obtain ⟨fz, sz⟩ := ihz h0.2.1 ε ρ hρ hok.2.2.1
    obtain ⟨sh, _, h0', hb, hout, _, _⟩ :=
      Computational.Proofs.WordRAM.Compile.NatRange.loop_family _ _ _ _ _ hok.2.2.2
    have hstep : ∀ j x acc, j < min K (aExpr w H ε l).1.1 → x ∈ (l.eval ρ).take K →
        Sat enc _ (sh j) acc → exprFitsW w enc f (.cons x (.cons acc ρ)) ∧
          Sat enc _ (sh (j + 1)) (f.eval (.cons x (.cons acc ρ))) := by
      intro j x acc hj hx hacc
      obtain ⟨ff, sf⟩ := ihf h0.2.2 (.cons _ (.cons _ ε)) (.cons x (.cons acc ρ))
        (envSat_cons enc (sl.2 x (mem_take'' hx)) (envSat_cons enc hacc hρ)) (hb j hj).1
      exact ⟨ff, sat_mono enc _ _ _ _ (hb j hj).2 sf⟩
    have hfold := Computational.Proofs.WordRAM.Compile.NatRange.foldr_idx
      (fun j b => Sat enc _ (sh j) b) (fun x => x ∈ (l.eval ρ).take K)
      (fun y acc => f.eval (.cons y (.cons acc ρ))) (min K (aExpr w H ε l).1.1) (z.eval ρ)
      (sat_mono enc _ _ _ _ h0' sz) (fun j x b hj hx hb' => (hstep j x b hj hx hb').2)
    have hlen : ((l.eval ρ).take K).length ≤ min K (aExpr w H ε l).1.1 := by
      rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
    refine ⟨⟨hok.1, fl, fz, fun j x hx => ?_⟩,
      sat_mono enc _ _ _ _ (hout _ hlen) (hfold _ (fun y hy => hy) hlen)⟩
    have hxm : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hx
    have hjl : j < ((l.eval ρ).take K).length := by
      rcases Nat.lt_or_ge j ((l.eval ρ).take K).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hx; cases hx
    have hdl : (((l.eval ρ).take K).drop (j + 1)).length < min K (aExpr w H ε l).1.1 := by
      rw [List.length_drop]; omega
    exact (hstep _ x _ hdl hxm (hfold _ (fun y hy => List.mem_of_mem_drop hy)
      (Nat.le_of_lt hdl))).1
  | tconst a iha =>
    intro h0 ε ρ hρ hok
    obtain ⟨fa, sa⟩ := iha h0 ε ρ hρ hok
    exact ⟨fa, fun _ => sa⟩
  | tget m i ihm ihi =>
    intro h0 ε ρ hρ hok
    obtain ⟨fm, sm⟩ := ihm h0.1 ε ρ hρ hok.1
    exact ⟨⟨fm, (ihi h0.2 ε ρ hρ hok.2).1⟩, sm _⟩
  | tset m i a ihm ihi iha =>
    intro h0 ε ρ hρ hok
    obtain ⟨fm, sm⟩ := ihm h0.1 ε ρ hρ hok.1
    obtain ⟨fa, sa⟩ := iha h0.2.2 ε ρ hρ hok.2.2
    refine ⟨⟨fm, (ihi h0.2.1 ε ρ hρ hok.2.1).1, fa⟩, fun j => ?_⟩
    simp only [Expr.eval]
    split
    · exact sat_max_right enc _ _ _ _ sa
    · exact sat_max_left enc _ _ _ _ (sm j)

end NoOpsWalk

section MirrorWalk

/-- Trivial hooks (never consulted: the body is op-free). -/
@[expose] def zeroHooks {S₀ : Sig} (O : Ops S₀) : OpHooks O :=
  ⟨fun o _ => Computational.Proofs.WordRAM.Compile.NatRange.Shp.zero (O.cod o), fun _ _ => 0⟩

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {P : SignalPqxdh.Primitives}
  {C : _root_.CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}

/-- Soundness core on the closed body: fits, and the output state satisfies `kindDrvShp (k + 1)`. -/
theorem mirBody_sound (S : Setup) (hS : SignalPqxdh.SetupFits32 S) (b : QueryBudget) (w nIO nInst k : ℕ)
    (hk : Fits w (k + 1)) (hs : Fits w (min b.q_total S.N_spk_tot))
    (ho : Fits w (min b.q_total S.N_opk_tot)) :
    ∀ ρ1, Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k) (ρ1.get .zero).1 →
      (BitCodec.encode (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt)
        (ρ1.get .zero).2.1)).length ≤ nIO →
      (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := Pt)
        (ρ1.get .zero).2.2)).length ≤ 2 ^ 17 →
      exprFitsW w (aEnc ℓ Pt)
        (liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (mirrorClampedBodyE (ℓ := ℓ) S b)) ρ1 ∧
      Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst (k + 1))
        ((liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (mirrorClampedBodyE (ℓ := ℓ) S b)).eval ρ1) := by
  intro ρ1 h1 hq hr
  rcases ρ1 with _ | ⟨x, ρ0⟩
  cases ρ0
  have henv : EnvSat (aEnc ℓ Pt)
      (.cons ((kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        (codecShp (nIO + 2 ^ 12) _, codecShp (2 ^ 17) _)) .nil) (Env.cons x Env.nil) :=
    ⟨⟨h1, sat_keyIndQ_of_encode_le hS (Nat.le_add_left _ _) _ (hq.trans (Nat.le_add_right _ _)),
      sat_keyIndR_of_encode_le (Nat.pow_le_pow_right (by decide) (by decide)) _ hr⟩, trivial⟩
  obtain ⟨hf, hsat⟩ := aExpr_sound_noOps w (aEnc ℓ Pt) (zeroHooks _) _
    (mirBody_noOps (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) S b)
    _ _ henv (mirBody_ok (P := P) (C := C) (K := K) (decT := decT) (encT := encT) S b w nIO nInst k (nIO + 2 ^ 12) (2 ^ 17)
      (zeroHooks _) hk hs ho)
  exact ⟨hf, sat_mono (aEnc ℓ Pt) _ _ _ _
    (mirBody_le
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT) S b w nIO nInst k (zeroHooks _)) hsat⟩

/-- **`mirror` certificate (`#66`).** -/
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
        (BitCodec.encode (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ .zero)))).length ≤ nIO ∧
        (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get .zero))).length ≤ 2 ^ 17)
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
  -- the closed-body facts at the current state
  have hcore : ∀ ρ : Env (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
        _root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
        .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0),
      m < qTot →
      KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ .zero)))) →
      (BitCodec.encode (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ .zero)))).length ≤ nIO →
      (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get .zero))).length ≤ 2 ^ 17 →
      exprFitsW w (aEnc ℓ Pt)
        (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
          (encT := MP.sp.encT) (mirrorClampedBodyE (ℓ := ℓ) S b))
        (Env.cons ((ρ.get (.succ (.succ (.succ .zero)))).1, (ρ.get (.succ .zero), ρ.get .zero))
          Env.nil) ∧
      Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
        (kindDrvShp S ℓ nIO (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (qTot - m))
        ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
          (encT := MP.sp.encT) (mirrorClampedBodyE (ℓ := ℓ) S b)).eval
          (Env.cons ((ρ.get (.succ (.succ (.succ .zero)))).1, (ρ.get (.succ .zero), ρ.get .zero))
            Env.nil)) := by
    intro ρ hm hR hq hr
    have hk : qTot - m = qTot - (m + 1) + 1 := by omega
    rw [hk]
    exact mirBody_sound S hS b w nIO _ (qTot - (m + 1))
      (lt_of_le_of_lt (by omega) hFq) hFs hFo _ hR.2.1 hq hr
  refine KEOK.pure _ hpure (fun ρ hP _ => ?_) (fun ρ hP _ => ?_) (fun ρ _ _ => ?_)
  · -- static fits
    obtain ⟨hm, hR, hq, hr⟩ := hP
    rw [exprFitsW_pureifyExpr]
    simp only [mirrorClampedE, liftLet1E, Expr.wkTop1, exprFitsW]
    refine ⟨by simp [Expr.v0, Expr.v1, Expr.v3, exprFitsW], ?_⟩
    refine (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.exprFitsW_renameM w _ _ _
      (Env.cons ((ρ.get (.succ (.succ (.succ .zero)))).1, (ρ.get (.succ .zero), ρ.get .zero))
        Env.nil) _ (fun _ v => by cases v with | zero => rfl | succ v => nomatch v)).2 ?_
    exact (hcore ρ hm hR hq hr).1
  · -- post-state
    obtain ⟨hm, hR, hq, hr⟩ := hP
    have hev : (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b (.fst .v3) .v1 .v0).eval ρ =
        (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
          (encT := MP.sp.encT) (mirrorClampedBodyE (ℓ := ℓ) S b)).eval
          (Env.cons ((ρ.get (.succ (.succ (.succ .zero)))).1, (ρ.get (.succ .zero), ρ.get .zero))
            Env.nil) := by
      simp only [mirrorClampedE, liftLet1E, Expr.eval]
      exact Expr.wkTop1_eval _ _ _
    rw [hev]
    have hrest := mirBody_eval_rest (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) S b
      (Env.cons ((ρ.get (.succ (.succ (.succ .zero)))).1, (ρ.get (.succ .zero), ρ.get .zero))
        Env.nil)
    obtain ⟨hm1, _, hgs, hsh, htr⟩ := hR
    have hk : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
    refine ⟨by omega, (hcore ρ hm ⟨hm1, ‹_›, hgs, hsh, htr⟩ hq hr).2, ?_, ?_, htr⟩
    · intro d hd gs hgs0
      have hd' : d ∈ (ρ.get (.succ (.succ (.succ .zero)))).1.2.2.2.1 := by
        rw [hrest] at hd; exact hd
      exact ⟨ghostSnapWFW_mono hk (hgs d hd' gs hgs0).1, ghostSnapWFW_mono hk (hgs d hd' gs hgs0).2⟩
    · exact sat_mono (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) _ _ _
        ⟨min_le_min_left _ hk, kindSessHShp_le ℓ hk⟩ hsh
  · -- dynamic work is zero
    rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0')]
    exact Nat.zero_le B

end MirrorWalk

end S_MirrorSOKD

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindMirror
