/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `DlGateOK`, `ArmShpIn` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmKCOK
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Deliver-arm post leaves (`HaltedKindDlPostKEOK`, #66 GENERIC-KOK H3b)

Untrusted, proofs only. The two atomic leaves of `haltedDrDlArmC` outside the lifted core:
`findRevHonestWireIdxAtomicE` (pure, one dynamic `bytesEq` per honest-wire entry) and
`kemOnDeliverPostAtomicE` (one tabled `spqrBraidRecv`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty Var atomicSig atomicE2EOps atomicPureOps B)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp aExpr aExpr_sound)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureGateHooks
  compPureGateHooks_sound)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (shpOf sat_shpOf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindSessHShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy findRevHonestWireIdxAtomicE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK (DlGateOK dlCBw
  loopX_le_of_mem blobEq_rec_le_w)

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- Atomic dependent-`ε` pure walker with a dynamic work bound (atomic analogue of
`keok_liftPure_aExpr_dyn`). -/
theorem keok_pure_aExpr_dyn (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt))
    (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (ε : Env Γ → AEnv Γ)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hpure : ExprOps IsPureE2EOp e)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (pureifyExpr e hpure)).2)
    (hdyn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork (rkPureOpW ℓ Pt w) (pureifyExpr e hpure) ρ ≤ B)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have hHg := compPureGateHooks_sound w L G Nb K H hH
  exact KEOK.pure e hpure
    (fun ρ hp hρ => (aExpr_sound w (aEnc ℓ Pt) _ hHg (pureifyExpr e hpure) (ε ρ) ρ
      (henv ρ hp hρ) (hok ρ hp hρ)).1)
    hpost hdyn

omit [DecidableEq Pt] [Zero Pt] in
/-- `foldrX` with a per-member step bound. -/
theorem foldrX_le_of_mem {α β : Type} (f : α → β → β) (g : α → β → ℕ) (c : ℕ) :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, ∀ acc, g x acc ≤ c) →
      Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX f g xs z ≤ xs.length * c
  | [], _, _ => Nat.zero_le _
  | x :: xs, z, h => by
      have ih := foldrX_le_of_mem f g c xs z (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hx := h x (by simp) (xs.foldr f z)
      simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX, List.length_cons,
        Nat.succ_mul]
      omega

/-- **`findRev` gate fit**: the honest-wire entry slot `(2ℓ+130000, 9(2ℓ+130000)+1)` against a
`≤ Wc`-bit deliver blob, at gate cap `2ℓ+2^22`, from the same headline width premise as
`dlGateOK_of_fits`. -/
theorem frGate_of_fits (w Wc : ℕ) (c : (atomicSig ℓ Pt).den (.bytes 32)) (hc : bLen ℓ Pt c ≤ Wc)
    (hF : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23))) :
    Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      ((Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
          ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1),
            (_root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) +
        2 ^ w * Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureCallExc
          (2 * ℓ + 2 ^ 22) 0 3839 0 (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
          (.bytesEq 32 32)
          ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1),
            (_root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) + 1)) := by
  have hexc : Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureCallExc
      (2 * ℓ + 2 ^ 22) 0 3839 0 (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
      (.bytesEq 32 32)
      ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1),
        (_root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) = 0 := by
    simp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureCallExc,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessExcB]
    omega
  have hio : (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt).opIo
        (.bytesEq 32 32)
        ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1),
          (_root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) ≤
      2 * (2 * ℓ + 130000) + 2 * _root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c + 4 := by
    simp only [Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.fitB,
      _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
      _root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.Ty.ioCap,
      _root_.ReductionDsl.B, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap, ite_self, PNat.val_ofNat]
    omega
  have hl := Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length ℓ Pt 32 c
  have hblk : _root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c = (c.length + 32 - 1) / 32 :=
    rfl
  simp only [bLen] at hc
  rw [hexc, Nat.mul_zero, Nat.add_zero]
  unfold Fits at hF ⊢
  refine Nat.lt_of_le_of_lt ?_ hF
  simp only [Computational.Proofs.WordRAM.Compile.Interface.opFitsK]
  apply Nat.mul_le_mul_left
  omega

/-- The deliver-arm triple `(gs, (sh, (q, c)))`. -/
abbrev dlTripT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (B 32)))

/-- Abstract env of the one-slot `findRev` frame. -/
@[expose] def frEps (k : ℕ) (ρ : Env [dlTripT ℓ Pt]) : AEnv [dlTripT ℓ Pt] :=
  .cons (gsShpK ℓ Pt k, (kindSessHShp ℓ k, shpOf (aEnc ℓ Pt) _ (envHd ρ).2.2)) .nil

/-- Pre of the one-slot `findRev` frame. -/
@[expose] def FrPre (k Wc : ℕ) (ρ : Env [dlTripT ℓ Pt]) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd ρ).1 ∧
    Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) (envHd ρ).2.1 ∧ ShTrackWF ℓ (envHd ρ).2.1 ∧
    bLen ℓ Pt (envHd ρ).2.2.2 ≤ Wc

theorem findRev_min_keok (k q Wc : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33))
    (hF : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23))) :
    KEOK S ℓ w cap MP hWin qc Q_dom (FrPre k Wc)
      (findRevHonestWireIdxAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) q
        (.snd (.fst (.snd .v0))) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))
      (fun _ _ => True) (q * (dlCBw w (2 * ℓ + 130000) + 100)) := by
  have hw64 : 64 ≤ w :=
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD.ramWordWindow_ge64 hWin).1
  refine keok_pure_aExpr_dyn (2 * ℓ + 2 ^ 22) 0 3839 0
    (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
    (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks_sound ℓ Pt hPt)
    (frEps k) _ ?hp ?henv ?hok ?hdyn (fun _ _ _ => trivial)
  case hp =>
    simp [findRevHonestWireIdxAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.findRevHonestWireIdxE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.boolEqE,
      Expr.v0, Expr.v1, Expr.v2, ExprOps,
      Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsPureE2EOp]
  case henv =>
    intro ρ hp _
    match ρ, hp with
    | .cons _ .nil, ⟨h1, h2, _, _⟩ => exact ⟨⟨h1, h2, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩
  case hok =>
    intro ρ hp _
    match ρ, hp with
    | .cons x .nil, ⟨_, _, _, hc⟩ =>
    simp only [findRevHonestWireIdxAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.findRevHonestWireIdxE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.boolEqE,
      Expr.v0, Expr.v1, Expr.v2]
    dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl]
    dsimp only [aExpr, AEnv.get, frEps, gsShpK, kindSessHShp,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp]
    and_intros
    all_goals first | trivial | (simp only [Fits] at hFq ⊢; omega) | skip
    refine Or.inr ⟨trivial, fun j hj => ?_⟩
    simp only [AEnv.get_zero, AEnv.get_succ]
    dsimp only [envHd, shpOf]
    dsimp only [AEnv.get, Shp.max, Shp.addMul, Shp.sub, Shp.Le, Shp.zero,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks]
    have hg := frGate_of_fits (ℓ := ℓ) w Wc x.2.2.2 hc hF
    have hjq : j < q := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    clear hj
    and_intros
    all_goals first | exact True.intro |
      (simp only [Fits, Nat.zero_add, Nat.zero_max, Nat.max_zero, Nat.max_self,
        Nat.add_sub_cancel_left, Nat.mul_one] at hFq ⊢; omega) | skip
    all_goals exact hg
  case hdyn =>
    intro ρ hp _
    match ρ, hp with
    | .cons x .nil, ⟨_, _, ⟨_, hR⟩, _⟩ =>
    simp only [findRevHonestWireIdxAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.findRevHonestWireIdxE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.boolEqE,
      Expr.v0, Expr.v1, Expr.v2]
    dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
      Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork]
    simp only [Nat.zero_add, Nat.add_zero]
    dsimp only [Expr.eval, Env.get]
    refine (foldrX_le_of_mem _ _ (dlCBw w (2 * ℓ + 130000)) _ _ fun r hr acc => ?_).trans
      (Nat.mul_le_mul (List.length_take_le _ _) (Nat.le_add_right _ _))
    have hb := blobEq_rec_le_w (w := w) (2 * ℓ + 130000) r.1 x.2.2.2 (hR r (List.mem_of_mem_take hr))
    rcases acc with ⟨o, n⟩
    cases o with
    | some _ => exact Nat.zero_le _
    | none =>
      dsimp only [Option.elim,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.rkPureOpW]
      simp only [max_self, Nat.add_zero]
      exact hb

end Leaves

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK
