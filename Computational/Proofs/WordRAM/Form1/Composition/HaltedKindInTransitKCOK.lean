/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DlArmKCOK`, `ArmShpIn` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
-- proof-setup: allow-public-import (`DrReceiveKCOK`, `bLen` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK
-- proof-setup: allow-public-import (`IsInlE2EOp`, `liftPureAtomicExpr` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
-- proof-setup: allow-public-import (`shpOf` in exported defs)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
-- proof-setup: allow-public-import (`GsWFW` in exported defs)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.ReductionDsl.CostAlg.Work

/-! # Shared in-transit-walk `KCOK` helpers (`HaltedKindInTransitKCOK`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B Env Expr Ty atomicPureOps atomicSig)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTrans e2eGsTy e2eInTransitE e2eRecTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr liftE2EExpr_cost)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat aExpr aExpr_sound)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genOpHooks overrideHooks)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_le_min
  encode_listBitVec8_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCallExc compPureCw
  compPureGateHooks compPureGateHooks_sound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (KEOK.pure_aExpr_cost_dep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen drOO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp isPure_liftE2E
  liftPureAtomicExpr pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr_eval rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.pure)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length sessExcB sessPureHooks)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

section Core
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- Every in-transit record of `gs` carries a ciphertext of at most `R` bytes. -/
@[expose] def DlRecOK (R : ℕ) (gs : (gsAtomicTy ℓ Pt).denote) : Prop :=
  ∀ r ∈ gs.2.2.2.2.2.2.1, r.2.2.1.length ≤ R

/-- Per-record dynamic `bytesEq` weight at `64 ≤ w`. -/
@[expose] def dlCB (R : ℕ) : ℕ := 35 + 13 * ((9 * R + 1) / 64)

/-- Word-size-parametric per-record weight. -/
@[expose] def dlCBw (w R : ℕ) : ℕ := 35 + 13 * ((9 * R + 1) / w)

theorem dlCBw_le_dlCB {w : ℕ} (R : ℕ) (hw : 64 ≤ w) : dlCBw w R ≤ dlCB R := by
  unfold dlCBw dlCB
  have : (9 * R + 1) / w ≤ (9 * R + 1) / 64 := Nat.div_le_div_left hw (by decide)
  omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
theorem inTransit_mem {Γ : List (Ty (e2eSig ℓ))}
    (q : ℕ) (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (qPE : Expr (drOO ℓ MP) Γ .bool)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    {r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote}
    (hr : (liftE2EExpr (Pt := Pt) (e2eInTransitE q sE qPE cE)).eval ρ = some r) :
    r ∈ ((liftE2EExpr (Pt := Pt) sE).eval ρ).2.2.2.2.2.2.1 := by
  dsimp only [e2eInTransitE, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, liftVar, Env.get] at hr
  exact List.mem_of_mem_take (List.mem_of_find?_eq_some hr)

/-- Dependent-`ε` analogue of `KEOK.liftPure_aExpr_cost`. -/
theorem keok_liftPure_aExpr_cost_dep (L G Nb K C : ℕ) (H : OpHooks (atomicPureOps ℓ Pt))
    (hH : H.Sound (aEnc ℓ Pt)) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (ε : Env (liftCtx (Pt := Pt) Γ) → AEnv (liftCtx (Pt := Pt) Γ))
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) (hp : ExprOps IsInlE2EOp e)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hcw : ExprOps (fun o => compPureCw ℓ Pt L G Nb K o ≤ C * (atomicPureOps ℓ Pt).cost o)
      (liftPureAtomicExpr (Pt := Pt) e hp))
    (hcost : C * e.cost ≤ B)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) t)
        (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).1
        ((liftPureAtomicExpr (Pt := Pt) e hp).eval ρ) → Q ρ ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) Q B := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  refine KEOK.pure_aExpr_cost_dep hWin L G Nb K C H hH ε (liftE2EExpr (Pt := Pt) e) hp' henv
    (fun ρ h0 hρ => by rw [heq]; exact hok ρ h0 hρ) (by rw [heq]; exact hcw)
    (by rw [liftE2EExpr_cost]; exact hcost) (fun ρ hp0 hρ hs => by
      rw [heq] at hs
      have hev : (liftPureAtomicExpr (Pt := Pt) e hp).eval ρ = (liftE2EExpr (Pt := Pt) e).eval ρ := by
        rw [← heq]; exact pureifyExpr_eval (liftE2EExpr (Pt := Pt) e) hp' ρ
      rw [← hev] at hs; exact hpost ρ hp0 hρ hs)

/-- Dynamic-work analogue of `keok_liftPure_aExpr_cost_dep`. -/
theorem keok_liftPure_aExpr_dyn (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt))
    (hH : H.Sound (aEnc ℓ Pt)) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (ε : Env (liftCtx (Pt := Pt) Γ) → AEnv (liftCtx (Pt := Pt) Γ))
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) (hp : ExprOps IsInlE2EOp e)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hdyn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork (rkPureOpW ℓ Pt w) (liftPureAtomicExpr (Pt := Pt) e hp) ρ ≤ B)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) t)
        (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).1
        ((liftPureAtomicExpr (Pt := Pt) e hp).eval ρ) → Q ρ ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) Q B := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  have hHg := compPureGateHooks_sound w L G Nb K H hH
  refine KEOK.pure (liftE2EExpr (Pt := Pt) e) hp'
    (fun ρ h0 hρ => by rw [heq]; exact (aExpr_sound w (aEnc ℓ Pt) _ hHg _ (ε ρ) ρ (henv ρ h0 hρ) (hok ρ h0 hρ)).1)
    (fun ρ h0 hρ => hpost ρ h0 hρ (aExpr_sound w (aEnc ℓ Pt) _ hHg _ (ε ρ) ρ (henv ρ h0 hρ) (hok ρ h0 hρ)).2)
    (fun ρ h0 hρ => by rw [heq]; exact hdyn ρ h0 hρ)

/-- `loopX` over a list whose members each cost at most `c`. -/
theorem loopX_le_of_mem {α : Type} (K c : ℕ) (xs : List α) (f : α → ℕ) (hf : ∀ x ∈ xs, f x ≤ c) :
    loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum (fun x hx => hf x (List.mem_of_mem_take hx))
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  exact (h2 ▸ h1).trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

/-- One record comparison, word-size-parametric. -/
theorem blobEq_rec_le_w (R : ℕ) (a b : List (BitVec 8)) (ha : a.length ≤ R) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ dlCBw w R := by
  rw [encode_listBitVec8_length a, encode_listBitVec8_length b]
  have h1 := blobEqExtra_le_min w (9 * a.length + 1) (9 * b.length + 1)
  have h2 : min (9 * a.length + 1) (9 * b.length + 1) / w ≤ (9 * R + 1) / w :=
    Nat.div_le_div_right ((Nat.min_le_left _ _).trans (by omega))
  unfold dlCBw; omega

/-- One record comparison at `64 ≤ w`. -/
theorem blobEq_rec_le (R : ℕ) (hw : 64 ≤ w) (a b : List (BitVec 8)) (ha : a.length ≤ R) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ dlCB R :=
  (blobEq_rec_le_w R a b ha).trans (dlCBw_le_dlCB R hw)

omit [DecidableEq Pt] [Zero Pt] in
/-- `pGet` of a `GsWFW` game state is `GhostSnapWFW`. -/
theorem ghostSnap_pGet {k : ℕ} (gs : (gsAtomicTy ℓ Pt).denote) (b : Bool) (h : GsWFW k gs) :
    GhostSnapWFW k (if b = true then gs.1.2 else gs.1.1) := by
  cases b <;> [exact h.1; exact h.2]

/-- Gate obligation of the deliver walk's `bytesEq 32 32` node. -/
@[expose] def DlGateOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (w L Wc : ℕ) :
    Prop :=
  ∀ c : (atomicSig ℓ Pt).den (.bytes 32), bLen ℓ Pt c ≤ Wc →
    Fits w (opFitsK * w * ((sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
        ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) +
      2 ^ w * compPureCallExc L 0 3839 0 (sessPureHooks ℓ Pt) (.bytesEq 32 32)
        ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) + 1))

omit [DecidableEq Pt] [Zero Pt] in
/-- Linear `opIo` bound for the deliver walk's `bytesEq 32 32` gate node. -/
theorem dlGate_opIo_le (c : (atomicSig ℓ Pt).den (.bytes 32)) :
    (sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
        ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) ≤
      2 * (2 * ℓ + 2 ^ 21) + 2 * AtomicSort.blocks ℓ Pt (.bytes 32) c + 4 := by
  simp only [sessPureHooks, overrideHooks, genOpHooks, fitB, AtomicPureOp.dom, AtomicPureOp.cod,
    AtomicPureOp.cost, Ty.ioCap, B, atomicSig, AtomicSort.ioCap, ite_self, PNat.val_ofNat]
  omega

/-- Closed-form `DlGateOK` from the headline width premise. -/
theorem dlGateOK_of_fits (w Wc : ℕ) (hF : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23))) :
    DlGateOK ℓ Pt w (2 * ℓ + 2 ^ 22) Wc := by
  intro c hc
  have hexc : compPureCallExc (2 * ℓ + 2 ^ 22) 0 3839 0 (sessPureHooks ℓ Pt) (.bytesEq 32 32)
      ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) = 0 := by
    simp only [compPureCallExc, sessExcB]; omega
  have hio := dlGate_opIo_le (ℓ := ℓ) (Pt := Pt) c
  have hl := aEnc_bytes_length ℓ Pt 32 c
  have hblk : AtomicSort.blocks ℓ Pt (.bytes 32) c = (c.length + 32 - 1) / 32 := rfl
  simp only [bLen] at hc
  rw [hexc, Nat.mul_zero, Nat.add_zero]
  exact Nat.lt_of_le_of_lt (by simp only [opFitsK]; exact Nat.mul_le_mul_left _ (by omega)) hF

/-- Witness, Regime A (`w = 64`). -/
theorem dlGate_fits_regimeA : Fits 64 (16 * 64 * (2 ^ 20 + 4 * 2 ^ 20 + 2 ^ 23)) := by
  unfold Fits; norm_num

/-- Witness, Regime B (`w = 192`). -/
theorem dlGate_fits_regimeB : Fits 192 (16 * 192 * (2 ^ 130 + 4 * 999999 + 2 ^ 23)) := by
  unfold Fits; norm_num

end Core

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK
