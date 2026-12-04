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
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
-- proof-setup: allow-public-import (`GsWFW` in exported defs)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.ReductionDsl.CostAlg.Work

/-!
# Shared in-transit-walk `KCOK` helpers (`HaltedKindInTransitKCOK`, #66 GENERIC-KOK H3b)

Shared by the deliver (`HaltedKindDlArmKCOK`) and inject (`HaltedKindIjArmKCOK`) arms: the
record cap `DlRecOK`, the per-record weight `dlCB`, the dependent-`ε` pure walkers, and the
`bytesEq 32 32` gate obligation `DlGateOK` with its closed form `dlGateOK_of_fits`.

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig B e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK KCOK.ite
  KCOK.caseOpt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.ret KCOK.bind
  KCOK.renComp KCOK.conseq KEOK.conseq KCOK.sample_bv256)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (shpOf sat_shpOf noTbl
  KEOK.pure_aExpr_cost_dep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (DlArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen drOO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK (DrReceiveKCOK)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrDlArmC
  dlCoreUnlifted runLiftedDlCore wk5Ren e2eTTop e2eR1T e2eR2T e2eDlArgT)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eInTransitE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (env_eta_cons)

open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

section Core

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- Every in-transit record of `gs` carries a ciphertext of at most `R` bytes. -/
@[expose] def DlRecOK (R : ℕ) (gs : (gsAtomicTy ℓ Pt).denote) : Prop :=
  ∀ r ∈ gs.2.2.2.2.2.2.1, r.2.2.1.length ≤ R

/-- Per-record dynamic `bytesEq` weight of the in-transit walk at record cap `R` bytes:
`blobEqExtra ≤ 35 + 13 * ((9 R + 1) / w)` at `64 ≤ w`. -/
@[expose] def dlCB (R : ℕ) : ℕ := 35 + 13 * ((9 * R + 1) / 64)

/-- Word-size-parametric per-record weight: `blobEqExtra ≤ 35 + 13 * ((9 R + 1) / w)` (any `w`).
At `64 ≤ w` it is at most `dlCB R` (`dlCBw_le_dlCB`); at Regime B (`w = 192`) it is ~3× smaller. -/
@[expose] def dlCBw (w R : ℕ) : ℕ := 35 + 13 * ((9 * R + 1) / w)

theorem dlCBw_le_dlCB {w : ℕ} (R : ℕ) (hw : 64 ≤ w) : dlCBw w R ≤ dlCB R := by
  unfold dlCBw dlCB
  have : (9 * R + 1) / w ≤ (9 * R + 1) / 64 := Nat.div_le_div_left hw (by decide)
  omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
theorem inTransit_mem {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (q : ℕ) (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (qPE : Expr (drOO ℓ MP) Γ .bool)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    {r : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecTy ℓ)).denote}
    (hr : (liftE2EExpr (Pt := Pt) (e2eInTransitE q sE qPE cE)).eval ρ = some r) :
    r ∈ ((liftE2EExpr (Pt := Pt) sE).eval ρ).2.2.2.2.2.2.1 := by
  dsimp only [e2eInTransitE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans,
    liftE2EExpr, Expr.eval, Expr.v0,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Env.get] at hr
  exact List.mem_of_mem_take (List.mem_of_find?_eq_some hr)


/-- Dependent-`ε` analogue of `KEOK.liftPure_aExpr_cost`: walks the cast-free
`liftPureAtomicExpr e hp` in `aExpr` under an environment-dependent abstract env. -/
theorem keok_liftPure_aExpr_cost_dep (L G Nb K C : ℕ)
    (H : Computational.Proofs.WordRAM.Compile.NatRange.OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt))
    (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (ε : Env (liftCtx (Pt := Pt) Γ) → AEnv (liftCtx (Pt := Pt) Γ))
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hp : ExprOps Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.IsInlE2EOp e)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ →
      EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks
        w L G Nb K H) (ε ρ) (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hcw : ExprOps
      (fun o => Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureCw
        ℓ Pt L G Nb K o ≤ C * (_root_.ReductionDsl.atomicPureOps ℓ Pt).cost o)
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr (Pt := Pt) e hp))
    (hcost : C * e.cost ≤ B)
    (hpost : ∀ ρ, P ρ → Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ →
      Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) t)
        (aExpr w (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks
          w L G Nb K H) (ε ρ) (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr (Pt := Pt) e hp)).1
        ((Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr (Pt := Pt) e hp).eval ρ) →
      Q ρ ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) Q B := by
  have hp' := Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.isPure_liftE2E (Pt := Pt) e hp
  have heq := Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  refine KEOK.pure_aExpr_cost_dep hWin L G Nb K C H hH ε (liftE2EExpr (Pt := Pt) e) hp' henv
    (fun ρ h0 hρ => by rw [heq]; exact hok ρ h0 hρ) (by rw [heq]; exact hcw)
    (by rw [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr_cost]; exact hcost)
    (fun ρ hp0 hρ hs => by
      rw [heq] at hs
      have hev : (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr (Pt := Pt) e hp).eval ρ =
          (liftE2EExpr (Pt := Pt) e).eval ρ := by
        rw [← heq]
        exact Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr_eval
          (liftE2EExpr (Pt := Pt) e) hp' ρ
      rw [← hev] at hs
      exact hpost ρ hp0 hρ hs)

/-- Dynamic-work analogue of `keok_liftPure_aExpr_cost_dep`: the `aExpr` walk supplies fits and
the post, while the work bound `exprWork rkPureOpW ≤ B` is proved directly, under `P ρ`. -/
theorem keok_liftPure_aExpr_dyn (L G Nb K : ℕ)
    (H : Computational.Proofs.WordRAM.Compile.NatRange.OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt))
    (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (ε : Env (liftCtx (Pt := Pt) Γ) → AEnv (liftCtx (Pt := Pt) Γ))
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hp : ExprOps Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.IsInlE2EOp e)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ →
      EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks
        w L G Nb K H) (ε ρ) (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hdyn : ∀ ρ, P ρ → Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ →
      Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.rkPureOpW ℓ Pt w)
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr (Pt := Pt) e hp) ρ ≤ B)
    (hpost : ∀ ρ, P ρ → Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ →
      Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) t)
        (aExpr w (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks
          w L G Nb K H) (ε ρ) (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr (Pt := Pt) e hp)).1
        ((Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr (Pt := Pt) e hp).eval ρ) →
      Q ρ ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) Q B := by
  have hp' := Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.isPure_liftE2E (Pt := Pt) e hp
  have heq := Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  have hHg := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks_sound
    w L G Nb K H hH
  refine Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure
    (liftE2EExpr (Pt := Pt) e) hp' (fun ρ h0 hρ => ?_) (fun ρ h0 hρ => ?_) (fun ρ h0 hρ => ?_)
  · rw [heq]
    exact (Computational.Proofs.WordRAM.Compile.NatRange.aExpr_sound w (aEnc ℓ Pt) _ hHg _ (ε ρ) ρ
      (henv ρ h0 hρ) (hok ρ h0 hρ)).1
  · exact hpost ρ h0 hρ (Computational.Proofs.WordRAM.Compile.NatRange.aExpr_sound w (aEnc ℓ Pt) _
      hHg _ (ε ρ) ρ (henv ρ h0 hρ) (hok ρ h0 hρ)).2
  · rw [heq]
    exact hdyn ρ h0 hρ

/-- `loopX` over a list whose members each cost at most `c`. -/
theorem loopX_le_of_mem {α : Type} (K c : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs, f x ≤ c) :
    Computational.Proofs.ReductionDsl.CostAlg.Work.loopX K xs f ≤ K * c := by
  unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum (fun x hx => hf x (List.mem_of_mem_take hx))
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  have h3 : (xs.take K).length ≤ K := List.length_take_le K xs
  calc ((xs.take K).map f).sum ≤ (xs.take K).length * c := h2 ▸ h1
    _ ≤ K * c := Nat.mul_le_mul_right c h3

/-- One record comparison: `blobEqExtra` on a `≤ R`-byte record ciphertext is at most `dlCB R`. -/
theorem blobEq_rec_le (R : ℕ) (hw : 64 ≤ w) (a b : List (BitVec 8)) (ha : a.length ≤ R) :
    Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra w
      (BitCodec.encode a).length (BitCodec.encode b).length ≤ dlCB R := by
  rw [Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.encode_listBitVec8_length a,
    Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.encode_listBitVec8_length b]
  have h1 := Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra_le_min w
    (9 * a.length + 1) (9 * b.length + 1)
  have hm : min (9 * a.length + 1) (9 * b.length + 1) ≤ 9 * R + 1 :=
    (Nat.min_le_left _ _).trans (by omega)
  have h2 : min (9 * a.length + 1) (9 * b.length + 1) / w ≤ (9 * R + 1) / 64 :=
    (Nat.div_le_div_right hm).trans (Nat.div_le_div_left hw (by decide))
  unfold dlCB
  omega

/-- One record comparison, word-size-parametric: `blobEqExtra` on a `≤ R`-byte record ciphertext
is at most `dlCBw w R` (no hypothesis on `w`). -/
theorem blobEq_rec_le_w (R : ℕ) (a b : List (BitVec 8)) (ha : a.length ≤ R) :
    Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra w
      (BitCodec.encode a).length (BitCodec.encode b).length ≤ dlCBw w R := by
  rw [Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.encode_listBitVec8_length a,
    Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.encode_listBitVec8_length b]
  have h1 := Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra_le_min w
    (9 * a.length + 1) (9 * b.length + 1)
  have hm : min (9 * a.length + 1) (9 * b.length + 1) ≤ 9 * R + 1 :=
    (Nat.min_le_left _ _).trans (by omega)
  have h2 : min (9 * a.length + 1) (9 * b.length + 1) / w ≤ (9 * R + 1) / w :=
    Nat.div_le_div_right hm
  unfold dlCBw
  omega

omit [DecidableEq Pt] [Zero Pt] in
/-- `pGet` of a `GsWFW` game state is `GhostSnapWFW`. -/
theorem ghostSnap_pGet {k : ℕ} (gs : (gsAtomicTy ℓ Pt).denote) (b : Bool)
    (h : GsWFW k gs) : GhostSnapWFW k (if b = true then gs.1.2 else gs.1.1) := by
  cases b
  · exact h.1
  · exact h.2

/-- **Gate obligation** of the deliver walk's single `bytesEq 32 32` node: the record operand has
the static `gsShpK` ciphertext slot, the deliver operand the exact shape of a `≤ Wc`-bit blob. -/
@[expose] def DlGateOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (w L Wc : ℕ) :
    Prop :=
  ∀ c : (atomicSig ℓ Pt).den (.bytes 32), bLen ℓ Pt c ≤ Wc →
    Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      ((Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
          ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25),
            (_root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) +
        2 ^ w * Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureCallExc
          L 0 3839 0 (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
          (.bytesEq 32 32)
          ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25),
            (_root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) + 1))

omit [DecidableEq Pt] [Zero Pt] in
/-- The gate node's `opIo`: `fitB` reads the blocks component, so only `2ℓ+2^21` and the deliver
blob's block count enter. -/
theorem dlGate_opIo_le (c : (atomicSig ℓ Pt).den (.bytes 32)) :
    (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
          ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25),
            (_root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) ≤
      2 * (2 * ℓ + 2 ^ 21) + 2 * _root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c + 4 := by
  simp only [Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.fitB,
    _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.Ty.ioCap,
    _root_.ReductionDsl.B, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap, ite_self, PNat.val_ofNat]
  omega

/-- **Gate fit, closed form**: at gate cap `L = 2ℓ + 2^22` the exception term vanishes and the
`opIo` is linear, so `DlGateOK` follows from the headline width premise alone. -/
theorem dlGateOK_of_fits (w Wc : ℕ) (hF : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23))) :
    DlGateOK ℓ Pt w (2 * ℓ + 2 ^ 22) Wc := by
  intro c hc
  have hexc : Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureCallExc
      (2 * ℓ + 2 ^ 22) 0 3839 0 (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
      (.bytesEq 32 32)
      ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25),
        (_root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) = 0 := by
    simp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureCallExc,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessExcB]
    omega
  have hio := dlGate_opIo_le (ℓ := ℓ) (Pt := Pt) c
  have hl := aEnc_bytes_length ℓ Pt 32 c
  have hblk : _root_.ReductionDsl.AtomicSort.blocks ℓ Pt (.bytes 32) c = (c.length + 32 - 1) / 32 :=
    rfl
  simp only [bLen] at hc
  rw [hexc, Nat.mul_zero, Nat.add_zero]
  unfold Fits at hF ⊢
  refine Nat.lt_of_le_of_lt ?_ hF
  simp only [Computational.Proofs.WordRAM.Compile.Interface.opFitsK]
  apply Nat.mul_le_mul_left
  omega

/-- Witness, Regime A (`w = 64`, `Wc = n = 2^20`, `ℓ ≤ 2^20`). -/
theorem dlGate_fits_regimeA : Fits 64 (16 * 64 * (2 ^ 20 + 4 * 2 ^ 20 + 2 ^ 23)) := by
  unfold Fits; norm_num

/-- Witness, Regime B (`w = 192`, `Wc = 2^130`, `ℓ = 999999`). -/
theorem dlGate_fits_regimeB : Fits 192 (16 * 192 * (2 ^ 130 + 4 * 999999 + 2 ^ 23)) := by
  unfold Fits; norm_num

end Core

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK
