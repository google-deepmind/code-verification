/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`FinFuel` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase

/-!
# Final-`ret` glue fuel of the halted DR step (`HaltedKindH7AsmGlueFin`, #67 H7 assembly)

Untrusted, proofs only. Discharges `FinFuel … 0` (`finRetE`, the lifted `finishLocalSmE2EE` plus the
outer tracker `listSetE`, both at budget `0` with zero operator/query premises):

* `finPre_idx_le`: when `prepE` returns `.inr act` on a `StepPre` state (`FinPre`), its first
  `listGetOptE` succeeded on `insts`, so the session index satisfies `idx ≤ qStart`;
* `keok_atomicListSetE_zero`: generic `KEOK` rule for `atomicListSetE K lE iE xE` at budget `0`
  via `KEOK.letEq`, `KEOK.struct`, `KEOK.snd`, and `KEOK.foldrB_pure`;
* `finFuel`: `FinFuel … 0` assembled compositionally with `KEOK.pair`, `KEOK.appLiftE`,
  `KEOK.letEq`, `KEOK.struct`, and `keok_atomicListSetE_zero`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eSig e2eOps smQT)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Abstract (ModelPrimBundle)
open _root_.ReductionDsl (Env Expr Ops Ty Var atomicSig atomicE2EOps)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListSetE liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftE appLiftE_eval)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (prepLocalSmInTy prepLocalSmCtxTy
  prepLocalSmE2EE finishLocalSmInTy finishLocalSmE2EE)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listGetOptE listSetE isBobAcceptSmRespE
  setInstMetaAcceptE)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eInstMetaTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (env_get_zero env_get_succ)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVal liftVal_heq
  liftTy_denote_eq)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.appLiftE
  KEOK.foldrB_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (FinPre GlueHyps FinFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj (KEOK.snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (isStruct KEOK.struct
  KEOK.letEq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.pure KEOK.pair)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps stepOutT outT
  armCtx topE prepE finRetE nInstOf stepArmPre_cons)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)

/-! ## Session index bound from `FinPre` -/

section IndexBound

private theorem foldr_getStep_lt {α : Type} (L i : ℕ) :
    ∀ (xs : List α) {d : α},
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + i = L) = true then some x else acc.2))
        (0, none)).2 = some d → i < L
  | [], _, h => by cases h
  | x :: xs, d, h => by
    dsimp only [List.foldr_cons] at h
    by_cases hc :
        decide ((xs.foldr (fun y (acc : ℕ × Option α) =>
          (acc.1 + 1, if decide (acc.1 + 1 + i = L) = true then some y else acc.2))
          (0, none)).1 + 1 + i = L) = true
    · have heq := of_decide_eq_true hc
      omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      exact foldr_getStep_lt L i xs h

private theorem listGetOptE_eval_lt {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (ρ : Env Γ)
    {d : t.denote} (h : (listGetOptE K lE iE).eval ρ = some d) :
    iE.eval ρ < (lE.eval ρ).length := by
  dsimp only [listGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval,
    env_get_zero, env_get_succ] at h
  exact foldr_getStep_lt (lE.eval ρ).length (iE.eval ρ) ((lE.eval ρ).take K) h

private theorem ite_inv {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  cases hc : c.eval ρ
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h

private theorem caseOpt_inv {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t u : Ty (e2eSig ℓ)} {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u}
    {ρ : Env Γ} {v : u.denote} (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

private theorem prepLocalSmE2EE_eval_inr_idx_lt {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nInst nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ))).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst nCorr nPrins).eval (.cons x .nil) = .inr p) :
    x.2.1 < x.1.2.2.2.1.length := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h
  · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨d, hd, -⟩
  · exact (Sum.inl_ne_inr h).elim
  exact listGetOptE_eval_lt nInst _ _ (.cons x .nil) hd

private def unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

private theorem liftVal_prep_idx_lt {S : Setup} {ℓ : ℕ} {Pt : Type}
    (x : (prepLocalSmInTy S ℓ).denote) (h : x.2.1 < x.1.2.2.2.1.length) :
    (liftVal (Pt := Pt) x).2.1 < (liftVal (Pt := Pt) x).1.2.2.2.1.length := by
  obtain ⟨⟨b0, cp, adv, insts, rest⟩, ix, sq⟩ := x
  change ix < (List.map _ insts).length
  rwa [List.length_map]

private theorem appLiftPrep_inr_idx_lt {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} (nInst nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ)))).denote)
    (h : (appLiftE (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst nCorr nPrins) argE).eval ρ = .inr pa) :
    (argE.eval ρ).2.1 < (argE.eval ρ).1.2.2.2.1.length := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h
  rw [← hx]
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h ⊢
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) nInst nCorr nPrins).eval (.cons x .nil) with
  | inl p => rw [hr] at h; cases h
  | inr p =>
    exact liftVal_prep_idx_lt x (prepLocalSmE2EE_eval_inr_idx_lt (Pt := Pt) nInst nCorr nPrins x p hr)

private theorem finPre_idx_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)
    (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ'))
    (hFin : FinPre S ℓ MP qep w n b qStart qs G m ρ) :
    (ρ.get (.succ (.succ (.succ (.succ .zero))))).2.1 ≤ qStart := by
  rcases ρ with _ | ⟨y, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ0⟩⟩⟩⟩⟩
  obtain ⟨hStep, htop, hpo, hinr, -⟩ := (stepArmPre_cons (MP := mpArgsOfBundle MP)
    _ _ (onlineClampedBudget b) qStart sh act po top ρ0).1 hFin
  rw [hinr] at hpo
  have hlt := appLiftPrep_inr_idx_lt (S := S) (ℓ := ℓ) (Pt := Pt)
    (nInstOf S (onlineClampedBudget b) qStart)
    (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total
    (.pair (.fst (.fst .v0)) (.snd .v0)) (.cons top ρ0) act hpo.symm
  have hlt' : top.2.1 < top.1.1.2.2.2.1.length := hlt
  have htop1 : top.1 = ρ0.get (.succ .zero) := by
    rw [htop]
    rfl
  have hKR := (kindReach_iff S ℓ _ b qStart (kindQTot b qStart qs) (m + 1)
    (ρ0.get (.succ .zero))).1 hStep.1.2.1
  have hLenLe : (ρ0.get (.succ .zero)).1.2.2.2.1.length ≤ qStart + 1 :=
    hKR.2.2.2.1.1.trans (Nat.add_le_add_right (Nat.min_le_left qStart _) 1)
  rw [htop1] at hlt'
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt' hLenLe)

end IndexBound

/-! ## Generic `KEOK` combinators at budget `0` -/

section Combinators

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

private theorem keok_pair_true {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE Γ b}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea (fun _ _ => True) 0)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb (fun _ _ => True) 0) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair ea eb) (fun _ _ => True) 0 :=
  (KEOK.pair ha hb).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

/-- Generic `KEOK` rule for `atomicListSetE K lE iE xE` at budget `0` when `lE, iE, xE` are
structural and `K + 1 + iE.eval ρ` fits in a word. -/
private theorem keok_atomicListSetE_zero {K : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (lE : AE Γ (.list t)) (iE : AE Γ .nat) (xE : AE Γ t)
    (hl : isStruct lE = true) (hi : isStruct iE = true) (hx : isStruct xE = true)
    (hK : Fits w K) (hBound : ∀ ρ, P ρ → Fits w (K + 1 + iE.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicListSetE K lE iE xE) (fun _ _ => True) 0 := by
  refine KEOK.letEq (Ba := 0) (Bb := 0) ?harg ?hb1
  case harg =>
    refine KEOK.struct _ ?_ (fun _ _ => rfl)
    simp only [isStruct, hl, hi, hx, Bool.and_self]
  case hb1 =>
    refine KEOK.letEq (Ba := 0) (Bb := 0) ?hlen ?hb2
    case hlen =>
      have hpLen : ExprOps IsPureE2EOp
          (Expr.len (.fst .v0) : AE (.prod (.list t) (.prod .nat t) :: Γ) .nat) := by
        simp only [ExprOps, Expr.v0]
      exact KEOK.pure (.len (.fst .v0)) hpLen
        (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)
    case hb2 =>
      let fStep : AE (t :: .prod .nat (.list t) :: .nat :: .prod (.list t) (.prod .nat t) :: Γ)
          (.prod .nat (.list t)) :=
        .pair (.add (.fst .v1) (.nat 1))
          (.cons (.ite (.eqN (.add (.add (.fst .v1) (.nat 1)) (.fst (.snd .v3))) .v2)
            (.snd (.snd .v3)) .v0) (.snd .v1))
      have hpl : ExprOps IsPureE2EOp
          (Expr.fst .v1 : AE (.nat :: .prod (.list t) (.prod .nat t) :: Γ) (.list t)) := by
        simp only [ExprOps, Expr.v1]
      have hpz : ExprOps IsPureE2EOp
          (Expr.pair (.nat 0) .nil :
            AE (.nat :: .prod (.list t) (.prod .nat t) :: Γ) (.prod .nat (.list t))) := by
        simp only [ExprOps, and_self]
      have hpf : ExprOps IsPureE2EOp fStep := by
        simp only [fStep, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_self]
      have h0f : ExprOps (fun _ => False) fStep := by
        simp only [fStep, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_self]
      refine (KEOK.snd (KEOK.foldrB_pure (hWin := hWin) (K := K) (M := K)
        (a := t) (b := .prod .nat (.list t))
        (l := .fst .v1) (z := .pair (.nat 0) .nil) (f := fStep)
        (Bl := 0) (Bz := 0) (Bf := 0)
        (ElemP := fun _ _ => True) (AccP := fun _ m acc => acc.1 = m ∧ acc.2.length = m)
        hpl hpz hpf hK ?hfL ?hfZ ?hfS)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
      case hfL =>
        exact KEOK.struct _ rfl fun _ _ => ⟨Nat.min_le_left K _, fun _ _ => trivial⟩
      case hfZ =>
        exact KEOK.pure (.pair (.nat 0) .nil) hpz
          (fun ρ _ _ => (exprFitsW_pureifyExpr (.pair (.nat 0) .nil) hpz ρ).2
            ⟨by unfold exprFitsW; unfold Fits at hK ⊢; omega, trivial⟩)
          (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => le_rfl)
      case hfS =>
        intro m hm
        refine KEOK.pure fStep hpf (fun ρf hPf _ => ?_) (fun ρf hPf _ => ?_) (fun ρf _ _ => ?_)
        · rcases ρf with _ | ⟨x, _ | ⟨⟨acc1, acc2⟩, _ | ⟨L, _ | ⟨⟨pl, pi, px⟩, ρ⟩⟩⟩⟩
          obtain ⟨⟨⟨hPρ, hpEq⟩, -⟩, -, hm1, hm2⟩ := hPf
          have hBi : Fits w (K + 1 + pi) := by
            have h0 := hBound ρ hPρ
            have hp2 : (pi : ℕ) = iE.eval ρ := congrArg (fun q => q.2.1) hpEq
            rwa [hp2]
          rw [exprFitsW_pureifyExpr]
          have hacc1 : (acc1 : ℕ) = m := hm1
          have hacc2 : acc2.length = m := hm2
          have hFit1 : Fits w 1 := by unfold Fits at hBi ⊢; omega
          have hFitM1 : Fits w ((acc1 : ℕ) + 1) := by
            rw [hacc1]; unfold Fits at hBi ⊢; omega
          have hFitMI : Fits w ((acc1 : ℕ) + 1 + (pi : ℕ)) := by
            rw [hacc1]; unfold Fits at hBi ⊢; omega
          have hFitL1 : Fits w (acc2.length + 1) := by unfold Fits at hBi ⊢; omega
          exact ⟨⟨trivial, hFit1, hFitM1⟩,
            ⟨⟨⟨⟨trivial, hFit1, hFitM1⟩, trivial, hFitMI⟩, trivial⟩,
              (ite_self True).symm ▸ trivial⟩,
            trivial, hFitL1⟩
        · rcases ρf with _ | ⟨x, _ | ⟨⟨acc1, acc2⟩, _ | ⟨L, _ | ⟨p, ρ⟩⟩⟩⟩
          obtain ⟨-, -, hm1, hm2⟩ := hPf
          have hacc1 : (acc1 : ℕ) = m := hm1
          have hacc2 : acc2.length = m := hm2
          exact ⟨congrArg (· + 1) hacc1, congrArg (· + 1) hacc2⟩
        · exact Nat.le_of_eq (exprWork_eq_zero_of_noOps (rkPureOpW ℓ Pt w)
            (pureifyExpr fStep hpf) ρf (exprOps_noOps_pureifyExpr fStep hpf h0f))

omit [BitCodec Pt] in
private theorem lift_finishLocalSmE2EE_eq (K : ℕ) :
    liftE2EExpr (Pt := Pt)
      (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) K) =
      let in0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [finishLocalSmInTy S ℓ] (finishLocalSmInTy S ℓ) := .v0
      let ctx0 := Expr.fst (.snd (.snd in0))
      let qf0 := Expr.fst (.snd (.snd (.snd in0)))
      let resp0 := Expr.fst (.snd (.snd (.snd (.snd in0))))
      let im0 := Expr.fst (.snd ctx0)
      let ikc0 := Expr.snd (.snd ctx0)
      let in1 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [e2eInstMetaTy S ℓ, finishLocalSmInTy S ℓ] (finishLocalSmInTy S ℓ) := .v1
      let s1 := Expr.fst in1
      let ix1 := Expr.fst (.snd in1)
      let ctx1 := Expr.fst (.snd (.snd in1))
      let gs'1 := Expr.snd (.snd (.snd (.snd (.snd in1))))
      let d1 := Expr.fst ctx1
      let base1 := Expr.fst s1
      let cp1 := Expr.fst (.snd s1)
      let adv1 := Expr.fst (.snd (.snd s1))
      let insts1 := Expr.fst (.snd (.snd (.snd s1)))
      let metas1 := Expr.fst (.snd (.snd (.snd (.snd s1))))
      let tail1 := Expr.snd (.snd (.snd (.snd (.snd s1))))
      let dEnc' := Expr.pair (.fst d1) (.pair (.fst (.snd d1))
        (.pair (.fst (.snd (.snd d1))) (.pair (.fst (.snd (.snd (.snd d1))))
          (.pair (.fst (.snd (.snd (.snd (.snd d1))))) (.some gs'1)))))
      .letE (liftE2EExpr (Pt := Pt)
          (.ite (.and (.not (.fst im0)) (isBobAcceptSmRespE qf0 resp0))
            (setInstMetaAcceptE im0 ikc0) im0))
        (.pair (liftE2EExpr (Pt := Pt) base1)
          (.pair (liftE2EExpr (Pt := Pt) cp1)
            (.pair (liftE2EExpr (Pt := Pt) adv1)
              (.pair (atomicListSetE K (liftE2EExpr (Pt := Pt) insts1)
                  (liftE2EExpr (Pt := Pt) ix1) (liftE2EExpr (Pt := Pt) dEnc'))
                (.pair (atomicListSetE K (liftE2EExpr (Pt := Pt) metas1)
                    (liftE2EExpr (Pt := Pt) ix1) .v0)
                  (liftE2EExpr (Pt := Pt) tail1)))))) := rfl

omit [BitCodec Pt] in
private theorem finRetE_eq (Γ' : List (Ty (atomicSig ℓ Pt))) (bOn : QueryBudget) (qSt : ℕ) :
    finRetE (S := S) (MP := MP) Γ' bOn qSt =
      Expr.pair (.fst .v0)
        (.pair (appLiftE
            (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (nInstOf S bOn qSt))
            (.pair (.fst (.fst .v4))
              (.pair (.fst (.snd .v4))
                (.pair (.snd (.snd .v2))
                  (.pair (.fst (.snd .v2))
                    (.pair (.fst .v0) (.fst (.snd .v0))))))))
          (atomicListSetE (nInstOf S bOn qSt) (.snd (.fst .v4)) (.fst (.snd .v4))
            (.snd (.snd .v0)))) := rfl

private theorem keok_finRetE {Γ' : List (Ty (atomicSig ℓ Pt))}
    {P : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') → Prop}
    (bOn : QueryBudget) (qSt : ℕ)
    (hFitK : Fits w (nInstOf S bOn qSt))
    (hBound : ∀ ρ, P ρ →
      Fits w (nInstOf S bOn qSt + 1 +
        (ρ.get (.succ (.succ (.succ (.succ .zero))))).2.1)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (finRetE (S := S) (MP := MP) Γ' bOn qSt) (fun _ _ => True) 0 := by
  rw [finRetE_eq]
  refine keok_pair_true (KEOK.struct _ rfl fun _ _ => trivial) ?_
  refine keok_pair_true ?hFinish ?hSessSet
  case hFinish =>
    refine KEOK.appLiftE (Ba := 0) (Bf := 0)
      (a := finishLocalSmInTy S ℓ) (b := e2eDrvStateTy S ℓ)
      (f := finishLocalSmE2EE (S := S) (nInstOf S bOn qSt))
      (Qa := fun _ x =>
        Fits w (nInstOf S bOn qSt + 1 +
          (Expr.fst (.snd (.var Var.zero)) :
            AE [liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)] .nat).eval (.cons x .nil)))
      (Qb := fun _ _ => True)
      ?hArg ?hBody (fun _ _ _ _ _ _ => trivial)
    case hArg =>
      exact KEOK.struct _ rfl fun ρ hP => hBound ρ hP
    case hBody =>
      rw [lift_finishLocalSmE2EE_eq]
      refine KEOK.letEq (Ba := 0) (Bb := 0) (KEOK.struct _ rfl fun _ _ => rfl) ?_
      refine keok_pair_true (KEOK.struct _ rfl fun _ _ => trivial) ?_
      refine keok_pair_true (KEOK.struct _ rfl fun _ _ => trivial) ?_
      refine keok_pair_true (KEOK.struct _ rfl fun _ _ => trivial) ?_
      refine keok_pair_true ?hInstSet ?_
      · exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl hFitK fun ρ2 hP2 => by
          rcases ρ2 with _ | ⟨im', _ | ⟨in0, _⟩⟩
          exact hP2.1.choose_spec.2
      · refine keok_pair_true ?hMetaSet (KEOK.struct _ rfl fun _ _ => trivial)
        exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl hFitK fun ρ2 hP2 => by
          rcases ρ2 with _ | ⟨im', _ | ⟨in0, _⟩⟩
          exact hP2.1.choose_spec.2
  case hSessSet =>
    exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl hFitK fun ρ hP => hBound ρ hP

end Combinators

/-! ## `finFuel` proof -/

section P6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop)
  (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **(A5)** final-`ret` fuel: `finRetE` (`finishLocalSmE2EE` + `listSetE`) is op-free, bound `0`. -/
theorem finFuel : FinFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G 0 := by
  intro hGlue m Γ'
  have hK_le : nInstOf S (onlineClampedBudget b) qStart ≤ qStart := Nat.min_le_left qStart _
  have hQ_le : qStart ≤ kindQTot b qStart qs := by
    unfold kindQTot
    omega
  have hFitBig : Fits w (qStart + kindQTot b qStart qs + 2 ^ 33) := hGlue.2.2.1
  have hFitK : Fits w (nInstOf S (onlineClampedBudget b) qStart) := by
    unfold Fits at hFitBig ⊢
    omega
  have hFitMax : Fits w (nInstOf S (onlineClampedBudget b) qStart + 1 + qStart) := by
    unfold Fits at hFitBig ⊢
    omega
  exact keok_finRetE (onlineClampedBudget b) qStart hFitK fun ρ hFin => by
    have hix := finPre_idx_le S ℓ MP qep w n b qStart qs G m ρ hFin
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hix _) hFitMax

end P6

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin
