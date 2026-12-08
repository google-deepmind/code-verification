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

Untrusted, proofs only. Discharges `FinFuel … 0` for `finRetE` (`finishLocalSmE2EE` plus the outer
tracker `listSetE`, both op-free at budget `0`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eSig smQT)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Abstract (ModelPrimBundle)
open _root_.ReductionDsl (Env Expr Ops Ty atomicSig atomicE2EOps)
open E2E.Dsl.HaltedDrSessionLifter (atomicListSetE)
open E2E.Dsl.HaltedDrSessionSimAux (appLiftE appLiftE_eval)
open E2E.Dsl.LocalSessionStepAux (listGetOptE listSetE)
open E2E.Dsl.M2Interfaces (e2eGsTy)
open E2E.Dsl.M3Interfaces (e2eDrvStateTy)
open E2E.Dsl.PqxdhSimTypes (env_get_succ env_get_zero)
open E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open E2E.Dsl.HaltedDrSessionSimDispatch (prepLocalSmInTy prepLocalSmCtxTy prepLocalSmE2EE
  finishLocalSmInTy finishLocalSmE2EE)
open Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftTy_denote_eq liftVal liftVal_heq)
open WordRAM.Compile.CodeSizeDepth (ExprOps)
open WordRAM.Compile.ExtAssembleC (QueryCode)
open WordRAM.Compile.Interface (exprFitsW)
open HaltedCompNativeChain (mpArgsOfBundle)
open HaltedKindDrSimSOKD (KEOK.appLiftE KEOK.conseq KEOK.foldrB_pure KEOK.ite)
open HaltedKindH7AsmGlue (FinFuel FinPre)
open HaltedKindKEOKProj (KEOK.fst KEOK.snd)
open HaltedKindKiQueryOkKEOKRo (KEOK.letEq KEOK.struct isStruct)
open HaltedKindPureSubprogsSOKDKi (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr
  exprWork_eq_zero_of_noOps)
open HaltedKindReachInst (kindQTot)
open HaltedKindReachSplit (kindReach_iff)
open HaltedKindSimBase (pureifyExpr rkPureOpW)
open HaltedKindSimExpr (KEOK KEOK.caseOpt KEOK.letE KEOK.pair KEOK.pure)
open HaltedKindStepWalk (KO armCtx finRetE nInstOf stepArmPre_cons stepOutT)
open Inst1 (compKindIface hwPos)
open PureifyOps (IsPureE2EOp)

section IndexBound

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem foldr_getStep_lt {α : Type} (L i : ℕ) :
    ∀ (xs : List α) {d : α},
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + i = L) = true then some x else acc.2))
        (0, none)).2 = some d → i < L
  | [], _, h => nomatch h
  | _ :: xs, _, h => by
    dsimp only [List.foldr_cons] at h
    split at h
    · have := of_decide_eq_true ‹_›; omega
    · exact foldr_getStep_lt L i xs h

private theorem ite_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · exact Or.inr h
  · exact Or.inl h

private theorem caseOpt_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
    {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u}
    {ρ : Env Γ} {v : u.denote} (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

private theorem prepLocalSmE2EE_eval_inr_idx_lt (nInst nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ))).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst nCorr nPrins).eval (.cons x .nil) = .inr p) :
    x.2.1 < x.1.2.2.2.1.length := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, hd, -⟩; · exact (Sum.inl_ne_inr h).elim
  dsimp only [listGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval,
    env_get_zero, env_get_succ] at hd
  exact foldr_getStep_lt _ _ _ hd

private theorem appLiftPrep_inr_idx_lt {Γ : List (Ty (atomicSig ℓ Pt))} (nInst nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ)))).denote)
    (h : (appLiftE (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst nCorr nPrins) argE).eval ρ = .inr pa) :
    (argE.eval ρ).2.1 < (argE.eval ρ).1.2.2.2.1.length := by
  let x : (prepLocalSmInTy S ℓ).denote := cast (liftTy_denote_eq _) (argE.eval ρ)
  have hx : liftVal (Pt := Pt) x = argE.eval ρ :=
    eq_of_heq ((liftVal_heq x).trans (cast_heq (liftTy_denote_eq _) _))
  rw [appLiftE_eval _ argE ρ x hx.symm] at h; rw [← hx]
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) nInst nCorr nPrins).eval (.cons x .nil) with
  | inl _ => rw [hr] at h; cases h
  | inr p =>
    have hlt := prepLocalSmE2EE_eval_inr_idx_lt (Pt := Pt) nInst nCorr nPrins x p hr
    obtain ⟨⟨_, _, _, insts, _⟩, ix, _⟩ := x
    change ix < (List.map _ insts).length; rwa [List.length_map]

private theorem finPre_idx_le [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)
    (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ'))
    (hFin : FinPre S ℓ MP qep w n b qStart qs G m ρ) :
    (ρ.get (.succ (.succ (.succ (.succ .zero))))).2.1 ≤ qStart := by
  rcases ρ with _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ0⟩⟩⟩⟩⟩
  obtain ⟨hStep, htop, hpo, hinr, -⟩ := (stepArmPre_cons (MP := mpArgsOfBundle MP)
    _ _ (onlineClampedBudget b) qStart sh act po top ρ0).1 hFin
  have hlt := appLiftPrep_inr_idx_lt (S := S) (ℓ := ℓ) (Pt := Pt)
    (nInstOf S (onlineClampedBudget b) qStart) (onlineClampedBudget b).q_total
    (onlineClampedBudget b).q_total (.pair (.fst (.fst .v0)) (.snd .v0))
    (.cons top ρ0) act (hinr ▸ hpo).symm
  have hKR := (kindReach_iff S ℓ _ b qStart (kindQTot b qStart qs) (m + 1)
    (ρ0.get (.succ .zero))).1 hStep.1.2.1
  have hLenLe : (ρ0.get (.succ .zero)).1.2.2.2.1.length ≤ qStart + 1 :=
    hKR.2.2.2.1.1.trans (Nat.add_le_add_right (Nat.min_le_left qStart _) 1)
  have hlt' : top.2.1 < top.1.1.2.2.2.1.length := hlt
  have h1 : top.1 = ρ0.get (.succ .zero) := by rw [htop]; rfl
  rw [h1] at hlt'
  exact Nat.le_of_lt_succ (hlt'.trans_le hLenLe)

end IndexBound

section Combinators

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
set_option hygiene false in
local notation "KO" => KEOK S ℓ w cap MP hWin qc Q_dom

private theorem keok_pair_true {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE Γ b}
    (ha : KO P ea (fun _ _ => True) 0) (hb : KO P eb (fun _ _ => True) 0) :
    KO P (.pair ea eb) (fun _ _ => True) 0 :=
  (KEOK.pair ha hb).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

private theorem keok_struct_true {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AE Γ a) (he : isStruct e = true) : KO P e (fun _ _ => True) 0 :=
  KEOK.struct e he fun _ _ => trivial

private theorem keok_atomicListSetE_zero {K : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (lE : AE Γ (.list t)) (iE : AE Γ .nat) (xE : AE Γ t)
    (hl : isStruct lE = true) (hi : isStruct iE = true) (hx : isStruct xE = true)
    (hK : Fits w K) (hBound : ∀ ρ, P ρ → Fits w (K + 1 + iE.eval ρ)) :
    KO P (atomicListSetE K lE iE xE) (fun _ _ => True) 0 := by
  refine KEOK.letEq (Ba := 0) (Bb := 0)
    (KEOK.struct _ (by simp only [isStruct, hl, hi, hx, Bool.and_self]) (fun _ _ => rfl)) ?_
  have hpLen : ExprOps IsPureE2EOp
      (Expr.len (.fst .v0) : AE (.prod (.list t) (.prod .nat t) :: Γ) .nat) := by
    simp [ExprOps, Expr.v0]
  refine KEOK.letEq (Ba := 0) (Bb := 0)
    (KEOK.pure (.len (.fst .v0)) hpLen
      (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)) ?_
  let fStep : AE (t :: .prod .nat (.list t) :: .nat :: .prod (.list t) (.prod .nat t) :: Γ)
      (.prod .nat (.list t)) :=
    .pair (.add (.fst .v1) (.nat 1))
      (.cons (.ite (.eqN (.add (.add (.fst .v1) (.nat 1)) (.fst (.snd .v3))) .v2)
        (.snd (.snd .v3)) .v0) (.snd .v1))
  have hpz : ExprOps IsPureE2EOp
      (Expr.pair (.nat 0) .nil :
        AE (.nat :: .prod (.list t) (.prod .nat t) :: Γ) (.prod .nat (.list t))) := by
    simp [ExprOps]
  have hpf : ExprOps IsPureE2EOp fStep := by
    simp [fStep, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  have h0f : ExprOps (fun _ => False) fStep := by
    simp [fStep, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  refine (KEOK.snd (KEOK.foldrB_pure (hWin := hWin) (K := K) (M := K)
    (a := t) (b := .prod .nat (.list t)) (l := .fst .v1) (z := .pair (.nat 0) .nil) (f := fStep)
    (Bl := 0) (Bz := 0) (Bf := 0) (ElemP := fun _ _ => True)
    (AccP := fun _ m acc => acc.1 = m ∧ acc.2.length = m) (by simp [ExprOps, Expr.v1]) hpz hpf hK
    (KEOK.struct _ rfl fun _ _ => ⟨Nat.min_le_left K _, fun _ _ => trivial⟩)
    (KEOK.pure (.pair (.nat 0) .nil) hpz
      (fun ρ _ _ => (exprFitsW_pureifyExpr (.pair (.nat 0) .nil) hpz ρ).2
        ⟨by
          unfold exprFitsW
          unfold Fits at hK ⊢
          omega, trivial⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => le_rfl))
    (fun m hm => KEOK.pure fStep hpf (fun ρf hPf _ => ?_) (fun ρf hPf _ => ?_)
      (fun ρf _ _ => Nat.le_of_eq (exprWork_eq_zero_of_noOps (rkPureOpW ℓ Pt w)
        (pureifyExpr fStep hpf) ρf (exprOps_noOps_pureifyExpr fStep hpf h0f)))))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  · rcases ρf with _ | ⟨_, _ | ⟨⟨acc1, acc2⟩, _ | ⟨_, _ | ⟨⟨_, pi, _⟩, ρ⟩⟩⟩⟩
    obtain ⟨⟨⟨hPρ, hpEq⟩, -⟩, -, hm1, hm2⟩ := hPf
    have hp2 : (pi : ℕ) = iE.eval ρ := congrArg (fun q => q.2.1) hpEq
    have hBi : Fits w (K + 1 + pi) := hp2 ▸ hBound ρ hPρ
    have hacc1 : (acc1 : ℕ) = m := hm1
    have hacc2 : acc2.length = m := hm2
    have hFle : ∀ u, u ≤ K + 1 + pi → Fits w u := fun u hu => by unfold Fits at hBi ⊢; omega
    have h1 := hFle 1 (by omega)
    have ha1 : Fits w ((acc1 : ℕ) + 1) := hacc1 ▸ hFle (m + 1) (by omega)
    rw [exprFitsW_pureifyExpr]
    exact ⟨⟨trivial, h1, ha1⟩,
      ⟨⟨⟨⟨trivial, h1, ha1⟩, trivial, hacc1 ▸ hFle (m + 1 + pi) (by omega)⟩, trivial⟩,
        (ite_self True).symm ▸ trivial⟩, trivial, hacc2 ▸ hFle (m + 1) (by omega)⟩
  · rcases ρf with _ | ⟨_, _ | ⟨⟨acc1, acc2⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
    exact ⟨congrArg (· + 1) hPf.2.2.1, congrArg (· + 1) hPf.2.2.2⟩

private theorem keok_finRetE {Γ' : List (Ty (atomicSig ℓ Pt))}
    {P : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') → Prop}
    (bOn : QueryBudget) (qSt : ℕ) (hFitK : Fits w (nInstOf S bOn qSt))
    (hBound : ∀ ρ, P ρ →
      Fits w (nInstOf S bOn qSt + 1 + (ρ.get (.succ (.succ (.succ (.succ .zero))))).2.1)) :
    KO P (finRetE (S := S) (MP := MP) Γ' bOn qSt) (fun _ _ => True) 0 := by
  unfold finRetE
  refine keok_pair_true (keok_struct_true _ rfl) (keok_pair_true ?_ ?_)
  · refine KEOK.appLiftE (Ba := 0) (Bf := 0)
      (a := finishLocalSmInTy S ℓ) (b := e2eDrvStateTy S ℓ)
      (f := finishLocalSmE2EE (S := S) (nInstOf S bOn qSt))
      (Qa := fun _ x => Fits w (nInstOf S bOn qSt + 1 + x.2.1))
      (Qb := fun _ _ => True)
      (KEOK.struct _ rfl fun ρ hP => hBound ρ hP) ?_ (fun _ _ _ _ _ _ => trivial)
    unfold finishLocalSmE2EE
    refine KEOK.letEq (Ba := 0) (Bb := 0) (KEOK.struct _ rfl fun _ _ => rfl) ?_
    refine keok_pair_true (keok_struct_true _ rfl)
      (keok_pair_true (keok_struct_true _ rfl)
        (keok_pair_true (keok_struct_true _ rfl)
          (keok_pair_true ?_ (keok_pair_true ?_ (keok_struct_true _ rfl)))))
    · exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl hFitK fun ρ2 hP2 => by
        rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP2.1.choose_spec.2
    · exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl hFitK fun ρ2 hP2 => by
        rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP2.1.choose_spec.2
  · exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl hFitK fun ρ hP => hBound ρ hP

end Combinators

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
  have hQ_le : qStart ≤ kindQTot b qStart qs := by unfold kindQTot; omega
  have hFitBig : Fits w (qStart + kindQTot b qStart qs + 2 ^ 33) := hGlue.2.2.1
  have hFitK : Fits w (nInstOf S (onlineClampedBudget b) qStart) := by
    unfold Fits at hFitBig ⊢; omega
  have hFitMax : Fits w (nInstOf S (onlineClampedBudget b) qStart + 1 + qStart) := by
    unfold Fits at hFitBig ⊢; omega
  exact keok_finRetE (onlineClampedBudget b) qStart hFitK fun ρ hFin =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (finPre_idx_le MP qep w n b qStart qs G m ρ hFin) _)
      hFitMax

end P6

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin
