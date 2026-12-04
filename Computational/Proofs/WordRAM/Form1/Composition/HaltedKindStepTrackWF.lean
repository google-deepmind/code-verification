/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`trackE`, `trkCtx`, `stOps` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
-- proof-setup: allow-public-import (`ShTrackWF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
-- proof-setup: allow-public-import (`compKindAnsPred` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Tracker-lookup support post `ShTrackWF` (`HaltedKindStepTrackWF`, #66 Track B)

Untrusted, proofs only. The tracker lookup `trackE` of the halted DR step (and its fallback
`initTrackZeroE`) only returns session handles satisfying `ShTrackWF`:

* `initTrackZeroE_shTrackWF`: the fresh tracker has an empty honest-wire list, and each initial V1
  braid state is either empty or the `.spqrNegotiateInit` answer, whose `2 ^ 20`-bit guard cap
  (`compKindAnsPred`) gives `≤ 2 ^ 17` bytes;
* `trackE_shTrackWF`: a found handle is a member of the session list (assumed `ShTrackWF`), and a
  missing one falls back to `initTrackZeroE`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepTrackWF

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (B Env Expr Sig Ops Ty atomicSig)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (trackE trkCtx stOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (bytes_len_le_of_sat
  v1_len_le_of_cap20)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT e2eEmbed
  initV1BraidStE initKemFailTrackE initKemFailSessionTrackE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListGetOptE)

/-! ## §1. `atomicListGetOptE` only returns list members -/

private theorem foldr_opt_mem {α β : Type} (f : α → β → β) (g : β → Option α) (init : β)
    (hinit : g init = none) (hf : ∀ x acc, g (f x acc) = some x ∨ g (f x acc) = g acc) :
    ∀ (xs : List α) (y : α), g (xs.foldr f init) = some y → y ∈ xs
  | [], _, h => by simp only [List.foldr_nil, hinit] at h; cases h
  | x :: xs, y, h => by
    rw [List.foldr_cons] at h
    rcases hf x (xs.foldr f init) with hx | hx
    · rw [hx] at h; cases h; exact List.mem_cons_self
    · rw [hx] at h; exact List.mem_cons_of_mem _ (foldr_opt_mem f g init hinit hf xs y h)

private theorem ite_some_or {α : Type} (c : Prop) [Decidable c] (y : α) (a : Option α) :
    (if c then some y else a) = some y ∨ (if c then some y else a) = a := by
  by_cases hc : c <;> simp [hc]

/-- `atomicListGetOptE K l i` evaluates to `some x` only for a member `x` of `l`. -/
theorem atomicListGetOptE_eval_mem {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (N : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (ρ : Env Γ) {x : t.denote}
    (h : (atomicListGetOptE N lE iE).eval ρ = some x) : x ∈ lE.eval ρ :=
  List.mem_of_mem_take (foldr_opt_mem _ Prod.snd _ rfl (fun _ _ => ite_some_or _ _ _) _ x h)

/-! ## §2. The fresh tracker -/

section Init

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the embedding of tracker ops. -/
local notation "EMB" => e2eEmbed ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [Inhabited Pt] [Zero Pt] in
/-- `.spqrNegotiateInit`-style answer `(b, some (some v₁))` under `ofCapAndNat cap 0`. -/
theorem sat_cap_some_some_bytes {cap' : ℕ}
    {y : (Ty.prod .bool (.opt (.opt (B (ℓ := ℓ) (Pt := Pt) 32)))).denote}
    (h : Sat (aEnc ℓ Pt) _ (ofCapAndNat cap' 0 _) y)
    {v₁ : (B (ℓ := ℓ) (Pt := Pt) 32).denote} (hy : y.2 = some (some v₁)) :
    9 * v₁.length + 1 ≤ cap' := by
  obtain ⟨y₁, y₂⟩ := y
  dsimp only at hy
  subst hy
  exact bytes_len_le_of_sat (s₁ := cap' + 2) v₁ h.2

omit [Inhabited Pt] [Zero Pt] in
/-- Trivial post for any expression. -/
private theorem kET {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (hWin : RAMWordWindow w) (e : Expr KO Γ t) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P e
      (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **Initial V1 braid state**: `≤ 2 ^ 17` bytes. -/
theorem initV1BraidSt_len (hWin : RAMWordWindow w) (isAlice : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) (pqrKeyE : Expr KO Γ _root_.ReductionDsl.BV256) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initV1BraidStE EMB isAlice pqrKeyE) (fun _ v => v.length ≤ 2 ^ 17) := by
  unfold initV1BraidStE
  refine HaltedKindKSuppCong.KESuppNF.caseOpt
    (Re := fun _ (o : Option (Option (B (ℓ := ℓ) (Pt := Pt) 32).denote)) =>
      ∀ v₁, o = some (some v₁) → 9 * v₁.length + 1 ≤ 2 ^ 20) ?_ ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.snd ?_
    refine HaltedKindKSuppAns.KESuppNF.tabledOp_ans hWin _ rfl _ (by exact trivial)
      (kET hWin _) ?_
    intro ρ x _ _ y hy v₁ hv
    exact sat_cap_some_some_bytes (hy rfl).2 hv
  · exact HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => Nat.zero_le _
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => ?_
    match ρ, hp with
    | .cons none _, _ => exact Nat.zero_le _
    | .cons (some v) _, ⟨_, hv⟩ => exact v1_len_le_of_cap20 (hv v rfl)

/-- **Fresh tracker**: both V1 braid states are `≤ 2 ^ 17` bytes. -/
theorem initKemFailTrack_v1 (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) (pqrKeyE : Expr KO Γ _root_.ReductionDsl.BV256) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initKemFailTrackE EMB pqrKeyE)
      (fun _ tr => tr.2.2.1.1.length ≤ 2 ^ 17 ∧ tr.2.2.1.2.length ≤ 2 ^ 17) := by
  unfold initKemFailTrackE
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Rb := fun _ (t : (Ty.prod _
        (Ty.prod (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32)) _)).denote) =>
      t.2.1.1.length ≤ 2 ^ 17 ∧ t.2.1.2.length ≤ 2 ^ 17)
    (kET hWin _) ?_ fun _ _ _ _ _ h => h
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Rb := fun _ (t :
        (Ty.prod (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32)) _).denote) =>
      t.1.1.length ≤ 2 ^ 17 ∧ t.1.2.length ≤ 2 ^ 17)
    (kET hWin _) ?_ fun _ _ _ _ _ h => h
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Ra := fun _ (t : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32)).denote) =>
      t.1.length ≤ 2 ^ 17 ∧ t.2.length ≤ 2 ^ 17)
    ?_ (kET hWin _) fun _ _ _ _ h _ => h
  exact HaltedKindKSuppCong.KESuppNF.pair (initV1BraidSt_len hWin true _ _)
    (initV1BraidSt_len hWin false _ _) fun _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩

/-- **Fresh session tracker** is `ShTrackWF`. -/
theorem initKemFailSessionTrack_shTrackWF (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) (pqrKeyE : Expr KO Γ _root_.ReductionDsl.BV256) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initKemFailSessionTrackE EMB pqrKeyE) (fun _ sh => ShTrackWF ℓ sh) := by
  unfold initKemFailSessionTrackE
  refine HaltedKindKSuppCong.KESuppNF.pair (Rb := fun _ l => l = [])
    (initKemFailTrack_v1 hWin P pqrKeyE)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  intro _ _ _ _ hx hy
  subst hy
  exact ⟨hx, fun _ he => nomatch he⟩

/-- **`initTrackZeroE` is `ShTrackWF`.** -/
theorem initTrackZeroE_shTrackWF
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (stOps ℓ MP).initTrackZeroE (fun _ sh => ShTrackWF ℓ sh) :=
  initKemFailSessionTrack_shTrackWF hWin P _

end Init

/-! ## §3. The tracker lookup -/

/-- **`trackE` is `ShTrackWF`** when every handle of the session list is. -/
theorem trackE_shTrackWF {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (b : QueryBudget) (qSt : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt)))
    (P : Env (trkCtx S ℓ Pt Γ') → Prop)
    (hSess : ∀ act po top ρ, P (.cons act (.cons po (.cons top ρ))) →
      ∀ sh ∈ top.1.2, ShTrackWF ℓ sh) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P (trackE (S := S) (MP := MP) Γ' b qSt) (fun _ sh => ShTrackWF ℓ sh) := by
  unfold trackE
  refine HaltedKindKSuppCong.KESuppNF.caseOpt
    (Re := fun _ o => ∀ sh, o = some sh → ShTrackWF ℓ sh) ?_
    (initTrackZeroE_shTrackWF S ℓ MP w hWin cap _) ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hP sh hsh => ?_
    match ρ, hP, hsh with
    | .cons act (.cons po (.cons top ρ)), hP, hsh =>
      exact hSess act po top ρ hP sh (atomicListGetOptE_eval_mem _ _ _ _ hsh)
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => ?_
    match ρ, hp with
    | .cons sh _, ⟨_, h⟩ => exact h sh rfl

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepTrackWF
