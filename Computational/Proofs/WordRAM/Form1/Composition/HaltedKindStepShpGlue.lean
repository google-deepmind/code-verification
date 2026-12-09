/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KESuppNF`, `compKindAnsPred`, `hwPos`, `RAMWordWindow` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
-- proof-setup: allow-public-import (`trackE`, `topE`, `prepE`, `trkCtx`, `stepCtx`, `StepArmPre` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
-- proof-setup: allow-public-import (`ArmShpIn`, `gsShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`KindReachSem`, `kindReachShp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
import Computational.Proofs.WordRAM.Session.RouterMacroCerts
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-! # Pre-side glue of the halted DR step shape walk (`HaltedKindStepShpGlue`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpGlue

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty Sig Ops atomicE2EOps atomicSig)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListGetOptE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT e2eEmbed
  initV1BraidStE initKemFailTrackE initKemFailSessionTrackE)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp kindSessHShp
  kindSessHShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindReachSem
  kindReachShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stOps stepCtx trkCtx
  armCtx topE prepE trackE StepArmPre stepArmPre_cons)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (bytes_len_le_of_sat
  v1_len_le_of_cap20)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (sat_u64)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

private theorem foldr_opt_mem {α β : Type} (f : α → β → β) (g : β → Option α) (init : β)
    (hinit : g init = none) (hf : ∀ x acc, g (f x acc) = some x ∨ g (f x acc) = g acc) :
    ∀ (xs : List α) (y : α), g (xs.foldr f init) = some y → y ∈ xs
  | [], _, h => by simp only [List.foldr_nil, hinit] at h; cases h
  | x :: xs, y, h => by
    rw [List.foldr_cons] at h
    rcases hf x (xs.foldr f init) with hx | hx <;> rw [hx] at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (foldr_opt_mem f g init hinit hf xs y h)

private theorem ite_some_or {α : Type} (c : Prop) [Decidable c] (y : α) (a : Option α) :
    (if c then some y else a) = some y ∨ (if c then some y else a) = a := by
  by_cases hc : c <;> simp [hc]

private theorem atomicListGetOptE_mem {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (ρ : Env Γ) {x : t.denote}
    (h : (atomicListGetOptE K lE iE).eval ρ = some x) : x ∈ lE.eval ρ :=
  List.mem_of_mem_take (foldr_opt_mem _ Prod.snd _ rfl (fun _ _ => ite_some_or _ _ _) _ x h)

section Init

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [Inhabited Pt] [Zero Pt] in
private theorem kET {hw : 0 < w}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

@[expose] def trk0 (t : Ty (atomicSig ℓ Pt)) (v : t.denote) : Prop :=
  Sat (aEnc ℓ Pt) t (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) 0 (0 + 2 ^ 32) t) v

omit [Inhabited Pt] [Zero Pt] in
private theorem trk0_v1 (bs : (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (h : bs.length ≤ 2 ^ 17) : trk0 (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32) bs := by
  refine ⟨?_, ?_⟩
  · show (bs.length + 32 - 1) / 32 ≤ 2 * ℓ + 130000; omega
  · show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 18 * ℓ + 2 ^ 21; rw [aEnc_bytes_length]; omega

omit [Inhabited Pt] [Zero Pt] in
private theorem trk0_u64 (v : BitVec 64) : trk0 (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt)) v := by
  obtain ⟨a1, a2⟩ := sat_u64 (ℓ := ℓ) (Pt := Pt) (K := 64) le_rfl v
  exact ⟨Nat.le_trans a1 (show 64 + 2 ≤ 2 * ℓ + 130000 by omega),
    Nat.le_trans a2 (show 64 ≤ 18 * ℓ + 2 ^ 21 by omega)⟩

private theorem initV1Atomic_len (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (isAlice : Bool)
    (pqrKeyE : Expr KO Γ (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initV1BraidStE EMB isAlice pqrKeyE) (fun _ y => y.length ≤ 2 ^ 17) := by
  unfold initV1BraidStE
  refine HaltedKindKSuppCong.KESuppNF.caseOpt
    (Re := fun _ (o : (Ty.opt (Ty.opt (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32))).denote) =>
      ∀ bs, o = some (some bs) → bs.length ≤ 2 ^ 17) ?_
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => Nat.zero_le _)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons none _, _ => Nat.zero_le _
      | .cons (some bs) _, h => h.2 bs rfl)
  refine HaltedKindKSuppExpr.KESuppNF.snd
    (R := fun _ (o : (Ty.opt (Ty.opt (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32))).denote) =>
      ∀ bs, o = some (some bs) → bs.length ≤ 2 ^ 17)
    (HaltedKindKSuppAns.KESuppNF.tabledOp_ans hWin
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl .spqrNegotiateInit)))) rfl _ (by trivial) (kET _)
      fun _ _ _ _ y hy bs hbs => ?_)
  obtain ⟨_, _⟩ := y; change _ = some (some bs) at hbs; subst hbs
  exact v1_len_le_of_cap20 (bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) bs (hy rfl).2.2)

private theorem initTrackZero_shp (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      ((stOps ℓ MP).initTrackZeroE (Γ := Γ))
      (fun _ sh => Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh ∧ ShTrackWF ℓ sh) := by
  change KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
    (initKemFailSessionTrackE EMB _) _
  unfold initKemFailSessionTrackE initKemFailTrackE
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Ra := fun _ (t : (kemTrackT ℓ Pt).denote) => trk0 _ t ∧ (t.2.2.1.1.length ≤ 2 ^ 17 ∧ t.2.2.1.2.length ≤ 2 ^ 17))
    (Rb := fun _ l => l = []) ?_
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => rfl)
    fun _ _ _ _ ha hb => by
      subst hb; exact ⟨⟨ha.1, Nat.zero_le _, fun _ h => nomatch h⟩, ha.2, fun _ h => nomatch h⟩
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET _) ?_
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ => trk0 _)
    (Rb := fun _ (t : (Ty.prod _ (Ty.prod (Ty.prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)) _)).denote) =>
      trk0 _ t ∧ (t.2.1.1.length ≤ 2 ^ 17 ∧ t.2.1.2.length ≤ 2 ^ 17))
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trk0_u64 _) ?_
    fun _ _ _ _ ha hb => ⟨⟨ha, hb.1⟩, hb.2⟩
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ => trk0 _)
    (Rb := fun _ (t : (Ty.prod (Ty.prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)) _).denote) =>
      trk0 _ t ∧ (t.1.1.length ≤ 2 ^ 17 ∧ t.1.2.length ≤ 2 ^ 17))
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
    fun _ _ _ _ ha hb => ⟨⟨ha, hb.1⟩, hb.2⟩
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Ra := fun _ (t : (Ty.prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)).denote) =>
      trk0 _ t ∧ (t.1.length ≤ 2 ^ 17 ∧ t.2.length ≤ 2 ^ 17))
    (Rb := fun _ => trk0 _) ?_
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ =>
      ⟨⟨Nat.zero_le _, fun _ h => nomatch h⟩, ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, trivial⟩)
    fun _ _ _ _ ha hb => ⟨⟨ha.1, hb⟩, ha.2⟩
  exact HaltedKindKSuppCong.KESuppNF.pair (initV1Atomic_len hWin true _) (initV1Atomic_len hWin false _)
    fun _ _ _ _ h₁ h₂ => ⟨⟨trk0_v1 _ h₁, trk0_v1 _ h₂⟩, h₁, h₂⟩

end Init

section Track

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

@[expose] def SessArmOK (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (sh : (sessHTy ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) sh ∧ ShTrackWF ℓ sh

theorem trackE_shp (hWin : RAMWordWindow w) {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget)
    (qSt k : ℕ) (Q : Env (trkCtx S ℓ Pt Γ') → Prop)
    (hQ : ∀ ρ3, Q ρ3 → ∀ sh ∈ (envHd (envTl (envTl ρ3))).1.2, SessArmOK ℓ k sh) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q
      (trackE (MP := MP) Γ' b qSt) (fun _ sh => SessArmOK ℓ k sh) := by
  unfold trackE
  exact HaltedKindKSuppCong.KESuppNF.caseOpt
    (Re := fun (ρ : Env (trkCtx S ℓ Pt Γ')) (o : Option (sessHTy ℓ Pt).denote) =>
      ∀ x, o = some x → x ∈ (envHd (envTl (envTl ρ))).1.2)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), _, _, hx => atomicListGetOptE_mem _ _ _ _ hx)
    ((initTrackZero_shp hWin).conseq (fun _ _ => trivial) fun _ _ _ h =>
      ⟨sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ (Nat.zero_le k)) h.1, h.2⟩)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons x ρ, h => hQ ρ h.1 x (h.2 x rfl))

end Track

section State

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

@[expose] def StepShpPre (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (k : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  (∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) gs ∧ GsWFW k gs) ∧
  (∀ sh ∈ s.2, SessArmOK ℓ k sh)

theorem stepShpPre_of_reach {nIO : ℕ} {b : QueryBudget} {qS qTot m : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (hS : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) s)
    (hR : KindReachSem S ℓ b qS qTot m s) : StepShpPre S ℓ Pt (qTot - m) s := by
  obtain ⟨-, hgs, -, hsh⟩ := hR
  refine ⟨fun d hd gs hg => ⟨?_, hgs d hd gs hg⟩, fun sh h => ⟨hS.2.2 sh h, hsh sh h⟩⟩
  have hd' := (hS.1.2.2.2.1.2 d hd).2.2.2.2.2
  rw [Option.mem_def] at hg; rw [hg] at hd'; exact hd'

end State

section Step

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

theorem trackE_shp_step (hWin : RAMWordWindow w) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (b : QueryBudget) (qSt k : ℕ) (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hP : ∀ ρ, P ρ → StepShpPre S ℓ Pt k (envHd (envTl ρ))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fun ρ3 => ((P (envTl (envTl (envTl ρ3))) ∧
          envHd (envTl (envTl ρ3)) = (topE (MP := MP) Γ').eval (envTl (envTl (envTl ρ3)))) ∧
        envHd (envTl ρ3) = (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl ρ3))) ∧
        envHd (envTl ρ3) = .inr (envHd ρ3))
      (trackE (MP := MP) Γ' b qSt) (fun _ sh => SessArmOK ℓ k sh) := by
  refine trackE_shp hWin b qSt k _ fun
    | .cons _ (.cons _ (.cons top ρ)), ⟨⟨⟨hPρ, htop⟩, _⟩, _⟩ => by
      change top = (topE (MP := MP) Γ').eval ρ at htop; subst htop
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact (hP _ hPρ).2

omit [Inhabited Pt] [Zero Pt] in
theorem armShpIn_of_stepArmPre {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt k : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hP : ∀ ρ, P ρ → StepShpPre S ℓ Pt k (envHd (envTl ρ)))
    (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h : StepArmPre (MP := MP) P (fun _ sh => SessArmOK ℓ k sh) b qSt ρ4) :
    ArmShpIn ℓ k (envHd (envTl ρ4)).1 (envHd ρ4) := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, hpo, hinr, hsh⟩ := (stepArmPre_cons P _ b qSt sh act po top ρ).1 h
  obtain ⟨hmem, hg⟩ := HaltedKindPrepGhostSem.appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act
    (hpo.symm.trans hinr)
  subst htop; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
  exact ⟨(hP _ hPρ).1 _ hmem act.1 hg, hsh⟩

end Step

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpGlue
